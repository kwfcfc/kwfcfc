//! Executable checks of the optimiser.
//!
//! The Verus proofs cover the engine against the specification in
//! `src/sem.rs`.  These tests run the compiled code against an independent
//! interpreter that mirrors that specification, to catch mismatches between
//! the specification and what was meant (and to show the rules firing).
use std::cell::Cell;
use std::collections::HashMap;
use tiger_opt::ir::{Args, BinOp, Exp, Fun, Prog, Rt, Stm, args_of, copy_exp, copy_stm};
use tiger_opt::pipeline::{Pass, optimize, run_pipeline};
use tiger_opt::prog::optimize_prog;
use tiger_opt::sem::{Fault, Mode, Overflow, Width};
use tiger_opt::tiger::{mk_for, mk_ge, mk_gt, mk_while_pre};
use tiger_opt::wf::check_prog;

// ----- reference interpreter (mirrors src/sem.rs) --------------------------

#[derive(Clone, Debug, PartialEq)]
enum Event {
    Flush,
}

#[derive(Clone, Debug, PartialEq, Default)]
struct Env {
    temps: HashMap<u32, i64>,
    mem: HashMap<i64, i64>,
    /// The events so far (the world; no input is read yet).
    events: Vec<Event>,
}

/// Every outcome keeps the events, as in `src/sem.rs`.
#[derive(Clone, Debug, PartialEq)]
enum Outcome {
    Done(Env),
    Break(u32, Env),
    Fault(&'static str, Vec<Event>),
    Exit(i128, Vec<Event>),
    Timeout(Vec<Event>),
}

fn events(o: &Outcome) -> &[Event] {
    match o {
        Outcome::Done(e) | Outcome::Break(_, e) => &e.events,
        Outcome::Fault(_, w) | Outcome::Exit(_, w) | Outcome::Timeout(w) => w,
    }
}

/// `b` gets at least as far as `a` (`approx` in `src/sem.rs`).
fn approx(a: &Outcome, b: &Outcome) -> bool {
    match a {
        Outcome::Timeout(w) => events(b).starts_with(w),
        _ => a == b,
    }
}

fn fault_name(f: Fault) -> &'static str {
    match f {
        Fault::DivByZero => "div0",
        Fault::Overflow => "overflow",
    }
}

fn bits(m: Mode) -> u32 {
    match m.width {
        Width::W32 => 32,
        Width::W64 => 64,
    }
}

/// Truncate to the target width (two's complement).
fn wrap(v: i128, m: Mode) -> i128 {
    let b = bits(m);
    let modulus = 1i128 << b;
    let min = -(modulus / 2);
    (v - min).rem_euclid(modulus) + min
}

fn finish(v: i128, m: Mode) -> Result<i128, Fault> {
    if wrap(v, m) == v {
        Ok(v)
    } else {
        match m.overflow {
            Overflow::Wrap => Ok(wrap(v, m)),
            Overflow::Trap => Err(Fault::Overflow),
        }
    }
}

fn eval(e: &Exp, env: &Env, m: Mode) -> Result<i128, Fault> {
    match e {
        Exp::Const(c) => Ok(wrap(*c as i128, m)),
        Exp::Temp(t) => Ok(wrap(*env.temps.get(t).unwrap_or(&0) as i128, m)),
        Exp::Mem(a) => {
            let a = eval(a, env, m)?;
            Ok(wrap(*env.mem.get(&(a as i64)).unwrap_or(&0) as i128, m))
        }
        Exp::BinOp(op, a, b) => {
            let x = eval(a, env, m)?;
            let y = eval(b, env, m)?;
            match op {
                BinOp::Add => finish(x + y, m),
                BinOp::Sub => finish(x - y, m),
                BinOp::Mul => finish(x * y, m),
                // i128 `/` truncates towards zero, like `trunc_div`.
                BinOp::Div if y == 0 => Err(Fault::DivByZero),
                BinOp::Div => finish(x / y, m),
                BinOp::Lt => Ok((x < y) as i128),
                BinOp::Le => Ok((x <= y) as i128),
                BinOp::Eq => Ok((x == y) as i128),
                BinOp::Ne => Ok((x != y) as i128),
            }
        }
    }
}

fn eval_args(a: &Args, env: &Env, m: Mode) -> Result<Vec<i128>, Fault> {
    let mut vs = Vec::new();
    let mut a = a;
    while let Args::Cons(e, rest) = a {
        vs.push(eval(e, env, m)?);
        a = rest;
    }
    Ok(vs)
}

thread_local! {
    /// Calls run so far, to check that the random tests exercise them.
    static CALLS: Cell<u64> = const { Cell::new(0) };
}

/// A statement without calls.
fn exec(s: &Stm, env: Env, fuel: u64, mode: Mode) -> Outcome {
    run(s, env, fuel, mode, &[])
}

/// A statement against a table of functions.
fn run(s: &Stm, env: Env, fuel: u64, mode: Mode, funs: &[Fun]) -> Outcome {
    match s {
        Stm::Nop => Outcome::Done(env),
        Stm::Break(n) => Outcome::Break(*n, env),
        Stm::Move(t, e) => match eval(e, &env, mode) {
            Ok(v) => {
                let mut env = env;
                env.temps.insert(*t, v as i64);
                Outcome::Done(env)
            }
            Err(f) => Outcome::Fault(fault_name(f), env.events.clone()),
        },
        Stm::Store(a, v) => match eval(a, &env, mode).and_then(|a| Ok((a, eval(v, &env, mode)?))) {
            Ok((a, v)) => {
                let mut env = env;
                env.mem.insert(a as i64, v as i64);
                Outcome::Done(env)
            }
            Err(f) => Outcome::Fault(fault_name(f), env.events.clone()),
        },
        Stm::Seq(a, b) => match run(a, env, fuel, mode, funs) {
            Outcome::Done(env) => run(b, env, fuel, mode, funs),
            o => o,
        },
        Stm::If(c, a, b) => match eval(c, &env, mode) {
            Ok(0) => run(b, env, fuel, mode, funs),
            Ok(_) => run(a, env, fuel, mode, funs),
            Err(f) => Outcome::Fault(fault_name(f), env.events.clone()),
        },
        Stm::While(c, b) => match eval(c, &env, mode) {
            Ok(0) => Outcome::Done(env),
            Ok(_) if fuel == 0 => Outcome::Timeout(env.events),
            Ok(_) => match run(b, env, fuel - 1, mode, funs) {
                Outcome::Done(env) => run(s, env, fuel - 1, mode, funs),
                Outcome::Break(0, env) => Outcome::Done(env),
                Outcome::Break(n, env) => Outcome::Break(n - 1, env),
                o => o,
            },
            Err(f) => Outcome::Fault(fault_name(f), env.events.clone()),
        },
        // the callee starts with only its parameters set and shares memory;
        // a call uses one unit of fuel, and a missing function never returns
        Stm::Call(d, k, a) => match eval_args(a, &env, mode) {
            Err(f) => Outcome::Fault(fault_name(f), env.events.clone()),
            Ok(vs) => {
                let Some(fun) = funs.get(*k as usize) else { return Outcome::Timeout(env.events) };
                if fuel == 0 {
                    return Outcome::Timeout(env.events);
                }
                CALLS.with(|c| c.set(c.get() + 1));
                let mut callee = Env { temps: HashMap::new(), mem: env.mem.clone(), events: env.events.clone() };
                for (p, v) in fun.params.iter().zip(&vs) {
                    callee.temps.insert(*p, *v as i64);
                }
                let end = match run(&fun.body, callee, fuel - 1, mode, funs) {
                    Outcome::Done(e) | Outcome::Break(_, e) => e,
                    o => return o,
                };
                match eval(&fun.result, &end, mode) {
                    Err(f) => Outcome::Fault(fault_name(f), end.events),
                    Ok(v) => {
                        let mut env = Env { temps: env.temps, mem: end.mem, events: end.events };
                        if let Some(t) = d {
                            env.temps.insert(*t, v as i64);
                        }
                        Outcome::Done(env)
                    }
                }
            }
        },
        // the runtime library: no fuel
        Stm::RtCall(_, f, a) => match eval_args(a, &env, mode) {
            Err(e) => Outcome::Fault(fault_name(e), env.events.clone()),
            Ok(vs) => match f {
                Rt::Flush => {
                    let mut env = env;
                    env.events.push(Event::Flush);
                    Outcome::Done(env)
                }
                Rt::Exit => Outcome::Exit(vs.first().copied().unwrap_or(0), env.events),
            },
        },
    }
}

fn size_e(e: &Exp) -> u64 {
    match e {
        Exp::Const(_) | Exp::Temp(_) => 1,
        Exp::Mem(a) => 1 + size_e(a),
        Exp::BinOp(_, a, b) => 1 + size_e(a) + size_e(b),
    }
}

fn size(s: &Stm) -> u64 {
    match s {
        Stm::Nop => 0,
        Stm::Move(_, e) => 1 + size_e(e),
        Stm::Store(a, v) => 1 + size_e(a) + size_e(v),
        Stm::Seq(a, b) => size(a) + size(b),
        Stm::If(c, a, b) => 1 + size_e(c) + size(a) + size(b),
        Stm::While(c, b) => 1 + size_e(c) + size(b),
        Stm::Break(_) => 1,
        Stm::Call(_, _, a) | Stm::RtCall(_, _, a) => {
            let mut n = 1;
            let mut a = a;
            while let Args::Cons(e, rest) = a {
                n += size_e(e);
                a = rest;
            }
            n
        }
    }
}

// ----- constructors --------------------------------------------------------

fn c(v: i64) -> Exp {
    Exp::Const(v)
}
fn t(n: u32) -> Exp {
    Exp::Temp(n)
}
fn bin(op: BinOp, a: Exp, b: Exp) -> Exp {
    Exp::BinOp(op, Box::new(a), Box::new(b))
}
fn mv(n: u32, e: Exp) -> Stm {
    Stm::Move(n, e)
}
fn seq(a: Stm, b: Stm) -> Stm {
    Stm::Seq(Box::new(a), Box::new(b))
}
fn while_(c: Exp, b: Stm) -> Stm {
    Stm::While(c, Box::new(b))
}
fn if_(c: Exp, a: Stm, b: Stm) -> Stm {
    Stm::If(c, Box::new(a), Box::new(b))
}

fn simplify(e: Exp, mode: Mode) -> String {
    // through `optimize`, as a `Move` to temporary 0
    let r = optimize(&vec![Pass::Simplify], mv(0, e), mode);
    match r {
        Stm::Move(_, e) => format!("{e:?}"),
        other => panic!("unexpected {other:?}"),
    }
}

// ----- rules ---------------------------------------------------------------

const MODES: [Mode; 4] = [
    Mode { width: Width::W64, overflow: Overflow::Wrap },
    Mode { width: Width::W64, overflow: Overflow::Trap },
    Mode { width: Width::W32, overflow: Overflow::Wrap },
    Mode { width: Width::W32, overflow: Overflow::Trap },
];
const WRAP64: Mode = MODES[0];
const TRAP64: Mode = MODES[1];
const WRAP32: Mode = MODES[2];

fn show(e: &Exp) -> String {
    format!("{e:?}")
}

#[test]
fn constant_folding() {
    use BinOp::*;
    let e = bin(Add, bin(Mul, c(6), c(7)), bin(Div, c(-7), c(2)));
    assert_eq!(simplify(e, WRAP64), "Const(39)");
    // faulting or out-of-range results are left alone
    assert_eq!(simplify(bin(Div, c(1), c(0)), WRAP64), show(&bin(Div, c(1), c(0))));
    let ovf = || bin(Add, c(i64::MAX), c(1));
    assert_eq!(simplify(ovf(), WRAP64), show(&ovf()));
    // folding respects the target width
    let ovf32 = || bin(Add, c(i32::MAX as i64), c(1));
    assert_eq!(simplify(ovf32(), WRAP32), show(&ovf32()));
    assert_eq!(simplify(ovf32(), WRAP64), "Const(2147483648)");
}

#[test]
fn literals_are_truncated_to_the_target_width() {
    let env = Env::default();
    assert_eq!(eval(&c(1 << 32), &env, WRAP32).map_err(fault_name), Ok(0));
    assert_eq!(eval(&c(1 << 32), &env, WRAP64).map_err(fault_name), Ok(1 << 32));
    // so `if 2^32` is not folded to its then-branch on a 32-bit target
    let prog = || if_(c(1 << 32), mv(0, c(1)), mv(0, c(2)));
    let out = optimize(&vec![Pass::FoldBranches], prog(), WRAP32);
    assert_eq!(format!("{out:?}"), format!("{:?}", prog()));
    let out = optimize(&vec![Pass::FoldBranches], prog(), WRAP64);
    assert_eq!(format!("{out:?}"), format!("{:?}", mv(0, c(1))));
}

#[test]
fn identities() {
    use BinOp::*;
    for mode in MODES {
        assert_eq!(simplify(bin(Add, t(1), c(0)), mode), "Temp(1)");
        assert_eq!(simplify(bin(Mul, c(1), t(1)), mode), "Temp(1)");
        assert_eq!(simplify(bin(Div, t(1), c(1)), mode), "Temp(1)");
        assert_eq!(simplify(bin(Mul, t(1), c(0)), mode), "Const(0)");
        assert_eq!(simplify(bin(Sub, t(1), t(1)), mode), "Const(0)");
        assert_eq!(simplify(bin(Le, t(1), t(1)), mode), "Const(1)");
    }
}

#[test]
fn faults_are_not_dropped() {
    use BinOp::*;
    for mode in MODES {
        // `x / y` may divide by zero, so `(x / y) * 0` is not `0`
        let e = || bin(Mul, bin(Div, t(1), t(2)), c(0));
        assert_eq!(simplify(e(), mode), show(&e()));
        let e = || bin(Sub, bin(Div, t(1), t(2)), bin(Div, t(1), t(2)));
        assert_eq!(simplify(e(), mode), show(&e()));
    }
    // with trapping overflow, `x + 1` may fault too
    let e = || bin(Mul, bin(Add, t(1), c(1)), c(0));
    assert_eq!(simplify(e(), TRAP64), show(&e()));
    assert_eq!(simplify(e(), WRAP64), "Const(0)");
}

#[test]
fn reassociation_only_when_overflow_wraps() {
    use BinOp::*;
    // (x + 3) + 4  ->  x + 7
    let e = || bin(Add, bin(Add, t(1), c(3)), c(4));
    assert_eq!(simplify(e(), WRAP64), show(&bin(Add, t(1), c(7))));
    assert_eq!(simplify(e(), TRAP64), show(&e()));
    // ... because with trapping it could remove a fault:
    let env = Env { temps: HashMap::from([(1, i64::MAX)]), ..Env::default() };
    let e = bin(Add, bin(Add, t(1), c(1)), c(-1));
    assert_eq!(eval(&e, &env, TRAP64).map_err(fault_name), Err("overflow"));
    assert_eq!(eval(&bin(Add, t(1), c(0)), &env, TRAP64).map_err(fault_name), Ok(i64::MAX as i128));
}

#[test]
fn unrolling_bounds_growth() {
    use BinOp::*;
    // i := 0; while i < 10 do (s := s + i; i := i + 1)
    let body = seq(mv(1, bin(Add, t(1), t(0))), mv(0, bin(Add, t(0), c(1))));
    let lp = while_(bin(Lt, t(0), c(10)), body);
    let prog = seq(mv(0, c(0)), lp);
    let n = size(&prog);
    let out = optimize(&vec![Pass::Unroll { max_body: 100 }], prog, WRAP64);
    assert!(size(&out) <= 2 * n);
    // too big a body: left alone
    let body = seq(mv(1, bin(Add, t(1), t(0))), mv(0, bin(Add, t(0), c(1))));
    let lp = while_(bin(Lt, t(0), c(10)), body);
    let n = size(&lp);
    let out = optimize(&vec![Pass::Unroll { max_body: 3 }], lp, WRAP64);
    assert_eq!(size(&out), n);
}

#[test]
fn break_leaves_the_given_number_of_loops() {
    use BinOp::*;
    let break_if = |e: Exp, n: u32| if_(e, Stm::Break(n), Stm::Nop);
    // i := 0;
    // while 1 do (j := 0;
    //             while 1 do (if j == 2 then Break(n); j := j + 1);
    //             if i == 3 then Break(0); i := i + 1)
    let prog = |n: u32| {
        let inner = while_(c(1), seq(break_if(bin(Eq, t(1), c(2)), n), mv(1, bin(Add, t(1), c(1)))));
        let rest = seq(break_if(bin(Eq, t(0), c(3)), 0), mv(0, bin(Add, t(0), c(1))));
        seq(mv(0, c(0)), while_(c(1), seq(mv(1, c(0)), seq(inner, rest))))
    };
    let end = |i: i64| Env { temps: HashMap::from([(0, i), (1, 2)]), ..Env::default() };
    // `Break(0)` leaves the inner loop only, `Break(1)` both
    for (n, i) in [(0, 3), (1, 0)] {
        assert_eq!(exec(&prog(n), Env::default(), 64, WRAP64), Outcome::Done(end(i)));
        // a `break` in either copy of an unrolled body leaves the same loops
        for max_body in [0, 100] {
            let out = optimize(&vec![Pass::Unroll { max_body }], prog(n), WRAP64);
            assert_eq!(exec(&out, Env::default(), 64, WRAP64), Outcome::Done(end(i)));
        }
    }
    // a `break` with loops left to leave is an outcome of its own, and it
    // skips the rest
    let lone = seq(while_(c(1), Stm::Break(1)), mv(0, c(1)));
    assert_eq!(exec(&lone, Env::default(), 1, WRAP64), Outcome::Break(0, Env::default()));
}

// ----- from the Tiger AST (`src/tiger.rs`) ----------------------------------

#[test]
fn comparisons_keep_the_operand_order() {
    let vals = [i64::MIN, -1, 0, 1, i64::MAX];
    let env = Env::default();
    for mode in MODES {
        for x in vals {
            for y in vals {
                let (xv, yv) = (eval(&c(x), &env, mode).unwrap(), eval(&c(y), &env, mode).unwrap());
                let gt = eval(&mk_gt(c(x), c(y)), &env, mode);
                let ge = eval(&mk_ge(c(x), c(y)), &env, mode);
                assert_eq!(gt.map_err(fault_name), Ok((xv > yv) as i128));
                assert_eq!(ge.map_err(fault_name), Ok((xv >= yv) as i128));
            }
        }
    }
    // the left operand's fault comes first; swapping would report the right one's
    use BinOp::*;
    let div0 = || bin(Div, c(1), c(0));
    let ovf = || bin(Mul, c(i64::MIN), c(2));
    assert_eq!(eval(&mk_gt(div0(), ovf()), &env, TRAP64).map_err(fault_name), Err("div0"));
    assert_eq!(eval(&bin(Lt, ovf(), div0()), &env, TRAP64).map_err(fault_name), Err("overflow"));
}

/// `n := 0; for i := lo to hi do (n := n + 1; last := i)`, with `i` in 0,
/// the bound in 1, `n` in 2 and `last` in 3.
fn counting_for(lo: Exp, hi: Exp) -> Stm {
    use BinOp::*;
    let body = seq(mv(2, bin(Add, t(2), c(1))), mv(3, t(0)));
    seq(mv(2, c(0)), mk_for(0, 1, lo, hi, body))
}

#[test]
fn for_loops_run_from_lo_to_hi() {
    use BinOp::*;
    for mode in MODES {
        let (min, max) = match mode.width {
            Width::W32 => (i32::MIN as i64, i32::MAX as i64),
            Width::W64 => (i64::MIN, i64::MAX),
        };
        for (lo, hi) in [(1, 5), (3, 3), (-2, 1), (max - 2, max), (min, min + 2)] {
            let out = exec(&counting_for(c(lo), c(hi)), Env::default(), 64, mode);
            let Outcome::Done(env) = out else { panic!("{mode:?} {lo}..{hi}: {out:?}") };
            assert_eq!(env.temps[&2], hi - lo + 1, "{mode:?} {lo}..{hi}");
            assert_eq!(env.temps[&3], hi, "{mode:?} {lo}..{hi}");
        }
        // an empty range runs no iteration
        let out = exec(&counting_for(c(5), c(1)), Env::default(), 64, mode);
        let Outcome::Done(env) = out else { panic!("{out:?}") };
        assert_eq!(env.temps[&2], 0);
        // `while i <= hi do (body; i := i + 1)` would be wrong at `hi = MAX`:
        // it overflows under `Trap`, and wraps around forever under `Wrap`
        let step = seq(mv(2, bin(Add, t(2), c(1))), mv(0, bin(Add, t(0), c(1))));
        let naive = seq(mv(0, c(max - 1)), while_(bin(Le, t(0), c(max)), step));
        let expect = match mode.overflow {
            Overflow::Trap => Outcome::Fault("overflow", vec![]),
            Overflow::Wrap => Outcome::Timeout(vec![]),
        };
        assert_eq!(exec(&naive, Env::default(), 64, mode), expect);
    }
    // the bounds are evaluated once, left to right: `hi` reads `mem[0]`,
    // which the body changes
    let body = Stm::Store(c(0), bin(Add, Exp::Mem(Box::new(c(0))), c(1)));
    let prog = mk_for(0, 1, c(1), Exp::Mem(Box::new(c(0))), body);
    let env = Env { mem: HashMap::from([(0, 3)]), ..Env::default() };
    let out = exec(&prog, env, 64, WRAP64);
    let Outcome::Done(end) = out else { panic!("{out:?}") };
    assert_eq!(end.mem[&0], 6);
    let div0 = || bin(Div, c(1), c(0));
    let ovf = || bin(Mul, c(i64::MIN), c(2));
    let prog = mk_for(0, 1, div0(), ovf(), Stm::Nop);
    assert_eq!(exec(&prog, Env::default(), 64, TRAP64), Outcome::Fault("div0", vec![]));
    // `Break(0)` in the body ends the `for`
    let body = seq(if_(bin(Eq, t(0), c(4)), Stm::Break(0), Stm::Nop), mv(2, bin(Add, t(2), c(1))));
    let out = exec(&mk_for(0, 1, c(1), c(10), body), Env::default(), 64, WRAP64);
    let Outcome::Done(env) = out else { panic!("{out:?}") };
    assert_eq!(env.temps[&2], 3);
}

#[test]
fn a_break_in_a_while_condition_leaves_the_enclosing_loop() {
    use BinOp::*;
    // i := 0; while i < 10 do (i := i + 1;
    //   while (if i == 3 then break; 0) do ())
    // The `break` belongs to the outer loop, so lowering makes it `Break(1)`.
    let prog = |n: u32| {
        let pre = if_(bin(Eq, t(0), c(3)), Stm::Break(n), Stm::Nop);
        let inner = mk_while_pre(pre, c(0), Stm::Nop);
        seq(mv(0, c(0)), while_(bin(Lt, t(0), c(10)), seq(mv(0, bin(Add, t(0), c(1))), inner)))
    };
    let ends_with = |n: u32, i: i64| {
        let end = Env { temps: HashMap::from([(0, i)]), ..Env::default() };
        assert_eq!(exec(&prog(n), Env::default(), 64, WRAP64), Outcome::Done(end));
    };
    ends_with(1, 3);
    // as `Break(0)` it would only end the inner loop
    ends_with(0, 10);
    // without statements in the condition, `While` runs the same way
    let body = || mv(1, bin(Sub, t(1), c(1)));
    let env = Env { temps: HashMap::from([(1, 4)]), ..Env::default() };
    let plain = exec(&while_(bin(Lt, c(0), t(1)), body()), env.clone(), 64, WRAP64);
    let pre = exec(&mk_while_pre(Stm::Nop, bin(Lt, c(0), t(1)), body()), env, 64, WRAP64);
    assert_eq!(plain, pre);
}

// ----- calls ---------------------------------------------------------------

fn call(d: Option<u32>, k: u32, a: Vec<Exp>) -> Stm {
    Stm::Call(d, k, args_of(a))
}

#[test]
fn calls_bind_parameters_and_share_memory() {
    use BinOp::*;
    // f(x, y) = (mem[0] := x; x * y + t7): the callee's t7 is its own, so 0
    let f = || Fun {
        params: vec![0, 1],
        body: Stm::Store(c(0), t(0)),
        result: bin(Add, bin(Mul, t(0), t(1)), t(7)),
    };
    let funs = [f()];
    let env = Env { temps: HashMap::from([(0, 10), (7, 100)]), ..Env::default() };
    let out = run(&call(Some(3), 0, vec![c(6), c(7)]), env, 8, WRAP64, &funs);
    // the caller's temporaries stay, its destination gets the result, and
    // the callee's store is visible
    let end = Env {
        temps: HashMap::from([(0, 10), (7, 100), (3, 42)]),
        mem: HashMap::from([(0, 6)]),
        ..Env::default()
    };
    assert_eq!(out, Outcome::Done(end));
    // the arguments are evaluated left to right, before the call
    let div0 = || bin(Div, c(1), c(0));
    let ovf = || bin(Mul, c(i64::MIN), c(2));
    let out = run(&call(None, 0, vec![div0(), ovf()]), Env::default(), 8, TRAP64, &funs);
    assert_eq!(out, Outcome::Fault("div0", vec![]));
    // a fault in the result is the call's
    let g = Fun { params: vec![0], body: Stm::Nop, result: bin(Div, c(1), t(0)) };
    let out = run(&call(Some(0), 0, vec![c(0)]), Env::default(), 8, WRAP64, &[g]);
    assert_eq!(out, Outcome::Fault("div0", vec![]));
    // a call uses one unit of fuel, and a missing function never returns
    assert_eq!(run(&call(None, 0, vec![c(1), c(2)]), Env::default(), 0, WRAP64, &funs), Outcome::Timeout(vec![]));
    assert_eq!(run(&call(None, 1, vec![]), Env::default(), 8, WRAP64, &funs), Outcome::Timeout(vec![]));
}

/// fact(n) = (if n <= 1 then r := 1 else (r := fact(n - 1); r := n * r); r)
fn fact() -> Fun {
    use BinOp::*;
    let rec = seq(call(Some(1), 0, vec![bin(Sub, t(0), c(1))]), mv(1, bin(Mul, t(0), t(1))));
    Fun { params: vec![0], body: if_(bin(Le, t(0), c(1)), mv(1, c(1)), rec), result: t(1) }
}

#[test]
fn recursion_uses_fuel() {
    let funs = [fact()];
    let prog = call(Some(2), 0, vec![c(5)]);
    // five nested calls need fuel 5
    assert_eq!(run(&prog, Env::default(), 4, WRAP64, &funs), Outcome::Timeout(vec![]));
    let end = Env { temps: HashMap::from([(2, 120)]), ..Env::default() };
    assert_eq!(run(&prog, Env::default(), 5, WRAP64, &funs), Outcome::Done(end));
    // endless recursion times out for every fuel
    let forever = [Fun { params: vec![], body: call(None, 0, vec![]), result: c(0) }];
    for fuel in [0, 10, 100] {
        assert_eq!(run(&call(None, 0, vec![]), Env::default(), fuel, WRAP64, &forever), Outcome::Timeout(vec![]));
    }
}

#[test]
fn optimize_prog_optimises_every_function() {
    use BinOp::*;
    // f(x) = (t1 := x + 0; t1 * 1), called from main
    let f = Fun { params: vec![0], body: mv(1, bin(Add, t(0), c(0))), result: bin(Mul, t(1), c(1)) };
    let prog = Prog { funs: vec![f, fact()], main: call(Some(2), 0, vec![c(7)]) };
    let opt = optimize_prog(&vec![Pass::Simplify], prog, WRAP64);
    assert_eq!(format!("{:?}", opt.funs[0].body), format!("{:?}", mv(1, t(0))));
    assert_eq!(format!("{:?}", opt.funs[0].result), "Temp(1)");
    let end = Env { temps: HashMap::from([(2, 7)]), ..Env::default() };
    assert_eq!(run(&opt.main, Env::default(), 4, WRAP64, &opt.funs), Outcome::Done(end));
}

// ----- the outside world ---------------------------------------------------

fn flush() -> Stm {
    Stm::RtCall(None, Rt::Flush, Args::Nil)
}

#[test]
fn events_and_exit_are_observable() {
    use BinOp::*;
    // `while 1 do flush()` and `while 1 do ()` both run out of every fuel,
    // but only the first produces events: they are not equivalent
    let loud = while_(c(1), flush());
    let quiet = while_(c(1), Stm::Nop);
    assert_eq!(exec(&loud, Env::default(), 3, WRAP64), Outcome::Timeout(vec![Event::Flush; 3]));
    assert_eq!(exec(&quiet, Env::default(), 3, WRAP64), Outcome::Timeout(vec![]));
    // the events before a fault are kept
    let prog = seq(flush(), mv(0, bin(Div, c(1), c(0))));
    assert_eq!(exec(&prog, Env::default(), 0, WRAP64), Outcome::Fault("div0", vec![Event::Flush]));
    // `exit` in a function ends the whole program
    let exit3 = Stm::RtCall(None, Rt::Exit, args_of(vec![c(3)]));
    let f = Fun { params: vec![], body: seq(flush(), exit3), result: c(0) };
    let main = seq(call(None, 0, vec![]), mv(0, c(99)));
    assert_eq!(run(&main, Env::default(), 4, WRAP64, &[f]), Outcome::Exit(3, vec![Event::Flush]));
    // unrolling keeps every flush, in order
    let lp = || seq(mv(0, c(0)), while_(bin(Lt, t(0), c(3)), seq(flush(), mv(0, bin(Add, t(0), c(1))))));
    let out = optimize(&vec![Pass::Unroll { max_body: 100 }], lp(), WRAP64);
    assert_eq!(events(&exec(&out, Env::default(), 8, WRAP64)), &[Event::Flush, Event::Flush, Event::Flush]);
    assert_eq!(exec(&out, Env::default(), 8, WRAP64), exec(&lp(), Env::default(), 8, WRAP64));
}

#[test]
fn check_prog_follows_the_type_checker() {
    let ok = |funs: Vec<Fun>, main: Stm| check_prog(&Prog { funs, main });
    let f = || Fun { params: vec![0, 1], body: Stm::Nop, result: t(0) };
    assert!(ok(vec![f()], call(Some(0), 0, vec![c(1), c(2)])));
    // a missing function, or the wrong number of arguments
    assert!(!ok(vec![f()], call(None, 1, vec![])));
    assert!(!ok(vec![f()], call(None, 0, vec![c(1)])));
    // a `break` must be inside a loop of its own function ...
    assert!(ok(vec![], while_(c(1), Stm::Break(0))));
    assert!(!ok(vec![], Stm::Break(0)));
    assert!(!ok(vec![], while_(c(1), Stm::Break(1))));
    let g = || Fun { params: vec![], body: Stm::Break(0), result: c(0) };
    assert!(!ok(vec![g()], Stm::Nop));
    // ... and a loop around the call does not count
    assert!(!ok(vec![g()], while_(c(1), call(None, 0, vec![]))));
    // `Break(1)` in a `while` condition belongs to the enclosing loop
    assert!(ok(vec![], while_(c(1), mk_while_pre(Stm::Break(1), c(1), Stm::Nop))));
    // the runtime functions take their own numbers of arguments
    assert!(ok(vec![], Stm::RtCall(None, Rt::Exit, args_of(vec![c(0)]))));
    assert!(!ok(vec![], Stm::RtCall(None, Rt::Exit, Args::Nil)));
    assert!(!ok(vec![], Stm::RtCall(Some(0), Rt::Flush, Args::Nil)));
}

#[test]
fn pipeline_trace() {
    use BinOp::*;
    let prog = seq(
        if_(bin(Eq, c(1), c(1)), mv(0, bin(Add, t(0), c(0))), mv(0, c(9))),
        while_(c(0), mv(1, c(1))),
    );
    let passes = vec![Pass::Simplify, Pass::FoldBranches];
    let trace = run_pipeline(&passes, prog, WRAP64);
    assert_eq!(trace.len(), 3);
    assert_eq!(format!("{:?}", trace[2]), format!("{:?}", mv(0, t(0))));
}

// ----- random differential testing ------------------------------------------

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        // xorshift64*
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

const OPS: [BinOp; 8] = [
    BinOp::Add,
    BinOp::Sub,
    BinOp::Mul,
    BinOp::Div,
    BinOp::Lt,
    BinOp::Le,
    BinOp::Eq,
    BinOp::Ne,
];

fn gen_exp(r: &mut Rng, depth: u32) -> Exp {
    match if depth == 0 { r.below(2) } else { r.below(7) } {
        0 => c([0, 1, 2, -1, 3, 7, i64::MAX, i64::MIN, i32::MAX as i64, 1 << 32][r.below(10) as usize]),
        1 => t(r.below(3) as u32),
        2 => Exp::Mem(Box::new(gen_exp(r, depth - 1))),
        // bias towards shapes the rules look for
        3 => bin(BinOp::Add, gen_exp(r, depth - 1), c(r.below(4) as i64 - 1)),
        4 => {
            // shapes the identity and reassociation rules match
            let x = gen_exp(r, depth - 1);
            let k = r.below(5) as i64 - 2;
            match r.below(4) {
                0 => bin(BinOp::Mul, x, c(0)),
                1 => bin(BinOp::Sub, copy_exp(&x), x),
                2 => bin(OPS[4 + r.below(4) as usize], copy_exp(&x), x),
                _ => bin(BinOp::Add, bin(BinOp::Add, x, c(k)), c(r.below(5) as i64 - 2)),
            }
        }
        _ => bin(OPS[r.below(8) as usize], gen_exp(r, depth - 1), gen_exp(r, depth - 1)),
    }
}

fn gen_stm(r: &mut Rng, depth: u32) -> Stm {
    gen_stm_in(r, depth, 0..0)
}

/// A statement that may call the functions in `callees`.
fn gen_stm_in(r: &mut Rng, depth: u32, callees: std::ops::Range<u32>) -> Stm {
    if !callees.is_empty() && r.below(5) == 0 {
        let k = callees.start + r.below((callees.end - callees.start) as u64) as u32;
        let d = [None, Some(0), Some(1), Some(2)][r.below(4) as usize];
        let args = (0..r.below(3)).map(|_| gen_exp(r, 1)).collect();
        return call(d, k, args);
    }
    let gen_stm = |r: &mut Rng, depth: u32| gen_stm_in(r, depth, callees.clone());
    match if depth == 0 { r.below(2) } else { r.below(9) } {
        0 => mv(r.below(3) as u32, gen_exp(r, 2)),
        1 => Stm::Store(gen_exp(r, 1), gen_exp(r, 2)),
        2 => seq(gen_stm(r, depth - 1), gen_stm(r, depth - 1)),
        3 => if_(gen_exp(r, 2), gen_stm(r, depth - 1), gen_stm(r, depth - 1)),
        // `flush()`, a conditional `exit`, or nothing
        4 => match r.below(4) {
            0 => Stm::RtCall(None, Rt::Flush, Args::Nil),
            1 => if_(gen_exp(r, 1), Stm::RtCall(None, Rt::Exit, args_of(vec![gen_exp(r, 1)])), Stm::Nop),
            _ => Stm::Nop,
        },
        // a conditional `break`; outside a loop it ends the program
        5 => if_(gen_exp(r, 1), Stm::Break([0, 0, 1][r.below(3) as usize]), Stm::Nop),
        // a `for` on temporaries of its own; the bounds are small, or may fault
        6 => {
            let i = 5 + 2 * depth;
            let bound = |r: &mut Rng| match r.below(4) {
                0 => gen_exp(r, 1),
                _ => c(r.below(4) as i64 - 1),
            };
            let (lo, hi) = (bound(r), bound(r));
            mk_for(i, i + 1, lo, hi, gen_stm(r, depth - 1))
        }
        // a `while` whose condition needs statements: they count down `k`
        7 => {
            let k = 3 + r.below(2) as u32;
            let pre = seq(mv(k, bin(BinOp::Sub, t(k), c(1))), gen_stm(r, depth - 1));
            let body = gen_stm(r, depth - 1);
            seq(mv(k, c(r.below(5) as i64)), mk_while_pre(pre, bin(BinOp::Lt, c(-1), t(k)), body))
        }
        // a loop on a dedicated counter, so most runs terminate
        _ => {
            let k = 3 + r.below(2) as u32;
            seq(
                mv(k, c(r.below(5) as i64)),
                while_(
                    bin(BinOp::Lt, c(0), t(k)),
                    seq(gen_stm(r, depth - 1), mv(k, bin(BinOp::Sub, t(k), c(1)))),
                ),
            )
        }
    }
}

fn gen_env(r: &mut Rng) -> Env {
    let mut env = Env::default();
    for i in 0..3 {
        env.temps.insert(i, [0, 1, -1, 5, i64::MAX, i64::MIN, i32::MAX as i64][r.below(7) as usize]);
    }
    env
}

const NFUNS: u32 = 3;

/// Three functions and a main statement.  A function calls only those
/// after it, so that most runs end.
fn gen_prog(r: &mut Rng) -> Prog {
    let funs = (0..NFUNS)
        .map(|j| Fun {
            params: [vec![], vec![0], vec![0, 1]][r.below(3) as usize].clone(),
            body: gen_stm_in(r, 2, j + 1..NFUNS),
            result: gen_exp(r, 2),
        })
        .collect();
    Prog { funs, main: gen_stm_in(r, 3, 0..NFUNS) }
}

fn copy_prog(p: &Prog) -> Prog {
    let copy = |f: &Fun| Fun { params: f.params.clone(), body: copy_stm(&f.body), result: copy_exp(&f.result) };
    Prog { funs: p.funs.iter().map(copy).collect(), main: copy_stm(&p.main) }
}

#[test]
fn random_programs_with_functions_are_equivalent() {
    let passes = vec![
        Pass::Simplify,
        Pass::FoldBranches,
        Pass::Unroll { max_body: 12 },
        Pass::Simplify,
        Pass::FoldBranches,
    ];
    let fuel = 64;
    let mut r = Rng(0x5eed_1234_abcd_0002);
    let (mut finished, mut changed, mut wf) = (0, 0, 0);
    let calls_before = CALLS.with(|c| c.get());
    for _ in 0..1500 {
        let mode = MODES[r.below(4) as usize];
        let prog = gen_prog(&mut r);
        let shown = format!("{prog:?}");
        let opt = optimize_prog(&passes, copy_prog(&prog), mode);
        assert!(size(&opt.main) <= 2 * size(&prog.main), "size bound: {shown}");
        for (a, b) in prog.funs.iter().zip(&opt.funs) {
            assert!(size(&b.body) <= 2 * size(&a.body), "size bound: {shown}");
        }
        if format!("{opt:?}") != shown {
            changed += 1;
        }
        // optimising keeps a program well-formed
        if check_prog(&prog) {
            wf += 1;
            assert!(check_prog(&opt), "{shown}\n=> {opt:?}");
        }
        for _ in 0..4 {
            let env = gen_env(&mut r);
            let a = run(&prog.main, env.clone(), fuel, mode, &prog.funs);
            let b = run(&opt.main, env.clone(), fuel, mode, &opt.funs);
            // as for statements: the same fuel one way, twice the other way
            finished += !matches!(a, Outcome::Timeout(_)) as u32;
            assert!(approx(&a, &b), "{mode:?} {shown}\n=> {opt:?}\n{env:?}\n{a:?}\n{b:?}");
            let a2 = run(&prog.main, env.clone(), 2 * fuel, mode, &prog.funs);
            assert!(approx(&b, &a2), "{mode:?} {shown}\n=> {opt:?}\n{env:?}\n{b:?}\n{a2:?}");
        }
    }
    let calls = CALLS.with(|c| c.get()) - calls_before;
    assert!(finished > 2000, "only {finished} finished runs");
    assert!(changed > 500, "only {changed} programs changed");
    assert!(calls > 3000, "only {calls} calls");
    assert!(wf > 100, "only {wf} well-formed programs");
}

#[test]
fn random_programs_are_equivalent() {
    let passes = vec![
        Pass::Simplify,
        Pass::FoldBranches,
        Pass::Unroll { max_body: 12 },
        Pass::Simplify,
        Pass::FoldBranches,
    ];
    let fuel = 64;
    let mut r = Rng(0x5eed_1234_abcd_0001);
    let (mut finished, mut faulted, mut broke, mut changed) = (0, 0, 0, 0);
    let (mut exited, mut flushed) = (0, 0);
    for _ in 0..4000 {
        let mode = MODES[r.below(4) as usize];
        let prog = gen_stm(&mut r, 3);
        let shown = format!("{prog:?}");
        let n = size(&prog);
        let trace = run_pipeline(&passes, prog, mode);
        let (orig, opt) = (&trace[0], trace.last().unwrap());
        assert!(size(opt) <= 2 * n, "size bound: {shown}");
        if format!("{opt:?}") != shown {
            changed += 1;
        }
        for _ in 0..4 {
            let env = gen_env(&mut r);
            let a = exec(orig, env.clone(), fuel, mode);
            let b = exec(opt, env.clone(), fuel, mode);
            // the optimised program gets as far as the original with the
            // same fuel: it finishes the same way, or, if the original runs
            // out of fuel, it has at least the original's events ...
            if !matches!(a, Outcome::Timeout(_)) {
                finished += 1;
                faulted += matches!(a, Outcome::Fault(..)) as u32;
                broke += matches!(a, Outcome::Break(..)) as u32;
                exited += matches!(a, Outcome::Exit(..)) as u32;
            }
            flushed += !events(&a).is_empty() as u32;
            assert!(approx(&a, &b), "{mode:?} {shown}\n=> {opt:?}\n{env:?}\n{a:?}\n{b:?}");
            // ... and the original gets as far as the optimised one with
            // twice the fuel (one unrolling pass)
            let a2 = exec(orig, env.clone(), 2 * fuel, mode);
            assert!(approx(&b, &a2), "{mode:?} {shown}\n=> {opt:?}\n{env:?}\n{b:?}\n{a2:?}");
        }
    }
    // make sure the test is not vacuous
    assert!(finished > 4000, "only {finished} finished runs");
    assert!(faulted > 500, "only {faulted} faulting runs");
    assert!(broke > 500, "only {broke} runs ending in a break");
    assert!(exited > 100, "only {exited} runs ending in exit");
    assert!(flushed > 500, "only {flushed} runs with events");
    assert!(changed > 1000, "only {changed} programs changed");
}
