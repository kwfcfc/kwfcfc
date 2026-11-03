//! An interpreter of the IR, to run what lowering produces.
//!
//! Copied from `tiger-opt/tests/codegen.rs`: its direct interpreter of the
//! IR (`eval`, `peval`, `exec`, `run_ir`) and its runtime, written from
//! `RUNTIME_SPEC.md`.  The LLVM side and the layout of memory in bytes are
//! left out, and two things changed: the string literals are the program's,
//! not a fixed table, at addresses apart from every block; and a loop runs
//! in a Rust loop rather than by one recursive call per iteration, with the
//! same use of fuel, so long loops do not overflow the test's stack.
use std::collections::HashMap;

use tiger_opt::ir::{
    Addr, Alloc, Arg, Args, BinOp, Dst, Exp, Fun, Lib, PExp, Prog, Rt, Stm, Sys,
};
use tiger_opt::sem::{Fault, Mode, Overflow, Width};

/// How a program ends.
#[derive(Debug, PartialEq)]
pub enum End {
    /// The main statement finished.
    Done,
    Fault(Fault),
    Exit(i128),
    /// Out of fuel.
    Timeout,
}

/// What a run produced: the output, and how it ended.
#[derive(Debug)]
pub struct Run {
    pub output: Vec<u8>,
    pub end: End,
}

/// Run `prog` on `input`.  Each iteration of a loop and each call uses a
/// unit of `fuel`.
pub fn run(prog: &Prog, input: &[u8], mode: Mode, fuel: u64) -> Run {
    let mut st = State {
        input: input.to_vec(),
        ..State::default()
    };
    for (k, s) in prog.strs.iter().enumerate() {
        st.strs.insert(literal(k as u32), s.clone());
    }
    let end = match run_ir(&prog.main, &mut st, fuel, &prog.funs, mode) {
        IrEnd::Done => End::Done,
        IrEnd::Break(n) => panic!("Break({n}) left the main statement"),
        IrEnd::Fault(f) => End::Fault(f),
        IrEnd::Exit(c) => End::Exit(c),
        IrEnd::Timeout => End::Timeout,
    };
    let output = st
        .events
        .into_iter()
        .flat_map(|e| match e {
            Event::Out(s) => s,
            Event::Flush | Event::In(_) => vec![],
        })
        .collect();
    Run { output, end }
}

fn bits(m: Mode) -> u32 {
    match m.width {
        Width::W32 => 32,
        Width::W64 => 64,
    }
}

fn wrap(v: i128, m: Mode) -> i128 {
    let modulus = 1i128 << bits(m);
    let min = -(modulus / 2);
    (v - min).rem_euclid(modulus) + min
}

/// A word of the IR's memory.
#[derive(Clone, Copy, Debug, PartialEq)]
enum V {
    I(i64),
    P(u64),
}

/// A block of the IR's memory: the fields of a record, or the elements of
/// an array (the IR does not tell them apart).
#[derive(Clone, Debug, PartialEq)]
struct Obj {
    words: Vec<V>,
}

/// An event of the outside world (`RUNTIME_SPEC.md` §1).
#[derive(Clone, Debug, PartialEq)]
enum Event {
    Out(Vec<u8>),
    Flush,
    In(Option<u8>),
}

#[derive(Clone, Debug, PartialEq)]
struct State {
    regs: HashMap<u32, i64>,
    /// Pointer temporaries, as addresses: `0` is `nil`, `literal(k)` is
    /// string literal `k`, and other addresses are blocks.
    ptrs: HashMap<u32, u64>,
    /// The memory, by block: records and arrays ...
    mem: HashMap<u64, Obj>,
    /// ... and strings.
    strs: HashMap<u64, Vec<u8>>,
    /// The block the runtime allocates next.
    next: u64,
    /// The events so far, and the input not read yet.
    events: Vec<Event>,
    input: Vec<u8>,
}

impl Default for State {
    fn default() -> State {
        State {
            regs: HashMap::new(),
            ptrs: HashMap::new(),
            mem: HashMap::new(),
            strs: HashMap::new(),
            next: 1,
            events: Vec::new(),
            input: Vec::new(),
        }
    }
}

impl State {
    /// A new block.
    fn alloc(&mut self) -> u64 {
        self.next += 1;
        self.next - 1
    }
}

fn read(st: &State, r: u32, m: Mode) -> i128 {
    wrap(*st.regs.get(&r).unwrap_or(&0) as i128, m)
}

fn read_ptr(st: &State, r: u32) -> u64 {
    *st.ptrs.get(&r).unwrap_or(&0)
}

/// The address of string literal `k`, apart from every block.
fn literal(k: u32) -> u64 {
    (1 << 48) + k as u64
}

// ----- the runtime -----------------------------------------------------------

/// How a run ends early: a fault, or `exit`.
#[derive(Debug, PartialEq)]
enum Stop {
    Fault(Fault),
    Exit(i128),
}

impl From<Fault> for Stop {
    fn from(f: Fault) -> Stop {
        Stop::Fault(f)
    }
}

/// An argument or a result of the runtime: an integer, or the characters
/// of a string.
enum RtVal {
    I(i128),
    S(Vec<u8>),
}

/// A `Sys` or `Lib` function of the runtime (`RUNTIME_SPEC.md` §3, §4) on
/// its arguments and the outside world of `st`: its result, if any.  A
/// string that `nil` points to is empty.
fn runtime(f: Rt, a: &[RtVal], st: &mut State) -> Result<Option<RtVal>, Stop> {
    let int = |k: usize| match &a[k] {
        RtVal::I(v) => *v,
        RtVal::S(_) => panic!("a string for an integer"),
    };
    let s = |k: usize| match &a[k] {
        RtVal::S(v) => v.clone(),
        RtVal::I(_) => panic!("an integer for a string"),
    };
    Ok(match f {
        Rt::Sys(Sys::Print) => {
            st.events.push(Event::Out(s(0)));
            None
        }
        Rt::Sys(Sys::Flush) => {
            st.events.push(Event::Flush);
            None
        }
        Rt::Sys(Sys::Getchar) => {
            if st.input.is_empty() {
                st.events.push(Event::In(None));
                Some(RtVal::S(vec![]))
            } else {
                let c = st.input.remove(0);
                st.events.push(Event::In(Some(c)));
                Some(RtVal::S(vec![c]))
            }
        }
        Rt::Sys(Sys::Exit) => return Err(Stop::Exit(int(0))),
        Rt::Lib(Lib::Ord) => {
            Some(RtVal::I(s(0).first().map_or(-1, |&c| c as i128)))
        }
        Rt::Lib(Lib::Chr) => {
            let i = int(0);
            if !(0..=255).contains(&i) {
                return Err(Stop::Fault(Fault::ChrRange));
            }
            Some(RtVal::S(vec![i as u8]))
        }
        Rt::Lib(Lib::Size) => Some(RtVal::I(s(0).len() as i128)),
        Rt::Lib(Lib::Substring) => {
            let (x, i, n) = (s(0), int(1), int(2));
            if i < 0 || n < 0 || i + n > x.len() as i128 {
                return Err(Stop::Fault(Fault::SubstringRange));
            }
            Some(RtVal::S(x[i as usize..(i + n) as usize].to_vec()))
        }
        Rt::Lib(Lib::Concat) => Some(RtVal::S([s(0), s(1)].concat())),
        Rt::Lib(Lib::Not) => Some(RtVal::I((int(0) == 0) as i128)),
        Rt::Lib(Lib::StringEq) => Some(RtVal::I((s(0) == s(1)) as i128)),
        Rt::Lib(Lib::StringCmp) => Some(RtVal::I(match s(0).cmp(&s(1)) {
            std::cmp::Ordering::Less => -1,
            std::cmp::Ordering::Equal => 0,
            std::cmp::Ordering::Greater => 1,
        })),
        Rt::Alloc(_) => unreachable!("the IR makes its own blocks"),
    })
}

// ----- the IR, directly ------------------------------------------------------

/// The characters of the string at `p`.
fn ir_str(st: &State, p: u64) -> Vec<u8> {
    if p == 0 { vec![] } else { st.strs[&p].clone() }
}

/// The block and the word an address finds: the pointer, then the index,
/// then the `nil` and bounds checks.
fn eval_addr(a: &Addr, st: &State, m: Mode) -> Result<(u64, usize), Fault> {
    match a {
        Addr::Field(p, k) => match peval(p, st, m)? {
            0 => Err(Fault::Nil),
            b => Ok((b, *k as usize)),
        },
        Addr::Elem(p, i) => {
            let b = peval(p, st, m)?;
            let v = eval(i, st, m)?;
            if b == 0 {
                return Err(Fault::Nil);
            }
            if v < 0 || v >= st.mem[&b].words.len() as i128 {
                return Err(Fault::Bounds);
            }
            Ok((b, v as usize))
        }
    }
}

fn load(a: &Addr, st: &State, m: Mode) -> Result<V, Fault> {
    let (b, k) = eval_addr(a, st, m)?;
    Ok(st.mem[&b].words[k])
}

fn peval(p: &PExp, st: &State, m: Mode) -> Result<u64, Fault> {
    Ok(match p {
        PExp::Nil => 0,
        PExp::Temp(x) => read_ptr(st, *x),
        PExp::Str(k) => literal(*k),
        PExp::Load(a) => match load(a, st, m)? {
            V::P(x) => x,
            V::I(_) => unreachable!("an ill-typed load"),
        },
    })
}

fn eval(e: &Exp, st: &State, m: Mode) -> Result<i128, Fault> {
    let fin = |v: i128| {
        if wrap(v, m) == v {
            Ok(v)
        } else {
            match m.overflow {
                Overflow::Wrap => Ok(wrap(v, m)),
                Overflow::Trap => Err(Fault::Overflow),
            }
        }
    };
    Ok(match e {
        Exp::Const(c) => wrap(*c as i128, m),
        Exp::Temp(t) => read(st, *t, m),
        Exp::BinOp(op, a, b) => {
            let (x, y) = (eval(a, st, m)?, eval(b, st, m)?);
            match op {
                BinOp::Add => fin(x + y)?,
                BinOp::Sub => fin(x - y)?,
                BinOp::Mul => fin(x * y)?,
                BinOp::Div if y == 0 => return Err(Fault::DivByZero),
                BinOp::Div => fin(x / y)?,
                BinOp::Lt => (x < y) as i128,
                BinOp::Le => (x <= y) as i128,
                BinOp::Eq => (x == y) as i128,
                BinOp::Ne => (x != y) as i128,
            }
        }
        Exp::PtrEq(p, q) => (peval(p, st, m)? == peval(q, st, m)?) as i128,
        Exp::Load(a) => match load(a, st, m)? {
            V::I(x) => wrap(x as i128, m),
            V::P(_) => unreachable!("an ill-typed load"),
        },
    })
}

fn arg_val(x: &Arg, st: &State, m: Mode) -> Result<V, Fault> {
    Ok(match x {
        Arg::Int(e) => V::I(eval(e, st, m)? as i64),
        Arg::Ptr(p) => V::P(peval(p, st, m)?),
    })
}

/// The values of the arguments, left to right.
fn arg_vals(a: &Args, st: &State, m: Mode) -> Result<Vec<V>, Fault> {
    let mut vs = Vec::new();
    let mut rest = a;
    while let Args::Cons(x, r) = rest {
        vs.push(arg_val(x, st, m)?);
        rest = r;
    }
    Ok(vs)
}

/// Assign a value to a temporary of its sort.
fn assign(d: &Dst, v: V, st: &mut State) {
    match (d, v) {
        (Dst::Int(t), V::I(i)) => {
            st.regs.insert(*t, i);
        }
        (Dst::Ptr(x), V::P(p)) => {
            st.ptrs.insert(*x, p);
        }
        _ => unreachable!("an ill-sorted assignment"),
    }
}

/// The statements without control flow or calls of Tiger functions.
fn exec(s: &Stm, st: &mut State, m: Mode) -> Result<(), Stop> {
    match s {
        Stm::Nop => {}
        Stm::Move(t, e) => {
            let v = eval(e, st, m)?;
            st.regs.insert(*t, v as i64);
        }
        Stm::PMove(x, p) => {
            let v = peval(p, st, m)?;
            st.ptrs.insert(*x, v);
        }
        Stm::Store(a, v) => {
            // the place first, then the value
            let (b, k) = eval_addr(a, st, m)?;
            let x = arg_val(v, st, m)?;
            st.mem.get_mut(&b).unwrap().words[k] = x;
        }
        Stm::RtCall(d, Rt::Alloc(k), a) => {
            // the values, left to right, then a new block: a record holds
            // them, an array `n` copies of the second
            let vs = arg_vals(a, st, m)?;
            let words = match k {
                Alloc::Record => vs,
                Alloc::Array | Alloc::ArrayPtr => {
                    let V::I(n) = vs[0] else {
                        unreachable!("a length")
                    };
                    if n < 0 {
                        return Err(Stop::Fault(Fault::NegativeSize));
                    }
                    vec![vs[1]; n as usize]
                }
            };
            let b = st.alloc();
            st.mem.insert(b, Obj { words });
            let Some(Dst::Ptr(x)) = d else {
                unreachable!("an ill-typed allocation")
            };
            st.ptrs.insert(*x, b);
        }
        Stm::RtCall(d, f, a) => {
            // the arguments, left to right
            let mut vs = Vec::new();
            for v in arg_vals(a, st, m)? {
                vs.push(match v {
                    V::I(i) => RtVal::I(i as i128),
                    V::P(p) => RtVal::S(ir_str(st, p)),
                });
            }
            // a new string is a new block
            let v = match runtime(*f, &vs, st)? {
                Some(RtVal::S(x)) => {
                    let b = st.alloc();
                    st.strs.insert(b, x);
                    Some(V::P(b))
                }
                Some(RtVal::I(i)) => Some(V::I(i as i64)),
                None => None,
            };
            match (d, v) {
                (Some(d), Some(v)) => assign(d, v, st),
                (None, _) => {}
                _ => unreachable!("an ill-typed call"),
            }
        }
        _ => unreachable!("not straight-line"),
    }
    Ok(())
}

// ----- control flow ----------------------------------------------------------

/// How a run of the IR ends.
#[derive(Debug, PartialEq)]
enum IrEnd {
    Done,
    Break(u32),
    Fault(Fault),
    Exit(i128),
    Timeout,
}

/// The temporaries of an activation.
type Frame = (HashMap<u32, i64>, HashMap<u32, u64>);

/// A call starts with no temporary set, and the caller's come back when it
/// returns; memory and the outside world are shared.
fn enter(st: &mut State) -> Frame {
    (std::mem::take(&mut st.regs), std::mem::take(&mut st.ptrs))
}

fn leave(st: &mut State, caller: Frame) {
    (st.regs, st.ptrs) = caller;
}

/// The IR with `If`, `While`, `Break` and calls, as `src/sem.rs` runs it:
/// each iteration of a loop and each call uses a unit of fuel, and the body
/// gets the rest.
fn run_ir(s: &Stm, st: &mut State, fuel: u64, fs: &[Fun], m: Mode) -> IrEnd {
    match s {
        Stm::Seq(a, b) => match run_ir(a, st, fuel, fs, m) {
            IrEnd::Done => run_ir(b, st, fuel, fs, m),
            o => o,
        },
        Stm::If(c, a, b) => match eval(c, st, m) {
            Ok(0) => run_ir(b, st, fuel, fs, m),
            Ok(_) => run_ir(a, st, fuel, fs, m),
            Err(f) => IrEnd::Fault(f),
        },
        Stm::While(c, b) => {
            let mut fuel = fuel;
            loop {
                match eval(c, st, m) {
                    Ok(0) => return IrEnd::Done,
                    Ok(_) if fuel == 0 => return IrEnd::Timeout,
                    Ok(_) => fuel -= 1,
                    Err(f) => return IrEnd::Fault(f),
                }
                match run_ir(b, st, fuel, fs, m) {
                    IrEnd::Done => {}
                    IrEnd::Break(0) => return IrEnd::Done,
                    IrEnd::Break(n) => return IrEnd::Break(n - 1),
                    o => return o,
                }
            }
        }
        Stm::Break(n) => IrEnd::Break(*n),
        Stm::Call(d, k, a) => {
            let vs = match arg_vals(a, st, m) {
                Ok(vs) => vs,
                Err(f) => return IrEnd::Fault(f),
            };
            let Some(fun) = fs.get(*k as usize) else {
                return IrEnd::Timeout;
            };
            if fuel == 0 {
                return IrEnd::Timeout;
            }
            let caller = enter(st);
            for (p, v) in fun.params.iter().zip(vs) {
                assign(p, v, st);
            }
            match run_ir(&fun.body, st, fuel - 1, fs, m) {
                IrEnd::Done | IrEnd::Break(_) => {}
                o => return o,
            }
            let v = match arg_val(&fun.result, st, m) {
                Ok(v) => v,
                Err(f) => return IrEnd::Fault(f),
            };
            leave(st, caller);
            if let Some(d) = d {
                assign(d, v, st);
            }
            IrEnd::Done
        }
        _ => match exec(s, st, m) {
            Ok(()) => IrEnd::Done,
            Err(Stop::Fault(f)) => IrEnd::Fault(f),
            Err(Stop::Exit(c)) => IrEnd::Exit(c),
        },
    }
}
