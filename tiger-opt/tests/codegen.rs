//! Executable checks of code generation for straight-line programs.
//!
//! The proofs cover `codegen` against the LLVM model in `src/lir.rs`.  This
//! test runs generated blocks on an independent interpreter written from
//! the LLVM Language Reference (wrapping `add`/`sub`/`mul`, the
//! `*.with.overflow` intrinsics, `sdiv` and its undefined cases, `icmp`,
//! `select`), and compares the result with a direct interpreter of the IR.
use std::collections::HashMap;
use tiger_opt::codegen::compile_block;
use tiger_opt::ir::{BinOp, Exp, Stm};
use tiger_opt::lir::{Arith, Instr, Opd, Pred};
use tiger_opt::sem::{Fault, Mode, Overflow, Width};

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

#[derive(Clone, Debug, PartialEq, Default)]
struct State {
    regs: HashMap<u32, i64>,
    mem: HashMap<i64, i64>,
}

fn read(st: &State, r: u32, m: Mode) -> i128 {
    wrap(*st.regs.get(&r).unwrap_or(&0) as i128, m)
}

// ----- the IR, directly ------------------------------------------------------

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
        Exp::Mem(a) => wrap(*st.mem.get(&(eval(a, st, m)? as i64)).unwrap_or(&0) as i128, m),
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
    })
}

fn exec(s: &Stm, st: &mut State, m: Mode) -> Result<(), Fault> {
    match s {
        Stm::Nop => {}
        Stm::Move(t, e) => {
            let v = eval(e, st, m)?;
            st.regs.insert(*t, v as i64);
        }
        Stm::Store(a, v) => {
            let a = eval(a, st, m)?;
            let v = eval(v, st, m)?;
            st.mem.insert(a as i64, v as i64);
        }
        Stm::Seq(a, b) => {
            exec(a, st, m)?;
            exec(b, st, m)?;
        }
        _ => unreachable!("not straight-line"),
    }
    Ok(())
}

// ----- LLVM, from the Language Reference -------------------------------------

#[derive(Debug, PartialEq)]
enum LlvmEnd {
    Fault(Fault),
    Undefined(&'static str),
}

fn run_llvm(is: &[Instr], st: &mut State, m: Mode) -> Result<(), LlvmEnd> {
    let val = |st: &State, o: Opd| match o {
        Opd::Reg(r) => read(st, r, m),
        // an iW constant
        Opd::Imm(c) => wrap(c as i128, m),
    };
    let min = -(1i128 << (bits(m) - 1));
    for i in is {
        match *i {
            Instr::Mov(d, a) => {
                let v = val(st, a);
                st.regs.insert(d, v as i64);
            }
            Instr::Bin(op, d, a, b) => {
                // no nsw: two's complement wrap
                let (x, y) = (val(st, a), val(st, b));
                let r = match op {
                    Arith::Add => x + y,
                    Arith::Sub => x - y,
                    Arith::Mul => x * y,
                };
                st.regs.insert(d, wrap(r, m) as i64);
            }
            Instr::BinOvf(op, d, ov, a, b) => {
                let (x, y) = (val(st, a), val(st, b));
                let r = match op {
                    Arith::Add => x + y,
                    Arith::Sub => x - y,
                    Arith::Mul => x * y,
                };
                st.regs.insert(d, wrap(r, m) as i64);
                st.regs.insert(ov, (wrap(r, m) != r) as i64);
            }
            Instr::SDiv(d, a, b) => {
                let (x, y) = (val(st, a), val(st, b));
                if y == 0 {
                    return Err(LlvmEnd::Undefined("sdiv by zero"));
                }
                if x == min && y == -1 {
                    return Err(LlvmEnd::Undefined("sdiv overflow"));
                }
                st.regs.insert(d, (x / y) as i64);
            }
            Instr::Cmp(p, d, a, b) => {
                let (x, y) = (val(st, a), val(st, b));
                let t = match p {
                    Pred::Slt => x < y,
                    Pred::Sle => x <= y,
                    Pred::Eq => x == y,
                    Pred::Ne => x != y,
                };
                st.regs.insert(d, t as i64);
            }
            Instr::Select(d, c, a, b) => {
                let v = if val(st, c) != 0 { val(st, a) } else { val(st, b) };
                st.regs.insert(d, v as i64);
            }
            Instr::Load(d, a) => {
                let v = wrap(*st.mem.get(&(val(st, a) as i64)).unwrap_or(&0) as i128, m);
                st.regs.insert(d, v as i64);
            }
            Instr::Store(a, v) => {
                let (a, v) = (val(st, a), val(st, v));
                st.mem.insert(a as i64, v as i64);
            }
            Instr::Guard(c, f) => {
                if val(st, c) != 0 {
                    return Err(LlvmEnd::Fault(f));
                }
            }
        }
    }
    Ok(())
}

// ----- random programs -----------------------------------------------------

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) % n
    }
}

const OPS: [BinOp; 8] =
    [BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::Div, BinOp::Lt, BinOp::Le, BinOp::Eq, BinOp::Ne];

const VALUES: [i64; 9] =
    [0, 1, -1, 2, 7, i64::MAX, i64::MIN, i32::MAX as i64, i32::MIN as i64];

fn gen_exp(r: &mut Rng, depth: u32) -> Exp {
    match if depth == 0 { r.below(2) } else { r.below(5) } {
        0 => Exp::Const(VALUES[r.below(9) as usize]),
        1 => Exp::Temp(r.below(4) as u32),
        2 => Exp::Mem(Box::new(gen_exp(r, depth - 1))),
        // division by -1 and by 0, often
        3 => Exp::BinOp(
            BinOp::Div,
            Box::new(gen_exp(r, depth - 1)),
            Box::new(Exp::Const([-1, 0, 1][r.below(3) as usize])),
        ),
        _ => Exp::BinOp(
            OPS[r.below(8) as usize],
            Box::new(gen_exp(r, depth - 1)),
            Box::new(gen_exp(r, depth - 1)),
        ),
    }
}

fn gen_stm(r: &mut Rng, depth: u32) -> Stm {
    match if depth == 0 { r.below(2) } else { r.below(4) } {
        0 => Stm::Move(r.below(4) as u32, gen_exp(r, 3)),
        1 => Stm::Store(gen_exp(r, 1), gen_exp(r, 2)),
        2 => Stm::Nop,
        _ => Stm::Seq(Box::new(gen_stm(r, depth - 1)), Box::new(gen_stm(r, depth - 1))),
    }
}

const MODES: [Mode; 4] = [
    Mode { width: Width::W64, overflow: Overflow::Wrap },
    Mode { width: Width::W64, overflow: Overflow::Trap },
    Mode { width: Width::W32, overflow: Overflow::Wrap },
    Mode { width: Width::W32, overflow: Overflow::Trap },
];

#[test]
fn min_div_minus_one_never_reaches_sdiv() {
    for m in MODES {
        let min = if bits(m) == 32 { i32::MIN as i64 } else { i64::MIN };
        let s = Stm::Move(
            0,
            Exp::BinOp(BinOp::Div, Box::new(Exp::Temp(1)), Box::new(Exp::Const(-1))),
        );
        let block = compile_block(&s, m).unwrap();
        let mut st = State::default();
        st.regs.insert(1, min);
        let got = run_llvm(&block.instrs, &mut st, m);
        match m.overflow {
            Overflow::Wrap => {
                assert_eq!(got, Ok(()));
                assert_eq!(read(&st, 0, m), min as i128);
            }
            Overflow::Trap => assert_eq!(got, Err(LlvmEnd::Fault(Fault::Overflow))),
        }
    }
}

#[test]
fn random_blocks_match_the_ir() {
    let mut r = Rng(0x0dd_c0de_5eed_0001);
    let (mut ok, mut faults) = (0, 0);
    for _ in 0..5000 {
        let m = MODES[r.below(4) as usize];
        let s = gen_stm(&mut r, 3);
        let block = compile_block(&s, m).expect("registers");
        for _ in 0..3 {
            let mut init = State::default();
            for t in 0..4 {
                init.regs.insert(t, VALUES[r.below(9) as usize]);
            }
            let mut ir = init.clone();
            let mut ll = init.clone();
            let want = exec(&s, &mut ir, m);
            let got = run_llvm(&block.instrs, &mut ll, m);
            match want {
                Ok(()) => {
                    ok += 1;
                    assert_eq!(got, Ok(()), "{m:?} {s:?}");
                    // the program's temporaries and memory agree
                    for t in 0..block.base {
                        assert_eq!(read(&ir, t, m), read(&ll, t, m), "{m:?} {s:?}");
                    }
                    assert_eq!(ir.mem, ll.mem, "{m:?} {s:?}");
                }
                Err(f) => {
                    faults += 1;
                    assert_eq!(got, Err(LlvmEnd::Fault(f)), "{m:?} {s:?}");
                }
            }
        }
    }
    assert!(ok > 3000 && faults > 1000, "{ok} ok, {faults} faults");
}
