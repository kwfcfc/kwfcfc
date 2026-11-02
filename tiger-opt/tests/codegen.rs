//! Executable checks of code generation: straight-line blocks, and
//! control-flow graphs of structured statements, with integer and pointer
//! temporaries, `nil`, string literals, and loads and stores of records
//! and arrays.
//!
//! The proofs cover `codegen` and `cfg` against the LLVM model in
//! `src/lir.rs`.  This test runs generated code on an independent
//! interpreter written from the LLVM Language Reference (wrapping
//! `add`/`sub`/`mul`, the `*.with.overflow` intrinsics, `sdiv` and its
//! undefined cases, `icmp` on integers and on pointers, `select`,
//! `getelementptr inbounds` with `load` and `store` on a memory of bytes,
//! `br`, `ret`), and compares the result with a direct interpreter of the
//! IR.  The heap of both starts from the same blocks, which this file lays
//! out by the ABI itself: a record's fields in order, an array's length
//! and then its elements, one word of `W` bits each.
use std::collections::HashMap;
use tiger_opt::cfg::compile_body;
use tiger_opt::codegen::compile_block;
use tiger_opt::ir::{Addr, Arg, BinOp, Exp, PExp, Stm};
use tiger_opt::lir::{Arith, BasicBlock, Instr, Opd, POpd, Pred, Term};
use tiger_opt::sem::{Fault, Mode, Overflow, Width};
use tiger_opt::shape::{check_stm, Cert, Shape, Ty};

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
/// an array (the IR does not tell them apart; the layout does).
#[derive(Clone, Debug, PartialEq)]
struct Obj {
    array: bool,
    words: Vec<V>,
}

#[derive(Clone, Debug, PartialEq, Default)]
struct State {
    regs: HashMap<u32, i64>,
    /// Pointer temporaries (the IR) or `ptr` slots (LLVM), as addresses:
    /// `0` is `nil` or `null`, `literal(k)` is string literal `k`, and
    /// `block_addr(j)` is block `j`.
    ptrs: HashMap<u32, u64>,
    /// The IR's memory, by block.
    mem: HashMap<u64, Obj>,
    /// LLVM's memory: the bytes of each object, by its address.
    bytes: HashMap<u64, Vec<u8>>,
}

fn read(st: &State, r: u32, m: Mode) -> i128 {
    wrap(*st.regs.get(&r).unwrap_or(&0) as i128, m)
}

fn read_ptr(st: &State, r: u32) -> u64 {
    *st.ptrs.get(&r).unwrap_or(&0)
}

/// The address of string literal `k`: in LLVM, of its global constant.
fn literal(k: u32) -> u64 {
    0x1000 + 0x10 * k as u64
}

/// Where block `j` is, aligned for every word.
fn block_addr(j: u64) -> u64 {
    0x10000 * (j + 1)
}

fn word_size(m: Mode) -> usize {
    bits(m) as usize / 8
}

/// The bytes of a block as the ABI lays it out, one word per value,
/// little-endian: a record's fields in order; an array's length, then its
/// elements.
fn layout(o: &Obj, m: Mode) -> Vec<u8> {
    let mut words: Vec<u64> = Vec::new();
    if o.array {
        words.push(o.words.len() as u64);
    }
    for v in &o.words {
        words.push(match *v {
            V::I(x) => x as u64,
            V::P(a) => a,
        });
    }
    let mut bytes = Vec::new();
    for w in words {
        for j in 0..word_size(m) {
            bytes.push((w >> (8 * j)) as u8);
        }
    }
    bytes
}

// ----- the IR, directly ------------------------------------------------------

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

fn exec(s: &Stm, st: &mut State, m: Mode) -> Result<(), Fault> {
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
            let x = match v {
                Arg::Int(e) => V::I(eval(e, st, m)? as i64),
                Arg::Ptr(p) => V::P(peval(p, st, m)?),
            };
            st.mem.get_mut(&b).unwrap().words[k] = x;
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

/// The word that `getelementptr inbounds i8, ptr p, iW off` points to: in
/// the object `p` points into (its provenance), at the offset there.  An
/// access outside that object, or not aligned to the word size, is
/// undefined.
fn access(
    st: &State,
    p: u64,
    off: i128,
    m: Mode,
) -> Result<(u64, usize), LlvmEnd> {
    let s = word_size(m) as i128;
    let found = st
        .bytes
        .iter()
        .find(|(b, o)| **b <= p && p < **b + o.len() as u64);
    let Some((&b, o)) = found else {
        return Err(LlvmEnd::Undefined("no object at the pointer"));
    };
    let at = (p - b) as i128 + off;
    if at < 0 || at + s > o.len() as i128 {
        return Err(LlvmEnd::Undefined("outside the object"));
    }
    if (b as i128 + at) % s != 0 {
        return Err(LlvmEnd::Undefined("misaligned"));
    }
    Ok((b, at as usize))
}

/// The `W / 8` bytes at `at` of object `b`, little-endian, unsigned.
fn read_bytes(st: &State, b: u64, at: usize, m: Mode) -> u64 {
    let o = &st.bytes[&b];
    (0..word_size(m)).fold(0, |v, j| v | (o[at + j] as u64) << (8 * j))
}

fn write_bytes(st: &mut State, b: u64, at: usize, v: u64, m: Mode) {
    let o = st.bytes.get_mut(&b).unwrap();
    for j in 0..word_size(m) {
        o[at + j] = (v >> (8 * j)) as u8;
    }
}

fn run_llvm(is: &[Instr], st: &mut State, m: Mode) -> Result<(), LlvmEnd> {
    let val = |st: &State, o: Opd| match o {
        Opd::Reg(r) => read(st, r, m),
        // an iW constant
        Opd::Imm(c) => wrap(c as i128, m),
    };
    let pval = |st: &State, o: POpd| match o {
        POpd::Reg(r) => read_ptr(st, r),
        POpd::Null => 0,
        // the address of the literal's global constant
        POpd::Str(k) => literal(k),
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
                let v = if val(st, c) != 0 {
                    val(st, a)
                } else {
                    val(st, b)
                };
                st.regs.insert(d, v as i64);
            }
            Instr::Guard(c, f) => {
                if val(st, c) != 0 {
                    return Err(LlvmEnd::Fault(f));
                }
            }
            Instr::PMov(d, p) => {
                let v = pval(st, p);
                st.ptrs.insert(d, v);
            }
            Instr::PtrEq(d, a, b) => {
                // icmp eq ptr: the same address
                let t = pval(st, a) == pval(st, b);
                st.regs.insert(d, t as i64);
            }
            Instr::Load(d, p, off) => {
                let (b, at) = access(st, pval(st, p), val(st, off), m)?;
                let v = wrap(read_bytes(st, b, at, m) as i128, m);
                st.regs.insert(d, v as i64);
            }
            Instr::PLoad(d, p, off) => {
                let (b, at) = access(st, pval(st, p), val(st, off), m)?;
                let v = read_bytes(st, b, at, m);
                st.ptrs.insert(d, v);
            }
            Instr::Store(p, off, v) => {
                let (b, at) = access(st, pval(st, p), val(st, off), m)?;
                let x = val(st, v) as u64;
                write_bytes(st, b, at, x, m);
            }
            Instr::PStore(p, off, v) => {
                let (b, at) = access(st, pval(st, p), val(st, off), m)?;
                let x = pval(st, v);
                write_bytes(st, b, at, x, m);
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

const VALUES: [i64; 9] = [
    0,
    1,
    -1,
    2,
    7,
    i64::MAX,
    i64::MIN,
    i32::MAX as i64,
    i32::MIN as i64,
];

/// `nil`, a pointer temporary or one of three string literals.
fn gen_pexp(r: &mut Rng) -> PExp {
    match r.below(3) {
        0 => PExp::Nil,
        1 => PExp::Temp(r.below(4) as u32),
        _ => PExp::Str(r.below(3) as u32),
    }
}

fn gen_exp(r: &mut Rng, depth: u32) -> Exp {
    match if depth == 0 { r.below(3) } else { r.below(5) } {
        0 => Exp::Const(VALUES[r.below(9) as usize]),
        1 => Exp::Temp(r.below(4) as u32),
        2 => Exp::PtrEq(Box::new(gen_pexp(r)), Box::new(gen_pexp(r))),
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
    match if depth == 0 { r.below(3) } else { r.below(4) } {
        0 => Stm::Move(r.below(4) as u32, gen_exp(r, 3)),
        1 => Stm::Nop,
        2 => Stm::PMove(r.below(4) as u32, gen_pexp(r)),
        _ => Stm::Seq(
            Box::new(gen_stm(r, depth - 1)),
            Box::new(gen_stm(r, depth - 1)),
        ),
    }
}

/// A start state: integer temporaries 0 to 3 hold random values, pointer
/// temporaries 0 to 3 `nil` or a string literal.
fn gen_init(r: &mut Rng) -> State {
    let mut init = State::default();
    for t in 0..4 {
        init.regs.insert(t, VALUES[r.below(9) as usize]);
        let p = [0, literal(0), literal(1)][r.below(3) as usize];
        init.ptrs.insert(t, p);
    }
    init
}

const MODES: [Mode; 4] = [
    Mode {
        width: Width::W64,
        overflow: Overflow::Wrap,
    },
    Mode {
        width: Width::W64,
        overflow: Overflow::Trap,
    },
    Mode {
        width: Width::W32,
        overflow: Overflow::Wrap,
    },
    Mode {
        width: Width::W32,
        overflow: Overflow::Trap,
    },
];

#[test]
fn min_div_minus_one_never_reaches_sdiv() {
    for m in MODES {
        let min = if bits(m) == 32 {
            i32::MIN as i64
        } else {
            i64::MIN
        };
        let s = Stm::Move(
            0,
            Exp::BinOp(
                BinOp::Div,
                Box::new(Exp::Temp(1)),
                Box::new(Exp::Const(-1)),
            ),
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
            Overflow::Trap => {
                assert_eq!(got, Err(LlvmEnd::Fault(Fault::Overflow)))
            }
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
            let init = gen_init(&mut r);
            let mut ir = init.clone();
            let mut ll = init.clone();
            let want = exec(&s, &mut ir, m);
            let got = run_llvm(&block.instrs, &mut ll, m);
            match want {
                Ok(()) => {
                    ok += 1;
                    assert_eq!(got, Ok(()), "{m:?} {s:?}");
                    // the program's temporaries agree
                    for t in 0..block.base {
                        assert_eq!(
                            read(&ir, t, m),
                            read(&ll, t, m),
                            "{m:?} {s:?}"
                        );
                        assert_eq!(
                            read_ptr(&ir, t),
                            read_ptr(&ll, t),
                            "{m:?} {s:?}"
                        );
                    }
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

#[test]
fn pointers_are_moved_and_compared() {
    // x0 := "s0"; x1 := x0; x2 := nil;
    // t0 := x1 = "s0"; t1 := x1 = x2; t2 := nil = x2; t3 := "s0" = "s1"
    let (x, lit) = (PExp::Temp, PExp::Str);
    let eq = |a: PExp, b: PExp| Exp::PtrEq(Box::new(a), Box::new(b));
    let prog = [
        Stm::PMove(0, lit(0)),
        Stm::PMove(1, x(0)),
        Stm::PMove(2, PExp::Nil),
        Stm::Move(0, eq(x(1), lit(0))),
        Stm::Move(1, eq(x(1), x(2))),
        Stm::Move(2, eq(PExp::Nil, x(2))),
        Stm::Move(3, eq(lit(0), lit(1))),
    ]
    .into_iter()
    .reduce(seq)
    .unwrap();
    for m in MODES {
        let block = compile_block(&prog, m).expect("compiles");
        let mut st = State::default();
        st.ptrs.insert(2, literal(1));
        assert_eq!(run_llvm(&block.instrs, &mut st, m), Ok(()));
        let ts: Vec<i128> = (0..4).map(|t| read(&st, t, m)).collect();
        assert_eq!(ts, [1, 0, 1, 0]);
        assert_eq!((read_ptr(&st, 1), read_ptr(&st, 2)), (literal(0), 0));
    }
}

// ----- memory ----------------------------------------------------------------

/// The types of the memory programs: record type 0 `{int, int, 0}` (a
/// list), array type 1 of `int` and array type 2 of records.  Pointer
/// temporaries 0 and 1 are records, 2 an array of `int`, 3 an array of
/// records.
fn heap_cert() -> Cert {
    Cert {
        shapes: vec![
            Shape::Record(vec![Ty::Int, Ty::Int, Ty::Ref(0)]),
            Shape::Array(Ty::Int),
            Shape::Array(Ty::Ref(0)),
        ],
        funs: vec![],
        main: vec![Ty::Ref(0), Ty::Ref(0), Ty::Ref(1), Ty::Ref(2)],
    }
}

/// Put blocks `objs` in both memories, laid out for LLVM.
fn put_blocks(st: &mut State, objs: Vec<Obj>, m: Mode) {
    for (j, o) in objs.into_iter().enumerate() {
        let b = block_addr(j as u64);
        st.bytes.insert(b, layout(&o, m));
        st.mem.insert(b, o);
    }
}

/// A start state with a heap of the types of `heap_cert`: records in
/// blocks 0 to 2, an array of integers in block 3 and one of records in
/// block 4, of random lengths and contents.  The pointer temporaries point
/// to blocks of their types, or are `nil`.
fn gen_heap_init(r: &mut Rng, m: Mode) -> State {
    let mut st = gen_init(r);
    let rec = |r: &mut Rng| {
        if r.below(3) == 0 {
            0
        } else {
            block_addr(r.below(3))
        }
    };
    let int = |r: &mut Rng| wrap(VALUES[r.below(9) as usize] as i128, m) as i64;
    let mut objs = Vec::new();
    for _ in 0..3 {
        let words = vec![V::I(int(r)), V::I(int(r)), V::P(rec(r))];
        objs.push(Obj {
            array: false,
            words,
        });
    }
    let n = r.below(4);
    let words = (0..n).map(|_| V::I(int(r))).collect();
    objs.push(Obj { array: true, words });
    let n = r.below(3);
    let words = (0..n).map(|_| V::P(rec(r))).collect();
    objs.push(Obj { array: true, words });
    put_blocks(&mut st, objs, m);
    for (x, b) in [(0, rec(r)), (1, rec(r)), (2, 3), (3, 4)] {
        let p = if x < 2 {
            b
        } else if r.below(5) == 0 {
            0
        } else {
            block_addr(b)
        };
        st.ptrs.insert(x, p);
    }
    st
}

/// An index: mostly near the bounds of a small array, sometimes a random
/// temporary.
fn gen_index(r: &mut Rng) -> Exp {
    match r.below(4) {
        0 => Exp::Temp(r.below(4) as u32),
        _ => Exp::Const(r.below(5) as i64 - 1),
    }
}

/// A pointer to a record.
fn gen_rec(r: &mut Rng, depth: u32) -> PExp {
    match if depth == 0 { 0 } else { r.below(4) } {
        0 | 1 => PExp::Temp(r.below(2) as u32),
        2 => PExp::Load(Box::new(Addr::Field(gen_rec(r, depth - 1), 2))),
        _ => PExp::Load(Box::new(Addr::Elem(PExp::Temp(3), gen_index(r)))),
    }
}

/// A pointer to a record, or `nil`.
fn gen_rec_or_nil(r: &mut Rng, depth: u32) -> PExp {
    if r.below(4) == 0 {
        PExp::Nil
    } else {
        gen_rec(r, depth)
    }
}

/// An integer expression that reads memory.
fn gen_mexp(r: &mut Rng, depth: u32) -> Exp {
    match if depth == 0 { r.below(2) } else { r.below(6) } {
        0 => Exp::Const(VALUES[r.below(9) as usize]),
        1 => Exp::Temp(r.below(4) as u32),
        2 => {
            let k = r.below(2) as u32;
            Exp::Load(Box::new(Addr::Field(gen_rec(r, 1), k)))
        }
        3 => Exp::Load(Box::new(Addr::Elem(PExp::Temp(2), gen_index(r)))),
        // `nil = nil` is not well-typed: the right one is a record
        4 => {
            Exp::PtrEq(Box::new(gen_rec_or_nil(r, 1)), Box::new(gen_rec(r, 1)))
        }
        _ => Exp::BinOp(
            OPS[r.below(8) as usize],
            Box::new(gen_mexp(r, depth - 1)),
            Box::new(gen_mexp(r, depth - 1)),
        ),
    }
}

/// A straight-line statement that reads and writes memory.
fn gen_mstm(r: &mut Rng, depth: u32) -> Stm {
    match if depth == 0 { r.below(6) } else { r.below(8) } {
        0 => Stm::Move(r.below(4) as u32, gen_mexp(r, 2)),
        1 => Stm::PMove(r.below(2) as u32, gen_rec_or_nil(r, 1)),
        2 => {
            let a = Addr::Field(gen_rec(r, 1), r.below(2) as u32);
            Stm::Store(a, Arg::Int(gen_mexp(r, 1)))
        }
        3 => {
            let a = Addr::Field(gen_rec(r, 1), 2);
            Stm::Store(a, Arg::Ptr(gen_rec_or_nil(r, 1)))
        }
        4 => {
            let a = Addr::Elem(PExp::Temp(2), gen_index(r));
            Stm::Store(a, Arg::Int(gen_mexp(r, 1)))
        }
        5 => {
            let a = Addr::Elem(PExp::Temp(3), gen_index(r));
            Stm::Store(a, Arg::Ptr(gen_rec_or_nil(r, 1)))
        }
        _ => seq(gen_mstm(r, depth - 1), gen_mstm(r, depth - 1)),
    }
}

/// The IR's memory, laid out, is LLVM's.
fn same_heap(ir: &State, ll: &State, m: Mode) -> bool {
    ir.mem.iter().all(|(b, o)| ll.bytes[b] == layout(o, m))
}

#[test]
fn random_memory_blocks_match_the_ir() {
    let mut r = Rng(0x3e3_0123_5eed_0001);
    let cert = heap_cert();
    let (mut ok, mut faults) = (0, 0);
    let mut seen = std::collections::HashSet::new();
    for _ in 0..3000 {
        let m = MODES[r.below(4) as usize];
        let s = gen_mstm(&mut r, 3);
        // the theorem is about well-typed programs
        assert!(check_stm(&s, &cert, 3, &cert.main), "{s:?}");
        let block = compile_block(&s, m).expect("compiles");
        for _ in 0..3 {
            let init = gen_heap_init(&mut r, m);
            let (mut ir, mut ll) = (init.clone(), init.clone());
            let want = exec(&s, &mut ir, m);
            let got = run_llvm(&block.instrs, &mut ll, m);
            match want {
                Ok(()) => {
                    ok += 1;
                    assert_eq!(got, Ok(()), "{m:?} {s:?}");
                    for t in 0..block.base {
                        assert_eq!(read(&ir, t, m), read(&ll, t, m), "{s:?}");
                        assert_eq!(read_ptr(&ir, t), read_ptr(&ll, t), "{s:?}");
                    }
                    assert!(same_heap(&ir, &ll, m), "{m:?} {s:?}");
                }
                Err(f) => {
                    faults += 1;
                    seen.insert(format!("{f:?}"));
                    assert_eq!(got, Err(LlvmEnd::Fault(f)), "{m:?} {s:?}");
                }
            }
        }
    }
    assert!(ok > 2000 && faults > 1000, "{ok} ok, {faults} faults");
    for f in ["Nil", "Bounds"] {
        assert!(seen.contains(f), "no {f} fault: {seen:?}");
    }
}

#[test]
fn memory_faults_come_in_the_ir_order() {
    use BinOp::*;
    let (t, c, x) = (Exp::Temp, Exp::Const, PExp::Temp);
    let elem = |p: PExp, i: Exp| Addr::Elem(p, i);
    let ld = |a: Addr| Exp::Load(Box::new(a));
    let div0 = || bin(Div, c(1), c(0));
    // x0.f2
    let next = || PExp::Load(Box::new(Addr::Field(x(0), 2)));
    let cases = [
        // element 1 of x2 = [7, 8]
        (Stm::Move(0, ld(elem(x(2), c(1)))), Ok(8)),
        (Stm::Move(0, ld(elem(x(2), c(2)))), Err(Fault::Bounds)),
        (Stm::Move(0, ld(elem(x(2), c(-1)))), Err(Fault::Bounds)),
        // x1 is nil
        (Stm::Move(0, ld(Addr::Field(x(1), 0))), Err(Fault::Nil)),
        // x3 is nil: the index first, then the nil check
        (
            Stm::PMove(0, PExp::Load(Box::new(elem(x(3), div0())))),
            Err(Fault::DivByZero),
        ),
        (
            Stm::PMove(0, PExp::Load(Box::new(elem(x(3), c(0))))),
            Err(Fault::Nil),
        ),
        // the place before the value
        (
            Stm::Store(elem(x(2), c(5)), Arg::Int(div0())),
            Err(Fault::Bounds),
        ),
        (
            Stm::Store(elem(x(2), c(0)), Arg::Int(div0())),
            Err(Fault::DivByZero),
        ),
        // a store, then a load of the same place
        (
            seq(
                Stm::Store(elem(x(2), c(0)), Arg::Int(c(42))),
                Stm::Move(0, ld(elem(x(2), t(1)))),
            ),
            Ok(42),
        ),
        // x0.f2 := x0;  t0 := x0.f2.f1
        (
            seq(
                Stm::Store(Addr::Field(x(0), 2), Arg::Ptr(x(0))),
                Stm::Move(0, ld(Addr::Field(next(), 1))),
            ),
            Ok(20),
        ),
    ];
    let cert = heap_cert();
    for (s, want) in cases {
        assert!(check_stm(&s, &cert, 0, &cert.main), "{s:?}");
        for m in MODES {
            let mut st = State::default();
            let rec = Obj {
                array: false,
                words: vec![V::I(10), V::I(20), V::P(0)],
            };
            let arr = Obj {
                array: true,
                words: vec![V::I(7), V::I(8)],
            };
            put_blocks(&mut st, vec![rec, arr], m);
            st.ptrs.insert(0, block_addr(0));
            st.ptrs.insert(2, block_addr(1));
            let mut ir = st.clone();
            let block = compile_block(&s, m).expect("compiles");
            let got = run_llvm(&block.instrs, &mut st, m);
            assert_eq!(exec(&s, &mut ir, m), want.map(|_| ()), "{s:?}");
            match want {
                Ok(v) => {
                    assert_eq!(got, Ok(()), "{m:?} {s:?}");
                    assert_eq!(read(&st, 0, m), v, "{m:?} {s:?}");
                    assert!(same_heap(&ir, &st, m), "{m:?} {s:?}");
                }
                Err(f) => assert_eq!(got, Err(LlvmEnd::Fault(f)), "{s:?}"),
            }
        }
    }
}

// ----- control flow ----------------------------------------------------------

/// How a run of the IR ends.
#[derive(Debug, PartialEq)]
enum IrEnd {
    Done,
    Break(u32),
    Fault(Fault),
    Timeout,
}

/// The IR with `If`, `While` and `Break`, as `src/sem.rs` runs it: each
/// iteration of a loop uses a unit of fuel, and the body gets the rest.
fn run_ir(s: &Stm, st: &mut State, fuel: u64, m: Mode) -> IrEnd {
    match s {
        Stm::Seq(a, b) => match run_ir(a, st, fuel, m) {
            IrEnd::Done => run_ir(b, st, fuel, m),
            o => o,
        },
        Stm::If(c, a, b) => match eval(c, st, m) {
            Ok(0) => run_ir(b, st, fuel, m),
            Ok(_) => run_ir(a, st, fuel, m),
            Err(f) => IrEnd::Fault(f),
        },
        Stm::While(c, b) => match eval(c, st, m) {
            Ok(0) => IrEnd::Done,
            Ok(_) if fuel == 0 => IrEnd::Timeout,
            Ok(_) => match run_ir(b, st, fuel - 1, m) {
                IrEnd::Done => run_ir(s, st, fuel - 1, m),
                IrEnd::Break(0) => IrEnd::Done,
                IrEnd::Break(n) => IrEnd::Break(n - 1),
                o => o,
            },
            Err(f) => IrEnd::Fault(f),
        },
        Stm::Break(n) => IrEnd::Break(*n),
        _ => match exec(s, st, m) {
            Ok(()) => IrEnd::Done,
            Err(f) => IrEnd::Fault(f),
        },
    }
}

/// How a run of a function's blocks ends.
#[derive(Debug, PartialEq)]
enum GraphEnd {
    Ret,
    Fault(Fault),
    Undefined(&'static str),
    Timeout,
}

/// The blocks from block 0, with at most `jumps` jumps (LLVM itself has no
/// such limit).  `br i1` goes to its first label when the loaded value is
/// not `0`.
fn run_graph(
    bs: &[BasicBlock],
    st: &mut State,
    jumps: u64,
    m: Mode,
) -> GraphEnd {
    let mut l = 0;
    let mut left = jumps;
    loop {
        let Some(b) = bs.get(l as usize) else {
            return GraphEnd::Undefined("no such block");
        };
        match run_llvm(&b.instrs, st, m) {
            Ok(()) => {}
            Err(LlvmEnd::Fault(f)) => return GraphEnd::Fault(f),
            Err(LlvmEnd::Undefined(why)) => return GraphEnd::Undefined(why),
        }
        l = match b.term {
            Term::Ret => return GraphEnd::Ret,
            Term::Br(t) => t,
            Term::CondBr(c, t, e) => {
                let v = match c {
                    Opd::Reg(r) => read(st, r, m),
                    Opd::Imm(i) => wrap(i as i128, m),
                };
                if v != 0 {
                    t
                } else {
                    e
                }
            }
        };
        if left == 0 {
            return GraphEnd::Timeout;
        }
        left -= 1;
    }
}

fn same_end(ir: &IrEnd, g: &GraphEnd) -> bool {
    match (ir, g) {
        (IrEnd::Done, GraphEnd::Ret) => true,
        (IrEnd::Fault(a), GraphEnd::Fault(b)) => a == b,
        _ => false,
    }
}

fn seq(a: Stm, b: Stm) -> Stm {
    Stm::Seq(Box::new(a), Box::new(b))
}

fn bin(op: BinOp, a: Exp, b: Exp) -> Exp {
    Exp::BinOp(op, Box::new(a), Box::new(b))
}

/// A structured statement inside `loops` loops.  Loops count down a
/// temporary of their own (4 and up), so most of them end; a `break`
/// leaves at most the loops around it.
fn gen_flow(r: &mut Rng, depth: u32, loops: u32) -> Stm {
    let pick = if depth == 0 { r.below(2) } else { r.below(7) };
    match pick {
        0 if r.below(4) == 0 => Stm::PMove(r.below(4) as u32, gen_pexp(r)),
        0 => Stm::Move(r.below(4) as u32, gen_exp(r, 2)),
        1 if loops > 0 => {
            let n = r.below(loops as u64) as u32;
            Stm::If(gen_exp(r, 1), Box::new(Stm::Break(n)), Box::new(Stm::Nop))
        }
        1 => Stm::Nop,
        2 | 3 => {
            let a = gen_flow(r, depth - 1, loops);
            seq(a, gen_flow(r, depth - 1, loops))
        }
        4 => Stm::If(
            gen_exp(r, 2),
            Box::new(gen_flow(r, depth - 1, loops)),
            Box::new(gen_flow(r, depth - 1, loops)),
        ),
        5 => {
            let k = 4 + loops;
            let (t, c) = (Exp::Temp, Exp::Const);
            let step = Stm::Move(k, bin(BinOp::Sub, t(k), c(1)));
            let body = seq(gen_flow(r, depth - 1, loops + 1), step);
            let test = bin(BinOp::Lt, c(0), t(k));
            let lp = Stm::While(test, Box::new(body));
            seq(Stm::Move(k, Exp::Const(r.below(4) as i64)), lp)
        }
        // a loop that only a `break`, a fault or the fuel ends
        _ => {
            let body = gen_flow(r, depth - 1, loops + 1);
            Stm::While(Exp::Const(1), Box::new(body))
        }
    }
}

#[test]
fn a_break_jumps_out_of_the_right_loop() {
    use BinOp::*;
    // t0 := 0;
    // while 1 do (t1 := 0;
    //             while 1 do (if t1 == 2 then Break(n); t1 := t1 + 1);
    //             if t0 == 3 then Break(0); t0 := t0 + 1)
    let t = Exp::Temp;
    let c = Exp::Const;
    let prog = |n: u32| {
        let brk = |e: Exp, n: u32| {
            Stm::If(e, Box::new(Stm::Break(n)), Box::new(Stm::Nop))
        };
        let inc = |k: u32| Stm::Move(k, bin(Add, t(k), c(1)));
        let loop_ = |b: Stm| Stm::While(c(1), Box::new(b));
        let inner = loop_(seq(brk(bin(Eq, t(1), c(2)), n), inc(1)));
        let rest = seq(brk(bin(Eq, t(0), c(3)), 0), inc(0));
        let outer = loop_(seq(Stm::Move(1, c(0)), seq(inner, rest)));
        seq(Stm::Move(0, c(0)), outer)
    };
    for (n, want) in [(0, 3), (1, 0)] {
        let m = MODES[0];
        let g = compile_body(&prog(n), m).expect("compiles");
        let mut st = State::default();
        assert_eq!(run_graph(&g.blocks, &mut st, 1000, m), GraphEnd::Ret);
        assert_eq!((read(&st, 0, m), read(&st, 1, m)), (want, 2));
    }
    // a `break` outside every loop has nowhere to go
    assert!(compile_body(&Stm::Break(0), MODES[0]).is_none());
}

#[test]
fn random_graphs_match_the_ir() {
    let mut r = Rng(0xc0f_f10e_5eed_0001);
    let (mut finished, mut faults, mut timeouts) = (0, 0, 0);
    for _ in 0..3000 {
        let m = MODES[r.below(4) as usize];
        let s = gen_flow(&mut r, 4, 0);
        let g = compile_body(&s, m).expect("compiles");
        for _ in 0..3 {
            let init = gen_init(&mut r);
            let agree = |a: &State, b: &State| {
                (0..g.base).all(|t| {
                    read(a, t, m) == read(b, t, m)
                        && read_ptr(a, t) == read_ptr(b, t)
                })
            };
            for fuel in [0, 1, 3, 10, 40] {
                let (mut ir, mut ll) = (init.clone(), init.clone());
                let want = run_ir(&s, &mut ir, fuel, m);
                let got = run_graph(&g.blocks, &mut ll, fuel, m);
                // never undefined; what the graph does with this fuel, the
                // IR does with it too; and when the IR runs out of fuel, so
                // does the graph
                assert!(!matches!(got, GraphEnd::Undefined(_)), "{m:?} {s:?}");
                if got != GraphEnd::Timeout {
                    let ok = same_end(&want, &got);
                    assert!(ok, "{m:?} {s:?} {want:?} {got:?}");
                    if got == GraphEnd::Ret {
                        assert!(agree(&ir, &ll), "{m:?} {s:?}");
                    }
                }
                if want == IrEnd::Timeout {
                    assert_eq!(got, GraphEnd::Timeout, "{m:?} {s:?}");
                }
            }
            // when the IR ends, the graph ends the same way with enough fuel
            let (mut ir, mut ll) = (init.clone(), init.clone());
            let want = run_ir(&s, &mut ir, 40, m);
            if want != IrEnd::Timeout {
                finished += 1;
                faults += matches!(want, IrEnd::Fault(_)) as u32;
                let got = run_graph(&g.blocks, &mut ll, 1 << 20, m);
                assert!(same_end(&want, &got), "{m:?} {s:?} {want:?} {got:?}");
                if got == GraphEnd::Ret {
                    assert!(agree(&ir, &ll), "{m:?} {s:?}");
                }
            } else {
                timeouts += 1;
            }
        }
    }
    let counts = format!("{finished} ended, {faults} faults, {timeouts} not");
    assert!(
        finished > 4000 && faults > 500 && timeouts > 200,
        "{counts}"
    );
}
