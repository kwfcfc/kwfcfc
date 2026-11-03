//! Executable checks of code generation: straight-line blocks, and
//! control-flow graphs of structured statements, with integer and pointer
//! temporaries, `nil`, string literals, loads and stores of records and
//! arrays, calls of the runtime's `Sys` and `Lib` functions, and calls of
//! Tiger functions, recursive ones too; and whole programs, through the
//! optimiser and code generation, against the source.
//!
//! The proofs cover `codegen` and `cfg` against the LLVM model in
//! `src/lir.rs`.  This test runs generated code on an independent
//! interpreter written from the LLVM Language Reference (wrapping
//! `add`/`sub`/`mul`, the `*.with.overflow` intrinsics, `sdiv` and its
//! undefined cases, `icmp` on integers and on pointers, `select`,
//! `getelementptr inbounds` with `load` and `store` on a memory of bytes,
//! `call`, `br`, `ret`), and compares the result with a direct interpreter
//! of the IR.  The heap of both starts from the same blocks, which this
//! file lays out by the ABI itself: a record's fields in order, an array's
//! length and then its elements, one word of `W` bits each, and a string's
//! length and then its characters.
//!
//! Both interpreters call one runtime, written from `RUNTIME_SPEC.md`
//! (`runtime`), which works on the characters of strings and on the
//! outside world.  Each side reads the strings from its own memory and
//! stores the new one there; on the LLVM side the allocator takes its
//! bytes from a cap, and runs out of memory when it is reached.  Records
//! and arrays are made by each side itself: the IR's `Alloc` makes the
//! block whole, LLVM's `alloc_record` leaves junk in the new block for the
//! stores that follow it, and `init_array` writes the length first.
use std::cell::Cell;
use std::collections::HashMap;
use tiger_opt::cfg::{compile_body, compile_funs};
use tiger_opt::codegen::compile_block;
use tiger_opt::compile::{compile, LProg};
use tiger_opt::ir::{
    Addr, Alloc, Arg, Args, BinOp, Dst, Exp, Fun, Lib, PExp, Prog, Rt, Stm, Sys,
};
use tiger_opt::lir::{
    Arith, BasicBlock, Instr, LArg, LDst, LFun, LRt, Opd, POpd, Pred, Term,
};
use tiger_opt::pipeline::Pass;
use tiger_opt::sem::{Fault, Mode, Overflow, Width};
use tiger_opt::shape::{check_shapes, check_stm, Cert, FunTys, Shape, Ty};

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
    /// Pointer temporaries (the IR) or `ptr` slots (LLVM), as addresses:
    /// `0` is `nil` or `null`, `literal(k)` is string literal `k`, and
    /// `block_addr(j)` is block `j`.
    ptrs: HashMap<u32, u64>,
    /// The IR's memory, by block: records and arrays ...
    mem: HashMap<u64, Obj>,
    /// ... and strings.
    strs: HashMap<u64, Vec<u8>>,
    /// LLVM's memory: the bytes of each object, by its address.
    bytes: HashMap<u64, Vec<u8>>,
    /// The block the runtime allocates next, on either side.
    next: u64,
    /// The events so far, and the input not read yet.
    events: Vec<Event>,
    input: Vec<u8>,
    /// LLVM: the bytes the runtime can still allocate.
    room: u64,
}

impl Default for State {
    fn default() -> State {
        State {
            regs: HashMap::new(),
            ptrs: HashMap::new(),
            mem: HashMap::new(),
            strs: HashMap::new(),
            bytes: HashMap::new(),
            next: 16,
            events: Vec::new(),
            input: Vec::new(),
            room: u64::MAX,
        }
    }
}

fn read(st: &State, r: u32, m: Mode) -> i128 {
    wrap(*st.regs.get(&r).unwrap_or(&0) as i128, m)
}

fn read_ptr(st: &State, r: u32) -> u64 {
    *st.ptrs.get(&r).unwrap_or(&0)
}

/// The address of string literal `k`: in LLVM, of its global constant.
fn literal(k: u32) -> u64 {
    0x1000 + 0x100 * k as u64
}

/// The string literals of the programs here.
const LITS: [&[u8]; 3] = [b"ab", b"abc", b""];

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

/// The bytes of a string as the ABI lays it out: its length in a word,
/// then its characters.
fn layout_str(s: &[u8], m: Mode) -> Vec<u8> {
    let mut bytes = Vec::new();
    for j in 0..word_size(m) {
        bytes.push(((s.len() as u64) >> (8 * j)) as u8);
    }
    bytes.extend_from_slice(s);
    bytes
}

/// Put the string literals in both memories.
fn put_literals(st: &mut State, m: Mode) {
    for (k, s) in LITS.iter().enumerate() {
        st.strs.insert(literal(k as u32), s.to_vec());
        st.bytes.insert(literal(k as u32), layout_str(s, m));
    }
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

/// A function of the runtime (`RUNTIME_SPEC.md` §3, §4) on its arguments
/// and the outside world of `st`: its result, if any.  A string that `nil`
/// points to is empty.
fn runtime(f: LRt, a: &[RtVal], st: &mut State) -> Result<Option<RtVal>, Stop> {
    let int = |k: usize| match &a[k] {
        RtVal::I(v) => *v,
        RtVal::S(_) => panic!("a string for an integer"),
    };
    let s = |k: usize| match &a[k] {
        RtVal::S(v) => v.clone(),
        RtVal::I(_) => panic!("an integer for a string"),
    };
    Ok(match f {
        LRt::Sys(Sys::Print) => {
            st.events.push(Event::Out(s(0)));
            None
        }
        LRt::Sys(Sys::Flush) => {
            st.events.push(Event::Flush);
            None
        }
        LRt::Sys(Sys::Getchar) => {
            if st.input.is_empty() {
                st.events.push(Event::In(None));
                Some(RtVal::S(vec![]))
            } else {
                let c = st.input.remove(0);
                st.events.push(Event::In(Some(c)));
                Some(RtVal::S(vec![c]))
            }
        }
        LRt::Sys(Sys::Exit) => return Err(Stop::Exit(int(0))),
        LRt::Lib(Lib::Ord) => {
            Some(RtVal::I(s(0).first().map_or(-1, |&c| c as i128)))
        }
        LRt::Lib(Lib::Chr) => {
            let i = int(0);
            if !(0..=255).contains(&i) {
                return Err(Stop::Fault(Fault::ChrRange));
            }
            Some(RtVal::S(vec![i as u8]))
        }
        LRt::Lib(Lib::Size) => Some(RtVal::I(s(0).len() as i128)),
        LRt::Lib(Lib::Substring) => {
            let (x, i, n) = (s(0), int(1), int(2));
            if i < 0 || n < 0 || i + n > x.len() as i128 {
                return Err(Stop::Fault(Fault::SubstringRange));
            }
            Some(RtVal::S(x[i as usize..(i + n) as usize].to_vec()))
        }
        LRt::Lib(Lib::Concat) => Some(RtVal::S([s(0), s(1)].concat())),
        LRt::Lib(Lib::Not) => Some(RtVal::I((int(0) == 0) as i128)),
        LRt::Lib(Lib::StringEq) => Some(RtVal::I((s(0) == s(1)) as i128)),
        LRt::Lib(Lib::StringCmp) => Some(RtVal::I(match s(0).cmp(&s(1)) {
            std::cmp::Ordering::Less => -1,
            std::cmp::Ordering::Equal => 0,
            std::cmp::Ordering::Greater => 1,
        })),
        // each side makes records and arrays in its own memory
        LRt::AllocRecord | LRt::InitArray | LRt::InitArrayPtr => {
            unreachable!("not on strings")
        }
    })
}

/// A parameter's or a result's type in a runtime function's declaration.
#[derive(Clone, Copy, Debug, PartialEq)]
enum K {
    I,
    P,
}

/// The declaration of a runtime function: `iW` or `ptr` parameters and
/// result.
fn decl(f: LRt) -> (Vec<K>, Option<K>) {
    use K::*;
    match f {
        LRt::Sys(Sys::Print) => (vec![P], None),
        LRt::Sys(Sys::Flush) => (vec![], None),
        LRt::Sys(Sys::Getchar) => (vec![], Some(P)),
        LRt::Sys(Sys::Exit) => (vec![I], None),
        LRt::Lib(Lib::Ord) => (vec![P], Some(I)),
        LRt::Lib(Lib::Chr) => (vec![I], Some(P)),
        LRt::Lib(Lib::Size) => (vec![P], Some(I)),
        LRt::Lib(Lib::Substring) => (vec![P, I, I], Some(P)),
        LRt::Lib(Lib::Concat) => (vec![P, P], Some(P)),
        LRt::Lib(Lib::Not) => (vec![I], Some(I)),
        LRt::Lib(Lib::StringEq) => (vec![P, P], Some(I)),
        LRt::Lib(Lib::StringCmp) => (vec![P, P], Some(I)),
        LRt::AllocRecord => (vec![I], Some(P)),
        LRt::InitArray => (vec![I, I], Some(P)),
        LRt::InitArrayPtr => (vec![I, P], Some(P)),
    }
}

/// LLVM: the runtime's allocator puts `bytes` in a new object, and
/// returns its address; out of memory if the cap does not leave room.
fn llvm_alloc(st: &mut State, bytes: Vec<u8>) -> Result<u64, LlvmEnd> {
    let size = bytes.len() as u64;
    if size > st.room {
        return Err(LlvmEnd::OutOfMemory);
    }
    st.room -= size;
    let b = block_addr(st.next);
    st.next += 1;
    st.bytes.insert(b, bytes);
    Ok(b)
}

/// LLVM: `alloc_record`, `init_array` and `init_array_ptr` on the operand
/// values `vs` (as `W`-bit words): a record's words hold junk until the
/// stores that follow, at least one word; an array has its length first.
fn llvm_alloc_call(
    f: LRt,
    vs: &[u64],
    st: &mut State,
    m: Mode,
) -> Result<u64, LlvmEnd> {
    let s = word_size(m);
    let n = wrap(vs[0] as i64 as i128, m);
    if n < 0 {
        return Err(LlvmEnd::Fault(Fault::NegativeSize));
    }
    let n = n as usize;
    let words: Vec<u64> = match f {
        LRt::AllocRecord => {
            let b = block_addr(st.next);
            (0..n.max(1))
                .map(|i| b ^ (0x9e37_79b9 * (i as u64 + 1)))
                .collect()
        }
        _ => [n as u64].into_iter().chain(vec![vs[1]; n]).collect(),
    };
    let mut bytes = Vec::new();
    for w in words {
        for j in 0..s {
            bytes.push((w >> (8 * j)) as u8);
        }
    }
    llvm_alloc(st, bytes)
}

// ----- the IR, directly ------------------------------------------------------

/// The characters of the IR's string at `p`.
fn ir_str(st: &State, p: u64) -> Vec<u8> {
    if p == 0 {
        vec![]
    } else {
        st.strs[&p].clone()
    }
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
        Stm::RtCall(d, Rt::Alloc(k), a) => {
            // the values, left to right, then a new block: a record holds
            // them, an array `n` copies of the second
            let mut vs = Vec::new();
            let mut rest = a;
            while let Args::Cons(x, r) = rest {
                vs.push(match x {
                    Arg::Int(e) => V::I(eval(e, st, m)? as i64),
                    Arg::Ptr(p) => V::P(peval(p, st, m)?),
                });
                rest = r;
            }
            let (array, words) = match k {
                Alloc::Record => (false, vs),
                Alloc::Array | Alloc::ArrayPtr => {
                    let V::I(n) = vs[0] else {
                        unreachable!("a length")
                    };
                    if n < 0 {
                        return Err(Stop::Fault(Fault::NegativeSize));
                    }
                    (true, vec![vs[1]; n as usize])
                }
            };
            let b = block_addr(st.next);
            st.next += 1;
            st.mem.insert(b, Obj { array, words });
            let Some(Dst::Ptr(x)) = d else {
                unreachable!("an ill-typed allocation")
            };
            st.ptrs.insert(*x, b);
        }
        Stm::RtCall(d, f, a) => {
            let f = match f {
                Rt::Sys(g) => LRt::Sys(*g),
                Rt::Lib(g) => LRt::Lib(*g),
                Rt::Alloc(_) => unreachable!("handled above"),
            };
            // the arguments, left to right
            let mut vs = Vec::new();
            let mut rest = a;
            while let Args::Cons(x, r) = rest {
                vs.push(match x {
                    Arg::Int(e) => RtVal::I(eval(e, st, m)?),
                    Arg::Ptr(p) => RtVal::S(ir_str(st, peval(p, st, m)?)),
                });
                rest = r;
            }
            // a new string is a new block
            let v = match runtime(f, &vs, st)? {
                Some(RtVal::S(x)) => {
                    let b = block_addr(st.next);
                    st.next += 1;
                    st.strs.insert(b, x);
                    Some(V::P(b))
                }
                Some(RtVal::I(i)) => Some(V::I(i as i64)),
                None => None,
            };
            match (d, v) {
                (Some(Dst::Int(t)), Some(V::I(i))) => {
                    st.regs.insert(*t, i);
                }
                (Some(Dst::Ptr(x)), Some(V::P(p))) => {
                    st.ptrs.insert(*x, p);
                }
                (None, _) => {}
                _ => unreachable!("an ill-typed call"),
            }
        }
        _ => unreachable!("not straight-line"),
    }
    Ok(())
}

// ----- LLVM, from the Language Reference -------------------------------------

#[derive(Debug, PartialEq)]
enum LlvmEnd {
    Fault(Fault),
    Exit(i128),
    OutOfMemory,
    Undefined(&'static str),
}

impl From<Stop> for LlvmEnd {
    fn from(s: Stop) -> LlvmEnd {
        match s {
            Stop::Fault(f) => LlvmEnd::Fault(f),
            Stop::Exit(c) => LlvmEnd::Exit(c),
        }
    }
}

/// The characters of the string at `p`: an object of the runtime's, its
/// length first.  The runtime reads `null` as the empty string.
fn llvm_str(st: &State, p: u64, m: Mode) -> Result<Vec<u8>, LlvmEnd> {
    if p == 0 {
        return Ok(vec![]);
    }
    let Some(o) = st.bytes.get(&p) else {
        return Err(LlvmEnd::Undefined("not a string"));
    };
    let s = word_size(m);
    let len = read_bytes(st, p, 0, m) as usize;
    if s + len != o.len() {
        return Err(LlvmEnd::Undefined("not a string"));
    }
    Ok(o[s..].to_vec())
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
            Instr::Call(d, f, ref args) => {
                // the call must match the function's declaration
                let (ps, res) = decl(f);
                let kinds: Vec<K> = args
                    .iter()
                    .map(|a| match a {
                        LArg::Int(_) => K::I,
                        LArg::Ptr(_) => K::P,
                    })
                    .collect();
                let into = match d {
                    Some(LDst::Int(_)) => Some(K::I),
                    Some(LDst::Ptr(_)) => Some(K::P),
                    None => None,
                };
                if kinds != ps || (into.is_some() && into != res) {
                    return Err(LlvmEnd::Undefined("not as declared"));
                }
                if let LRt::AllocRecord | LRt::InitArray | LRt::InitArrayPtr = f
                {
                    let vs: Vec<u64> = args
                        .iter()
                        .map(|a| match *a {
                            LArg::Int(o) => val(st, o) as u64,
                            LArg::Ptr(p) => pval(st, p),
                        })
                        .collect();
                    let b = llvm_alloc_call(f, &vs, st, m)?;
                    if let Some(LDst::Ptr(r)) = d {
                        st.ptrs.insert(r, b);
                    }
                    continue;
                }
                let mut vs = Vec::new();
                for a in args {
                    vs.push(match *a {
                        LArg::Int(o) => RtVal::I(val(st, o)),
                        LArg::Ptr(p) => RtVal::S(llvm_str(st, pval(st, p), m)?),
                    });
                }
                let v = match runtime(f, &vs, st)? {
                    // the allocator: the string's length and characters
                    Some(RtVal::S(x)) => {
                        let size = (word_size(m) + x.len()) as u64;
                        if size > st.room {
                            return Err(LlvmEnd::OutOfMemory);
                        }
                        st.room -= size;
                        let b = block_addr(st.next);
                        st.next += 1;
                        st.bytes.insert(b, layout_str(&x, m));
                        b as i128
                    }
                    Some(RtVal::I(i)) => i,
                    None => 0,
                };
                match d {
                    Some(LDst::Int(r)) => {
                        st.regs.insert(r, v as i64);
                    }
                    Some(LDst::Ptr(r)) => {
                        st.ptrs.insert(r, v as u64);
                    }
                    None => {}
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
fn gen_init(r: &mut Rng, m: Mode) -> State {
    let mut init = State::default();
    put_literals(&mut init, m);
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
            let init = gen_init(&mut r, m);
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
                Err(e) => {
                    faults += 1;
                    assert_eq!(got, Err(LlvmEnd::from(e)), "{m:?} {s:?}");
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
    let mut st = gen_init(r, m);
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

/// The IR's memory, laid out, is LLVM's, and the runtime allocates next
/// at the same block.  An empty record takes a word in LLVM.
fn same_heap(ir: &State, ll: &State, m: Mode) -> bool {
    let same = |b: &u64, o: &Obj| {
        let want = layout(o, m);
        if want.is_empty() {
            ll.bytes[b].len() == word_size(m)
        } else {
            ll.bytes[b] == want
        }
    };
    ir.next == ll.next
        && ir.mem.iter().all(|(b, o)| same(b, o))
        && ir.strs.iter().all(|(b, s)| ll.bytes[b] == layout_str(s, m))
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
                Err(e) => {
                    faults += 1;
                    let Stop::Fault(f) = e else {
                        unreachable!("no exit here")
                    };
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
            let want_ir = want.map(|_| ()).map_err(Stop::Fault);
            assert_eq!(exec(&s, &mut ir, m), want_ir, "{s:?}");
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

// ----- creating records and arrays -------------------------------------------

/// A statement that creates a record or an array of the types of
/// `heap_cert`, or reads and writes memory.  Lengths are small, negative,
/// or large enough to run out of a small cap.
fn gen_astm(r: &mut Rng, depth: u32) -> Stm {
    let len =
        |r: &mut Rng| Exp::Const([-1, 0, 1, 2, 3, 1000][r.below(6) as usize]);
    let alloc = |d: u32, k: Alloc, a: Vec<Arg>| {
        Stm::RtCall(Some(Dst::Ptr(d)), Rt::Alloc(k), args(a))
    };
    match if depth == 0 { r.below(5) } else { r.below(7) } {
        0 => {
            let a = vec![
                Arg::Int(gen_mexp(r, 1)),
                Arg::Int(gen_mexp(r, 1)),
                Arg::Ptr(gen_rec_or_nil(r, 1)),
            ];
            alloc(r.below(2) as u32, Alloc::Record, a)
        }
        1 => {
            let a = vec![Arg::Int(len(r)), Arg::Int(gen_mexp(r, 1))];
            alloc(2, Alloc::Array, a)
        }
        2 => {
            let a = vec![Arg::Int(len(r)), Arg::Ptr(gen_rec_or_nil(r, 1))];
            alloc(3, Alloc::ArrayPtr, a)
        }
        3 | 4 => gen_mstm(r, 0),
        _ => seq(gen_astm(r, depth - 1), gen_astm(r, depth - 1)),
    }
}

#[test]
fn random_allocations_match_the_ir() {
    let mut r = Rng(0xa11_0c8e_5eed_0001);
    let cert = heap_cert();
    let mut seen: HashMap<String, u32> = HashMap::new();
    for _ in 0..3000 {
        let m = MODES[r.below(4) as usize];
        let s = gen_astm(&mut r, 3);
        // the theorem is about well-typed programs
        assert!(check_stm(&s, &cert, 3, &cert.main), "{s:?}");
        let block = compile_block(&s, m).expect("compiles");
        for _ in 0..3 {
            let mut init = gen_heap_init(&mut r, m);
            if r.below(3) == 0 {
                init.room = r.below(300);
            }
            let (mut ir, mut ll) = (init.clone(), init.clone());
            let want = exec(&s, &mut ir, m);
            let got = run_llvm(&block.instrs, &mut ll, m);
            let what = match (&want, &got) {
                // only under a cap
                (_, Err(LlvmEnd::OutOfMemory)) => {
                    assert!(init.room < u64::MAX, "{m:?} {s:?}");
                    "OutOfMemory".to_string()
                }
                (Ok(()), _) => "Ok".to_string(),
                (Err(Stop::Fault(f)), _) => format!("{f:?}"),
                (Err(Stop::Exit(_)), _) => "Exit".to_string(),
            };
            *seen.entry(what.clone()).or_default() += 1;
            if what == "OutOfMemory" {
                continue;
            }
            assert!(same_stop(&want, &got), "{m:?} {s:?} {want:?} {got:?}");
            if want.is_ok() {
                for t in 0..block.base {
                    assert_eq!(read(&ir, t, m), read(&ll, t, m), "{s:?}");
                    assert_eq!(read_ptr(&ir, t), read_ptr(&ll, t), "{s:?}");
                }
                assert!(same_heap(&ir, &ll, m), "{m:?} {s:?}");
            }
        }
    }
    let want = ["Ok", "OutOfMemory", "NegativeSize", "Nil", "Bounds"];
    for k in want {
        assert!(seen.get(k).is_some_and(|&n| n > 20), "{k}: {seen:?}");
    }
}

#[test]
fn records_and_arrays_are_created() {
    use BinOp::*;
    let (c, x) = (Exp::Const, PExp::Temp);
    let alloc = |d: u32, k: Alloc, a: Vec<Arg>| {
        Stm::RtCall(Some(Dst::Ptr(d)), Rt::Alloc(k), args(a))
    };
    let ld = |a: Addr| Exp::Load(Box::new(a));
    let fld = |p: PExp, k: u32| Addr::Field(p, k);
    let elem = |p: PExp, i: Exp| Addr::Elem(p, i);
    let div0 = || bin(Div, c(1), c(0));
    let (i, p) = (Arg::Int, Arg::Ptr);
    let cases = [
        // x0 := {11, 21, x0}: the third field is the old x0 (block 0,
        // {10, 20, nil}), not the new record;  t0 := x0.f2.f1
        (
            seq(
                alloc(0, Alloc::Record, vec![i(c(11)), i(c(21)), p(x(0))]),
                Stm::Move(0, ld(fld(PExp::Load(Box::new(fld(x(0), 2))), 1))),
            ),
            Ok(20),
        ),
        // x1 := {1, 2, nil};  t0 := x1.f1
        (
            seq(
                alloc(1, Alloc::Record, vec![i(c(1)), i(c(2)), p(PExp::Nil)]),
                Stm::Move(0, ld(fld(x(1), 1))),
            ),
            Ok(2),
        ),
        // the fields first, left to right, then the record
        (
            alloc(1, Alloc::Record, vec![i(div0()), i(c(2)), p(PExp::Nil)]),
            Err(Stop::Fault(Fault::DivByZero)),
        ),
        // x2 := int_array(3, 7);  t0 := x2[2]
        (
            seq(
                alloc(2, Alloc::Array, vec![i(c(3)), i(c(7))]),
                Stm::Move(0, ld(elem(x(2), c(2)))),
            ),
            Ok(7),
        ),
        (
            seq(
                alloc(2, Alloc::Array, vec![i(c(3)), i(c(7))]),
                Stm::Move(0, ld(elem(x(2), c(3)))),
            ),
            Err(Stop::Fault(Fault::Bounds)),
        ),
        // the length and the value before the check of the length
        (
            alloc(2, Alloc::Array, vec![i(c(-1)), i(c(0))]),
            Err(Stop::Fault(Fault::NegativeSize)),
        ),
        (
            alloc(2, Alloc::Array, vec![i(c(-1)), i(div0())]),
            Err(Stop::Fault(Fault::DivByZero)),
        ),
        // x3 := rec_array(2, x0);  t0 := x3[1].f1
        (
            seq(
                alloc(3, Alloc::ArrayPtr, vec![i(c(2)), p(x(0))]),
                Stm::Move(
                    0,
                    ld(fld(PExp::Load(Box::new(elem(x(3), c(1)))), 1)),
                ),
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
            put_blocks(&mut st, vec![rec], m);
            st.ptrs.insert(0, block_addr(0));
            let mut ir = st.clone();
            let block = compile_block(&s, m).expect("compiles");
            let got = run_llvm(&block.instrs, &mut st, m);
            let want_ir = want.as_ref().map(|_| ()).map_err(|e| match e {
                Stop::Fault(f) => Stop::Fault(*f),
                Stop::Exit(c) => Stop::Exit(*c),
            });
            assert_eq!(exec(&s, &mut ir, m), want_ir, "{s:?}");
            assert!(same_stop(&want_ir, &got), "{m:?} {s:?} {got:?}");
            if let Ok(v) = want {
                assert_eq!(read(&st, 0, m), v, "{m:?} {s:?}");
                assert!(same_heap(&ir, &st, m), "{m:?} {s:?}");
                for t in 0..block.base {
                    assert_eq!(read_ptr(&ir, t), read_ptr(&st, t), "{s:?}");
                }
            }
        }
    }
}

#[test]
fn empty_records_are_distinct_and_take_a_word() {
    // type unit = {};  x0 := unit {}; x1 := unit {};
    // t0 := x0 = x1;  t1 := x0 = nil
    let cert = Cert {
        shapes: vec![Shape::Record(vec![])],
        funs: vec![],
        main: vec![Ty::Ref(0), Ty::Ref(0)],
    };
    let unit = |d: u32| {
        Stm::RtCall(Some(Dst::Ptr(d)), Rt::Alloc(Alloc::Record), Args::Nil)
    };
    let eq = |a: PExp, b: PExp| Exp::PtrEq(Box::new(a), Box::new(b));
    let (x, nil) = (PExp::Temp, PExp::Nil);
    let prog = [
        unit(0),
        unit(1),
        Stm::Move(0, eq(x(0), x(1))),
        Stm::Move(1, eq(x(0), nil)),
    ]
    .into_iter()
    .reduce(seq)
    .unwrap();
    assert!(check_stm(&prog, &cert, 0, &cert.main), "{prog:?}");
    for m in MODES {
        let block = compile_block(&prog, m).expect("compiles");
        let mut ir = State::default();
        assert_eq!(exec(&prog, &mut ir, m), Ok(()));
        // enough room for both: a word each
        let mut st = State::default();
        st.room = 2 * word_size(m) as u64;
        assert_eq!(run_llvm(&block.instrs, &mut st, m), Ok(()), "{m:?}");
        assert_eq!((read(&st, 0, m), read(&st, 1, m)), (0, 0), "{m:?}");
        assert_ne!(read_ptr(&st, 0), read_ptr(&st, 1));
        assert!(same_heap(&ir, &st, m), "{m:?}");
        // room for one only
        let mut st = State::default();
        st.room = 2 * word_size(m) as u64 - 1;
        let got = run_llvm(&block.instrs, &mut st, m);
        assert_eq!(got, Err(LlvmEnd::OutOfMemory), "{m:?}");
    }
}

// ----- calls of the runtime --------------------------------------------------

/// The types of the programs that call the runtime: pointer temporaries 0
/// to 3 are strings.
fn str_cert() -> Cert {
    Cert {
        shapes: vec![],
        funs: vec![],
        main: vec![Ty::Str; 4],
    }
}

fn args(xs: Vec<Arg>) -> Args {
    xs.into_iter()
        .rev()
        .fold(Args::Nil, |r, x| Args::Cons(x, Box::new(r)))
}

/// A string: a string temporary or a literal.
fn gen_str(r: &mut Rng) -> PExp {
    if r.below(2) == 0 {
        PExp::Temp(r.below(4) as u32)
    } else {
        PExp::Str(r.below(3) as u32)
    }
}

/// A small integer, near the ranges the runtime checks, one computed in a
/// scratch register, or a division by zero.
fn gen_small(r: &mut Rng) -> Exp {
    let c = Exp::Const;
    match r.below(7) {
        0 => Exp::Temp(r.below(4) as u32),
        1 => bin(BinOp::Div, c(1), c(0)),
        2 => c([65, 255, 256, -1][r.below(4) as usize]),
        3 => bin(BinOp::Add, Exp::Temp(r.below(4) as u32), c(1)),
        _ => c(r.below(4) as i64),
    }
}

/// A call of a `Sys` or `Lib` function; its result, if any, goes to a
/// temporary or is dropped.
fn gen_call(r: &mut Rng) -> Stm {
    let s = |r: &mut Rng| Arg::Ptr(gen_str(r));
    let i = |r: &mut Rng| Arg::Int(gen_small(r));
    let t = |r: &mut Rng| {
        let k = r.below(5) as u32;
        (k < 4).then_some(Dst::Int(k))
    };
    let x = |r: &mut Rng| {
        let k = r.below(5) as u32;
        (k < 4).then_some(Dst::Ptr(k))
    };
    let (d, f, a) = match r.below(23) {
        0..=3 => (None, Rt::Sys(Sys::Print), vec![s(r)]),
        4 => (None, Rt::Sys(Sys::Flush), vec![]),
        5 | 6 => (x(r), Rt::Sys(Sys::Getchar), vec![]),
        7 => (None, Rt::Sys(Sys::Exit), vec![i(r)]),
        8 | 9 => (t(r), Rt::Lib(Lib::Ord), vec![s(r)]),
        10 | 11 => (x(r), Rt::Lib(Lib::Chr), vec![i(r)]),
        12 => (t(r), Rt::Lib(Lib::Size), vec![s(r)]),
        13 | 14 => (x(r), Rt::Lib(Lib::Substring), vec![s(r), i(r), i(r)]),
        15 | 16 => (x(r), Rt::Lib(Lib::Concat), vec![s(r), s(r)]),
        17 => (t(r), Rt::Lib(Lib::Not), vec![i(r)]),
        18 | 19 => (t(r), Rt::Lib(Lib::StringEq), vec![s(r), s(r)]),
        _ => (t(r), Rt::Lib(Lib::StringCmp), vec![s(r), s(r)]),
    };
    Stm::RtCall(d, f, args(a))
}

/// Straight-line code with calls of the runtime.
fn gen_cstm(r: &mut Rng, depth: u32) -> Stm {
    match if depth == 0 { r.below(4) } else { r.below(6) } {
        0 | 1 => gen_call(r),
        2 => Stm::Move(r.below(4) as u32, gen_small(r)),
        3 => Stm::PMove(r.below(4) as u32, gen_str(r)),
        _ => seq(gen_cstm(r, depth - 1), gen_cstm(r, depth - 1)),
    }
}

/// A start state for calls: small integers, strings that are literals or
/// `nil`, a short input, and often a cap on the runtime's memory.
fn gen_str_init(r: &mut Rng, m: Mode) -> State {
    let mut st = State::default();
    put_literals(&mut st, m);
    for t in 0..4 {
        st.regs.insert(t, r.below(4) as i64);
        let p = [0, literal(0), literal(1), literal(2)][r.below(4) as usize];
        st.ptrs.insert(t, p);
    }
    st.input = (0..r.below(3))
        .map(|_| b"xy"[r.below(2) as usize])
        .collect();
    if r.below(2) == 0 {
        st.room = r.below(40);
    }
    st
}

/// The LLVM run ends as the IR's does.
fn same_stop(ir: &Result<(), Stop>, ll: &Result<(), LlvmEnd>) -> bool {
    match (ir, ll) {
        (Ok(()), Ok(())) => true,
        (Err(Stop::Fault(a)), Err(LlvmEnd::Fault(b))) => a == b,
        (Err(Stop::Exit(a)), Err(LlvmEnd::Exit(b))) => a == b,
        _ => false,
    }
}

#[test]
fn random_calls_match_the_ir() {
    let mut r = Rng(0xca1_1ed_5eed_0001);
    let cert = str_cert();
    let mut seen: HashMap<String, u32> = HashMap::new();
    for _ in 0..3000 {
        let m = MODES[r.below(4) as usize];
        let s = gen_cstm(&mut r, 3);
        // the theorem is about well-typed programs
        assert!(check_stm(&s, &cert, 3, &cert.main), "{s:?}");
        let block = compile_block(&s, m).expect("compiles");
        for _ in 0..3 {
            let init = gen_str_init(&mut r, m);
            let (mut ir, mut ll) = (init.clone(), init.clone());
            let want = exec(&s, &mut ir, m);
            let got = run_llvm(&block.instrs, &mut ll, m);
            let what = match (&want, &got) {
                // only under a cap, and with a prefix of the IR's events
                (_, Err(LlvmEnd::OutOfMemory)) => {
                    assert!(init.room < u64::MAX, "{m:?} {s:?}");
                    assert!(ir.events.starts_with(&ll.events), "{s:?}");
                    "OutOfMemory".to_string()
                }
                (Ok(()), _) => "Ok".to_string(),
                (Err(Stop::Fault(f)), _) => format!("{f:?}"),
                (Err(Stop::Exit(_)), _) => "Exit".to_string(),
            };
            *seen.entry(what.clone()).or_default() += 1;
            if what == "OutOfMemory" {
                continue;
            }
            // the same end, in the same world
            assert!(same_stop(&want, &got), "{m:?} {s:?} {want:?} {got:?}");
            assert_eq!(ir.events, ll.events, "{m:?} {s:?}");
            assert_eq!(ir.input, ll.input, "{m:?} {s:?}");
            if want.is_ok() {
                for t in 0..block.base {
                    assert_eq!(read(&ir, t, m), read(&ll, t, m), "{s:?}");
                    assert_eq!(read_ptr(&ir, t), read_ptr(&ll, t), "{s:?}");
                }
                assert!(same_heap(&ir, &ll, m), "{m:?} {s:?}");
            }
        }
    }
    let want = [
        "Ok",
        "Exit",
        "OutOfMemory",
        "ChrRange",
        "SubstringRange",
        "DivByZero",
    ];
    for k in want {
        assert!(seen.get(k).is_some_and(|&n| n > 20), "{k}: {seen:?}");
    }
}

#[test]
fn runtime_calls_in_order() {
    use BinOp::*;
    let (c, x, lit) = (Exp::Const, PExp::Temp, PExp::Str);
    let call = |d: Option<Dst>, f: Rt, a: Vec<Arg>| Stm::RtCall(d, f, args(a));
    let (s, i) = (Arg::Ptr, Arg::Int);
    let (pt, it) = (|k| Some(Dst::Ptr(k)), |k| Some(Dst::Int(k)));
    let print = |p: PExp| call(None, Rt::Sys(Sys::Print), vec![s(p)]);
    let out = |b: &[u8]| Event::Out(b.to_vec());
    let cases = [
        // print "ab"; x0 := "ab" ^ "abc"; print x0; t0 := size(x0)
        (
            [
                print(lit(0)),
                call(pt(0), Rt::Lib(Lib::Concat), vec![s(lit(0)), s(lit(1))]),
                print(x(0)),
                call(it(0), Rt::Lib(Lib::Size), vec![s(x(0))]),
            ]
            .into_iter()
            .reduce(seq)
            .unwrap(),
            Ok(5),
            vec![out(b"ab"), out(b"ababc")],
        ),
        // the output before a fault and before an exit stays
        (
            seq(
                print(lit(0)),
                call(pt(0), Rt::Lib(Lib::Chr), vec![i(c(256))]),
            ),
            Err(Stop::Fault(Fault::ChrRange)),
            vec![out(b"ab")],
        ),
        (
            [
                print(lit(1)),
                call(None, Rt::Sys(Sys::Exit), vec![i(c(3))]),
                print(lit(0)),
            ]
            .into_iter()
            .reduce(seq)
            .unwrap(),
            Err(Stop::Exit(3)),
            vec![out(b"abc")],
        ),
        // the arguments first, left to right, then the runtime's check
        (
            call(
                pt(0),
                Rt::Lib(Lib::Substring),
                vec![s(lit(1)), i(bin(Div, c(1), c(0))), i(c(9))],
            ),
            Err(Stop::Fault(Fault::DivByZero)),
            vec![],
        ),
        (
            call(
                pt(0),
                Rt::Lib(Lib::Substring),
                vec![s(lit(1)), i(c(1)), i(c(9))],
            ),
            Err(Stop::Fault(Fault::SubstringRange)),
            vec![],
        ),
        // input "q": x0 := getchar(); x1 := getchar();
        // t1 := string_cmp(x0, x1); t0 := ord(x1)
        (
            [
                call(pt(0), Rt::Sys(Sys::Getchar), vec![]),
                call(pt(1), Rt::Sys(Sys::Getchar), vec![]),
                call(it(1), Rt::Lib(Lib::StringCmp), vec![s(x(0)), s(x(1))]),
                call(it(0), Rt::Lib(Lib::Ord), vec![s(x(1))]),
            ]
            .into_iter()
            .reduce(seq)
            .unwrap(),
            Ok(-1),
            vec![Event::In(Some(b'q')), Event::In(None)],
        ),
        // x3 is nil, which the runtime reads as ""
        (
            call(it(0), Rt::Lib(Lib::StringEq), vec![s(x(3)), s(lit(2))]),
            Ok(1),
            vec![],
        ),
    ];
    let cert = str_cert();
    for (prog, want, events) in cases {
        assert!(check_stm(&prog, &cert, 3, &cert.main), "{prog:?}");
        for m in MODES {
            let block = compile_block(&prog, m).expect("compiles");
            let mut st = State::default();
            put_literals(&mut st, m);
            st.input = b"q".to_vec();
            let mut ir = st.clone();
            let got = run_llvm(&block.instrs, &mut st, m);
            let want_ir = want.as_ref().map(|_| ()).map_err(|e| match e {
                Stop::Fault(f) => Stop::Fault(*f),
                Stop::Exit(c) => Stop::Exit(*c),
            });
            assert_eq!(exec(&prog, &mut ir, m), want_ir, "{prog:?}");
            assert!(same_stop(&want_ir, &got), "{m:?} {prog:?} {got:?}");
            assert_eq!(st.events, events, "{m:?} {prog:?}");
            assert_eq!(ir.events, events, "{m:?} {prog:?}");
            if let Ok(v) = want {
                assert_eq!(read(&st, 0, m), v, "{m:?} {prog:?}");
                assert!(same_heap(&ir, &st, m), "{m:?} {prog:?}");
            }
        }
    }
}

#[test]
fn the_runtime_runs_out_of_memory_after_the_output() {
    // x0 := "ab" ^ ""; print x0; x1 := x0 ^ x0, with room for x0 only
    let (x, lit) = (PExp::Temp, PExp::Str);
    let concat = |d: u32, a: PExp, b: PExp| {
        let a = args(vec![Arg::Ptr(a), Arg::Ptr(b)]);
        Stm::RtCall(Some(Dst::Ptr(d)), Rt::Lib(Lib::Concat), a)
    };
    let print = Stm::RtCall(
        None,
        Rt::Sys(Sys::Print),
        args(vec![Arg::Ptr(PExp::Temp(0))]),
    );
    let prog =
        seq(concat(0, lit(0), lit(2)), seq(print, concat(1, x(0), x(0))));
    for m in MODES {
        let block = compile_block(&prog, m).expect("compiles");
        let mut st = State::default();
        put_literals(&mut st, m);
        let mut ir = st.clone();
        st.room = (word_size(m) + 2) as u64;
        let got = run_llvm(&block.instrs, &mut st, m);
        assert_eq!(got, Err(LlvmEnd::OutOfMemory), "{m:?}");
        assert_eq!(st.events, vec![Event::Out(b"ab".to_vec())], "{m:?}");
        // the IR goes on, with these events first
        assert_eq!(exec(&prog, &mut ir, m), Ok(()));
        assert!(ir.events.starts_with(&st.events));
    }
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

thread_local! {
    /// The calls the IR has returned from in this test, those made by a
    /// callee, and how deep in calls it is.
    static RETURNS: Cell<u64> = const { Cell::new(0) };
    static NESTED: Cell<u64> = const { Cell::new(0) };
    static DEPTH: Cell<u64> = const { Cell::new(0) };
}

/// The temporaries (the IR) or register slots (LLVM) of an activation.
type Frame = (HashMap<u32, i64>, HashMap<u32, u64>);

/// A call starts with no temporary set, and the caller's come back when it
/// returns; memory and the outside world are shared.
fn enter(st: &mut State) -> Frame {
    (std::mem::take(&mut st.regs), std::mem::take(&mut st.ptrs))
}

fn leave(st: &mut State, caller: Frame) {
    (st.regs, st.ptrs) = caller;
}

/// Assign a value to a temporary or a register of its sort.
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

fn arg_val(x: &Arg, st: &State, m: Mode) -> Result<V, Fault> {
    Ok(match x {
        Arg::Int(e) => V::I(eval(e, st, m)? as i64),
        Arg::Ptr(p) => V::P(peval(p, st, m)?),
    })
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
        Stm::While(c, b) => match eval(c, st, m) {
            Ok(0) => IrEnd::Done,
            Ok(_) if fuel == 0 => IrEnd::Timeout,
            Ok(_) => match run_ir(b, st, fuel - 1, fs, m) {
                IrEnd::Done => run_ir(s, st, fuel - 1, fs, m),
                IrEnd::Break(0) => IrEnd::Done,
                IrEnd::Break(n) => IrEnd::Break(n - 1),
                o => o,
            },
            Err(f) => IrEnd::Fault(f),
        },
        Stm::Break(n) => IrEnd::Break(*n),
        Stm::Call(d, k, a) => {
            // the arguments, left to right
            let mut vs = Vec::new();
            let mut rest = a;
            while let Args::Cons(x, r) = rest {
                match arg_val(x, st, m) {
                    Ok(v) => vs.push(v),
                    Err(f) => return IrEnd::Fault(f),
                }
                rest = r;
            }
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
            DEPTH.with(|n| n.set(n.get() + 1));
            let end = run_ir(&fun.body, st, fuel - 1, fs, m);
            DEPTH.with(|n| n.set(n.get() - 1));
            match end {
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
            RETURNS.with(|n| n.set(n.get() + 1));
            if DEPTH.with(|n| n.get()) > 0 {
                NESTED.with(|n| n.set(n.get() + 1));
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

/// How a run of a function's blocks ends.
#[derive(Debug, PartialEq)]
enum GraphEnd {
    Ret,
    Fault(Fault),
    Exit(i128),
    OutOfMemory,
    Undefined(&'static str),
    Timeout,
}

/// The value of a call's operand.
fn larg_val(a: &LArg, st: &State, m: Mode) -> V {
    match *a {
        LArg::Int(Opd::Reg(r)) => V::I(read(st, r, m) as i64),
        LArg::Int(Opd::Imm(c)) => V::I(wrap(c as i128, m) as i64),
        LArg::Ptr(POpd::Reg(r)) => V::P(read_ptr(st, r)),
        LArg::Ptr(POpd::Null) => V::P(0),
        LArg::Ptr(POpd::Str(k)) => V::P(literal(k)),
    }
}

/// The blocks from block 0, the functions of the program being `lfs`, with
/// at most `fuel` jumps and calls in all, callees' included (LLVM itself
/// has no such limit); a return leaves the rest in `fuel`.  `br i1` goes
/// to its first label when the loaded value is not `0`.  A call starts with
/// no slot set but the parameters, and the caller has its own back when
/// it returns.
fn run_fn(
    lfs: &[LFun],
    bs: &[BasicBlock],
    st: &mut State,
    fuel: &mut u64,
    m: Mode,
) -> GraphEnd {
    let mut l = 0;
    loop {
        let Some(b) = bs.get(l as usize) else {
            return GraphEnd::Undefined("no such block");
        };
        match run_llvm(&b.instrs, st, m) {
            Ok(()) => {}
            Err(LlvmEnd::Fault(f)) => return GraphEnd::Fault(f),
            Err(LlvmEnd::Exit(c)) => return GraphEnd::Exit(c),
            Err(LlvmEnd::OutOfMemory) => return GraphEnd::OutOfMemory,
            Err(LlvmEnd::Undefined(why)) => return GraphEnd::Undefined(why),
        }
        if matches!(b.term, Term::Ret) {
            return GraphEnd::Ret;
        }
        if *fuel == 0 {
            return GraphEnd::Timeout;
        }
        *fuel -= 1;
        l = match &b.term {
            Term::Ret => unreachable!("returned above"),
            Term::Br(t) => *t,
            Term::CondBr(c, t, e) => {
                let v = match *c {
                    Opd::Reg(r) => read(st, r, m),
                    Opd::Imm(i) => wrap(i as i128, m),
                };
                if v != 0 {
                    *t
                } else {
                    *e
                }
            }
            Term::Call(d, k, args, next) => {
                // the call must match the function's definition
                let Some(f) = lfs.get(*k as usize) else {
                    return GraphEnd::Undefined("no such function");
                };
                let sorts = |a: &LArg, p: &LDst| {
                    matches!(
                        (a, p),
                        (LArg::Int(_), LDst::Int(_))
                            | (LArg::Ptr(_), LDst::Ptr(_))
                    )
                };
                let fits = args.len() == f.params.len()
                    && args.iter().zip(&f.params).all(|(a, p)| sorts(a, p));
                if !fits {
                    return GraphEnd::Undefined("not as defined");
                }
                let vs: Vec<V> =
                    args.iter().map(|a| larg_val(a, st, m)).collect();
                let caller = enter(st);
                for (p, v) in f.params.iter().zip(vs) {
                    let p = match *p {
                        LDst::Int(r) => Dst::Int(r),
                        LDst::Ptr(r) => Dst::Ptr(r),
                    };
                    assign(&p, v, st);
                }
                match run_fn(lfs, &f.blocks, st, fuel, m) {
                    GraphEnd::Ret => {}
                    e => return e,
                }
                let v = larg_val(&f.result, st, m);
                leave(st, caller);
                match (d, v) {
                    (None, _) => {}
                    (Some(LDst::Int(r)), V::I(i)) => {
                        st.regs.insert(*r, i);
                    }
                    (Some(LDst::Ptr(r)), V::P(p)) => {
                        st.ptrs.insert(*r, p);
                    }
                    _ => {
                        return GraphEnd::Undefined(
                            "a result of the wrong sort",
                        )
                    }
                }
                *next
            }
        };
    }
}

/// `run_fn` with `fuel`.
fn run_graph(
    lfs: &[LFun],
    bs: &[BasicBlock],
    st: &mut State,
    fuel: u64,
    m: Mode,
) -> GraphEnd {
    let mut left = fuel;
    run_fn(lfs, bs, st, &mut left, m)
}

fn same_end(ir: &IrEnd, g: &GraphEnd) -> bool {
    match (ir, g) {
        (IrEnd::Done, GraphEnd::Ret) => true,
        (IrEnd::Fault(a), GraphEnd::Fault(b)) => a == b,
        (IrEnd::Exit(a), GraphEnd::Exit(b)) => a == b,
        _ => false,
    }
}

fn seq(a: Stm, b: Stm) -> Stm {
    Stm::Seq(Box::new(a), Box::new(b))
}

fn bin(op: BinOp, a: Exp, b: Exp) -> Exp {
    Exp::BinOp(op, Box::new(a), Box::new(b))
}

/// A call in a loop: output, a string that grows, its size, or input.
fn gen_flow_call(r: &mut Rng) -> Stm {
    let x = r.below(4) as u32;
    let s = |p: PExp| Arg::Ptr(p);
    let (d, f, a) = match r.below(4) {
        0 => (None, Rt::Sys(Sys::Print), vec![s(PExp::Temp(x))]),
        1 => {
            let a = vec![s(PExp::Temp(x)), s(PExp::Str(1))];
            (Some(Dst::Ptr(x)), Rt::Lib(Lib::Concat), a)
        }
        2 => {
            let t = Some(Dst::Int(r.below(4) as u32));
            (t, Rt::Lib(Lib::Size), vec![s(PExp::Temp(x))])
        }
        _ => (Some(Dst::Ptr(x)), Rt::Sys(Sys::Getchar), vec![]),
    };
    Stm::RtCall(d, f, args(a))
}

/// A structured statement inside `loops` loops.  Loops count down a
/// temporary of their own (4 and up), so most of them end; a `break`
/// leaves at most the loops around it.
fn gen_flow(r: &mut Rng, depth: u32, loops: u32) -> Stm {
    let pick = if depth == 0 { r.below(2) } else { r.below(7) };
    match pick {
        0 if r.below(5) == 0 => gen_flow_call(r),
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
        assert_eq!(run_graph(&[], &g.blocks, &mut st, 1000, m), GraphEnd::Ret);
        assert_eq!((read(&st, 0, m), read(&st, 1, m)), (want, 2));
    }
    // a `break` outside every loop has nowhere to go
    assert!(compile_body(&Stm::Break(0), MODES[0]).is_none());
}

#[test]
fn random_graphs_match_the_ir() {
    let mut r = Rng(0xc0f_f10e_5eed_0001);
    let (mut finished, mut faults, mut timeouts) = (0, 0, 0);
    let mut printing_timeouts = 0;
    for _ in 0..3000 {
        let m = MODES[r.below(4) as usize];
        let s = gen_flow(&mut r, 4, 0);
        let g = compile_body(&s, m).expect("compiles");
        for _ in 0..3 {
            let mut init = gen_init(&mut r, m);
            init.input = (0..r.below(4)).map(|_| r.below(256) as u8).collect();
            let agree = |a: &State, b: &State| {
                (0..g.base).all(|t| {
                    read(a, t, m) == read(b, t, m)
                        && read_ptr(a, t) == read_ptr(b, t)
                })
            };
            for fuel in [0, 1, 3, 10, 40] {
                let (mut ir, mut ll) = (init.clone(), init.clone());
                let want = run_ir(&s, &mut ir, fuel, &[], m);
                let got = run_graph(&[], &g.blocks, &mut ll, fuel, m);
                // never undefined; what the graph does with this fuel, the
                // IR does with it too; and when the IR runs out of fuel, so
                // does the graph
                assert!(!matches!(got, GraphEnd::Undefined(_)), "{m:?} {s:?}");
                if got != GraphEnd::Timeout {
                    let ok = same_end(&want, &got);
                    assert!(ok, "{m:?} {s:?} {want:?} {got:?}");
                    assert_eq!(ir.events, ll.events, "{m:?} {s:?}");
                    if got == GraphEnd::Ret {
                        assert!(agree(&ir, &ll), "{m:?} {s:?}");
                    }
                } else {
                    // out of fuel: nothing the IR does not print with it
                    let prefix = ir.events.starts_with(&ll.events);
                    assert!(prefix, "{m:?} {s:?} {:?}", ll.events);
                }
                if want == IrEnd::Timeout {
                    assert_eq!(got, GraphEnd::Timeout, "{m:?} {s:?}");
                    // with enough fuel the graph gets past what the IR
                    // printed before it ran out: more fuel until it does
                    let mut more = 16;
                    loop {
                        let mut far = init.clone();
                        let end = run_graph(&[], &g.blocks, &mut far, more, m);
                        if far.events.starts_with(&ir.events) {
                            break;
                        }
                        let short = end == GraphEnd::Timeout && more < 1 << 16;
                        assert!(short, "{m:?} {s:?} {:?}", ir.events);
                        more *= 4;
                    }
                    if !ir.events.is_empty() {
                        printing_timeouts += 1;
                    }
                }
            }
            // when the IR ends, the graph ends the same way with enough fuel
            let (mut ir, mut ll) = (init.clone(), init.clone());
            let want = run_ir(&s, &mut ir, 40, &[], m);
            if want != IrEnd::Timeout {
                finished += 1;
                faults += matches!(want, IrEnd::Fault(_)) as u32;
                let got = run_graph(&[], &g.blocks, &mut ll, 1 << 20, m);
                assert!(same_end(&want, &got), "{m:?} {s:?} {want:?} {got:?}");
                assert_eq!(ir.events, ll.events, "{m:?} {s:?}");
                if got == GraphEnd::Ret {
                    assert!(agree(&ir, &ll), "{m:?} {s:?}");
                }
            } else {
                timeouts += 1;
            }
        }
    }
    let counts = format!(
        "{finished} ended, {faults} faults, {timeouts} not, \
         {printing_timeouts} out of fuel after some events"
    );
    assert!(
        finished > 4000
            && faults > 500
            && timeouts > 200
            && printing_timeouts > 100,
        "{counts}"
    );
}

// ----- calls of Tiger functions ----------------------------------------------

/// `if c then a`.
fn when(c: Exp, a: Stm) -> Stm {
    Stm::If(c, Box::new(a), Box::new(Stm::Nop))
}

/// The graphs of the functions `fs` and of `main`.
fn compile_prog(
    fs: &Vec<Fun>,
    main: &Stm,
    m: Mode,
) -> (Vec<LFun>, Vec<BasicBlock>) {
    let lfs = compile_funs(fs, m).expect("the functions compile");
    let g = compile_body(main, m).expect("main compiles");
    (lfs, g.blocks)
}

/// `fact(n) = if 0 < n then n * fact(n - 1) else 1`, `even` and `odd` of
/// each other, `rep(n, s)`, `n` copies of `s`, and two with an empty body,
/// whose result needs registers past those of the body:
/// `next(n) = (n + 1) * n`, and `unset(n) = (t1 + 1) * t1` of a temporary
/// that is never set, so `0`.  The callee's `t1` is not the caller's.
fn calls() -> Vec<Fun> {
    use BinOp::*;
    let (t, c) = (Exp::Temp, Exp::Const);
    let call = |d: Dst, k: u32, xs: Vec<Arg>| Stm::Call(Some(d), k, args(xs));
    let fact = Fun {
        params: vec![Dst::Int(0)],
        body: Stm::If(
            bin(Lt, c(0), t(0)),
            Box::new(seq(
                call(Dst::Int(1), 0, vec![Arg::Int(bin(Sub, t(0), c(1)))]),
                Stm::Move(1, bin(Mul, t(0), t(1))),
            )),
            Box::new(Stm::Move(1, c(1))),
        ),
        result: Arg::Int(t(1)),
    };
    let parity = |other: u32, at_zero: i64| Fun {
        params: vec![Dst::Int(0)],
        body: Stm::If(
            bin(Eq, t(0), c(0)),
            Box::new(Stm::Move(1, c(at_zero))),
            Box::new(call(
                Dst::Int(1),
                other,
                vec![Arg::Int(bin(Sub, t(0), c(1)))],
            )),
        ),
        result: Arg::Int(t(1)),
    };
    let rep = Fun {
        params: vec![Dst::Int(0), Dst::Ptr(0)],
        body: Stm::If(
            bin(Lt, c(0), t(0)),
            Box::new(seq(
                call(
                    Dst::Ptr(1),
                    3,
                    vec![
                        Arg::Int(bin(Sub, t(0), c(1))),
                        Arg::Ptr(PExp::Temp(0)),
                    ],
                ),
                Stm::RtCall(
                    Some(Dst::Ptr(1)),
                    Rt::Lib(Lib::Concat),
                    args(vec![
                        Arg::Ptr(PExp::Temp(0)),
                        Arg::Ptr(PExp::Temp(1)),
                    ]),
                ),
            )),
            Box::new(Stm::PMove(1, PExp::Str(2))),
        ),
        result: Arg::Ptr(PExp::Temp(1)),
    };
    let next = Fun {
        params: vec![Dst::Int(0)],
        body: Stm::Nop,
        result: Arg::Int(bin(Mul, bin(Add, t(0), c(1)), t(0))),
    };
    let unset = Fun {
        params: vec![Dst::Int(0)],
        body: Stm::Nop,
        result: Arg::Int(bin(Mul, bin(Add, t(1), c(1)), t(1))),
    };
    vec![fact, parity(2, 1), parity(1, 0), rep, next, unset]
}

#[test]
fn calls_return_to_the_caller() {
    let (t, c) = (Exp::Temp, Exp::Const);
    let call = |d: Dst, k: u32, xs: Vec<Arg>| Stm::Call(Some(d), k, args(xs));
    let fs = calls();
    // t1 := 7; t0 := fact(5); t2 := even(7); t3 := odd(t1);
    // p0 := rep(3, "ab"); print(p0); t4 := next(5); t5 := unset(5)
    let main = [
        Stm::Move(1, c(7)),
        call(Dst::Int(0), 0, vec![Arg::Int(c(5))]),
        call(Dst::Int(2), 1, vec![Arg::Int(c(7))]),
        call(Dst::Int(3), 2, vec![Arg::Int(t(1))]),
        call(Dst::Ptr(0), 3, vec![Arg::Int(c(3)), Arg::Ptr(PExp::Str(0))]),
        Stm::RtCall(
            None,
            Rt::Sys(Sys::Print),
            args(vec![Arg::Ptr(PExp::Temp(0))]),
        ),
        call(Dst::Int(4), 4, vec![Arg::Int(c(5))]),
        call(Dst::Int(5), 5, vec![Arg::Int(c(5))]),
    ]
    .into_iter()
    .rev()
    .reduce(|b, a| seq(a, b))
    .unwrap();
    for m in MODES {
        let (lfs, bs) = compile_prog(&fs, &main, m);
        let mut init = State::default();
        put_literals(&mut init, m);
        let (mut ir, mut ll) = (init.clone(), init.clone());
        assert_eq!(run_ir(&main, &mut ir, 100, &fs, m), IrEnd::Done);
        assert_eq!(run_graph(&lfs, &bs, &mut ll, 1000, m), GraphEnd::Ret);
        for st in [&ir, &ll] {
            let got: Vec<i128> = (0..6).map(|t| read(st, t, m)).collect();
            assert_eq!(got, vec![120, 7, 0, 1, 30, 0], "{m:?}");
            assert_eq!(st.events, vec![Event::Out(b"ababab".to_vec())]);
        }
        assert_eq!(read_ptr(&ir, 0), read_ptr(&ll, 0), "{m:?}");
    }
}

#[test]
fn the_end_of_a_callee_is_the_end_of_the_caller() {
    use BinOp::*;
    let (t, c) = (Exp::Temp, Exp::Const);
    let print = |p: PExp| {
        Stm::RtCall(None, Rt::Sys(Sys::Print), args(vec![Arg::Ptr(p)]))
    };
    let fun = |body: Stm, result: Arg| Fun {
        params: vec![Dst::Int(0)],
        body,
        result,
    };
    let div0 = || bin(Div, t(0), c(0));
    let exit = |x: i64| {
        Stm::RtCall(None, Rt::Sys(Sys::Exit), args(vec![Arg::Int(c(x))]))
    };
    let recur = Stm::Call(None, 0, args(vec![Arg::Int(t(0))]));
    let cases = [
        // a fault in the body, or in the result
        (
            fun(Stm::Move(1, div0()), Arg::Int(t(1))),
            IrEnd::Fault(Fault::DivByZero),
        ),
        (
            fun(print(PExp::Str(0)), Arg::Int(div0())),
            IrEnd::Fault(Fault::DivByZero),
        ),
        // `exit`
        (fun(exit(3), Arg::Int(t(0))), IrEnd::Exit(3)),
        // no end: print, then call itself
        (
            fun(seq(print(PExp::Str(0)), recur), Arg::Int(t(0))),
            IrEnd::Timeout,
        ),
    ];
    let main = seq(
        Stm::Call(Some(Dst::Int(0)), 0, args(vec![Arg::Int(c(1))])),
        print(PExp::Str(1)),
    );
    let cases: Vec<(Vec<Fun>, IrEnd)> =
        cases.into_iter().map(|(f, e)| (vec![f], e)).collect();
    for m in MODES {
        let mut init = State::default();
        put_literals(&mut init, m);
        for (fs, want) in &cases {
            let (lfs, bs) = compile_prog(fs, &main, m);
            for fuel in [0, 1, 2, 5, 9] {
                let (mut ir, mut ll) = (init.clone(), init.clone());
                let got_ir = run_ir(&main, &mut ir, fuel, fs, m);
                let got = run_graph(&lfs, &bs, &mut ll, fuel, m);
                if fuel == 0 {
                    // out of fuel at the first call, on both sides
                    assert_eq!(got_ir, IrEnd::Timeout);
                    assert_eq!(got, GraphEnd::Timeout);
                }
                assert!(fuel == 0 || got_ir == *want, "{m:?} {got_ir:?}");
                if got == GraphEnd::Timeout {
                    // a prefix of the IR's events
                    assert!(ir.events.starts_with(&ll.events), "{m:?}");
                } else {
                    assert!(same_end(&got_ir, &got), "{m:?} {got:?}");
                    assert_eq!(ir.events, ll.events, "{m:?}");
                }
                if *want == IrEnd::Timeout {
                    // the IR prints once a call; the graph gets past that
                    // with more fuel
                    assert_eq!(got, GraphEnd::Timeout, "{m:?}");
                    let mut far = init.clone();
                    let end = run_graph(&lfs, &bs, &mut far, 3 * fuel + 3, m);
                    assert_eq!(end, GraphEnd::Timeout, "{m:?}");
                    assert!(far.events.starts_with(&ir.events), "{m:?}");
                }
            }
            // with enough fuel, the graph ends as the IR does
            if *want != IrEnd::Timeout {
                let (mut ir, mut ll) = (init.clone(), init.clone());
                assert_eq!(run_ir(&main, &mut ir, 9, fs, m), *want);
                let got = run_graph(&lfs, &bs, &mut ll, 100, m);
                assert!(same_end(want, &got), "{m:?} {got:?}");
                assert_eq!(ir.events, ll.events, "{m:?}");
            }
        }
        // a callee that has no room for its string: the program ends,
        // after the output before it, while the IR goes on
        let concat = Stm::RtCall(
            Some(Dst::Ptr(1)),
            Rt::Lib(Lib::Concat),
            args(vec![Arg::Ptr(PExp::Str(0)), Arg::Ptr(PExp::Str(1))]),
        );
        let fs = vec![fun(seq(print(PExp::Str(0)), concat), Arg::Int(t(0)))];
        let (lfs, bs) = compile_prog(&fs, &main, m);
        let (mut ir, mut ll) = (init.clone(), init.clone());
        ll.room = word_size(m) as u64 + 4;
        assert_eq!(run_graph(&lfs, &bs, &mut ll, 9, m), GraphEnd::OutOfMemory);
        assert_eq!(ll.events, vec![Event::Out(b"ab".to_vec())], "{m:?}");
        assert_eq!(run_ir(&main, &mut ir, 9, &fs, m), IrEnd::Done);
        assert!(ir.events.starts_with(&ll.events));
    }
}

/// An integer expression of temporaries 0 to 3, without `PtrEq` (which
/// strings do not have).
fn gen_iexp(r: &mut Rng, depth: u32) -> Exp {
    match if depth == 0 { r.below(2) } else { r.below(4) } {
        0 => Exp::Const(VALUES[r.below(9) as usize]),
        1 => Exp::Temp(r.below(4) as u32),
        // division by -1 and by 0, often
        2 => {
            let d = Exp::Const([-1, 0, 1][r.below(3) as usize]);
            bin(BinOp::Div, gen_iexp(r, depth - 1), d)
        }
        _ => {
            let op = OPS[r.below(8) as usize];
            bin(op, gen_iexp(r, depth - 1), gen_iexp(r, depth - 1))
        }
    }
}

/// A well-typed statement of a function of `nf`, or of the main
/// statement: as `gen_flow`, with calls.  Every function takes two
/// integers and a string (temporaries 0 and 1, pointer temporary 0); the
/// even ones return an integer, the odd ones a string.  Temporary 0
/// counts down: a call passes `t0 - 1` and is made only when `0 < t0`,
/// and nothing else assigns temporary 0, so every chain of calls ends.
fn gen_fflow(r: &mut Rng, depth: u32, loops: u32, nf: u32) -> Stm {
    use BinOp::*;
    let (t, c) = (Exp::Temp, Exp::Const);
    let pick = if depth == 0 { r.below(3) } else { r.below(9) };
    match pick {
        0 => {
            let k = r.below(nf as u64) as u32;
            let d = match (k % 2, r.below(3)) {
                (_, 0) => None,
                (0, _) => Some(Dst::Int(1 + r.below(3) as u32)),
                _ => Some(Dst::Ptr(r.below(4) as u32)),
            };
            let a = vec![
                Arg::Int(bin(Sub, t(0), c(1))),
                Arg::Int(gen_iexp(r, 1)),
                Arg::Ptr(gen_str(r)),
            ];
            when(bin(Lt, c(0), t(0)), Stm::Call(d, k, args(a)))
        }
        1 if r.below(3) == 0 => {
            // output, or a string that grows
            let x = r.below(4) as u32;
            let p = Arg::Ptr(PExp::Temp(x));
            if r.below(2) == 0 {
                Stm::RtCall(None, Rt::Sys(Sys::Print), args(vec![p]))
            } else {
                let a = args(vec![p, Arg::Ptr(PExp::Str(1))]);
                Stm::RtCall(Some(Dst::Ptr(x)), Rt::Lib(Lib::Concat), a)
            }
        }
        1 => Stm::PMove(r.below(4) as u32, gen_str(r)),
        2 => Stm::Move(1 + r.below(3) as u32, gen_iexp(r, 2)),
        3 if loops > 0 => {
            let n = r.below(loops as u64) as u32;
            when(gen_iexp(r, 1), Stm::Break(n))
        }
        3 | 4 => {
            let a = gen_fflow(r, depth - 1, loops, nf);
            seq(a, gen_fflow(r, depth - 1, loops, nf))
        }
        5 => Stm::If(
            gen_iexp(r, 2),
            Box::new(gen_fflow(r, depth - 1, loops, nf)),
            Box::new(gen_fflow(r, depth - 1, loops, nf)),
        ),
        6 | 7 => {
            let k = 4 + loops;
            let step = Stm::Move(k, bin(Sub, t(k), c(1)));
            let body = seq(gen_fflow(r, depth - 1, loops + 1, nf), step);
            let lp = Stm::While(bin(Lt, c(0), t(k)), Box::new(body));
            seq(Stm::Move(k, c(r.below(4) as i64)), lp)
        }
        // a loop that only a `break`, a fault or the fuel ends
        _ => {
            let body = gen_fflow(r, depth - 1, loops + 1, nf);
            Stm::While(c(1), Box::new(body))
        }
    }
}

/// A program of one to three functions, and its certificate: pointer
/// temporaries 0 to 3 are strings.
fn gen_fprog(r: &mut Rng) -> (Prog, Cert) {
    let nf = 1 + r.below(3) as u32;
    let funs = (0..nf)
        .map(|k| Fun {
            params: vec![Dst::Int(0), Dst::Int(1), Dst::Ptr(0)],
            body: gen_fflow(r, 3, 0, nf),
            result: if k % 2 == 0 {
                Arg::Int(gen_iexp(r, 2))
            } else {
                Arg::Ptr(gen_str(r))
            },
        })
        .collect();
    let tys = |k: u32| FunTys {
        params: vec![Ty::Int, Ty::Int, Ty::Str],
        ptrs: vec![Ty::Str; 4],
        result: if k % 2 == 0 { Ty::Int } else { Ty::Str },
    };
    let cert = Cert {
        shapes: vec![],
        funs: (0..nf).map(tys).collect(),
        main: vec![Ty::Str; 4],
    };
    let strs = LITS.iter().map(|s| s.to_vec()).collect();
    let main = gen_fflow(r, 4, 0, nf);
    (Prog { strs, funs, main }, cert)
}

#[test]
fn random_functions_match_the_ir() {
    let mut r = Rng(0xf00_ca11_5eed_0001);
    let (mut finished, mut faults, mut timeouts) = (0, 0, 0);
    let mut printing_timeouts = 0;
    for _ in 0..1500 {
        let m = MODES[r.below(4) as usize];
        let (p, cert) = gen_fprog(&mut r);
        assert!(check_shapes(&p, &cert), "{p:?}");
        let (fs, s) = (&p.funs, &p.main);
        let lfs = compile_funs(fs, m).expect("the functions compile");
        let g = compile_body(s, m).expect("main compiles");
        for _ in 0..3 {
            let mut init = gen_init(&mut r, m);
            // calls one to three deep
            init.regs.insert(0, 1 + r.below(3) as i64);
            let agree = |a: &State, b: &State| {
                (0..g.base).all(|t| {
                    read(a, t, m) == read(b, t, m)
                        && read_ptr(a, t) == read_ptr(b, t)
                })
            };
            for fuel in [0, 1, 3, 10] {
                let (mut ir, mut ll) = (init.clone(), init.clone());
                let want = run_ir(s, &mut ir, fuel, fs, m);
                let got = run_graph(&lfs, &g.blocks, &mut ll, fuel, m);
                // as in `random_graphs_match_the_ir`
                assert!(!matches!(got, GraphEnd::Undefined(_)), "{m:?} {p:?}");
                if got != GraphEnd::Timeout {
                    let ok = same_end(&want, &got);
                    assert!(ok, "{m:?} {p:?} {want:?} {got:?}");
                    assert_eq!(ir.events, ll.events, "{m:?} {p:?}");
                    if got == GraphEnd::Ret {
                        assert!(agree(&ir, &ll), "{m:?} {p:?}");
                    }
                } else {
                    let prefix = ir.events.starts_with(&ll.events);
                    assert!(prefix, "{m:?} {p:?} {:?}", ll.events);
                }
                if want == IrEnd::Timeout {
                    assert_eq!(got, GraphEnd::Timeout, "{m:?} {p:?}");
                    let mut more = 16;
                    loop {
                        let mut far = init.clone();
                        let end = run_graph(&lfs, &g.blocks, &mut far, more, m);
                        if far.events.starts_with(&ir.events) {
                            break;
                        }
                        let short = end == GraphEnd::Timeout && more < 1 << 16;
                        assert!(short, "{m:?} {p:?} {:?}", ir.events);
                        more *= 4;
                    }
                    if !ir.events.is_empty() {
                        printing_timeouts += 1;
                    }
                }
            }
            let (mut ir, mut ll) = (init.clone(), init.clone());
            let want = run_ir(s, &mut ir, 12, fs, m);
            if want != IrEnd::Timeout {
                finished += 1;
                faults += matches!(want, IrEnd::Fault(_)) as u32;
                let got = run_graph(&lfs, &g.blocks, &mut ll, 1 << 20, m);
                assert!(same_end(&want, &got), "{m:?} {p:?} {want:?} {got:?}");
                assert_eq!(ir.events, ll.events, "{m:?} {p:?}");
                if got == GraphEnd::Ret {
                    assert!(agree(&ir, &ll), "{m:?} {p:?}");
                }
            } else {
                timeouts += 1;
            }
        }
    }
    let (returns, nested) = (RETURNS.with(Cell::get), NESTED.with(Cell::get));
    let counts = format!(
        "{finished} ended, {faults} faults, {timeouts} not, \
         {printing_timeouts} out of fuel after some events; \
         {returns} returns, {nested} of them to a callee"
    );
    assert!(
        finished > 3000
            && faults > 600
            && timeouts > 600
            && printing_timeouts > 100
            && returns > 5000
            && nested > 1000,
        "{counts}"
    );
}

// ----- whole programs --------------------------------------------------------

/// The state a program with the string literals `strs` starts in, on
/// both sides: no temporary or slot set, the literals, and the input.
fn start(strs: &[Vec<u8>], input: &[u8], m: Mode) -> State {
    let mut st = State::default();
    for (k, s) in strs.iter().enumerate() {
        st.strs.insert(literal(k as u32), s.clone());
        st.bytes.insert(literal(k as u32), layout_str(s, m));
    }
    st.input = input.to_vec();
    st
}

/// The blocks of a compiled program, in all.
fn nblocks(lp: &LProg) -> usize {
    lp.main.blocks.len() + lp.funs.iter().map(|f| f.blocks.len()).sum::<usize>()
}

/// A compiled program's run: its main graph, under its functions' graphs.
fn run_lprog(lp: &LProg, st: &mut State, fuel: u64, m: Mode) -> GraphEnd {
    run_graph(&lp.funs, &lp.main.blocks, st, fuel, m)
}

/// Lists of passes for `compile`: none, each alone, and all of them.
fn pass_lists() -> Vec<Vec<Pass>> {
    let all = vec![
        Pass::Simplify,
        Pass::FoldBranches,
        Pass::Unroll { max_body: 100 },
    ];
    let mut lists = vec![vec![]];
    lists.extend(all.iter().map(|p| vec![*p]));
    lists.push(all);
    lists
}

/// The program of `calls_return_to_the_caller`, through the whole
/// compiler with each list of passes, from the start state.
#[test]
fn a_program_compiles_through_the_pipeline() {
    let c = Exp::Const;
    let call = |d: Dst, k: u32, xs: Vec<Arg>| Stm::Call(Some(d), k, args(xs));
    // t0 := fact(5); t2 := odd(7); p0 := rep(3, "ab"); print(p0)
    let main = || {
        [
            call(Dst::Int(0), 0, vec![Arg::Int(c(5))]),
            call(Dst::Int(2), 2, vec![Arg::Int(c(7))]),
            call(Dst::Ptr(0), 3, vec![Arg::Int(c(3)), Arg::Ptr(PExp::Str(0))]),
            Stm::RtCall(
                None,
                Rt::Sys(Sys::Print),
                args(vec![Arg::Ptr(PExp::Temp(0))]),
            ),
        ]
        .into_iter()
        .rev()
        .reduce(|b, a| seq(a, b))
        .unwrap()
    };
    let strs = || LITS.iter().map(|s| s.to_vec()).collect();
    for m in MODES {
        for passes in pass_lists() {
            let p = Prog {
                strs: strs(),
                funs: calls(),
                main: main(),
            };
            let lp = compile(&passes, p, m).expect("compiles");
            let mut st = start(&lp.strs, &[], m);
            let end = run_lprog(&lp, &mut st, 1000, m);
            assert_eq!(end, GraphEnd::Ret, "{m:?} {passes:?}");
            assert_eq!((read(&st, 0, m), read(&st, 2, m)), (120, 1));
            assert_eq!(st.events, vec![Event::Out(b"ababab".to_vec())]);
        }
    }
}

/// A random program as lowering would give it: `gen_fprog` with the main
/// statement first setting the depth of calls (temporary 0).
fn gen_source(r: &mut Rng) -> (Prog, Cert) {
    let (p, cert) = gen_fprog(r);
    let depth = Stm::Move(0, Exp::Const(1 + r.below(3) as i64));
    let main = seq(depth, p.main);
    (
        Prog {
            strs: p.strs,
            funs: p.funs,
            main,
        },
        cert,
    )
}

/// Up to three passes, in any order.
fn gen_passes(r: &mut Rng) -> Vec<Pass> {
    (0..r.below(4))
        .map(|_| match r.below(3) {
            0 => Pass::Simplify,
            1 => Pass::FoldBranches,
            _ => Pass::Unroll {
                max_body: 4 + r.below(40),
            },
        })
        .collect()
}

/// The source's run with the least fuel `f` (a power of two, up to 128)
/// for which `ok` holds of it, if any.
fn source_with(
    p: &Prog,
    init: &State,
    m: Mode,
    ok: impl Fn(&IrEnd, &State) -> bool,
) -> Option<(IrEnd, State)> {
    (0..8).map(|i| 1u64 << i).find_map(|f| {
        let mut st = init.clone();
        let end = run_ir(&p.main, &mut st, f, &p.funs, m);
        ok(&end, &st).then_some((end, st))
    })
}

/// Each claim of `theorem_compile_correct` on random programs, compiled
/// with random passes, against the unoptimised source: what the machine
/// does with some fuel, the source does with some fuel, and the other way
/// round.
#[test]
fn random_programs_match_the_source() {
    let mut r = Rng(0x50_0a_ce_5eed_0001);
    let (mut ended, mut timeouts, mut changed) = (0, 0, 0);
    for _ in 0..600 {
        let m = MODES[r.below(4) as usize];
        // the source, and copies of it for the compiler
        let seed = r.0;
        let (p, cert) = gen_source(&mut r);
        let (copy, _) = gen_source(&mut Rng(seed));
        let (plain, _) = gen_source(&mut Rng(seed));
        assert!(check_shapes(&p, &cert), "{p:?}");
        let passes = gen_passes(&mut r);
        let lp = compile(&passes, copy, m).expect("compiles");
        let lp0 = compile(&vec![], plain, m).expect("compiles");
        changed += (nblocks(&lp) != nblocks(&lp0)) as u32;
        let base = lp.main.base;
        let agree = |a: &State, b: &State| {
            (0..base).all(|t| {
                read(a, t, m) == read(b, t, m)
                    && read_ptr(a, t) == read_ptr(b, t)
            })
        };
        for _ in 0..2 {
            let input: Vec<u8> =
                (0..r.below(4)).map(|_| r.below(256) as u8).collect();
            // the source with its literals, the machine with the compiled
            // program's
            let init = start(&p.strs, &input, m);
            let linit = start(&lp.strs, &input, m);
            // what the machine does with some fuel, the source does with
            // some fuel
            for fuel in [0, 1, 3, 10, 40] {
                let mut ll = linit.clone();
                let got = run_lprog(&lp, &mut ll, fuel, m);
                assert!(!matches!(got, GraphEnd::Undefined(_)), "{m:?} {p:?}");
                let found = if got == GraphEnd::Timeout {
                    source_with(&p, &init, m, |_, ir| {
                        ir.events.starts_with(&ll.events)
                    })
                } else {
                    source_with(&p, &init, m, |end, _| *end != IrEnd::Timeout)
                };
                let (want, ir) = found.expect("the source gets as far");
                if got != GraphEnd::Timeout {
                    let ok = same_end(&want, &got);
                    assert!(ok, "{m:?} {passes:?} {p:?} {want:?} {got:?}");
                    assert_eq!(ir.events, ll.events, "{m:?} {p:?}");
                    if got == GraphEnd::Ret {
                        assert!(agree(&ir, &ll), "{m:?} {passes:?} {p:?}");
                    }
                }
            }
            // what the source does, the machine does with some fuel
            let mut ir = init.clone();
            let want = run_ir(&p.main, &mut ir, 12, &p.funs, m);
            let mut ll = linit.clone();
            if want != IrEnd::Timeout {
                ended += 1;
                let got = run_lprog(&lp, &mut ll, 1 << 20, m);
                assert!(same_end(&want, &got), "{m:?} {p:?} {want:?} {got:?}");
                assert_eq!(ir.events, ll.events, "{m:?} {p:?}");
                if got == GraphEnd::Ret {
                    assert!(agree(&ir, &ll), "{m:?} {passes:?} {p:?}");
                }
            } else {
                // out of fuel: with enough fuel the machine gets past the
                // source's events
                timeouts += 1;
                let mut more = 16;
                loop {
                    let mut far = linit.clone();
                    let end = run_lprog(&lp, &mut far, more, m);
                    if far.events.starts_with(&ir.events) {
                        break;
                    }
                    let short = end == GraphEnd::Timeout && more < 1 << 16;
                    assert!(short, "{m:?} {p:?} {:?}", ir.events);
                    more *= 4;
                }
            }
        }
    }
    let counts = format!(
        "{ended} ended, {timeouts} not; the passes changed {changed} of 600"
    );
    assert!(ended > 800 && timeouts > 150 && changed > 150, "{counts}");
}
