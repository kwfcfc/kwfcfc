//! A model of the subset of LLVM IR that code generation emits
//! (specification and data types).
//!
//! Every register stands for an `alloca` slot of type `iW`, as in clang's
//! `-O0` output; `mem2reg` turns the slots into SSA values.  An instruction
//! reads its operands from slots and writes its result to a slot, so the
//! emitter expands each instruction into loads, one LLVM instruction (or a
//! short fixed sequence, noted below), and a store.
//!
//! The semantics follows the LLVM Language Reference for the instructions
//! used, including where they are undefined: `sdiv` by zero or of `MIN` by
//! `-1` is immediate undefined behaviour.  Arithmetic carries no `nsw`, so
//! it wraps.
//!
//! A function is a control-flow graph of basic blocks (`BasicBlock`):
//! straight-line instructions, then a terminator (`br`, a conditional
//! `br`, or `ret`).  `run_cfg` runs it.  LLVM has no fuel; the model uses a
//! unit of fuel per jump, so that a run that never ends runs out of fuel
//! for every fuel, as in the IR.
//!
//! There are no pointers, loads or stores yet: code generation does not
//! handle memory so far.
use crate::sem::*;
use vstd::prelude::*;

verus! {

/// A slot (`alloca`) of type `iW`.  The IR's temporaries are the registers
/// below the program's scratch base; code generation allocates scratch
/// registers above it.
pub type Reg = u32;

#[derive(Clone, Copy, Debug)]
pub enum Opd {
    Reg(Reg),
    /// An `iW` constant: truncated to `W` bits.
    Imm(i64),
}

#[derive(Clone, Copy, Debug)]
pub enum Arith {
    Add,
    Sub,
    Mul,
}

#[derive(Clone, Copy, Debug)]
pub enum Pred {
    Slt,
    Sle,
    Eq,
    Ne,
}

#[derive(Clone, Copy, Debug)]
pub enum Instr {
    /// Copy (a load and a store).
    Mov(Reg, Opd),
    /// `add`/`sub`/`mul` without `nsw`/`nuw`: wraps.
    Bin(Arith, Reg, Opd, Opd),
    /// `llvm.{sadd,ssub,smul}.with.overflow.iW`: the first register gets the
    /// wrapped result, the second `1` on signed overflow and `0` otherwise
    /// (`extractvalue` + `zext`).
    BinOvf(Arith, Reg, Reg, Opd, Opd),
    /// `sdiv`: undefined if the divisor is `0`, or for `MIN / -1`.
    SDiv(Reg, Opd, Opd),
    /// `icmp` + `zext`: `1` or `0`.
    Cmp(Pred, Reg, Opd, Opd),
    /// `icmp ne 0` + `select`.
    Select(Reg, Opd, Opd, Opd),
    /// `icmp ne 0` + `br` to a block that calls the runtime's
    /// `noreturn` error handler with this fault, or on to the rest of the
    /// block.
    Guard(Opd, Fault),
}

/// Result of running instructions.
pub enum LRes {
    Ok(Env),
    Fault(Fault),
    /// Undefined behaviour: code generation must never get here.
    UB,
}

pub open spec fn opd_val(o: Opd, st: Env, w: Width) -> int {
    match o {
        Opd::Reg(r) => read_temp(st, r, w),
        Opd::Imm(c) => wrap(c as int, w),
    }
}

pub open spec fn arith(op: Arith, a: int, b: int) -> int {
    match op {
        Arith::Add => a + b,
        Arith::Sub => a - b,
        Arith::Mul => a * b,
    }
}

pub open spec fn pred(p: Pred, a: int, b: int) -> bool {
    match p {
        Pred::Slt => a < b,
        Pred::Sle => a <= b,
        Pred::Eq => a == b,
        Pred::Ne => a != b,
    }
}

pub open spec fn step(i: Instr, st: Env, w: Width) -> LRes {
    match i {
        Instr::Mov(d, a) => LRes::Ok(set_temp(st, d, opd_val(a, st, w))),
        Instr::Bin(op, d, a, b) => {
            let r = arith(op, opd_val(a, st, w), opd_val(b, st, w));
            LRes::Ok(set_temp(st, d, wrap(r, w)))
        },
        Instr::BinOvf(op, d, ov, a, b) => {
            let r = arith(op, opd_val(a, st, w), opd_val(b, st, w));
            LRes::Ok(set_temp(set_temp(st, d, wrap(r, w)), ov, bool_val(!in_range(r, w))))
        },
        Instr::SDiv(d, a, b) => {
            let (x, y) = (opd_val(a, st, w), opd_val(b, st, w));
            if y == 0 || (x == min_int(w) && y == -1) {
                LRes::UB
            } else {
                LRes::Ok(set_temp(st, d, trunc_div(x, y)))
            }
        },
        Instr::Cmp(p, d, a, b) => LRes::Ok(
            set_temp(st, d, bool_val(pred(p, opd_val(a, st, w), opd_val(b, st, w)))),
        ),
        Instr::Select(d, c, a, b) => LRes::Ok(
            set_temp(
                st,
                d,
                if opd_val(c, st, w) != 0 {
                    opd_val(a, st, w)
                } else {
                    opd_val(b, st, w)
                },
            ),
        ),
        Instr::Guard(c, f) => if opd_val(c, st, w) != 0 {
            LRes::Fault(f)
        } else {
            LRes::Ok(st)
        },
    }
}

/// Run a straight-line sequence of instructions.
pub open spec fn run(is: Seq<Instr>, st: Env, w: Width) -> LRes
    decreases is.len(),
{
    if is.len() == 0 {
        LRes::Ok(st)
    } else {
        match step(is[0], st, w) {
            LRes::Ok(st1) => run(is.drop_first(), st1, w),
            r => r,
        }
    }
}

pub proof fn lemma_run_append(a: Seq<Instr>, b: Seq<Instr>, st: Env, w: Width)
    ensures
        run(a + b, st, w) == match run(a, st, w) {
            LRes::Ok(st1) => run(b, st1, w),
            r => r,
        },
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b).drop_first() =~= a.drop_first() + b);
        match step(a[0], st, w) {
            LRes::Ok(st1) => lemma_run_append(a.drop_first(), b, st1, w),
            _ => {},
        }
    }
}

pub proof fn lemma_run_one(i: Instr, st: Env, w: Width)
    ensures
        run(seq![i], st, w) == step(i, st, w),
{
    reveal_with_fuel(run, 2);
    assert(seq![i].drop_first() =~= Seq::<Instr>::empty());
}

/// The instructions of `is` from position `k` on.
pub open spec fn from(is: Seq<Instr>, k: int) -> Seq<Instr> {
    is.subrange(k, is.len() as int)
}

/// Running `is` from position `k` is running instruction `k`, then the
/// rest.
pub proof fn lemma_run_from(is: Seq<Instr>, k: int, st: Env, w: Width)
    requires
        0 <= k < is.len(),
    ensures
        run(from(is, k), st, w) == match step(is[k], st, w) {
            LRes::Ok(st1) => run(from(is, k + 1), st1, w),
            r => r,
        },
{
    assert(from(is, k)[0] == is[k]);
    assert(from(is, k).drop_first() =~= from(is, k + 1));
}

/// All of `is` is `is` from position `0`, and nothing is left at the end.
pub proof fn lemma_from_ends(is: Seq<Instr>, st: Env, w: Width)
    ensures
        from(is, 0) == is,
        run(from(is, is.len() as int), st, w) == LRes::Ok(st),
{
    assert(from(is, 0) =~= is);
    assert(from(is, is.len() as int) =~= Seq::<Instr>::empty());
}

// ===== control-flow graphs ==============================================

/// A basic block: its index in the function's blocks.
pub type Label = u32;

/// How a basic block ends.
#[derive(Clone, Copy, Debug)]
pub enum Term {
    /// `br label %l`.
    Br(Label),
    /// `icmp ne 0` + `br i1`: to the first block if the operand is
    /// non-zero, to the second otherwise.
    CondBr(Opd, Label, Label),
    /// `ret`: the end of the function.
    Ret,
}

/// Straight-line instructions, then a terminator.  (A `Guard` is in the
/// middle of a block here; the emitter splits the block there.)
#[derive(Debug)]
pub struct BasicBlock {
    pub instrs: Vec<Instr>,
    pub term: Term,
}

/// How a run of a control-flow graph ends.
pub enum CRes {
    Ret(Env),
    Fault(Fault),
    /// Undefined behaviour: code generation must never get here.
    UB,
    /// Out of fuel.
    Timeout,
}

/// The block a terminator jumps to.
pub open spec fn target(t: Term, st: Env, w: Width) -> Label {
    match t {
        Term::Br(l) => l,
        Term::CondBr(c, l1, l2) => if opd_val(c, st, w) != 0 {
            l1
        } else {
            l2
        },
        Term::Ret => 0,
    }
}

/// Run the blocks `bs` from block `l`.  Every jump uses one unit of fuel.
/// A jump to a block that does not exist is undefined.
pub open spec fn run_cfg(
    bs: Seq<BasicBlock>,
    l: Label,
    st: Env,
    fuel: nat,
    w: Width,
) -> CRes
    decreases fuel,
{
    if l as int >= bs.len() {
        CRes::UB
    } else {
        let b = bs[l as int];
        match run(b.instrs@, st, w) {
            LRes::Ok(st1) => match b.term {
                Term::Ret => CRes::Ret(st1),
                _ => if fuel == 0 {
                    CRes::Timeout
                } else {
                    let l2 = target(b.term, st1, w);
                    run_cfg(bs, l2, st1, (fuel - 1) as nat, w)
                },
            },
            LRes::Fault(f) => CRes::Fault(f),
            LRes::UB => CRes::UB,
        }
    }
}

/// More fuel changes nothing once a run has ended.
pub proof fn lemma_run_cfg_mono(
    bs: Seq<BasicBlock>,
    l: Label,
    st: Env,
    f1: nat,
    f2: nat,
    w: Width,
)
    requires
        f1 <= f2,
        !(run_cfg(bs, l, st, f1, w) is Timeout),
    ensures
        run_cfg(bs, l, st, f2, w) == run_cfg(bs, l, st, f1, w),
    decreases f1,
{
    if (l as int) < bs.len() {
        let b = bs[l as int];
        if let LRes::Ok(st1) = run(b.instrs@, st, w) {
            if !(b.term is Ret) && f1 > 0 {
                let l2 = target(b.term, st1, w);
                let (g1, g2) = ((f1 - 1) as nat, (f2 - 1) as nat);
                lemma_run_cfg_mono(bs, l2, st1, g1, g2, w);
            }
        }
    }
}

} // verus!
