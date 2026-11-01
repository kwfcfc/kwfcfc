//! The Tree IR fragment the optimiser works on.
//!
//! This is Appel's Tree IR with two simplifications that make the
//! semantics tractable for verification:
//!
//! * control flow is structured (`If`/`While`/`Break`) instead of
//!   `JUMP`/`CJUMP` and labels, and relational operators are ordinary
//!   binary operators producing `0`/`1`;
//! * expressions are pure (no `ESEQ`, no `CALL`), as they are after
//!   canonicalisation; `MEM` reads and `MOVE(MEM ..)` writes are modelled
//!   against a memory map.
use vstd::prelude::*;

verus! {

/// A temporary (virtual register).
pub type Temp = u32;

#[derive(Clone, Copy, Debug)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    /// Signed division, truncating towards zero.
    Div,
    Lt,
    Le,
    Eq,
    Ne,
}

#[derive(Debug)]
pub enum Exp {
    Const(i64),
    Temp(Temp),
    /// Load from memory.
    Mem(Box<Exp>),
    BinOp(BinOp, Box<Exp>, Box<Exp>),
}

#[derive(Debug)]
pub enum Stm {
    Nop,
    Move(Temp, Exp),
    /// `MOVE(MEM(addr), value)`.
    Store(Exp, Exp),
    Seq(Box<Stm>, Box<Stm>),
    /// Runs the first branch when the condition is non-zero.
    If(Exp, Box<Stm>, Box<Stm>),
    /// Runs the body while the condition is non-zero.
    While(Exp, Box<Stm>),
    /// `Break(n)` leaves the `n + 1` innermost enclosing `While`s.  Tiger's
    /// `break` is `Break(0)`, unless lowering has put IR loops of its own
    /// between the `break` and its Tiger loop: a `break` in a `while`
    /// condition belongs to the enclosing loop, but the statements of the
    /// condition run inside the `while`'s IR loop, so it becomes `Break(1)`.
    /// The type checker rejects a `break` outside a loop.
    Break(u32),
}

// ----- size: the code-size measure the growth theorems are stated in ------

/// Number of IR nodes in an expression.
pub open spec fn size_e(e: Exp) -> nat
    decreases e,
{
    match e {
        Exp::Const(_) => 1,
        Exp::Temp(_) => 1,
        Exp::Mem(a) => 1 + size_e(*a),
        Exp::BinOp(_, a, b) => 1 + size_e(*a) + size_e(*b),
    }
}

/// Number of IR nodes in a statement.  `Nop` and `Seq` are glue and emit no
/// code, so they count zero.
pub open spec fn size(s: Stm) -> nat
    decreases s,
{
    match s {
        Stm::Nop => 0,
        Stm::Move(_, e) => 1 + size_e(e),
        Stm::Store(a, v) => 1 + size_e(a) + size_e(v),
        Stm::Seq(a, b) => size(*a) + size(*b),
        Stm::If(c, a, b) => 1 + size_e(c) + size(*a) + size(*b),
        Stm::While(c, b) => 1 + size_e(c) + size(*b),
        Stm::Break(_) => 1,
    }
}

/// Number of loops in a statement.
pub open spec fn loops(s: Stm) -> nat
    decreases s,
{
    match s {
        Stm::Seq(a, b) => loops(*a) + loops(*b),
        Stm::If(_, a, b) => loops(*a) + loops(*b),
        Stm::While(_, b) => 1 + loops(*b),
        _ => 0,
    }
}

pub open spec fn loop_free(s: Stm) -> bool {
    loops(s) == 0
}

/// `s` contains an assignment to temporary `t`.
pub open spec fn writes(s: Stm, t: Temp) -> bool
    decreases s,
{
    match s {
        Stm::Move(d, _) => d == t,
        Stm::Seq(a, b) => writes(*a, t) || writes(*b, t),
        Stm::If(_, a, b) => writes(*a, t) || writes(*b, t),
        Stm::While(_, b) => writes(*b, t),
        _ => false,
    }
}

pub open spec fn mk_bin(op: BinOp, a: Exp, b: Exp) -> Exp {
    Exp::BinOp(op, Box::new(a), Box::new(b))
}

// ----- executable helpers ------------------------------------------------

pub fn binop_eq(a: BinOp, b: BinOp) -> (r: bool)
    ensures
        r == (a == b),
{
    match (a, b) {
        (BinOp::Add, BinOp::Add) => true,
        (BinOp::Sub, BinOp::Sub) => true,
        (BinOp::Mul, BinOp::Mul) => true,
        (BinOp::Div, BinOp::Div) => true,
        (BinOp::Lt, BinOp::Lt) => true,
        (BinOp::Le, BinOp::Le) => true,
        (BinOp::Eq, BinOp::Eq) => true,
        (BinOp::Ne, BinOp::Ne) => true,
        _ => false,
    }
}

/// Structural equality.
pub fn exp_eq(a: &Exp, b: &Exp) -> (r: bool)
    ensures
        r == (*a == *b),
    decreases *a,
{
    match (a, b) {
        (Exp::Const(x), Exp::Const(y)) => *x == *y,
        (Exp::Temp(x), Exp::Temp(y)) => *x == *y,
        (Exp::Mem(x), Exp::Mem(y)) => exp_eq(x, y),
        (Exp::BinOp(o1, x1, y1), Exp::BinOp(o2, x2, y2)) => {
            binop_eq(*o1, *o2) && exp_eq(x1, x2) && exp_eq(y1, y2)
        },
        _ => false,
    }
}

pub fn copy_exp(e: &Exp) -> (r: Exp)
    ensures
        r == *e,
    decreases *e,
{
    match e {
        Exp::Const(c) => Exp::Const(*c),
        Exp::Temp(t) => Exp::Temp(*t),
        Exp::Mem(a) => Exp::Mem(Box::new(copy_exp(a))),
        Exp::BinOp(op, a, b) => Exp::BinOp(*op, Box::new(copy_exp(a)), Box::new(copy_exp(b))),
    }
}

pub fn copy_stm(s: &Stm) -> (r: Stm)
    ensures
        r == *s,
    decreases *s,
{
    match s {
        Stm::Nop => Stm::Nop,
        Stm::Move(t, e) => Stm::Move(*t, copy_exp(e)),
        Stm::Store(a, v) => Stm::Store(copy_exp(a), copy_exp(v)),
        Stm::Seq(a, b) => Stm::Seq(Box::new(copy_stm(a)), Box::new(copy_stm(b))),
        Stm::If(c, a, b) => Stm::If(copy_exp(c), Box::new(copy_stm(a)), Box::new(copy_stm(b))),
        Stm::While(c, b) => Stm::While(copy_exp(c), Box::new(copy_stm(b))),
        Stm::Break(n) => Stm::Break(*n),
    }
}

pub fn writes_temp(s: &Stm, t: Temp) -> (r: bool)
    ensures
        r == writes(*s, t),
    decreases *s,
{
    match s {
        Stm::Move(d, _) => *d == t,
        Stm::Seq(a, b) => writes_temp(a, t) || writes_temp(b, t),
        Stm::If(_, a, b) => writes_temp(a, t) || writes_temp(b, t),
        Stm::While(_, b) => writes_temp(b, t),
        _ => false,
    }
}

pub fn is_loop_free(s: &Stm) -> (r: bool)
    ensures
        r == loop_free(*s),
    decreases *s,
{
    match s {
        Stm::Seq(a, b) => is_loop_free(a) && is_loop_free(b),
        Stm::If(_, a, b) => is_loop_free(a) && is_loop_free(b),
        Stm::While(_, _) => false,
        _ => true,
    }
}

/// Saturation point for executable size computations.
pub const SIZE_SAT: u64 = 0x4000_0000_0000_0000;

pub open spec fn sat(n: nat) -> nat {
    if n < SIZE_SAT {
        n
    } else {
        SIZE_SAT as nat
    }
}

pub fn exp_size(e: &Exp) -> (r: u64)
    ensures
        r == sat(size_e(*e)),
    decreases *e,
{
    match e {
        Exp::Const(_) => 1,
        Exp::Temp(_) => 1,
        Exp::Mem(a) => {
            let n = exp_size(a);
            if n < SIZE_SAT { n + 1 } else { SIZE_SAT }
        },
        Exp::BinOp(_, a, b) => {
            let n = exp_size(a) + exp_size(b) + 1;
            if n < SIZE_SAT { n } else { SIZE_SAT }
        },
    }
}

pub fn stm_size(s: &Stm) -> (r: u64)
    ensures
        r == sat(size(*s)),
    decreases *s,
{
    match s {
        Stm::Nop => 0,
        Stm::Move(_, e) => {
            let n = exp_size(e);
            if n < SIZE_SAT { n + 1 } else { SIZE_SAT }
        },
        Stm::Store(a, v) => {
            let n = exp_size(a) + exp_size(v) + 1;
            if n < SIZE_SAT { n } else { SIZE_SAT }
        },
        Stm::Seq(a, b) => {
            let n = stm_size(a) + stm_size(b);
            if n < SIZE_SAT { n } else { SIZE_SAT }
        },
        Stm::If(c, a, b) => {
            let n = exp_size(c) + stm_size(a) + stm_size(b) + 1;
            if n < SIZE_SAT { n } else { SIZE_SAT }
        },
        Stm::While(c, b) => {
            let n = exp_size(c) + stm_size(b) + 1;
            if n < SIZE_SAT { n } else { SIZE_SAT }
        },
        Stm::Break(_) => 1,
    }
}

} // verus!
