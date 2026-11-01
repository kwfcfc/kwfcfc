//! The Tree IR fragment the optimiser works on.
//!
//! This is Appel's Tree IR with two simplifications that make the
//! semantics tractable for verification:
//!
//! * control flow is structured (`If`/`While`/`Break`) instead of
//!   `JUMP`/`CJUMP` and labels, and relational operators are ordinary
//!   binary operators producing `0`/`1`;
//! * expressions are pure (no `ESEQ`, no `CALL`), as they are after
//!   canonicalisation: a call is a statement, `Call(d, f, args)`, like
//!   `MOVE(TEMP d, CALL(f, args))`.  `MEM` reads and `MOVE(MEM ..)` writes
//!   are modelled against a memory map.
//!
//! A program (`Prog`) is a table of functions and a main statement.
use vstd::prelude::*;

verus! {

/// A temporary (virtual register).
pub type Temp = u32;

/// A function: an index into the program's table.
pub type FunId = u32;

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

/// A function of the runtime library.  So far only those that take and
/// return integers; the string functions come with pointers.
#[derive(Clone, Copy, Debug)]
pub enum Rt {
    /// `flush()`: flush standard output.
    Flush,
    /// `exit(i)`: end the program with code `i`.
    Exit,
}

/// How many arguments a runtime function takes.
pub open spec fn rt_arity(f: Rt) -> nat {
    match f {
        Rt::Flush => 0,
        Rt::Exit => 1,
    }
}

pub fn rt_arity_of(f: Rt) -> (r: usize)
    ensures
        r == rt_arity(f),
{
    match f {
        Rt::Flush => 0,
        Rt::Exit => 1,
    }
}

/// The arguments of a call.  A list rather than a `Vec`, so that argument
/// lists with the same elements are equal, as for `Exp`.
#[derive(Debug)]
pub enum Args {
    Nil,
    Cons(Exp, Box<Args>),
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
    /// `Call(d, f, args)` evaluates `args` left to right, runs function
    /// `f` on them, and assigns its result to `d`, if given.
    Call(Option<Temp>, FunId, Args),
    /// `RtCall(d, f, args)`: a call of the runtime library.  Neither function
    /// so far returns a value, so `d` is `None` in a well-formed program.
    RtCall(Option<Temp>, Rt, Args),
}

/// A function.  It runs `body` with its parameters bound to the arguments
/// and no other temporaries, then evaluates `result`.
#[derive(Debug)]
pub struct Fun {
    pub params: Vec<Temp>,
    pub body: Stm,
    pub result: Exp,
}

/// A program: its functions, indexed by `FunId`, and its main statement.
#[derive(Debug)]
pub struct Prog {
    pub funs: Vec<Fun>,
    pub main: Stm,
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

pub open spec fn size_args(a: Args) -> nat
    decreases a,
{
    match a {
        Args::Nil => 0,
        Args::Cons(e, r) => size_e(e) + size_args(*r),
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
        Stm::Call(_, _, a) => 1 + size_args(a),
        Stm::RtCall(_, _, a) => 1 + size_args(a),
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
        Stm::Call(d, _, _) => d == Some(t),
        Stm::RtCall(d, _, _) => d == Some(t),
        Stm::Seq(a, b) => writes(*a, t) || writes(*b, t),
        Stm::If(_, a, b) => writes(*a, t) || writes(*b, t),
        Stm::While(_, b) => writes(*b, t),
        _ => false,
    }
}

pub open spec fn max(a: nat, b: nat) -> nat {
    if a >= b {
        a
    } else {
        b
    }
}

pub open spec fn args_len(a: Args) -> nat
    decreases a,
{
    match a {
        Args::Nil => 0,
        Args::Cons(_, r) => 1 + args_len(*r),
    }
}

/// How many enclosing loops the `break`s of `s` need: `Break(n)` needs
/// `n + 1`, and a `While` provides one.
pub open spec fn break_depth(s: Stm) -> nat
    decreases s,
{
    match s {
        Stm::Break(n) => n as nat + 1,
        Stm::Seq(a, b) => max(break_depth(*a), break_depth(*b)),
        Stm::If(_, a, b) => max(break_depth(*a), break_depth(*b)),
        Stm::While(_, b) => if break_depth(*b) > 0 {
            (break_depth(*b) - 1) as nat
        } else {
            0
        },
        _ => 0,
    }
}

/// Every call in `s` names a function of `fs` and passes one argument per
/// parameter.
pub open spec fn calls_ok(s: Stm, fs: Seq<Fun>) -> bool
    decreases s,
{
    match s {
        Stm::Call(_, k, a) => (k as int) < fs.len() && args_len(a) == fs[k as int].params@.len(),
        Stm::RtCall(d, f, a) => d is None && args_len(a) == rt_arity(f),
        Stm::Seq(a, b) => calls_ok(*a, fs) && calls_ok(*b, fs),
        Stm::If(_, a, b) => calls_ok(*a, fs) && calls_ok(*b, fs),
        Stm::While(_, b) => calls_ok(*b, fs),
        _ => true,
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

pub fn copy_args(a: &Args) -> (r: Args)
    ensures
        r == *a,
    decreases *a,
{
    match a {
        Args::Nil => Args::Nil,
        Args::Cons(e, rest) => Args::Cons(copy_exp(e), Box::new(copy_args(rest))),
    }
}

/// The argument list of a `Vec`, in order.
pub fn args_of(v: Vec<Exp>) -> Args {
    let mut v = v;
    let mut r = Args::Nil;
    while v.len() > 0
        decreases v.len(),
    {
        let e = v.pop().unwrap();
        r = Args::Cons(e, Box::new(r));
    }
    r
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
        Stm::Call(d, f, a) => Stm::Call(*d, *f, copy_args(a)),
        Stm::RtCall(d, f, a) => Stm::RtCall(*d, *f, copy_args(a)),
    }
}

pub fn writes_temp(s: &Stm, t: Temp) -> (r: bool)
    ensures
        r == writes(*s, t),
    decreases *s,
{
    match s {
        Stm::Move(d, _) => *d == t,
        Stm::Call(d, _, _) => *d == Some(t),
        Stm::RtCall(d, _, _) => *d == Some(t),
        Stm::Seq(a, b) => writes_temp(a, t) || writes_temp(b, t),
        Stm::If(_, a, b) => writes_temp(a, t) || writes_temp(b, t),
        Stm::While(_, b) => writes_temp(b, t),
        _ => false,
    }
}

proof fn lemma_break_depth_bound(s: Stm)
    ensures
        break_depth(s) <= u32::MAX as nat + 1,
    decreases s,
{
    match s {
        Stm::Seq(a, b) => {
            lemma_break_depth_bound(*a);
            lemma_break_depth_bound(*b);
        },
        Stm::If(_, a, b) => {
            lemma_break_depth_bound(*a);
            lemma_break_depth_bound(*b);
        },
        Stm::While(_, b) => lemma_break_depth_bound(*b),
        _ => {},
    }
}

pub fn break_depth_of(s: &Stm) -> (r: u64)
    ensures
        r == break_depth(*s),
    decreases *s,
{
    proof {
        lemma_break_depth_bound(*s);
    }
    match s {
        Stm::Break(n) => *n as u64 + 1,
        Stm::Seq(a, b) | Stm::If(_, a, b) => {
            let (x, y) = (break_depth_of(a), break_depth_of(b));
            if x >= y { x } else { y }
        },
        Stm::While(_, b) => {
            let x = break_depth_of(b);
            if x > 0 { x - 1 } else { 0 }
        },
        _ => 0,
    }
}

/// `a` has `n` arguments.
pub fn args_count_is(a: &Args, n: usize) -> (r: bool)
    ensures
        r == (args_len(*a) == n),
    decreases *a,
{
    match a {
        Args::Nil => n == 0,
        Args::Cons(_, rest) => n > 0 && args_count_is(rest, n - 1),
    }
}

pub fn check_calls(s: &Stm, fs: &Vec<Fun>) -> (r: bool)
    ensures
        r == calls_ok(*s, fs@),
    decreases *s,
{
    match s {
        Stm::Call(_, k, a) => (*k as usize) < fs.len() && args_count_is(a, fs[*k as usize].params.len()),
        Stm::RtCall(d, f, a) => d.is_none() && args_count_is(a, rt_arity_of(*f)),
        Stm::Seq(a, b) | Stm::If(_, a, b) => check_calls(a, fs) && check_calls(b, fs),
        Stm::While(_, b) => check_calls(b, fs),
        _ => true,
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

pub fn args_size(a: &Args) -> (r: u64)
    ensures
        r == sat(size_args(*a)),
    decreases *a,
{
    match a {
        Args::Nil => 0,
        Args::Cons(e, rest) => {
            let n = exp_size(e) + args_size(rest);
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
        Stm::Call(_, _, a) | Stm::RtCall(_, _, a) => {
            let n = args_size(a);
            if n < SIZE_SAT { n + 1 } else { SIZE_SAT }
        },
    }
}

} // verus!
