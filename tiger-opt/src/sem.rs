//! Reference semantics of the IR (specification only).
//!
//! The IR has no undefined behaviour.  Integers are `W`-bit two's
//! complement for a target width `W` (64, or 32 on MIPS32), and literals are
//! truncated to `W` bits.  Signed overflow either wraps or is a runtime
//! error (`Overflow`), and division by zero is always a runtime error.
//!
//! Expressions evaluate left to right to a value or a fault.  Statements run
//! under a fuel bound that is consumed by loop iterations, so an execution
//! ends in `Done`, `Fault`, or `Timeout` (out of fuel; a diverging program
//! times out for every fuel), or in `Break(n, ·)` when a `break` leaves the
//! statement with `n` more loops to leave: each enclosing `While` ends with
//! `Done` on `Break(0, ·)` and passes `Break(n + 1, ·)` on as `Break(n, ·)`.
use crate::ir::*;
use vstd::prelude::*;

verus! {

/// Target integer width.
#[derive(Clone, Copy, Debug)]
pub enum Width {
    W32,
    W64,
}

/// What signed overflow (including `MIN / -1`) does.
#[derive(Clone, Copy, Debug)]
pub enum Overflow {
    /// Two's-complement wrap-around.
    Wrap,
    /// A runtime error, like `-fsanitize=signed-integer-overflow` with
    /// `-fno-sanitize-recover`.
    Trap,
}

/// Arithmetic semantics: target width and overflow behaviour.
#[derive(Clone, Copy, Debug)]
pub struct Mode {
    pub width: Width,
    pub overflow: Overflow,
}

/// Runtime errors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    DivByZero,
    Overflow,
}

/// Result of evaluating an expression.
pub enum Ev {
    Val(int),
    Err(Fault),
}

/// Machine state: temporaries and memory.  Absent entries read as `0`.
/// Values are stored as `i64` and truncated to the target width when read.
pub struct Env {
    pub temps: Map<Temp, i64>,
    pub mem: Map<i64, i64>,
}

pub enum Outcome {
    Done(Env),
    /// A `break` left the statement in this state, and still has to leave
    /// this many enclosing loops after the innermost one.
    Break(nat, Env),
    Fault(Fault),
    Timeout,
}

pub open spec fn bits(w: Width) -> nat {
    match w {
        Width::W32 => 32,
        Width::W64 => 64,
    }
}

pub open spec fn modulus(w: Width) -> int {
    match w {
        Width::W32 => 0x1_0000_0000,
        Width::W64 => 0x1_0000_0000_0000_0000,
    }
}

pub open spec fn min_int(w: Width) -> int {
    -(modulus(w) / 2)
}

pub open spec fn max_int(w: Width) -> int {
    modulus(w) / 2 - 1
}

pub open spec fn in_range(v: int, w: Width) -> bool {
    min_int(w) <= v <= max_int(w)
}

/// Two's-complement wrap-around of a mathematical integer into `W` bits.
pub open spec fn wrap(v: int, w: Width) -> int {
    (v - min_int(w)) % modulus(w) + min_int(w)
}

pub open spec fn abs(v: int) -> int {
    if v < 0 {
        -v
    } else {
        v
    }
}

/// Division truncating towards zero (Rust/C semantics).
pub open spec fn trunc_div(a: int, b: int) -> int {
    let q = abs(a) / abs(b);
    if (a < 0) == (b < 0) {
        q
    } else {
        -q
    }
}

/// Turn the mathematical result of an arithmetic operation into a value.
pub open spec fn finish(v: int, mode: Mode) -> Ev {
    if in_range(v, mode.width) {
        Ev::Val(v)
    } else {
        match mode.overflow {
            Overflow::Wrap => Ev::Val(wrap(v, mode.width)),
            Overflow::Trap => Ev::Err(Fault::Overflow),
        }
    }
}

pub open spec fn bool_val(b: bool) -> int {
    if b {
        1
    } else {
        0
    }
}

pub open spec fn eval_binop(op: BinOp, a: int, b: int, mode: Mode) -> Ev {
    match op {
        BinOp::Add => finish(a + b, mode),
        BinOp::Sub => finish(a - b, mode),
        BinOp::Mul => finish(a * b, mode),
        BinOp::Div => if b == 0 {
            Ev::Err(Fault::DivByZero)
        } else {
            finish(trunc_div(a, b), mode)
        },
        BinOp::Lt => Ev::Val(bool_val(a < b)),
        BinOp::Le => Ev::Val(bool_val(a <= b)),
        BinOp::Eq => Ev::Val(bool_val(a == b)),
        BinOp::Ne => Ev::Val(bool_val(a != b)),
    }
}

pub open spec fn read_temp(env: Env, t: Temp, w: Width) -> int {
    if env.temps.dom().contains(t) {
        wrap(env.temps[t] as int, w)
    } else {
        0
    }
}

pub open spec fn read_mem(env: Env, addr: int, w: Width) -> int {
    if env.mem.dom().contains(addr as i64) {
        wrap(env.mem[addr as i64] as int, w)
    } else {
        0
    }
}

pub open spec fn eval(e: Exp, env: Env, mode: Mode) -> Ev
    decreases e,
{
    match e {
        // literals are truncated to the target width
        Exp::Const(c) => Ev::Val(wrap(c as int, mode.width)),
        Exp::Temp(t) => Ev::Val(read_temp(env, t, mode.width)),
        Exp::Mem(a) => match eval(*a, env, mode) {
            Ev::Val(addr) => Ev::Val(read_mem(env, addr, mode.width)),
            Ev::Err(f) => Ev::Err(f),
        },
        // left operand first
        Exp::BinOp(op, a, b) => match eval(*a, env, mode) {
            Ev::Err(f) => Ev::Err(f),
            Ev::Val(x) => match eval(*b, env, mode) {
                Ev::Err(f) => Ev::Err(f),
                Ev::Val(y) => eval_binop(op, x, y, mode),
            },
        },
    }
}

/// Opaque, so that proofs about long instruction sequences do not reason
/// about nested map updates; `lemma_set_temp` gives its meaning.
#[verifier::opaque]
pub open spec fn set_temp(env: Env, t: Temp, v: int) -> Env {
    Env { temps: env.temps.insert(t, v as i64), mem: env.mem }
}

#[verifier::opaque]
pub open spec fn set_mem(env: Env, addr: int, v: int) -> Env {
    Env { temps: env.temps, mem: env.mem.insert(addr as i64, v as i64) }
}

pub open spec fn exec(s: Stm, env: Env, fuel: nat, mode: Mode) -> Outcome
    decreases fuel, s,
{
    match s {
        Stm::Nop => Outcome::Done(env),
        Stm::Break(n) => Outcome::Break(n as nat, env),
        Stm::Move(t, e) => match eval(e, env, mode) {
            Ev::Val(v) => Outcome::Done(set_temp(env, t, v)),
            Ev::Err(f) => Outcome::Fault(f),
        },
        Stm::Store(a, v) => match eval(a, env, mode) {
            Ev::Err(f) => Outcome::Fault(f),
            Ev::Val(x) => match eval(v, env, mode) {
                Ev::Err(f) => Outcome::Fault(f),
                Ev::Val(y) => Outcome::Done(set_mem(env, x, y)),
            },
        },
        Stm::Seq(a, b) => match exec(*a, env, fuel, mode) {
            Outcome::Done(env1) => exec(*b, env1, fuel, mode),
            // a `break`, a fault or a timeout skips `b`
            o => o,
        },
        Stm::If(c, a, b) => match eval(c, env, mode) {
            Ev::Val(v) => if v != 0 {
                exec(*a, env, fuel, mode)
            } else {
                exec(*b, env, fuel, mode)
            },
            Ev::Err(f) => Outcome::Fault(f),
        },
        Stm::While(c, b) => match eval(c, env, mode) {
            Ev::Val(v) => if v == 0 {
                Outcome::Done(env)
            } else if fuel == 0 {
                Outcome::Timeout
            } else {
                match exec(*b, env, (fuel - 1) as nat, mode) {
                    Outcome::Done(env1) => exec(s, env1, (fuel - 1) as nat, mode),
                    // `Break(0)` ends this loop; others go on outwards
                    Outcome::Break(n, env1) => if n == 0 {
                        Outcome::Done(env1)
                    } else {
                        Outcome::Break((n - 1) as nat, env1)
                    },
                    o => o,
                }
            },
            Ev::Err(f) => Outcome::Fault(f),
        },
    }
}

/// Reading after a write: the written temporary reads `v` truncated to `W`
/// bits, the others read as before, and memory is unchanged.
pub proof fn lemma_set_temp(env: Env, t: Temp, v: int, w: Width)
    requires
        i64::MIN <= v <= i64::MAX,
    ensures
        read_temp(set_temp(env, t, v), t, w) == wrap(v, w),
        forall|r: Temp| r != t ==> #[trigger] read_temp(set_temp(env, t, v), r, w) == read_temp(env, r, w),
        set_temp(env, t, v).mem == env.mem,
{
    reveal(set_temp);
}

/// A memory write changes no temporary.
pub proof fn lemma_set_mem(env: Env, addr: int, v: int, w: Width)
    ensures
        forall|r: Temp| #[trigger] read_temp(set_mem(env, addr, v), r, w) == read_temp(env, r, w),
{
    reveal(set_mem);
}

// ----- expressions that cannot fault ---------------------------------------

/// Operators that never fault in `mode`: comparisons always, `+ - *` when
/// overflow wraps, `/` never (division by zero).
pub open spec fn op_total(op: BinOp, mode: Mode) -> bool {
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul => mode.overflow == Overflow::Wrap,
        BinOp::Div => false,
        _ => true,
    }
}

/// `e` evaluates to a value in every state.  Rules that drop an operand
/// (`x * 0 -> 0`, `x - x -> 0`) require it, so as not to drop a fault.
pub open spec fn total(e: Exp, mode: Mode) -> bool
    decreases e,
{
    match e {
        Exp::Const(_) => true,
        Exp::Temp(_) => true,
        Exp::Mem(a) => total(*a, mode),
        Exp::BinOp(op, a, b) => op_total(op, mode) && total(*a, mode) && total(*b, mode),
    }
}

pub fn is_total(e: &Exp, mode: Mode) -> (r: bool)
    ensures
        r == total(*e, mode),
    decreases *e,
{
    match e {
        Exp::Const(_) => true,
        Exp::Temp(_) => true,
        Exp::Mem(a) => is_total(a, mode),
        Exp::BinOp(op, a, b) => {
            let op_ok = match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul => matches!(mode.overflow, Overflow::Wrap),
                BinOp::Div => false,
                _ => true,
            };
            op_ok && is_total(a, mode) && is_total(b, mode)
        },
    }
}

/// `c` is in the range of `w` (so the literal is not truncated).
pub fn fits(c: i64, w: Width) -> (r: bool)
    ensures
        r == in_range(c as int, w),
{
    match w {
        Width::W32 => -0x8000_0000 <= c && c <= 0x7fff_ffff,
        Width::W64 => true,
    }
}

// ----- basic facts --------------------------------------------------------

pub proof fn lemma_wrap_in_range(v: int, w: Width)
    ensures
        in_range(wrap(v, w), w),
{
}

pub proof fn lemma_wrap_id(v: int, w: Width)
    requires
        in_range(v, w),
    ensures
        wrap(v, w) == v,
{
    vstd::arithmetic::div_mod::lemma_small_mod((v - min_int(w)) as nat, modulus(w) as nat);
}

/// With wrapping overflow, `finish` is `wrap`.
pub proof fn lemma_finish_wrap(v: int, mode: Mode)
    requires
        mode.overflow == Overflow::Wrap,
    ensures
        finish(v, mode) == Ev::Val(wrap(v, mode.width)),
{
    if in_range(v, mode.width) {
        lemma_wrap_id(v, mode.width);
    }
}

pub proof fn lemma_eval_in_range(e: Exp, env: Env, mode: Mode)
    ensures
        eval(e, env, mode) matches Ev::Val(v) ==> in_range(v, mode.width),
    decreases e,
{
    let w = mode.width;
    match e {
        Exp::Const(c) => lemma_wrap_in_range(c as int, w),
        Exp::Temp(t) => {
            if env.temps.dom().contains(t) {
                lemma_wrap_in_range(env.temps[t] as int, w);
            }
        },
        Exp::Mem(a) => {
            if let Ev::Val(addr) = eval(*a, env, mode) {
                if env.mem.dom().contains(addr as i64) {
                    lemma_wrap_in_range(env.mem[addr as i64] as int, w);
                }
            }
        },
        Exp::BinOp(op, a, b) => {
            lemma_eval_in_range(*a, env, mode);
            lemma_eval_in_range(*b, env, mode);
            if let Ev::Val(x) = eval(*a, env, mode) {
                if let Ev::Val(y) = eval(*b, env, mode) {
                    lemma_wrap_in_range(x + y, w);
                    lemma_wrap_in_range(x - y, w);
                    lemma_wrap_in_range(x * y, w);
                    if y != 0 {
                        lemma_wrap_in_range(trunc_div(x, y), w);
                    }
                }
            }
        },
    }
}

pub proof fn lemma_total_val(e: Exp, env: Env, mode: Mode)
    requires
        total(e, mode),
    ensures
        eval(e, env, mode) is Val,
    decreases e,
{
    match e {
        Exp::Mem(a) => lemma_total_val(*a, env, mode),
        Exp::BinOp(op, a, b) => {
            lemma_total_val(*a, env, mode);
            lemma_total_val(*b, env, mode);
        },
        _ => {},
    }
}

/// Loop-free statements never run out of fuel.
pub proof fn lemma_loop_free_no_timeout(s: Stm, env: Env, fuel: nat, mode: Mode)
    requires
        loop_free(s),
    ensures
        exec(s, env, fuel, mode) != Outcome::Timeout,
    decreases s,
{
    match s {
        Stm::Seq(a, b) => {
            lemma_loop_free_no_timeout(*a, env, fuel, mode);
            if let Outcome::Done(env1) = exec(*a, env, fuel, mode) {
                lemma_loop_free_no_timeout(*b, env1, fuel, mode);
            }
        },
        Stm::If(_, a, b) => {
            lemma_loop_free_no_timeout(*a, env, fuel, mode);
            lemma_loop_free_no_timeout(*b, env, fuel, mode);
        },
        _ => {},
    }
}

/// The state a run ends in, when it finishes normally or by a `break`.
pub open spec fn end_env(o: Outcome) -> Option<Env> {
    match o {
        Outcome::Done(env) => Some(env),
        Outcome::Break(_, env) => Some(env),
        _ => None,
    }
}

/// A statement that does not assign `t` leaves it as it was.
pub proof fn lemma_no_write(s: Stm, t: Temp, env: Env, fuel: nat, mode: Mode)
    requires
        !writes(s, t),
    ensures
        end_env(exec(s, env, fuel, mode)) matches Some(env2) ==> read_temp(env2, t, mode.width)
            == read_temp(env, t, mode.width),
    decreases fuel, s,
{
    let w = mode.width;
    match s {
        Stm::Move(d, e) => {
            lemma_eval_in_range(e, env, mode);
            if let Ev::Val(v) = eval(e, env, mode) {
                lemma_set_temp(env, d, v, w);
            }
        },
        Stm::Store(a, v) => {
            if let (Ev::Val(x), Ev::Val(y)) = (eval(a, env, mode), eval(v, env, mode)) {
                lemma_set_mem(env, x, y, w);
            }
        },
        Stm::Seq(a, b) => {
            lemma_no_write(*a, t, env, fuel, mode);
            if let Outcome::Done(env1) = exec(*a, env, fuel, mode) {
                lemma_no_write(*b, t, env1, fuel, mode);
            }
        },
        Stm::If(_, a, b) => {
            lemma_no_write(*a, t, env, fuel, mode);
            lemma_no_write(*b, t, env, fuel, mode);
        },
        Stm::While(c, b) => {
            if fuel > 0 {
                let f1 = (fuel - 1) as nat;
                lemma_no_write(*b, t, env, f1, mode);
                if let Outcome::Done(env1) = exec(*b, env, f1, mode) {
                    lemma_no_write(s, t, env1, f1, mode);
                }
            }
        },
        _ => {},
    }
}

/// More fuel does not change a finished execution.
pub proof fn lemma_exec_mono(s: Stm, env: Env, f1: nat, f2: nat, mode: Mode)
    requires
        f1 <= f2,
        exec(s, env, f1, mode) != Outcome::Timeout,
    ensures
        exec(s, env, f2, mode) == exec(s, env, f1, mode),
    decreases f1, s,
{
    match s {
        Stm::Seq(a, b) => {
            lemma_exec_mono(*a, env, f1, f2, mode);
            if let Outcome::Done(env1) = exec(*a, env, f1, mode) {
                lemma_exec_mono(*b, env1, f1, f2, mode);
            }
        },
        Stm::If(c, a, b) => {
            if let Ev::Val(v) = eval(c, env, mode) {
                if v != 0 {
                    lemma_exec_mono(*a, env, f1, f2, mode);
                } else {
                    lemma_exec_mono(*b, env, f1, f2, mode);
                }
            }
        },
        Stm::While(c, b) => {
            if let Ev::Val(v) = eval(c, env, mode) {
                if v != 0 {
                    lemma_exec_mono(*b, env, (f1 - 1) as nat, (f2 - 1) as nat, mode);
                    if let Outcome::Done(env1) = exec(*b, env, (f1 - 1) as nat, mode) {
                        lemma_exec_mono(s, env1, (f1 - 1) as nat, (f2 - 1) as nat, mode);
                    }
                }
            }
        },
        _ => {},
    }
}

} // verus!
