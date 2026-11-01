//! Reference semantics of the IR (specification only).
//!
//! The IR has no undefined behaviour.  Integers are `W`-bit two's
//! complement for a target width `W` (64, or 32 on MIPS32), and literals are
//! truncated to `W` bits.  Signed overflow either wraps or is a runtime
//! error (`Overflow`), and division by zero is always a runtime error.
//!
//! Expressions evaluate left to right to a value or a fault.  Statements run
//! under a fuel bound that each loop iteration and each call uses up, so an
//! execution ends in `Done`, `Fault`, `Exit` (from `exit`), or `Timeout`
//! (out of fuel; a diverging program times out for every fuel), or in
//! `Break(n, ·)` when a `break` leaves the statement with `n` more loops to
//! leave: each enclosing `While` ends with `Done` on `Break(0, ·)` and
//! passes `Break(n + 1, ·)` on as `Break(n, ·)`.
//!
//! The state includes the outside world (`World`): the events so far and
//! the input not yet read.  Every outcome keeps it, so the events before a
//! fault, an `exit` or the end of the fuel are observable.  `approx` orders
//! outcomes by how far a run got; `lemma_exec_mono` shows that more fuel
//! never loses progress.
//!
//! Statements run against a table of functions, `fs`.  A call evaluates its
//! arguments left to right and runs the function's body from a state of its
//! own: the parameters are bound to the arguments, no other temporary is
//! set, and memory is shared with the caller.  The caller then gets the
//! result in its destination and the callee's memory; its other temporaries
//! are as before.
//!
//! The type checker rejects calls of undeclared functions, calls with the
//! wrong number of arguments, and a `break` outside a loop of its own
//! function.  `exec` still says what such programs do, as it must be total,
//! but `wf.rs` shows that a well-formed program never gets there.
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

/// Result of evaluating the arguments of a call.
pub enum Evs {
    Vals(Seq<int>),
    Err(Fault),
}

/// An observable event.
pub enum Event {
    /// Bytes written to standard output.
    Out(Seq<u8>),
    /// Standard output flushed.
    Flush,
    /// A byte read from standard input, or the end of the input.
    In(Option<u8>),
}

/// The program's dealings with the outside world: the events so far, and
/// the input not yet read.
pub struct World {
    pub events: Seq<Event>,
    pub input: Seq<u8>,
}

/// Machine state: temporaries, memory and the outside world.  Absent
/// entries read as `0`.  Values are stored as `i64` and truncated to the
/// target width when read.
pub struct Env {
    pub temps: Map<Temp, i64>,
    pub mem: Map<i64, i64>,
    pub world: World,
}

/// How a run ends.  Every outcome keeps the outside world, so the events
/// before a fault, an `exit` or the end of the fuel are observable too.
pub enum Outcome {
    Done(Env),
    /// A `break` left the statement in this state, and still has to leave
    /// this many enclosing loops after the innermost one.
    Break(nat, Env),
    Fault(Fault, World),
    /// `exit(code)` ended the program.
    Exit(int, World),
    /// Out of fuel.
    Timeout(World),
}

pub open spec fn events_of(o: Outcome) -> Seq<Event> {
    match o {
        Outcome::Done(env) => env.world.events,
        Outcome::Break(_, env) => env.world.events,
        Outcome::Fault(_, w) => w.events,
        Outcome::Exit(_, w) => w.events,
        Outcome::Timeout(w) => w.events,
    }
}

/// `a` is a prefix of `b`.
pub open spec fn prefix(a: Seq<Event>, b: Seq<Event>) -> bool {
    a.len() <= b.len() && forall|i: int| 0 <= i < a.len() ==> a[i] == b[i]
}

/// `o2` gets at least as far as `o1`: if `o1` ran out of fuel, `o2` has at
/// least its events; otherwise the two are the same.
pub open spec fn approx(o1: Outcome, o2: Outcome) -> bool {
    match o1 {
        Outcome::Timeout(w) => prefix(w.events, events_of(o2)),
        _ => o1 == o2,
    }
}

pub proof fn lemma_prefix_trans(a: Seq<Event>, b: Seq<Event>, c: Seq<Event>)
    requires
        prefix(a, b),
        prefix(b, c),
    ensures
        prefix(a, c),
{
    assert forall|i: int| 0 <= i < a.len() implies a[i] == c[i] by {
        assert(a[i] == b[i]);
    }
}

pub proof fn lemma_approx_trans(o1: Outcome, o2: Outcome, o3: Outcome)
    requires
        approx(o1, o2),
        approx(o2, o3),
    ensures
        approx(o1, o3),
{
    if let Outcome::Timeout(w) = o1 {
        if let Outcome::Timeout(w2) = o2 {
            lemma_prefix_trans(w.events, w2.events, events_of(o3));
        }
    }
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

/// The arguments, left to right; the first fault wins.
pub open spec fn eval_args(a: Args, env: Env, mode: Mode) -> Evs
    decreases a,
{
    match a {
        Args::Nil => Evs::Vals(Seq::empty()),
        Args::Cons(e, r) => match eval(e, env, mode) {
            Ev::Err(f) => Evs::Err(f),
            Ev::Val(v) => match eval_args(*r, env, mode) {
                Evs::Err(f) => Evs::Err(f),
                Evs::Vals(vs) => Evs::Vals(seq![v] + vs),
            },
        },
    }
}

/// Opaque, so that proofs about long instruction sequences do not reason
/// about nested map updates; `lemma_set_temp` gives its meaning.
#[verifier::opaque]
pub open spec fn set_temp(env: Env, t: Temp, v: int) -> Env {
    Env { temps: env.temps.insert(t, v as i64), mem: env.mem, world: env.world }
}

#[verifier::opaque]
pub open spec fn set_mem(env: Env, addr: int, v: int) -> Env {
    Env { temps: env.temps, mem: env.mem.insert(addr as i64, v as i64), world: env.world }
}

/// Bind parameters to values, in order.  (A well-formed program passes one
/// argument per parameter; see `wf.rs`.)
pub open spec fn bind(ps: Seq<Temp>, vs: Seq<int>, env: Env) -> Env
    decreases ps.len(),
{
    if ps.len() == 0 || vs.len() == 0 {
        env
    } else {
        bind(ps.drop_first(), vs.drop_first(), set_temp(env, ps[0], vs[0]))
    }
}

/// The state a call of `fun` from `env` starts in: the parameters bound to
/// `vs`, no other temporary, and the caller's memory and world.
pub open spec fn entry(fun: Fun, vs: Seq<int>, env: Env) -> Env {
    bind(fun.params@, vs, Env { temps: Map::empty(), mem: env.mem, world: env.world })
}

/// How a call ends after the body of `fun` ended in `env1`: its result is
/// assigned to `d`, if given, and the callee's memory is kept.
pub open spec fn returned(fun: Fun, env: Env, d: Option<Temp>, env1: Env, mode: Mode) -> Outcome {
    match eval(fun.result, env1, mode) {
        Ev::Err(f) => Outcome::Fault(f, env1.world),
        Ev::Val(v) => {
            let back = Env { temps: env.temps, mem: env1.mem, world: env1.world };
            Outcome::Done(
                match d {
                    Some(t) => set_temp(back, t, v),
                    None => back,
                },
            )
        },
    }
}

/// The runtime library (`RUNTIME_SPEC.md`).  Its calls use no fuel.
pub open spec fn rt_exec(f: Rt, vs: Seq<int>, env: Env) -> Outcome {
    match f {
        Rt::Flush => Outcome::Done(
            Env {
                temps: env.temps,
                mem: env.mem,
                world: World { events: env.world.events.push(Event::Flush), input: env.world.input },
            },
        ),
        Rt::Exit => Outcome::Exit(
            if vs.len() > 0 {
                vs[0]
            } else {
                0
            },
            env.world,
        ),
    }
}

pub open spec fn exec(s: Stm, env: Env, fuel: nat, mode: Mode, fs: Seq<Fun>) -> Outcome
    decreases fuel, s,
{
    match s {
        Stm::Nop => Outcome::Done(env),
        Stm::Break(n) => Outcome::Break(n as nat, env),
        Stm::Move(t, e) => match eval(e, env, mode) {
            Ev::Val(v) => Outcome::Done(set_temp(env, t, v)),
            Ev::Err(f) => Outcome::Fault(f, env.world),
        },
        Stm::Store(a, v) => match eval(a, env, mode) {
            Ev::Err(f) => Outcome::Fault(f, env.world),
            Ev::Val(x) => match eval(v, env, mode) {
                Ev::Err(f) => Outcome::Fault(f, env.world),
                Ev::Val(y) => Outcome::Done(set_mem(env, x, y)),
            },
        },
        Stm::Seq(a, b) => match exec(*a, env, fuel, mode, fs) {
            Outcome::Done(env1) => exec(*b, env1, fuel, mode, fs),
            // a `break`, a fault or a timeout skips `b`
            o => o,
        },
        Stm::If(c, a, b) => match eval(c, env, mode) {
            Ev::Val(v) => if v != 0 {
                exec(*a, env, fuel, mode, fs)
            } else {
                exec(*b, env, fuel, mode, fs)
            },
            Ev::Err(f) => Outcome::Fault(f, env.world),
        },
        Stm::While(c, b) => match eval(c, env, mode) {
            Ev::Val(v) => if v == 0 {
                Outcome::Done(env)
            } else if fuel == 0 {
                Outcome::Timeout(env.world)
            } else {
                match exec(*b, env, (fuel - 1) as nat, mode, fs) {
                    Outcome::Done(env1) => exec(s, env1, (fuel - 1) as nat, mode, fs),
                    // `Break(0)` ends this loop; others go on outwards
                    Outcome::Break(n, env1) => if n == 0 {
                        Outcome::Done(env1)
                    } else {
                        Outcome::Break((n - 1) as nat, env1)
                    },
                    o => o,
                }
            },
            Ev::Err(f) => Outcome::Fault(f, env.world),
        },
        // a call uses one unit of fuel; a function not in the table, which a
        // well-formed program does not call, never returns
        Stm::Call(d, k, a) => match eval_args(a, env, mode) {
            Evs::Err(f) => Outcome::Fault(f, env.world),
            Evs::Vals(vs) => if k >= fs.len() || fuel == 0 {
                Outcome::Timeout(env.world)
            } else {
                let fun = fs[k as int];
                match exec(fun.body, entry(fun, vs, env), (fuel - 1) as nat, mode, fs) {
                    Outcome::Done(env1) => returned(fun, env, d, env1, mode),
                    // no `break` leaves the body of a well-formed program
                    Outcome::Break(_, env1) => returned(fun, env, d, env1, mode),
                    o => o,
                }
            },
        },
        Stm::RtCall(_, f, a) => match eval_args(a, env, mode) {
            Evs::Err(e) => Outcome::Fault(e, env.world),
            Evs::Vals(vs) => rt_exec(f, vs, env),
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

/// Writing a temporary or memory leaves the outside world alone.
pub proof fn lemma_set_world(env: Env, t: Temp, addr: int, v: int)
    ensures
        set_temp(env, t, v).world == env.world,
        set_mem(env, addr, v).world == env.world,
{
    reveal(set_temp);
    reveal(set_mem);
}

proof fn lemma_bind_world(ps: Seq<Temp>, vs: Seq<int>, env: Env)
    ensures
        bind(ps, vs, env).world == env.world,
    decreases ps.len(),
{
    if ps.len() > 0 && vs.len() > 0 {
        lemma_set_world(env, ps[0], 0, vs[0]);
        lemma_bind_world(ps.drop_first(), vs.drop_first(), set_temp(env, ps[0], vs[0]));
    }
}

/// A call starts in the caller's world.
pub proof fn lemma_entry_world(fun: Fun, vs: Seq<int>, env: Env)
    ensures
        entry(fun, vs, env).world == env.world,
{
    lemma_bind_world(fun.params@, vs, Env { temps: Map::empty(), mem: env.mem, world: env.world });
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

/// The state a run ends in, when it finishes normally or by a `break`.
pub open spec fn end_env(o: Outcome) -> Option<Env> {
    match o {
        Outcome::Done(env) => Some(env),
        Outcome::Break(_, env) => Some(env),
        _ => None,
    }
}

/// A statement that does not assign `t` leaves it as it was.
pub proof fn lemma_no_write(s: Stm, t: Temp, env: Env, fuel: nat, mode: Mode, fs: Seq<Fun>)
    requires
        !writes(s, t),
    ensures
        end_env(exec(s, env, fuel, mode, fs)) matches Some(env2) ==> read_temp(env2, t, mode.width)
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
            lemma_no_write(*a, t, env, fuel, mode, fs);
            if let Outcome::Done(env1) = exec(*a, env, fuel, mode, fs) {
                lemma_no_write(*b, t, env1, fuel, mode, fs);
            }
        },
        Stm::If(_, a, b) => {
            lemma_no_write(*a, t, env, fuel, mode, fs);
            lemma_no_write(*b, t, env, fuel, mode, fs);
        },
        Stm::While(c, b) => {
            if fuel > 0 {
                let f1 = (fuel - 1) as nat;
                lemma_no_write(*b, t, env, f1, mode, fs);
                if let Outcome::Done(env1) = exec(*b, env, f1, mode, fs) {
                    lemma_no_write(s, t, env1, f1, mode, fs);
                }
            }
        },
        Stm::Call(d, k, a) => {
            // the callee has temporaries of its own; only `d` changes here
            if let (Evs::Vals(vs), Some(d)) = (eval_args(a, env, mode), d) {
                if k < fs.len() && fuel > 0 {
                    let fun = fs[k as int];
                    if let Some(env1) = end_env(
                        exec(fun.body, entry(fun, vs, env), (fuel - 1) as nat, mode, fs),
                    ) {
                        lemma_eval_in_range(fun.result, env1, mode);
                        if let Ev::Val(v) = eval(fun.result, env1, mode) {
                            lemma_set_temp(Env { temps: env.temps, mem: env1.mem, world: env1.world }, d, v, w);
                        }
                    }
                }
            }
        },
        _ => {},
    }
}

/// A run never takes back events: it ends with the events it started with,
/// and maybe more.
pub proof fn lemma_events_grow(s: Stm, env: Env, fuel: nat, mode: Mode, fs: Seq<Fun>)
    ensures
        prefix(env.world.events, events_of(exec(s, env, fuel, mode, fs))),
    decreases fuel, s,
{
    let ev = env.world.events;
    match s {
        Stm::Move(t, e) => {
            if let Ev::Val(v) = eval(e, env, mode) {
                lemma_set_world(env, t, 0, v);
            }
        },
        Stm::Store(a, v) => {
            if let (Ev::Val(x), Ev::Val(y)) = (eval(a, env, mode), eval(v, env, mode)) {
                lemma_set_world(env, 0, x, y);
            }
        },
        Stm::Seq(a, b) => {
            lemma_events_grow(*a, env, fuel, mode, fs);
            if let Outcome::Done(env1) = exec(*a, env, fuel, mode, fs) {
                lemma_events_grow(*b, env1, fuel, mode, fs);
                lemma_prefix_trans(ev, env1.world.events, events_of(exec(*b, env1, fuel, mode, fs)));
            }
        },
        Stm::If(_, a, b) => {
            lemma_events_grow(*a, env, fuel, mode, fs);
            lemma_events_grow(*b, env, fuel, mode, fs);
        },
        Stm::While(c, b) => {
            if fuel > 0 {
                let f1 = (fuel - 1) as nat;
                lemma_events_grow(*b, env, f1, mode, fs);
                if let Outcome::Done(env1) = exec(*b, env, f1, mode, fs) {
                    lemma_events_grow(s, env1, f1, mode, fs);
                    lemma_prefix_trans(ev, env1.world.events, events_of(exec(s, env1, f1, mode, fs)));
                }
            }
        },
        Stm::Call(d, k, a) => {
            if let Evs::Vals(vs) = eval_args(a, env, mode) {
                if k < fs.len() && fuel > 0 {
                    let fun = fs[k as int];
                    let env0 = entry(fun, vs, env);
                    lemma_entry_world(fun, vs, env);
                    lemma_events_grow(fun.body, env0, (fuel - 1) as nat, mode, fs);
                    if let Some(env1) = end_env(exec(fun.body, env0, (fuel - 1) as nat, mode, fs)) {
                        if let (Ev::Val(v), Some(t)) = (eval(fun.result, env1, mode), d) {
                            lemma_set_world(Env { temps: env.temps, mem: env1.mem, world: env1.world }, t, 0, v);
                        }
                    }
                }
            }
        },
        _ => {},
    }
}

/// More fuel never loses progress: a finished run stays the same, and a run
/// that ran out of fuel gets at least as far.
pub proof fn lemma_exec_mono(s: Stm, env: Env, f1: nat, f2: nat, mode: Mode, fs: Seq<Fun>)
    requires
        f1 <= f2,
    ensures
        approx(exec(s, env, f1, mode, fs), exec(s, env, f2, mode, fs)),
    decreases f1, s,
{
    match s {
        Stm::Seq(a, b) => {
            lemma_exec_mono(*a, env, f1, f2, mode, fs);
            match exec(*a, env, f1, mode, fs) {
                Outcome::Done(env1) => lemma_exec_mono(*b, env1, f1, f2, mode, fs),
                Outcome::Timeout(w) => {
                    // the rest after `a` only adds events
                    if let Outcome::Done(env2) = exec(*a, env, f2, mode, fs) {
                        lemma_events_grow(*b, env2, f2, mode, fs);
                        lemma_prefix_trans(w.events, env2.world.events, events_of(exec(*b, env2, f2, mode, fs)));
                    }
                },
                _ => {},
            }
        },
        Stm::If(c, a, b) => {
            lemma_exec_mono(*a, env, f1, f2, mode, fs);
            lemma_exec_mono(*b, env, f1, f2, mode, fs);
        },
        Stm::While(c, b) => {
            if let Ev::Val(v) = eval(c, env, mode) {
                if v != 0 {
                    lemma_events_grow(s, env, f2, mode, fs);
                    if f1 > 0 {
                        let (g1, g2) = ((f1 - 1) as nat, (f2 - 1) as nat);
                        lemma_exec_mono(*b, env, g1, g2, mode, fs);
                        match exec(*b, env, g1, mode, fs) {
                            Outcome::Done(env1) => lemma_exec_mono(s, env1, g1, g2, mode, fs),
                            Outcome::Timeout(w) => {
                                // the rest of the loop only adds events
                                if let Outcome::Done(env2) = exec(*b, env, g2, mode, fs) {
                                    lemma_events_grow(s, env2, g2, mode, fs);
                                    lemma_prefix_trans(
                                        w.events,
                                        env2.world.events,
                                        events_of(exec(s, env2, g2, mode, fs)),
                                    );
                                }
                            },
                            _ => {},
                        }
                    }
                }
            }
        },
        Stm::Call(d, k, a) => {
            lemma_events_grow(s, env, f2, mode, fs);
            if let Evs::Vals(vs) = eval_args(a, env, mode) {
                if k < fs.len() && f1 > 0 {
                    let fun = fs[k as int];
                    let env0 = entry(fun, vs, env);
                    let (g1, g2) = ((f1 - 1) as nat, (f2 - 1) as nat);
                    lemma_exec_mono(fun.body, env0, g1, g2, mode, fs);
                    if let Outcome::Timeout(w) = exec(fun.body, env0, g1, mode, fs) {
                        // returning only adds the callee's events
                        if let Some(env2) = end_env(exec(fun.body, env0, g2, mode, fs)) {
                            if let (Ev::Val(v), Some(t)) = (eval(fun.result, env2, mode), d) {
                                lemma_set_world(Env { temps: env.temps, mem: env2.mem, world: env2.world }, t, 0, v);
                            }
                        }
                    }
                }
            }
        },
        _ => {},
    }
}

} // verus!
