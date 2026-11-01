//! Verified translation from the IR to the LLVM model (`lir`).
//!
//! This part covers expressions and straight-line statements (`Nop`,
//! `Move`, `Store`, `Seq`), which become one basic block.  The proof shows
//! that the block computes what the IR computes, faults where the IR
//! faults, and never reaches LLVM's undefined behaviour.
//!
//! The IR's temporaries are the registers below `base`; an expression's
//! intermediate values go to fresh scratch registers from `base` up, which
//! every statement reuses.
//!
//! The proofs are Hoare-style.  Correctness of a piece of code is a triple
//! (`computes`, `stm_code_ok`); instructions are reasoned about with three
//! rules (`rule_write`, `rule_write2`, `rule_guard`); and the operator
//! proofs are proof outlines: one rule per instruction, with the
//! assertion that holds after it in a comment.
//!
//! The operator proofs keep `wrap` folded (`hide(wrap)`): its definition
//! is a `%` by a modulus that depends on `W`, and unfolding it at every
//! intermediate state makes them slow and sensitive to unrelated changes
//! in the query.  What they need to know about `wrap` comes from lemmas
//! such as `lemma_wrap_id` and `lemma_wrap_in_range`.
use crate::ir::*;
use crate::lir::*;
use crate::sem::*;
#[allow(unused_imports)] // used only in specifications and proofs
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

// ===== registers ================================================================

/// All temporaries of `e` are below `n`.
pub open spec fn exp_below(e: Exp, n: Reg) -> bool
    decreases e,
{
    match e {
        Exp::Const(_) => true,
        Exp::Temp(t) => t < n,
        Exp::Mem(a) => exp_below(*a, n),
        Exp::BinOp(_, a, b) => exp_below(*a, n) && exp_below(*b, n),
    }
}

pub open spec fn args_below(a: Args, n: Reg) -> bool
    decreases a,
{
    match a {
        Args::Nil => true,
        Args::Cons(e, r) => exp_below(e, n) && args_below(*r, n),
    }
}

pub open spec fn stm_below(s: Stm, n: Reg) -> bool
    decreases s,
{
    match s {
        Stm::Nop => true,
        Stm::Move(t, e) => t < n && exp_below(e, n),
        Stm::Store(a, v) => exp_below(a, n) && exp_below(v, n),
        Stm::Seq(a, b) => stm_below(*a, n) && stm_below(*b, n),
        Stm::If(c, a, b) => exp_below(c, n) && stm_below(*a, n) && stm_below(*b, n),
        Stm::While(c, b) => exp_below(c, n) && stm_below(*b, n),
        Stm::Break(_) => true,
        Stm::Call(d, _, a) => (d matches Some(t) ==> t < n) && args_below(a, n),
        Stm::RtCall(d, _, a) => (d matches Some(t) ==> t < n) && args_below(a, n),
    }
}

pub open spec fn opd_below(o: Opd, n: Reg) -> bool {
    match o {
        Opd::Reg(r) => r < n,
        Opd::Imm(_) => true,
    }
}

proof fn lemma_exp_below_mono(e: Exp, n: Reg, m: Reg)
    requires
        exp_below(e, n),
        n <= m,
    ensures
        exp_below(e, m),
    decreases e,
{
    match e {
        Exp::Mem(a) => lemma_exp_below_mono(*a, n, m),
        Exp::BinOp(_, a, b) => {
            lemma_exp_below_mono(*a, n, m);
            lemma_exp_below_mono(*b, n, m);
        },
        _ => {},
    }
}

proof fn lemma_args_below_mono(a: Args, n: Reg, m: Reg)
    requires
        args_below(a, n),
        n <= m,
    ensures
        args_below(a, m),
    decreases a,
{
    if let Args::Cons(e, r) = a {
        lemma_exp_below_mono(e, n, m);
        lemma_args_below_mono(*r, n, m);
    }
}

proof fn lemma_stm_below_mono(s: Stm, n: Reg, m: Reg)
    requires
        stm_below(s, n),
        n <= m,
    ensures
        stm_below(s, m),
    decreases s,
{
    match s {
        Stm::Move(_, e) => lemma_exp_below_mono(e, n, m),
        Stm::Store(a, v) => {
            lemma_exp_below_mono(a, n, m);
            lemma_exp_below_mono(v, n, m);
        },
        Stm::Seq(a, b) => {
            lemma_stm_below_mono(*a, n, m);
            lemma_stm_below_mono(*b, n, m);
        },
        Stm::If(c, a, b) => {
            lemma_exp_below_mono(c, n, m);
            lemma_stm_below_mono(*a, n, m);
            lemma_stm_below_mono(*b, n, m);
        },
        Stm::While(c, b) => {
            lemma_exp_below_mono(c, n, m);
            lemma_stm_below_mono(*b, n, m);
        },
        Stm::Call(_, _, a) => lemma_args_below_mono(a, n, m),
        Stm::RtCall(_, _, a) => lemma_args_below_mono(a, n, m),
        _ => {},
    }
}

// ===== agreement =================================================================

/// `a` and `b` read the same `W`-bit values from every register below `n`,
/// and have the same memory.
pub open spec fn agree(a: Env, b: Env, n: Reg, w: Width) -> bool {
    &&& forall|r: Reg| r < n ==> #[trigger] read_temp(a, r, w) == read_temp(b, r, w)
    &&& a.mem == b.mem
}

proof fn lemma_agree_trans(a: Env, b: Env, c: Env, n: Reg, w: Width)
    requires
        agree(a, b, n, w),
        agree(b, c, n, w),
    ensures
        agree(a, c, n, w),
{
    assert forall|r: Reg| r < n implies #[trigger] read_temp(a, r, w) == read_temp(c, r, w) by {
        assert(read_temp(a, r, w) == read_temp(b, r, w));
    }
}

proof fn lemma_agree_mono(a: Env, b: Env, n: Reg, m: Reg, w: Width)
    requires
        agree(a, b, n, w),
        m <= n,
    ensures
        agree(a, b, m, w),
{
}

/// Agreeing states evaluate expressions alike.
proof fn lemma_eval_agree(e: Exp, a: Env, b: Env, n: Reg, mode: Mode)
    requires
        exp_below(e, n),
        agree(a, b, n, mode.width),
    ensures
        eval(e, a, mode) == eval(e, b, mode),
    decreases e,
{
    match e {
        Exp::Mem(x) => lemma_eval_agree(*x, a, b, n, mode),
        Exp::BinOp(_, x, y) => {
            lemma_eval_agree(*x, a, b, n, mode);
            lemma_eval_agree(*y, a, b, n, mode);
        },
        _ => {},
    }
}

/// The same write on both sides keeps agreement.
proof fn lemma_agree_set_both(a: Env, b: Env, t: Reg, v: int, n: Reg, w: Width)
    requires
        agree(a, b, n, w),
    ensures
        agree(set_temp(a, t, v), set_temp(b, t, v), n, w),
{
    reveal(set_temp);
    assert forall|r: Reg| r < n implies #[trigger] read_temp(set_temp(a, t, v), r, w) == read_temp(
        set_temp(b, t, v),
        r,
        w,
    ) by {
        if r != t {
            assert(read_temp(a, r, w) == read_temp(b, r, w));
        }
    }
}

proof fn lemma_agree_store_both(a: Env, b: Env, x: int, v: int, n: Reg, w: Width)
    requires
        agree(a, b, n, w),
    ensures
        agree(set_mem(a, x, v), set_mem(b, x, v), n, w),
{
    reveal(set_mem);
    assert forall|r: Reg| r < n implies #[trigger] read_temp(set_mem(a, x, v), r, w) == read_temp(
        set_mem(b, x, v),
        r,
        w,
    ) by {
        assert(read_temp(a, r, w) == read_temp(b, r, w));
    }
}

proof fn lemma_opd_in_range(o: Opd, st: Env, w: Width)
    ensures
        in_range(opd_val(o, st, w), w),
{
    match o {
        Opd::Reg(r) => {
            if st.temps.dom().contains(r) {
                lemma_wrap_in_range(st.temps[r] as int, w);
            }
        },
        Opd::Imm(c) => lemma_wrap_in_range(c as int, w),
    }
}

/// The immediates code generation uses read as themselves.
proof fn lemma_small_imms(st: Env, w: Width)
    ensures
        opd_val(Opd::Imm(0), st, w) == 0,
        opd_val(Opd::Imm(1), st, w) == 1,
        opd_val(Opd::Imm(-1i64), st, w) == -1,
{
    lemma_wrap_id(0, w);
    lemma_wrap_id(1, w);
    lemma_wrap_id(-1, w);
}

// ===== Hoare rules for instructions ==============================================

/// `{ agree(st0, ·, n) }  is[k] writes v to d  { d = v, agree(st0, ·, n) }`
///
/// For any instruction whose effect is to write `v` to a scratch register
/// `d >= n`: afterwards `d` reads `v`, every other register reads as
/// before, memory is unchanged, and so are operands below `n`.
proof fn rule_write(is: Seq<Instr>, k: int, d: Reg, v: int, st0: Env, st: Env, n: Reg, w: Width) -> (st2: Env)
    requires
        0 <= k < is.len(),
        step(is[k], st, w) == LRes::Ok(set_temp(st, d, v)),
        in_range(v, w),
        d >= n,
        agree(st0, st, n, w),
    ensures
        run(from(is, k), st, w) == run(from(is, k + 1), st2, w),
        read_temp(st2, d, w) == v,
        forall|r: Reg| r != d ==> #[trigger] read_temp(st2, r, w) == read_temp(st, r, w),
        forall|o: Opd| opd_below(o, n) ==> #[trigger] opd_val(o, st2, w) == opd_val(o, st, w),
        agree(st0, st2, n, w),
{
    lemma_run_from(is, k, st, w);
    lemma_wrap_id(v, w);
    lemma_set_temp(st, d, v, w);
    let st2 = set_temp(st, d, v);
    assert forall|r: Reg| r < n implies #[trigger] read_temp(st0, r, w) == read_temp(st2, r, w) by {
        assert(read_temp(st0, r, w) == read_temp(st, r, w));
    }
    st2
}

/// `{ agree(st0, ·, n) }  is[k] writes v to d, v2 to d2  { d = v, d2 = v2, agree(st0, ·, n) }`
proof fn rule_write2(
    is: Seq<Instr>,
    k: int,
    d: Reg,
    v: int,
    d2: Reg,
    v2: int,
    st0: Env,
    st: Env,
    n: Reg,
    w: Width,
) -> (st2: Env)
    requires
        0 <= k < is.len(),
        step(is[k], st, w) == LRes::Ok(set_temp(set_temp(st, d, v), d2, v2)),
        in_range(v, w),
        in_range(v2, w),
        d >= n,
        d2 >= n,
        d != d2,
        agree(st0, st, n, w),
    ensures
        run(from(is, k), st, w) == run(from(is, k + 1), st2, w),
        read_temp(st2, d, w) == v,
        read_temp(st2, d2, w) == v2,
        forall|r: Reg| r != d && r != d2 ==> #[trigger] read_temp(st2, r, w) == read_temp(st, r, w),
        forall|o: Opd| opd_below(o, n) ==> #[trigger] opd_val(o, st2, w) == opd_val(o, st, w),
        agree(st0, st2, n, w),
{
    lemma_run_from(is, k, st, w);
    lemma_wrap_id(v, w);
    lemma_wrap_id(v2, w);
    lemma_set_temp(st, d, v, w);
    lemma_set_temp(set_temp(st, d, v), d2, v2, w);
    let st2 = set_temp(set_temp(st, d, v), d2, v2);
    assert forall|r: Reg| r < n implies #[trigger] read_temp(st0, r, w) == read_temp(st2, r, w) by {
        assert(read_temp(st0, r, w) == read_temp(st, r, w));
    }
    st2
}

/// `{ c = 0 } guard c, f { }`  and  `{ c != 0 } guard c, f { fault f }`
proof fn rule_guard(is: Seq<Instr>, k: int, c: Opd, f: Fault, st: Env, w: Width)
    requires
        0 <= k < is.len(),
        is[k] == Instr::Guard(c, f),
    ensures
        run(from(is, k), st, w) == if opd_val(c, st, w) != 0 {
            LRes::Fault(f)
        } else {
            run(from(is, k + 1), st, w)
        },
{
    lemma_run_from(is, k, st, w);
}

// ===== triples for code ===========================================================

/// The Hoare triple of expression code, for one start state `st`:
///
/// - if `r` is a value `v`:  `{ st } is { o = v, agree(st, ·, n) }`
/// - if `r` is a fault `f`:  `{ st } is { fault f }`
///
/// Either way the code has no undefined behaviour.
pub open spec fn computes(is: Seq<Instr>, st: Env, o: Opd, r: Ev, n: Reg, w: Width) -> bool {
    match r {
        Ev::Val(v) => run(is, st, w) is Ok && opd_val(o, run(is, st, w)->Ok_0, w) == v && agree(
            st,
            run(is, st, w)->Ok_0,
            n,
            w,
        ),
        Ev::Err(f) => run(is, st, w) == LRes::Fault(f),
    }
}

/// `is` computes `e` into `o`, from every state, using scratch registers
/// from `n` up to `n2`.
pub open spec fn exp_code_ok(e: Exp, is: Seq<Instr>, o: Opd, n: Reg, n2: Reg, mode: Mode) -> bool {
    &&& n <= n2
    &&& opd_below(o, n2)
    &&& forall|st: Env| #[trigger] computes(is, st, o, eval(e, st, mode), n, mode.width)
}

/// `is` computes `oa op ob` into `o` (operands below `n`), from every
/// state, using scratch registers from `n` up to `n2`.
pub open spec fn op_code_ok(op: BinOp, is: Seq<Instr>, oa: Opd, ob: Opd, o: Opd, n: Reg, n2: Reg, mode: Mode) -> bool {
    let w = mode.width;
    &&& n <= n2
    &&& opd_below(o, n2)
    &&& forall|st: Env| #[trigger]
        computes(is, st, o, eval_binop(op, opd_val(oa, st, w), opd_val(ob, st, w), mode), n, w)
}

// ===== operator code =================================================================

/// Code for `+ - *`: an instruction without `nsw` when overflow wraps; the
/// overflow intrinsic and a guard when it traps.
pub open spec fn arith_seq(aop: Arith, oa: Opd, ob: Opd, d: Reg, mode: Mode) -> Seq<Instr> {
    match mode.overflow {
        Overflow::Wrap => seq![Instr::Bin(aop, d, oa, ob)],
        Overflow::Trap => seq![
            Instr::BinOvf(aop, d, (d + 1) as Reg, oa, ob),
            Instr::Guard(Opd::Reg((d + 1) as Reg), Fault::Overflow),
        ],
    }
}

pub open spec fn arith_of(op: BinOp, aop: Arith) -> bool {
    ||| op == BinOp::Add && aop == Arith::Add
    ||| op == BinOp::Sub && aop == Arith::Sub
    ||| op == BinOp::Mul && aop == Arith::Mul
}

proof fn lemma_arith_code(op: BinOp, aop: Arith, oa: Opd, ob: Opd, d: Reg, n: Reg, mode: Mode)
    requires
        arith_of(op, aop),
        opd_below(oa, n),
        opd_below(ob, n),
        d >= n,
        d + 2 <= u32::MAX,
    ensures
        op_code_ok(op, arith_seq(aop, oa, ob, d, mode), oa, ob, Opd::Reg(d), n, (d + 2) as Reg, mode),
{
    hide(wrap);
    let w = mode.width;
    let c = arith_seq(aop, oa, ob, d, mode);
    assert forall|st: Env| #[trigger]
        computes(c, st, Opd::Reg(d), eval_binop(op, opd_val(oa, st, w), opd_val(ob, st, w), mode), n, w) by {
        let (x, y) = (opd_val(oa, st, w), opd_val(ob, st, w));
        let r = arith(aop, x, y);
        lemma_from_ends(c, st, w);
        lemma_wrap_in_range(r, w);
        match mode.overflow {
            Overflow::Wrap => {
                // { oa = x, ob = y }
                lemma_finish_wrap(r, mode);
                let s1 = rule_write(c, 0, d, wrap(r, w), st, st, n, w);
                // { d = wrap(x op y) }       = x op y, as the IR wraps
                lemma_from_ends(c, s1, w);
            },
            Overflow::Trap => {
                // { oa = x, ob = y }
                let ov = (d + 1) as Reg;
                let s1 = rule_write2(c, 0, d, wrap(r, w), ov, bool_val(!in_range(r, w)), st, st, n, w);
                // { d = wrap(x op y), ov = [x op y overflows] }
                rule_guard(c, 1, Opd::Reg(ov), Fault::Overflow, s1, w);
                // overflow: fault Overflow, as the IR does;  otherwise { d = x op y }
                lemma_from_ends(c, s1, w);
                if in_range(r, w) {
                    lemma_wrap_id(r, w);
                }
            },
        }
    }
}

pub open spec fn pred_of(op: BinOp, p: Pred) -> bool {
    ||| op == BinOp::Lt && p == Pred::Slt
    ||| op == BinOp::Le && p == Pred::Sle
    ||| op == BinOp::Eq && p == Pred::Eq
    ||| op == BinOp::Ne && p == Pred::Ne
}

proof fn lemma_cmp_code(op: BinOp, p: Pred, oa: Opd, ob: Opd, d: Reg, n: Reg, mode: Mode)
    requires
        pred_of(op, p),
        opd_below(oa, n),
        opd_below(ob, n),
        d >= n,
        d < u32::MAX,
    ensures
        op_code_ok(op, seq![Instr::Cmp(p, d, oa, ob)], oa, ob, Opd::Reg(d), n, (d + 1) as Reg, mode),
{
    hide(wrap);
    let w = mode.width;
    let c = seq![Instr::Cmp(p, d, oa, ob)];
    assert forall|st: Env| #[trigger]
        computes(c, st, Opd::Reg(d), eval_binop(op, opd_val(oa, st, w), opd_val(ob, st, w), mode), n, w) by {
        let (x, y) = (opd_val(oa, st, w), opd_val(ob, st, w));
        lemma_from_ends(c, st, w);
        // { oa = x, ob = y }
        let s1 = rule_write(c, 0, d, bool_val(pred(p, x, y)), st, st, n, w);
        // { d = [x p y] }
        lemma_from_ends(c, s1, w);
    }
}

/// `x / -1 == -x`.
proof fn lemma_trunc_div_neg_one(x: int)
    ensures
        trunc_div(x, -1) == -x,
{
    lemma_div_by_multiple(abs(x), 1);
}

/// `sdiv` is defined, and its quotient in range, for a divisor that is
/// neither `0` nor `-1`.
proof fn lemma_sdiv_safe(x: int, y: int, w: Width)
    requires
        in_range(x, w),
        in_range(y, w),
        y != 0,
        y != -1,
    ensures
        in_range(trunc_div(x, y), w),
{
    let h = modulus(w) / 2;
    if abs(y) == 1 {
        lemma_div_by_multiple(abs(x), 1);
    } else {
        lemma_div_is_ordered_by_denominator(abs(x), 2, abs(y));
        lemma_div_is_ordered(abs(x), h, 2);
        lemma_div_pos_is_pos(abs(x), abs(y));
    }
}

/// Code for `/`.  Registers from `d`:
///
/// ```text
///   z   = icmp eq b, 0          guard z: DivByZero
///   m   = icmp eq b, -1
///   b1  = select m, 1, b        neither 0 nor -1
///   q   = sdiv a, b1            defined
///   ng  = sub 0, a              (Trap: ssub.with.overflow 0, a -> ng, ov;
///                                      bad = select m, ov, 0;  guard bad: Overflow)
///   res = select m, ng, q
/// ```
///
/// `x / -1` is computed as `0 - x`, so `MIN / -1` wraps or traps like any
/// other overflow and `sdiv` never sees its undefined cases.
pub open spec fn div_seq(oa: Opd, ob: Opd, d: Reg, mode: Mode) -> Seq<Instr> {
    let (z, m, b1, q, ng, ov, bad, res) = (
        d,
        (d + 1) as Reg,
        (d + 2) as Reg,
        (d + 3) as Reg,
        (d + 4) as Reg,
        (d + 5) as Reg,
        (d + 6) as Reg,
        (d + 7) as Reg,
    );
    match mode.overflow {
        Overflow::Wrap => seq![
            Instr::Cmp(Pred::Eq, z, ob, Opd::Imm(0)),
            Instr::Guard(Opd::Reg(z), Fault::DivByZero),
            Instr::Cmp(Pred::Eq, m, ob, Opd::Imm(-1i64)),
            Instr::Select(b1, Opd::Reg(m), Opd::Imm(1), ob),
            Instr::SDiv(q, oa, Opd::Reg(b1)),
            Instr::Bin(Arith::Sub, ng, Opd::Imm(0), oa),
            Instr::Select(res, Opd::Reg(m), Opd::Reg(ng), Opd::Reg(q)),
        ],
        Overflow::Trap => seq![
            Instr::Cmp(Pred::Eq, z, ob, Opd::Imm(0)),
            Instr::Guard(Opd::Reg(z), Fault::DivByZero),
            Instr::Cmp(Pred::Eq, m, ob, Opd::Imm(-1i64)),
            Instr::Select(b1, Opd::Reg(m), Opd::Imm(1), ob),
            Instr::SDiv(q, oa, Opd::Reg(b1)),
            Instr::BinOvf(Arith::Sub, ng, ov, Opd::Imm(0), oa),
            Instr::Select(bad, Opd::Reg(m), Opd::Reg(ov), Opd::Imm(0)),
            Instr::Guard(Opd::Reg(bad), Fault::Overflow),
            Instr::Select(res, Opd::Reg(m), Opd::Reg(ng), Opd::Reg(q)),
        ],
    }
}

proof fn lemma_div_code(oa: Opd, ob: Opd, d: Reg, n: Reg, mode: Mode)
    requires
        opd_below(oa, n),
        opd_below(ob, n),
        d >= n,
        d + 8 <= u32::MAX,
    ensures
        op_code_ok(BinOp::Div, div_seq(oa, ob, d, mode), oa, ob, Opd::Reg((d + 7) as Reg), n, (d + 8) as Reg, mode),
{
    let w = mode.width;
    let c = div_seq(oa, ob, d, mode);
    let o = Opd::Reg((d + 7) as Reg);
    assert forall|st: Env| #[trigger]
        computes(c, st, o, eval_binop(BinOp::Div, opd_val(oa, st, w), opd_val(ob, st, w), mode), n, w) by {
        lemma_div_code_at(oa, ob, d, n, mode, st);
    }
}

/// Instructions 0-4 of the division code, for a divisor `y != 0`: the
/// zero check passes, and `q` gets `x / y1`, which is in range, where `y1`
/// is `y` with `-1` replaced by `1`.
proof fn lemma_div_head(oa: Opd, ob: Opd, d: Reg, n: Reg, mode: Mode, st: Env) -> (s4: Env)
    requires
        opd_below(oa, n),
        opd_below(ob, n),
        d >= n,
        d + 8 <= u32::MAX,
        opd_val(ob, st, mode.width) != 0,
    ensures
        ({
            let w = mode.width;
            let c = div_seq(oa, ob, d, mode);
            let (x, y) = (opd_val(oa, st, w), opd_val(ob, st, w));
            let y1 = if y == -1 { 1 } else { y };
            &&& run(c, st, w) == run(from(c, 5), s4, w)
            &&& read_temp(s4, (d + 1) as Reg, w) == bool_val(y == -1)
            &&& read_temp(s4, (d + 3) as Reg, w) == trunc_div(x, y1)
            &&& in_range(trunc_div(x, y1), w)
            &&& opd_val(oa, s4, w) == x
            &&& agree(st, s4, n, w)
        }),
{
    hide(wrap);
    let w = mode.width;
    let c = div_seq(oa, ob, d, mode);
    let (z, m, b1, q) = (d, (d + 1) as Reg, (d + 2) as Reg, (d + 3) as Reg);
    let (x, y) = (opd_val(oa, st, w), opd_val(ob, st, w));
    lemma_opd_in_range(oa, st, w);
    lemma_opd_in_range(ob, st, w);
    lemma_from_ends(c, st, w);
    // { oa = x, ob = y, y != 0 }
    lemma_small_imms(st, w);
    let s1 = rule_write(c, 0, z, bool_val(y == 0), st, st, n, w);
    // { z = 0 }
    rule_guard(c, 1, Opd::Reg(z), Fault::DivByZero, s1, w);
    // (the guard passes)
    lemma_small_imms(s1, w);
    let s2 = rule_write(c, 2, m, bool_val(y == -1), st, s1, n, w);
    // { m = [y = -1] }
    let y1 = if y == -1 { 1 } else { y };
    lemma_small_imms(s2, w);
    let s3 = rule_write(c, 3, b1, y1, st, s2, n, w);
    // { b1 = y1 },  which is neither 0 nor -1
    lemma_sdiv_safe(x, y1, w);
    let s4 = rule_write(c, 4, q, trunc_div(x, y1), st, s3, n, w);
    // { q = x / y1 },  x / y1 in range     (sdiv is defined)
    s4
}

/// The division code computes `x / y`, faulting on `y = 0` and, when
/// overflow traps, on `MIN / -1`.
proof fn lemma_div_code_at(oa: Opd, ob: Opd, d: Reg, n: Reg, mode: Mode, st: Env)
    requires
        opd_below(oa, n),
        opd_below(ob, n),
        d >= n,
        d + 8 <= u32::MAX,
    ensures
        ({
            let w = mode.width;
            computes(
                div_seq(oa, ob, d, mode),
                st,
                Opd::Reg((d + 7) as Reg),
                eval_binop(BinOp::Div, opd_val(oa, st, w), opd_val(ob, st, w), mode),
                n,
                w,
            )
        }),
{
    hide(wrap);
    let w = mode.width;
    let c = div_seq(oa, ob, d, mode);
    let (z, m, q, ng, ov, bad, res) = (
        d,
        (d + 1) as Reg,
        (d + 3) as Reg,
        (d + 4) as Reg,
        (d + 5) as Reg,
        (d + 6) as Reg,
        (d + 7) as Reg,
    );
    let (x, y) = (opd_val(oa, st, w), opd_val(ob, st, w));
    if y == 0 {
        // { ob = 0 }
        lemma_from_ends(c, st, w);
        lemma_small_imms(st, w);
        let s1 = rule_write(c, 0, z, 1, st, st, n, w);
        // { z = 1 }
        rule_guard(c, 1, Opd::Reg(z), Fault::DivByZero, s1, w);
        // fault DivByZero, as the IR does
        return;
    }
    let s4 = lemma_div_head(oa, ob, d, n, mode, st);
    // { oa = x, m = [y = -1], q = x / y1 },  x / y1 in range
    lemma_opd_in_range(oa, st, w);
    lemma_trunc_div_neg_one(x);
    lemma_wrap_in_range(-x, w);
    if in_range(-x, w) {
        lemma_wrap_id(-x, w);
    }
    lemma_small_imms(s4, w);
    match mode.overflow {
        Overflow::Wrap => {
            let s5 = rule_write(c, 5, ng, wrap(-x, w), st, s4, n, w);
            // { ng = wrap(-x) }
            let v = if y == -1 { wrap(-x, w) } else { trunc_div(x, y) };
            let s6 = rule_write(c, 6, res, v, st, s5, n, w);
            // { res = (y = -1 ? wrap(-x) : x / y) }  = x / y wrapped, as in the IR
            lemma_from_ends(c, s6, w);
            lemma_finish_wrap(trunc_div(x, y), mode);
        },
        Overflow::Trap => {
            let s5 = rule_write2(c, 5, ng, wrap(-x, w), ov, bool_val(!in_range(-x, w)), st, s4, n, w);
            // { ng = wrap(-x), ov = [-x overflows] }
            let bv = if y == -1 { bool_val(!in_range(-x, w)) } else { 0 };
            lemma_small_imms(s5, w);
            let s6 = rule_write(c, 6, bad, bv, st, s5, n, w);
            // { bad = [y = -1 and -x overflows] }
            rule_guard(c, 7, Opd::Reg(bad), Fault::Overflow, s6, w);
            // bad: fault Overflow, as the IR does for MIN / -1
            if bv == 0 {
                let v = if y == -1 { -x } else { trunc_div(x, y) };
                let s7 = rule_write(c, 8, res, v, st, s6, n, w);
                // { res = x / y }, as in the IR
                lemma_from_ends(c, s7, w);
            }
        },
    }
}

/// Code for `mem[a]`: the code for `a`, then a load.
proof fn lemma_mem_code(a: Exp, ia: Seq<Instr>, oa: Opd, d: Reg, n: Reg, n1: Reg, mode: Mode)
    requires
        exp_code_ok(a, ia, oa, n, n1, mode),
        d >= n1,
        d < u32::MAX,
    ensures
        exp_code_ok(Exp::Mem(Box::new(a)), ia + seq![Instr::Load(d, oa)], Opd::Reg(d), n, (d + 1) as Reg, mode),
{
    let w = mode.width;
    let c = seq![Instr::Load(d, oa)];
    let is = ia + c;
    assert forall|st: Env| #[trigger]
        computes(is, st, Opd::Reg(d), eval(Exp::Mem(Box::new(a)), st, mode), n, w) by {
        lemma_run_append(ia, c, st, w);
        assert(computes(ia, st, oa, eval(a, st, mode), n, w));
        if let Ev::Val(x) = eval(a, st, mode) {
            let s1 = run(ia, st, w)->Ok_0;
            // { oa = x, agree(st, ·, n) }
            if s1.mem.dom().contains(x as i64) {
                lemma_wrap_in_range(s1.mem[x as i64] as int, w);
            }
            lemma_from_ends(c, s1, w);
            let s2 = rule_write(c, 0, d, read_mem(s1, x, w), st, s1, n, w);
            // { d = mem[x] }
            lemma_from_ends(c, s2, w);
        }
    }
}

/// Code for `a op b`: the code for `a`, then for `b`, then for `op`.  The
/// code for `b` uses scratch registers above `a`'s result, so it keeps it.
proof fn lemma_bin_code(
    op: BinOp,
    a: Exp,
    b: Exp,
    ia: Seq<Instr>,
    ib: Seq<Instr>,
    iop: Seq<Instr>,
    oa: Opd,
    ob: Opd,
    o: Opd,
    n: Reg,
    n1: Reg,
    n2: Reg,
    n3: Reg,
    mode: Mode,
)
    requires
        exp_below(b, n),
        exp_code_ok(a, ia, oa, n, n1, mode),
        exp_code_ok(b, ib, ob, n1, n2, mode),
        op_code_ok(op, iop, oa, ob, o, n2, n3, mode),
    ensures
        exp_code_ok(mk_bin(op, a, b), ia + ib + iop, o, n, n3, mode),
{
    let w = mode.width;
    let is = ia + ib + iop;
    assert forall|st: Env| #[trigger] computes(is, st, o, eval(mk_bin(op, a, b), st, mode), n, w) by {
        lemma_run_append(ia + ib, iop, st, w);
        lemma_run_append(ia, ib, st, w);
        assert(computes(ia, st, oa, eval(a, st, mode), n, w));
        if let Ev::Val(x) = eval(a, st, mode) {
            let s1 = run(ia, st, w)->Ok_0;
            // { oa = x, agree(st, ·, n) }
            lemma_eval_agree(b, st, s1, n, mode);
            assert(computes(ib, s1, ob, eval(b, s1, mode), n1, w));
            if let Ev::Val(y) = eval(b, st, mode) {
                let s2 = run(ib, s1, w)->Ok_0;
                // { oa = x (it is below n1), ob = y, agree(st, ·, n) }
                assert(opd_val(oa, s2, w) == x) by {
                    if let Opd::Reg(r) = oa {
                        assert(read_temp(s1, r, w) == read_temp(s2, r, w));
                    }
                }
                lemma_agree_mono(s1, s2, n1, n, w);
                lemma_agree_trans(st, s1, s2, n, w);
                assert(computes(iop, s2, o, eval_binop(op, x, y, mode), n2, w));
                if let Ev::Val(v) = eval_binop(op, x, y, mode) {
                    // { o = x op y }
                    let s3 = run(iop, s2, w)->Ok_0;
                    lemma_agree_mono(s2, s3, n2, n, w);
                    lemma_agree_trans(st, s2, s3, n, w);
                }
            }
        }
    }
}

// ===== the expression compiler =========================================================

pub struct ExpCode {
    pub instrs: Vec<Instr>,
    pub opd: Opd,
    /// First scratch register not used.
    pub next: Reg,
}

/// Code for an operator on operands below `n`, with scratch registers
/// from `d >= n` up.
#[allow(unused_variables)] // `n` appears only in the contract
fn op_code(op: BinOp, oa: Opd, ob: Opd, d: Reg, n: Reg, mode: Mode) -> (r: Option<(Vec<Instr>, Opd, Reg)>)
    requires
        opd_below(oa, n),
        opd_below(ob, n),
        d >= n,
    ensures
        r matches Some((is, o, n2)) ==> op_code_ok(op, is@, oa, ob, o, n, n2, mode),
{
    if d > u32::MAX - 8 {
        return None;
    }
    let mut is = Vec::new();
    let aop = match op {
        BinOp::Add => Some(Arith::Add),
        BinOp::Sub => Some(Arith::Sub),
        BinOp::Mul => Some(Arith::Mul),
        _ => None,
    };
    if let Some(aop) = aop {
        match mode.overflow {
            Overflow::Wrap => is.push(Instr::Bin(aop, d, oa, ob)),
            Overflow::Trap => {
                is.push(Instr::BinOvf(aop, d, d + 1, oa, ob));
                is.push(Instr::Guard(Opd::Reg(d + 1), Fault::Overflow));
            },
        }
        proof {
            assert(is@ =~= arith_seq(aop, oa, ob, d, mode));
            lemma_arith_code(op, aop, oa, ob, d, n, mode);
        }
        Some((is, Opd::Reg(d), d + 2))
    } else if matches!(op, BinOp::Div) {
        is.push(Instr::Cmp(Pred::Eq, d, ob, Opd::Imm(0)));
        is.push(Instr::Guard(Opd::Reg(d), Fault::DivByZero));
        is.push(Instr::Cmp(Pred::Eq, d + 1, ob, Opd::Imm(-1)));
        is.push(Instr::Select(d + 2, Opd::Reg(d + 1), Opd::Imm(1), ob));
        is.push(Instr::SDiv(d + 3, oa, Opd::Reg(d + 2)));
        match mode.overflow {
            Overflow::Wrap => is.push(Instr::Bin(Arith::Sub, d + 4, Opd::Imm(0), oa)),
            Overflow::Trap => {
                is.push(Instr::BinOvf(Arith::Sub, d + 4, d + 5, Opd::Imm(0), oa));
                is.push(Instr::Select(d + 6, Opd::Reg(d + 1), Opd::Reg(d + 5), Opd::Imm(0)));
                is.push(Instr::Guard(Opd::Reg(d + 6), Fault::Overflow));
            },
        }
        is.push(Instr::Select(d + 7, Opd::Reg(d + 1), Opd::Reg(d + 4), Opd::Reg(d + 3)));
        proof {
            assert(is@ =~= div_seq(oa, ob, d, mode));
            lemma_div_code(oa, ob, d, n, mode);
        }
        Some((is, Opd::Reg(d + 7), d + 8))
    } else {
        let p = match op {
            BinOp::Lt => Pred::Slt,
            BinOp::Le => Pred::Sle,
            BinOp::Eq => Pred::Eq,
            _ => Pred::Ne,
        };
        is.push(Instr::Cmp(p, d, oa, ob));
        proof {
            assert(is@ =~= seq![Instr::Cmp(p, d, oa, ob)]);
            lemma_cmp_code(op, p, oa, ob, d, n, mode);
        }
        Some((is, Opd::Reg(d), d + 1))
    }
}

/// Compile `e` with scratch registers from `n` up; `None` if registers run
/// out.
pub fn compile_exp(e: &Exp, n: Reg, mode: Mode) -> (r: Option<ExpCode>)
    requires
        exp_below(*e, n),
    ensures
        r matches Some(c) ==> exp_code_ok(*e, c.instrs@, c.opd, n, c.next, mode),
    decreases *e,
{
    match e {
        Exp::Const(c) => Some(ExpCode { instrs: Vec::new(), opd: Opd::Imm(*c), next: n }),
        Exp::Temp(t) => Some(ExpCode { instrs: Vec::new(), opd: Opd::Reg(*t), next: n }),
        Exp::Mem(a) => {
            let ca = compile_exp(a, n, mode)?;
            if ca.next == u32::MAX {
                return None;
            }
            let d = ca.next;
            proof {
                lemma_mem_code(**a, ca.instrs@, ca.opd, d, n, ca.next, mode);
            }
            let ghost ia = ca.instrs@;
            let mut is = ca.instrs;
            is.push(Instr::Load(d, ca.opd));
            proof {
                assert(is@ =~= ia + seq![Instr::Load(d, ca.opd)]);
            }
            Some(ExpCode { instrs: is, opd: Opd::Reg(d), next: d + 1 })
        },
        Exp::BinOp(op, a, b) => {
            let ca = compile_exp(a, n, mode)?;
            proof {
                lemma_exp_below_mono(**b, n, ca.next);
            }
            let cb = compile_exp(b, ca.next, mode)?;
            let (iop, o, n3) = op_code(*op, ca.opd, cb.opd, cb.next, cb.next, mode)?;
            proof {
                lemma_bin_code(*op, **a, **b, ca.instrs@, cb.instrs@, iop@, ca.opd, cb.opd, o, n, ca.next, cb.next, n3, mode);
                assert(*e == mk_bin(*op, **a, **b));
            }
            let ghost all = ca.instrs@ + cb.instrs@ + iop@;
            let mut is = ca.instrs;
            let mut ib = cb.instrs;
            let mut iop = iop;
            is.append(&mut ib);
            is.append(&mut iop);
            proof {
                assert(is@ =~= all);
            }
            Some(ExpCode { instrs: is, opd: o, next: n3 })
        },
    }
}

// ===== straight-line statements ==========================================================

/// Statements without control flow: they compile to one basic block.
pub open spec fn straight(s: Stm) -> bool
    decreases s,
{
    match s {
        Stm::Nop => true,
        Stm::Move(_, _) => true,
        Stm::Store(_, _) => true,
        Stm::Seq(a, b) => straight(*a) && straight(*b),
        _ => false,
    }
}

/// The Hoare triple of statement code, for an IR state `env` and a machine
/// state `st` that agree below `base`:
///
/// - if `s` ends in `env2`:   `{ st } is { agree(env2, ·, base) }`
/// - if `s` faults with `f`:  `{ st } is { fault f }`
///
/// Straight-line code neither breaks, exits nor times out.
pub open spec fn stm_code_ok_at(
    s: Stm,
    is: Seq<Instr>,
    base: Reg,
    mode: Mode,
    env: Env,
    st: Env,
    f: nat,
    fs: Seq<Fun>,
) -> bool {
    let w = mode.width;
    match exec(s, env, f, mode, fs) {
        Outcome::Done(env2) => run(is, st, w) is Ok && agree(env2, run(is, st, w)->Ok_0, base, w),
        Outcome::Fault(e, _) => run(is, st, w) == LRes::Fault(e),
        Outcome::Break(_, _) => false,
        Outcome::Exit(_, _) => false,
        Outcome::Timeout(_) => false,
    }
}

pub open spec fn stm_code_ok(s: Stm, is: Seq<Instr>, base: Reg, mode: Mode) -> bool {
    forall|env: Env, st: Env, f: nat, fs: Seq<Fun>|
        agree(env, st, base, mode.width) ==> #[trigger] stm_code_ok_at(s, is, base, mode, env, st, f, fs)
}

/// `t := e`: the code for `e`, then a copy into `t`.
proof fn lemma_move_code(t: Temp, e: Exp, ie: Seq<Instr>, o: Opd, base: Reg, n2: Reg, mode: Mode)
    requires
        t < base,
        exp_below(e, base),
        exp_code_ok(e, ie, o, base, n2, mode),
    ensures
        stm_code_ok(Stm::Move(t, e), ie + seq![Instr::Mov(t, o)], base, mode),
{
    let w = mode.width;
    let c = seq![Instr::Mov(t, o)];
    let is = ie + c;
    assert forall|env: Env, st: Env, f: nat, fs: Seq<Fun>| agree(env, st, base, w) implies #[trigger] stm_code_ok_at(
        Stm::Move(t, e),
        is,
        base,
        mode,
        env,
        st,
        f,
        fs,
    ) by {
        lemma_run_append(ie, c, st, w);
        lemma_eval_agree(e, env, st, base, mode);
        assert(computes(ie, st, o, eval(e, st, mode), base, w));
        if let Ev::Val(v) = eval(e, env, mode) {
            let s1 = run(ie, st, w)->Ok_0;
            // { o = v, agree(env, ·, base) }
            lemma_agree_trans(env, st, s1, base, w);
            lemma_run_one(c[0], s1, w);
            // { t = v }: agrees with the IR's  env[t := v]
            lemma_agree_set_both(env, s1, t, v, base, w);
        }
    }
}

/// `mem[a] := v`: the code for `a`, then for `v`, then a store.
proof fn lemma_store_code(
    a: Exp,
    v: Exp,
    ia: Seq<Instr>,
    iv: Seq<Instr>,
    oa: Opd,
    ov: Opd,
    base: Reg,
    n1: Reg,
    n2: Reg,
    mode: Mode,
)
    requires
        exp_below(a, base),
        exp_below(v, base),
        exp_code_ok(a, ia, oa, base, n1, mode),
        exp_code_ok(v, iv, ov, n1, n2, mode),
    ensures
        stm_code_ok(Stm::Store(a, v), ia + iv + seq![Instr::Store(oa, ov)], base, mode),
{
    let w = mode.width;
    let c = seq![Instr::Store(oa, ov)];
    let is = ia + iv + c;
    assert forall|env: Env, st: Env, f: nat, fs: Seq<Fun>| agree(env, st, base, w) implies #[trigger] stm_code_ok_at(
        Stm::Store(a, v),
        is,
        base,
        mode,
        env,
        st,
        f,
        fs,
    ) by {
        lemma_run_append(ia + iv, c, st, w);
        lemma_run_append(ia, iv, st, w);
        lemma_eval_agree(a, env, st, base, mode);
        assert(computes(ia, st, oa, eval(a, st, mode), base, w));
        if let Ev::Val(x) = eval(a, env, mode) {
            let s1 = run(ia, st, w)->Ok_0;
            // { oa = x, agree(env, ·, base) }
            lemma_agree_trans(env, st, s1, base, w);
            lemma_eval_agree(v, env, s1, base, mode);
            assert(computes(iv, s1, ov, eval(v, s1, mode), n1, w));
            if let Ev::Val(y) = eval(v, env, mode) {
                let s2 = run(iv, s1, w)->Ok_0;
                // { oa = x, ov = y, agree(env, ·, base) }
                assert(opd_val(oa, s2, w) == x) by {
                    if let Opd::Reg(r) = oa {
                        assert(read_temp(s1, r, w) == read_temp(s2, r, w));
                    }
                }
                lemma_agree_mono(s1, s2, n1, base, w);
                lemma_agree_trans(env, s1, s2, base, w);
                lemma_run_one(c[0], s2, w);
                // { mem[x] = y }: agrees with the IR's  env.mem[x := y]
                lemma_agree_store_both(env, s2, x, y, base, w);
            }
        }
    }
}

/// `a; b`: the code for `a`, then for `b`.
proof fn lemma_seq_code(a: Stm, b: Stm, ia: Seq<Instr>, ib: Seq<Instr>, base: Reg, mode: Mode)
    requires
        stm_code_ok(a, ia, base, mode),
        stm_code_ok(b, ib, base, mode),
    ensures
        stm_code_ok(Stm::Seq(Box::new(a), Box::new(b)), ia + ib, base, mode),
{
    let w = mode.width;
    let s = Stm::Seq(Box::new(a), Box::new(b));
    let is = ia + ib;
    assert forall|env: Env, st: Env, f: nat, fs: Seq<Fun>| agree(env, st, base, w) implies #[trigger] stm_code_ok_at(
        s,
        is,
        base,
        mode,
        env,
        st,
        f,
        fs,
    ) by {
        lemma_run_append(ia, ib, st, w);
        assert(stm_code_ok_at(a, ia, base, mode, env, st, f, fs));
        if let Outcome::Done(env1) = exec(a, env, f, mode, fs) {
            let s1 = run(ia, st, w)->Ok_0;
            // { agree(env1, ·, base) }
            assert(stm_code_ok_at(b, ib, base, mode, env1, s1, f, fs));
        }
    }
}

/// Compile a straight-line statement whose temporaries are below `base`,
/// with scratch registers from `base` up.
pub fn compile_stm(s: &Stm, base: Reg, mode: Mode) -> (r: Option<Vec<Instr>>)
    requires
        straight(*s),
        stm_below(*s, base),
    ensures
        r matches Some(is) ==> stm_code_ok(*s, is@, base, mode),
    decreases *s,
{
    match s {
        Stm::Nop => Some(Vec::new()),
        Stm::Move(t, e) => {
            let ce = compile_exp(e, base, mode)?;
            proof {
                lemma_move_code(*t, *e, ce.instrs@, ce.opd, base, ce.next, mode);
            }
            let ghost ie = ce.instrs@;
            let mut is = ce.instrs;
            is.push(Instr::Mov(*t, ce.opd));
            proof {
                assert(is@ =~= ie + seq![Instr::Mov(*t, ce.opd)]);
            }
            Some(is)
        },
        Stm::Store(a, v) => {
            let ca = compile_exp(a, base, mode)?;
            proof {
                lemma_exp_below_mono(*v, base, ca.next);
            }
            let cv = compile_exp(v, ca.next, mode)?;
            proof {
                lemma_store_code(*a, *v, ca.instrs@, cv.instrs@, ca.opd, cv.opd, base, ca.next, cv.next, mode);
            }
            let ghost all = ca.instrs@ + cv.instrs@ + seq![Instr::Store(ca.opd, cv.opd)];
            let mut is = ca.instrs;
            let mut iv = cv.instrs;
            is.append(&mut iv);
            is.push(Instr::Store(ca.opd, cv.opd));
            proof {
                assert(is@ =~= all);
            }
            Some(is)
        },
        Stm::Seq(a, b) => {
            let ia = compile_stm(a, base, mode)?;
            let ib = compile_stm(b, base, mode)?;
            proof {
                lemma_seq_code(**a, **b, ia@, ib@, base, mode);
            }
            let ghost all = ia@ + ib@;
            let mut is = ia;
            let mut ib = ib;
            is.append(&mut ib);
            proof {
                assert(is@ =~= all);
            }
            Some(is)
        },
        _ => None,
    }
}

// ===== whole straight-line programs ======================================================

fn max_reg(x: Reg, y: Reg) -> (r: Reg)
    ensures
        r >= x,
        r >= y,
{
    if x < y { y } else { x }
}

/// A register bound for the temporaries of `e`.
fn exp_bound(e: &Exp) -> (r: Option<Reg>)
    ensures
        r matches Some(n) ==> exp_below(*e, n),
    decreases *e,
{
    match e {
        Exp::Const(_) => Some(0),
        Exp::Temp(t) => if *t < u32::MAX { Some(*t + 1) } else { None },
        Exp::Mem(a) => exp_bound(a),
        Exp::BinOp(_, a, b) => {
            let (x, y) = (exp_bound(a)?, exp_bound(b)?);
            let m = max_reg(x, y);
            proof {
                lemma_exp_below_mono(**a, x, m);
                lemma_exp_below_mono(**b, y, m);
            }
            Some(m)
        },
    }
}

/// A register bound for the temporaries of a straight-line `s`.
fn stm_bound(s: &Stm) -> (r: Option<Reg>)
    ensures
        r matches Some(n) ==> straight(*s) ==> stm_below(*s, n),
    decreases *s,
{
    match s {
        Stm::Move(t, e) => {
            let x = exp_bound(e)?;
            if *t == u32::MAX {
                return None;
            }
            let m = max_reg(x, *t + 1);
            proof {
                lemma_exp_below_mono(*e, x, m);
            }
            Some(m)
        },
        Stm::Store(a, v) => {
            let (x, y) = (exp_bound(a)?, exp_bound(v)?);
            let m = max_reg(x, y);
            proof {
                lemma_exp_below_mono(*a, x, m);
                lemma_exp_below_mono(*v, y, m);
            }
            Some(m)
        },
        Stm::Seq(a, b) => {
            let (x, y) = (stm_bound(a)?, stm_bound(b)?);
            let m = max_reg(x, y);
            proof {
                if straight(*s) {
                    lemma_stm_below_mono(**a, x, m);
                    lemma_stm_below_mono(**b, y, m);
                }
            }
            Some(m)
        },
        _ => Some(0),
    }
}

/// The compiled block of a straight-line program.
pub struct Block {
    pub instrs: Vec<Instr>,
    /// The program's temporaries are the registers below `base`.
    pub base: Reg,
}

/// Compile a straight-line program to one basic block.
pub fn compile_block(s: &Stm, mode: Mode) -> (r: Option<Block>)
    requires
        straight(*s),
    ensures
        r matches Some(b) ==> stm_code_ok(*s, b.instrs@, b.base, mode),
{
    let base = stm_bound(s)?;
    let instrs = compile_stm(s, base, mode)?;
    Some(Block { instrs, base })
}

/// **Correctness of the block.**  Started from the IR's state, the block
/// never has undefined behaviour; it ends in a state that reads the same
/// values as the IR's from every temporary and has the same memory, or
/// faults with the same error.
pub proof fn theorem_block_correct(s: Stm, b: Block, mode: Mode, env: Env, f: nat, fs: Seq<Fun>)
    requires stm_code_ok(s, b.instrs@, b.base, mode),
    ensures
        run(b.instrs@, env, mode.width) != LRes::UB,
        exec(s, env, f, mode, fs) is Done ==> run(b.instrs@, env, mode.width) is Ok && agree(
            exec(s, env, f, mode, fs)->Done_0,
            run(b.instrs@, env, mode.width)->Ok_0,
            b.base,
            mode.width,
        ),
        exec(s, env, f, mode, fs) is Fault ==> run(b.instrs@, env, mode.width) == LRes::Fault(
            exec(s, env, f, mode, fs)->Fault_0,
        ),
{
    assert(stm_code_ok_at(s, b.instrs@, b.base, mode, env, env, f, fs));
}

} // verus!
