//! Verified translation from the IR to the LLVM model (`lir`).
//!
//! This part covers expressions that do not read memory: integer
//! expressions, pointer expressions (`nil`, pointer temporaries and string
//! literals) and comparisons of pointers; and straight-line statements
//! (`Nop`, `Move`, `PMove`, `Seq`), which become one basic block.  The
//! proof shows that the block computes what the IR computes, faults where
//! the IR faults, and never reaches LLVM's undefined behaviour.  Memory
//! comes later; `exp_below`, `pexp_below` and `stm_below` are false for
//! code that reads or writes it, so it is never compiled.
//!
//! The IR's temporaries are the registers below `base`, integer temporary
//! `t` in integer register `t` and pointer temporary `x` in pointer
//! register `x`; an expression's intermediate values go to fresh scratch
//! registers from `base` up, which every statement reuses.
//!
//! The proofs are Hoare-style.  Correctness of a piece of code is a triple
//! (`computes`, `pcomputes`, `exp_code_ok`, `pexp_code_ok`,
//! `stm_code_ok`); instructions are reasoned
//! about with three rules (`rule_write`, `rule_write2`, `rule_guard`); and
//! the operator proofs are proof outlines: one rule per instruction, with
//! the assertion that holds after it in a comment.
//!
//! The triples for IR code start from a machine state that agrees with a
//! well-typed state of the IR (`agree`, `layout.rs`), for every
//! certificate `cert` under which the code is well-typed and every heap
//! typing `ht`.  Expression code then computes the IR's value; statement
//! code ends in a state that agrees with the IR's, for a heap typing that
//! extends `ht` (`agree_grown`).
//!
//! The operator proofs keep `wrap` folded (`hide(wrap)`): its definition
//! is a `%` by a modulus that depends on `W`, and unfolding it at every
//! intermediate state makes them slow and sensitive to unrelated changes
//! in the query.  What they need to know about `wrap` comes from lemmas
//! such as `lemma_wrap_id` and `lemma_wrap_in_range`.
use crate::ir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::layout::*;
use crate::lir::*;
use crate::sem::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::shape::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::shape_sound::*;
#[allow(unused_imports)] // used only in specifications and proofs
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

// ===== registers ========================================================

/// All temporaries of `e` are below `n`, and `e` does not read memory
/// (which code generation does not handle yet).
pub open spec fn exp_below(e: Exp, n: Reg) -> bool
    decreases e,
{
    match e {
        Exp::Const(_) => true,
        Exp::Temp(t) => t < n,
        Exp::BinOp(_, a, b) => exp_below(*a, n) && exp_below(*b, n),
        Exp::Load(_) => false,
        Exp::PtrEq(p, q) => pexp_below(*p, n) && pexp_below(*q, n),
    }
}

/// All temporaries of `p` are below `n`, and `p` does not read memory.
pub open spec fn pexp_below(p: PExp, n: Reg) -> bool {
    match p {
        PExp::Temp(x) => x < n,
        PExp::Load(_) => false,
        _ => true,
    }
}

/// An integer argument below `n`; pointers are not handled yet.
pub open spec fn arg_below(a: Arg, n: Reg) -> bool {
    match a {
        Arg::Int(e) => exp_below(e, n),
        Arg::Ptr(_) => false,
    }
}

pub open spec fn args_below(a: Args, n: Reg) -> bool
    decreases a,
{
    match a {
        Args::Nil => true,
        Args::Cons(x, r) => arg_below(x, n) && args_below(*r, n),
    }
}

/// No result, or an integer temporary below `n`.
pub open spec fn dst_below(d: Option<Dst>, n: Reg) -> bool {
    match d {
        Some(Dst::Int(t)) => t < n,
        Some(Dst::Ptr(_)) => false,
        None => true,
    }
}

pub open spec fn stm_below(s: Stm, n: Reg) -> bool
    decreases s,
{
    match s {
        Stm::Nop => true,
        Stm::Move(t, e) => t < n && exp_below(e, n),
        Stm::PMove(x, p) => x < n && pexp_below(p, n),
        Stm::Store(_, _) => false,
        Stm::Seq(a, b) => stm_below(*a, n) && stm_below(*b, n),
        Stm::If(c, a, b) => {
            exp_below(c, n) && stm_below(*a, n) && stm_below(*b, n)
        },
        Stm::While(c, b) => exp_below(c, n) && stm_below(*b, n),
        Stm::Break(_) => true,
        Stm::Call(d, _, a) => dst_below(d, n) && args_below(a, n),
        Stm::RtCall(d, _, a) => dst_below(d, n) && args_below(a, n),
    }
}

pub open spec fn opd_below(o: Opd, n: Reg) -> bool {
    match o {
        Opd::Reg(r) => r < n,
        Opd::Imm(_) => true,
    }
}

pub open spec fn popd_below(o: POpd, n: Reg) -> bool {
    match o {
        POpd::Reg(r) => r < n,
        _ => true,
    }
}

pub proof fn lemma_exp_below_mono(e: Exp, n: Reg, m: Reg)
    requires
        exp_below(e, n),
        n <= m,
    ensures
        exp_below(e, m),
    decreases e,
{
    if let Exp::BinOp(_, a, b) = e {
        lemma_exp_below_mono(*a, n, m);
        lemma_exp_below_mono(*b, n, m);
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
    if let Args::Cons(x, r) = a {
        if let Arg::Int(e) = x {
            lemma_exp_below_mono(e, n, m);
        }
        lemma_args_below_mono(*r, n, m);
    }
}

pub proof fn lemma_stm_below_mono(s: Stm, n: Reg, m: Reg)
    requires
        stm_below(s, n),
        n <= m,
    ensures
        stm_below(s, m),
    decreases s,
{
    match s {
        Stm::Move(_, e) => lemma_exp_below_mono(e, n, m),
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

proof fn lemma_opd_in_range(o: Opd, st: LState, w: Width)
    ensures
        in_range(opd_val(o, st, w), w),
{
    match o {
        Opd::Reg(r) => {
            if st.ints.dom().contains(r) {
                lemma_wrap_in_range(st.ints[r] as int, w);
            }
        },
        Opd::Imm(c) => lemma_wrap_in_range(c as int, w),
    }
}

/// The immediates code generation uses read as themselves.
proof fn lemma_small_imms(st: LState, w: Width)
    ensures
        opd_val(Opd::Imm(0), st, w) == 0,
        opd_val(Opd::Imm(1), st, w) == 1,
        opd_val(Opd::Imm(-1i64), st, w) == -1,
{
    lemma_wrap_id(0, w);
    lemma_wrap_id(1, w);
    lemma_wrap_id(-1, w);
}

// ===== Hoare rules for instructions =====================================

/// `{ same_below(st0, ·, n) }  is[k] writes v to d
///  { d = v, same_below(st0, ·, n) }`
///
/// For any instruction whose effect is to write `v` to a scratch register
/// `d >= n`: afterwards `d` reads `v`, every other register reads as
/// before, the heap and the world are unchanged, and so are operands below
/// `n`.
proof fn rule_write(
    is: Seq<Instr>,
    k: int,
    d: Reg,
    v: int,
    st0: LState,
    st: LState,
    n: Reg,
    w: Width,
) -> (st2: LState)
    requires
        0 <= k < is.len(),
        step(is[k], st, w) == LRes::Ok(set_reg(st, d, v)),
        in_range(v, w),
        d >= n,
        same_below(st0, st, n, w),
    ensures
        run(from(is, k), st, w) == run(from(is, k + 1), st2, w),
        read_reg(st2, d, w) == v,
        forall|r: Reg|
            r != d ==> #[trigger] read_reg(st2, r, w) == read_reg(st, r, w),
        forall|o: Opd| opd_below(o, n) ==> #[trigger] opd_val(o, st2, w)
            == opd_val(o, st, w),
        same_below(st0, st2, n, w),
{
    lemma_run_from(is, k, st, w);
    lemma_wrap_id(v, w);
    lemma_set_reg(st, d, v, w);
    let st2 = set_reg(st, d, v);
    assert forall|r: Reg| r < n implies #[trigger] read_reg(st0, r, w)
        == read_reg(st2, r, w) by {
        assert(read_reg(st0, r, w) == read_reg(st, r, w));
    }
    assert forall|r: Reg| r < n implies #[trigger] read_preg(st0, r)
        == read_preg(st2, r) by {
        assert(read_preg(st0, r) == read_preg(st, r));
    }
    st2
}

/// `{ same_below(st0, ·, n) }  is[k] writes v to d, v2 to d2
///  { d = v, d2 = v2, same_below(st0, ·, n) }`
proof fn rule_write2(
    is: Seq<Instr>,
    k: int,
    d: Reg,
    v: int,
    d2: Reg,
    v2: int,
    st0: LState,
    st: LState,
    n: Reg,
    w: Width,
) -> (st2: LState)
    requires
        0 <= k < is.len(),
        step(is[k], st, w) == LRes::Ok(set_reg(set_reg(st, d, v), d2, v2)),
        in_range(v, w),
        in_range(v2, w),
        d >= n,
        d2 >= n,
        d != d2,
        same_below(st0, st, n, w),
    ensures
        run(from(is, k), st, w) == run(from(is, k + 1), st2, w),
        read_reg(st2, d, w) == v,
        read_reg(st2, d2, w) == v2,
        forall|r: Reg|
            r != d && r != d2 ==> #[trigger] read_reg(st2, r, w) == read_reg(
                st,
                r,
                w,
            ),
        forall|o: Opd| opd_below(o, n) ==> #[trigger] opd_val(o, st2, w)
            == opd_val(o, st, w),
        same_below(st0, st2, n, w),
{
    lemma_run_from(is, k, st, w);
    lemma_wrap_id(v, w);
    lemma_wrap_id(v2, w);
    lemma_set_reg(st, d, v, w);
    lemma_set_reg(set_reg(st, d, v), d2, v2, w);
    let st2 = set_reg(set_reg(st, d, v), d2, v2);
    assert forall|r: Reg| r < n implies #[trigger] read_reg(st0, r, w)
        == read_reg(st2, r, w) by {
        assert(read_reg(st0, r, w) == read_reg(st, r, w));
    }
    assert forall|r: Reg| r < n implies #[trigger] read_preg(st0, r)
        == read_preg(st2, r) by {
        assert(read_preg(st0, r) == read_preg(st, r));
    }
    st2
}

/// `{ c = 0 } guard c, f { }`  and  `{ c != 0 } guard c, f { fault f }`
proof fn rule_guard(
    is: Seq<Instr>,
    k: int,
    c: Opd,
    f: Fault,
    st: LState,
    w: Width,
)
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

// ===== triples for code =================================================

/// The Hoare triple of code that computes a value, for one start state
/// `st`:
///
/// - if `r` is a value `v`:  `{ st } is { o = v, same_below(st, ·, n) }`
/// - if `r` is a fault `f`:  `{ st } is { fault f }`
///
/// Either way the code has no undefined behaviour.
pub open spec fn computes(
    is: Seq<Instr>,
    st: LState,
    o: Opd,
    r: Ev,
    n: Reg,
    w: Width,
) -> bool {
    match r {
        Ev::Val(v) => {
            &&& run(is, st, w) is Ok
            &&& opd_val(o, run(is, st, w)->Ok_0, w) == v
            &&& same_below(st, run(is, st, w)->Ok_0, n, w)
        },
        Ev::Err(f) => run(is, st, w) == LRes::Fault(f),
    }
}

/// From every machine state that agrees below `base` with a state of the
/// IR in which `e` is well-typed, `is` computes `e` into `o` and keeps the
/// registers below `n`.
pub open spec fn exp_computes(
    e: Exp,
    is: Seq<Instr>,
    o: Opd,
    base: Reg,
    n: Reg,
    mode: Mode,
) -> bool {
    let w = mode.width;
    forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        exp_ok(e, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
            ==> computes(is, st, o, eval(e, env, mode), n, w)
}

/// `is` computes `e` into `o` (`exp_computes`); the temporaries of `e` are
/// below `base`, and the scratch registers from `n` up to `n2`.
pub open spec fn exp_code_ok(
    e: Exp,
    is: Seq<Instr>,
    o: Opd,
    base: Reg,
    n: Reg,
    n2: Reg,
    mode: Mode,
) -> bool {
    &&& base <= n <= n2
    &&& opd_below(o, n2)
    &&& exp_computes(e, is, o, base, n, mode)
}

/// The Hoare triple of code that computes a pointer, for one start state
/// `st`:
///
/// - if `r` is a pointer `x`:  `{ st } is { o = x, same_below(st, ·, n) }`
/// - if `r` is a fault `f`:    `{ st } is { fault f }`
pub open spec fn pcomputes(
    is: Seq<Instr>,
    st: LState,
    o: POpd,
    r: PEv,
    n: Reg,
    w: Width,
) -> bool {
    match r {
        PEv::Val(x) => {
            &&& run(is, st, w) is Ok
            &&& popd_val(o, run(is, st, w)->Ok_0) == x
            &&& same_below(st, run(is, st, w)->Ok_0, n, w)
        },
        PEv::Err(f) => run(is, st, w) == LRes::Fault(f),
    }
}

/// Pointer expression `p` is well-typed: it is `nil`, or has a type.
pub open spec fn p_ok(p: PExp, c: Cert, n: nat, g: Seq<Ty>) -> bool {
    p is Nil || pty(p, c, n, g) is Some
}

/// From every machine state that agrees below `base` with a state of the
/// IR in which `p` is well-typed, `is` computes `p` into `o` and keeps the
/// registers below `n`.
pub open spec fn pexp_computes(
    p: PExp,
    is: Seq<Instr>,
    o: POpd,
    base: Reg,
    n: Reg,
    mode: Mode,
) -> bool {
    let w = mode.width;
    forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        p_ok(p, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
            ==> pcomputes(is, st, o, peval(p, env, mode), n, w)
}

/// `is` computes `p` into `o` (`pexp_computes`); the temporaries of `p`
/// are below `base`, and the scratch registers from `n` up to `n2`.
pub open spec fn pexp_code_ok(
    p: PExp,
    is: Seq<Instr>,
    o: POpd,
    base: Reg,
    n: Reg,
    n2: Reg,
    mode: Mode,
) -> bool {
    &&& base <= n <= n2
    &&& popd_below(o, n2)
    &&& pexp_computes(p, is, o, base, n, mode)
}

/// `is` computes `oa op ob` into `o` (operands below `n`), from every
/// state, using scratch registers from `n` up to `n2`.
pub open spec fn op_code_ok(
    op: BinOp,
    is: Seq<Instr>,
    oa: Opd,
    ob: Opd,
    o: Opd,
    n: Reg,
    n2: Reg,
    mode: Mode,
) -> bool {
    let w = mode.width;
    &&& n <= n2
    &&& opd_below(o, n2)
    &&& forall|st: LState| #[trigger]
        computes(
            is,
            st,
            o,
            eval_binop(op, opd_val(oa, st, w), opd_val(ob, st, w), mode),
            n,
            w,
        )
}

// ===== operator code ====================================================

/// Code for `+ - *`: an instruction without `nsw` when overflow wraps; the
/// overflow intrinsic and a guard when it traps.
pub open spec fn arith_seq(
    aop: Arith,
    oa: Opd,
    ob: Opd,
    d: Reg,
    mode: Mode,
) -> Seq<Instr> {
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

proof fn lemma_arith_code(
    op: BinOp,
    aop: Arith,
    oa: Opd,
    ob: Opd,
    d: Reg,
    n: Reg,
    mode: Mode,
)
    requires
        arith_of(op, aop),
        opd_below(oa, n),
        opd_below(ob, n),
        d >= n,
        d + 2 <= u32::MAX,
    ensures
        op_code_ok(
            op,
            arith_seq(aop, oa, ob, d, mode),
            oa,
            ob,
            Opd::Reg(d),
            n,
            (d + 2) as Reg,
            mode,
        ),
{
    hide(wrap);
    let w = mode.width;
    let c = arith_seq(aop, oa, ob, d, mode);
    assert forall|st: LState| #[trigger]
        computes(
            c,
            st,
            Opd::Reg(d),
            eval_binop(op, opd_val(oa, st, w), opd_val(ob, st, w), mode),
            n,
            w,
        ) by {
        let (x, y) = (opd_val(oa, st, w), opd_val(ob, st, w));
        let r = arith(aop, x, y);
        lemma_from_ends(c, st, w);
        lemma_wrap_in_range(r, w);
        lemma_same_refl(st, n, w);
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
                let b = bool_val(!in_range(r, w));
                let s1 = rule_write2(c, 0, d, wrap(r, w), ov, b, st, st, n, w);
                // { d = wrap(x op y), ov = [x op y overflows] }
                rule_guard(c, 1, Opd::Reg(ov), Fault::Overflow, s1, w);
                // overflow: fault Overflow, as the IR does;
                // otherwise { d = x op y }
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

proof fn lemma_cmp_code(
    op: BinOp,
    p: Pred,
    oa: Opd,
    ob: Opd,
    d: Reg,
    n: Reg,
    mode: Mode,
)
    requires
        pred_of(op, p),
        opd_below(oa, n),
        opd_below(ob, n),
        d >= n,
        d < u32::MAX,
    ensures
        op_code_ok(
            op,
            seq![Instr::Cmp(p, d, oa, ob)],
            oa,
            ob,
            Opd::Reg(d),
            n,
            (d + 1) as Reg,
            mode,
        ),
{
    hide(wrap);
    let w = mode.width;
    let c = seq![Instr::Cmp(p, d, oa, ob)];
    assert forall|st: LState| #[trigger]
        computes(
            c,
            st,
            Opd::Reg(d),
            eval_binop(op, opd_val(oa, st, w), opd_val(ob, st, w), mode),
            n,
            w,
        ) by {
        let (x, y) = (opd_val(oa, st, w), opd_val(ob, st, w));
        lemma_from_ends(c, st, w);
        lemma_same_refl(st, n, w);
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
///                                      bad = select m, ov, 0;
///                                      guard bad: Overflow)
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
        op_code_ok(
            BinOp::Div,
            div_seq(oa, ob, d, mode),
            oa,
            ob,
            Opd::Reg((d + 7) as Reg),
            n,
            (d + 8) as Reg,
            mode,
        ),
{
    let w = mode.width;
    let c = div_seq(oa, ob, d, mode);
    let o = Opd::Reg((d + 7) as Reg);
    assert forall|st: LState| #[trigger]
        computes(
            c,
            st,
            o,
            eval_binop(
                BinOp::Div,
                opd_val(oa, st, w),
                opd_val(ob, st, w),
                mode,
            ),
            n,
            w,
        ) by {
        lemma_div_code_at(oa, ob, d, n, mode, st);
    }
}

/// Instructions 0-4 of the division code, for a divisor `y != 0`: the
/// zero check passes, and `q` gets `x / y1`, which is in range, where `y1`
/// is `y` with `-1` replaced by `1`.
proof fn lemma_div_head(
    oa: Opd,
    ob: Opd,
    d: Reg,
    n: Reg,
    mode: Mode,
    st: LState,
) -> (s4: LState)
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
            let y1 = if y == -1 {
                1
            } else {
                y
            };
            &&& run(c, st, w) == run(from(c, 5), s4, w)
            &&& read_reg(s4, (d + 1) as Reg, w) == bool_val(y == -1)
            &&& read_reg(s4, (d + 3) as Reg, w) == trunc_div(x, y1)
            &&& in_range(trunc_div(x, y1), w)
            &&& opd_val(oa, s4, w) == x
            &&& same_below(st, s4, n, w)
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
    lemma_same_refl(st, n, w);
    // { oa = x, ob = y, y != 0 }
    lemma_small_imms(st, w);
    let s1 = rule_write(c, 0, z, bool_val(y == 0), st, st, n, w);
    // { z = 0 }
    rule_guard(c, 1, Opd::Reg(z), Fault::DivByZero, s1, w);
    // (the guard passes)
    lemma_small_imms(s1, w);
    let s2 = rule_write(c, 2, m, bool_val(y == -1), st, s1, n, w);
    // { m = [y = -1] }
    let y1 = if y == -1 {
        1
    } else {
        y
    };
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
proof fn lemma_div_code_at(
    oa: Opd,
    ob: Opd,
    d: Reg,
    n: Reg,
    mode: Mode,
    st: LState,
)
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
                eval_binop(
                    BinOp::Div,
                    opd_val(oa, st, w),
                    opd_val(ob, st, w),
                    mode,
                ),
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
        lemma_same_refl(st, n, w);
        let s1 = rule_write(c, 0, z, 1, st, st, n, w);
        // { z = 1 }
        rule_guard(c, 1, Opd::Reg(z), Fault::DivByZero, s1, w);
        // fault DivByZero, as the IR does
        return ;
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
            let v = if y == -1 {
                wrap(-x, w)
            } else {
                trunc_div(x, y)
            };
            let s6 = rule_write(c, 6, res, v, st, s5, n, w);
            // { res = (y = -1 ? wrap(-x) : x / y) }
            //   = x / y wrapped, as in the IR
            lemma_from_ends(c, s6, w);
            lemma_finish_wrap(trunc_div(x, y), mode);
        },
        Overflow::Trap => {
            let b = bool_val(!in_range(-x, w));
            let s5 = rule_write2(c, 5, ng, wrap(-x, w), ov, b, st, s4, n, w);
            // { ng = wrap(-x), ov = [-x overflows] }
            let bv = if y == -1 {
                b
            } else {
                0
            };
            lemma_small_imms(s5, w);
            let s6 = rule_write(c, 6, bad, bv, st, s5, n, w);
            // { bad = [y = -1 and -x overflows] }
            rule_guard(c, 7, Opd::Reg(bad), Fault::Overflow, s6, w);
            // bad: fault Overflow, as the IR does for MIN / -1
            if bv == 0 {
                let v = if y == -1 {
                    -x
                } else {
                    trunc_div(x, y)
                };
                let s7 = rule_write(c, 8, res, v, st, s6, n, w);
                // { res = x / y }, as in the IR
                lemma_from_ends(c, s7, w);
            }
        },
    }
}

// ===== expression code ==================================================

/// A constant needs no code: it is an immediate.
proof fn lemma_const_code(k: i64, base: Reg, n: Reg, mode: Mode)
    requires
        base <= n,
    ensures
        exp_code_ok(
            Exp::Const(k),
            Seq::empty(),
            Opd::Imm(k),
            base,
            n,
            n,
            mode,
        ),
{
    let w = mode.width;
    let (e, none) = (Exp::Const(k), Seq::<Instr>::empty());
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        exp_ok(e, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies computes(none, st, Opd::Imm(k), eval(e, env, mode), n, w) by {
        lemma_same_refl(st, n, w);
    }
}

/// A temporary below `base` needs no code: it is the register of the same
/// number.
proof fn lemma_temp_code(t: Temp, base: Reg, n: Reg, mode: Mode)
    requires
        t < base,
        base <= n,
    ensures
        exp_code_ok(
            Exp::Temp(t),
            Seq::empty(),
            Opd::Reg(t),
            base,
            n,
            n,
            mode,
        ),
{
    let w = mode.width;
    let (e, none) = (Exp::Temp(t), Seq::<Instr>::empty());
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        exp_ok(e, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies computes(none, st, Opd::Reg(t), eval(e, env, mode), n, w) by {
        // { register t holds temporary t }
        assert(read_reg(st, t, w) == read_temp(env, t, w));
        lemma_same_refl(st, n, w);
    }
}

/// Code for `a op b`: the code for `a`, then for `b`, then for `op`.  The
/// code for `b` uses scratch registers above `a`'s result, so it keeps it,
/// and it keeps the registers below `base`, so the state still agrees with
/// the IR's when it starts.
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
    base: Reg,
    n: Reg,
    n1: Reg,
    n2: Reg,
    n3: Reg,
    mode: Mode,
)
    requires
        exp_code_ok(a, ia, oa, base, n, n1, mode),
        exp_code_ok(b, ib, ob, base, n1, n2, mode),
        op_code_ok(op, iop, oa, ob, o, n2, n3, mode),
    ensures
        exp_code_ok(mk_bin(op, a, b), ia + ib + iop, o, base, n, n3, mode),
{
    let w = mode.width;
    let is = ia + ib + iop;
    let e = mk_bin(op, a, b);
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        exp_ok(e, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies computes(is, st, o, eval(e, env, mode), n, w) by {
        lemma_run_append(ia + ib, iop, st, w);
        lemma_run_append(ia, ib, st, w);
        // { exp_ok(a), exp_ok(b) }
        assert(computes(ia, st, oa, eval(a, env, mode), n, w));
        if let Ev::Val(x) = eval(a, env, mode) {
            let s1 = run(ia, st, w)->Ok_0;
            // { oa = x, same_below(st, ·, n) }: still agrees with env
            lemma_same_mono(st, s1, n, base, w);
            lemma_agree_same(cert, lits, g, ht, env, st, s1, base, w);
            assert(computes(ib, s1, ob, eval(b, env, mode), n1, w));
            if let Ev::Val(y) = eval(b, env, mode) {
                let s2 = run(ib, s1, w)->Ok_0;
                // { oa = x (it is below n1), ob = y, same_below(st, ·, n) }
                assert(opd_val(oa, s2, w) == x) by {
                    if let Opd::Reg(r) = oa {
                        assert(read_reg(s1, r, w) == read_reg(s2, r, w));
                    }
                }
                lemma_same_mono(s1, s2, n1, n, w);
                lemma_same_trans(st, s1, s2, n, w);
                assert(computes(iop, s2, o, eval_binop(op, x, y, mode), n2, w));
                if let Ev::Val(v) = eval_binop(op, x, y, mode) {
                    // { o = x op y }
                    let s3 = run(iop, s2, w)->Ok_0;
                    lemma_same_mono(s2, s3, n2, n, w);
                    lemma_same_trans(st, s2, s3, n, w);
                }
            }
        }
    }
}

// ===== pointer code =====================================================

/// The operand of a pointer expression that needs no code.
pub open spec fn pleaf(p: PExp) -> POpd {
    match p {
        PExp::Temp(x) => POpd::Reg(x),
        PExp::Str(k) => POpd::Str(k),
        _ => POpd::Null,
    }
}

/// `nil`, a pointer temporary below `base` and a string literal need no
/// code: they are `null`, the pointer register of the same number, and the
/// global constant of the literal.
proof fn lemma_pleaf_code(p: PExp, base: Reg, n: Reg, mode: Mode)
    requires
        pexp_below(p, base),
        !(p is Load),
        base <= n,
    ensures
        pexp_code_ok(p, Seq::empty(), pleaf(p), base, n, n, mode),
{
    let w = mode.width;
    let none = Seq::<Instr>::empty();
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        p_ok(p, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies pcomputes(none, st, pleaf(p), peval(p, env, mode), n, w) by {
        if let PExp::Temp(x) = p {
            // { pointer register x holds pointer temporary x }
            assert(read_preg(st, x) == read_ptr(env, x));
        }
        lemma_same_refl(st, n, w);
    }
}

/// Code for `p == q` on pointers: the code for `p`, then for `q`, then
/// `icmp eq ptr` into `d`.  As for `a op b`, the code for `q` keeps the
/// result of `p` and the registers below `base`.
proof fn lemma_ptr_eq_code(
    p: PExp,
    q: PExp,
    ip: Seq<Instr>,
    iq: Seq<Instr>,
    op: POpd,
    oq: POpd,
    d: Reg,
    base: Reg,
    n: Reg,
    n1: Reg,
    mode: Mode,
)
    requires
        pexp_code_ok(p, ip, op, base, n, n1, mode),
        pexp_code_ok(q, iq, oq, base, n1, d, mode),
        d < u32::MAX,
    ensures
        exp_code_ok(
            Exp::PtrEq(Box::new(p), Box::new(q)),
            ip + iq + seq![Instr::PtrEq(d, op, oq)],
            Opd::Reg(d),
            base,
            n,
            (d + 1) as Reg,
            mode,
        ),
{
    let w = mode.width;
    let cmp = seq![Instr::PtrEq(d, op, oq)];
    let is = ip + iq + cmp;
    let e = Exp::PtrEq(Box::new(p), Box::new(q));
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState|
        #![trigger agree(cert, lits, g, ht, env, st, base, w)]
        exp_ok(e, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies computes(is, st, Opd::Reg(d), eval(e, env, mode), n, w) by {
        lemma_run_append(ip + iq, cmp, st, w);
        lemma_run_append(ip, iq, st, w);
        // { p_ok(p), p_ok(q) }
        assert(pcomputes(ip, st, op, peval(p, env, mode), n, w));
        if let PEv::Val(x) = peval(p, env, mode) {
            let s1 = run(ip, st, w)->Ok_0;
            // { op = x, same_below(st, ·, n) }: still agrees with env
            lemma_same_mono(st, s1, n, base, w);
            lemma_agree_same(cert, lits, g, ht, env, st, s1, base, w);
            assert(pcomputes(iq, s1, oq, peval(q, env, mode), n1, w));
            if let PEv::Val(y) = peval(q, env, mode) {
                let s2 = run(iq, s1, w)->Ok_0;
                // { op = x (it is below n1), oq = y, same_below(st, ·, n) }
                assert(popd_val(op, s2) == x) by {
                    if let POpd::Reg(r) = op {
                        assert(read_preg(s1, r) == read_preg(s2, r));
                    }
                }
                lemma_same_mono(s1, s2, n1, n, w);
                lemma_same_trans(st, s1, s2, n, w);
                lemma_from_ends(cmp, s2, w);
                let s3 = rule_write(cmp, 0, d, bool_val(x == y), st, s2, n, w);
                // { d = [x = y] }, as the IR compares
                lemma_from_ends(cmp, s3, w);
            }
        }
    }
}

// ===== the expression compiler ==========================================

pub struct ExpCode {
    pub instrs: Vec<Instr>,
    pub opd: Opd,
    /// First scratch register not used.
    pub next: Reg,
}

pub struct PExpCode {
    pub instrs: Vec<Instr>,
    pub opd: POpd,
    /// First scratch register not used.
    pub next: Reg,
}

/// Compile `p`, whose temporaries are below `base`, with scratch registers
/// from `n` up.
#[allow(unused_variables)]  // `mode` appears only in the contract
pub fn compile_pexp(p: &PExp, base: Reg, n: Reg, mode: Mode) -> (r: Option<
    PExpCode,
>)
    requires
        pexp_below(*p, base),
        base <= n,
    ensures
        r matches Some(c) ==> pexp_code_ok(
            *p,
            c.instrs@,
            c.opd,
            base,
            n,
            c.next,
            mode,
        ),
{
    let opd = match p {
        PExp::Nil => POpd::Null,
        PExp::Temp(x) => POpd::Reg(*x),
        PExp::Str(k) => POpd::Str(*k),
        // not reached: `pexp_below` is false for it
        PExp::Load(_) => return None,
    };
    proof {
        lemma_pleaf_code(*p, base, n, mode);
    }
    Some(PExpCode { instrs: Vec::new(), opd, next: n })
}

/// Code for an operator on operands below `n`, with scratch registers
/// from `d >= n` up.
#[allow(unused_variables)]  // `n` appears only in the contract
fn op_code(op: BinOp, oa: Opd, ob: Opd, d: Reg, n: Reg, mode: Mode) -> (r:
    Option<(Vec<Instr>, Opd, Reg)>)
    requires
        opd_below(oa, n),
        opd_below(ob, n),
        d >= n,
    ensures
        r matches Some((is, o, n2)) ==> op_code_ok(
            op,
            is@,
            oa,
            ob,
            o,
            n,
            n2,
            mode,
        ),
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
        let (m, b1, q, ng) = (d + 1, d + 2, d + 3, d + 4);
        is.push(Instr::Cmp(Pred::Eq, d, ob, Opd::Imm(0)));
        is.push(Instr::Guard(Opd::Reg(d), Fault::DivByZero));
        is.push(Instr::Cmp(Pred::Eq, m, ob, Opd::Imm(-1)));
        is.push(Instr::Select(b1, Opd::Reg(m), Opd::Imm(1), ob));
        is.push(Instr::SDiv(q, oa, Opd::Reg(b1)));
        match mode.overflow {
            Overflow::Wrap => {
                is.push(Instr::Bin(Arith::Sub, ng, Opd::Imm(0), oa))
            },
            Overflow::Trap => {
                let (ov, bad) = (d + 5, d + 6);
                is.push(Instr::BinOvf(Arith::Sub, ng, ov, Opd::Imm(0), oa));
                let (rm, rov) = (Opd::Reg(m), Opd::Reg(ov));
                is.push(Instr::Select(bad, rm, rov, Opd::Imm(0)));
                is.push(Instr::Guard(Opd::Reg(bad), Fault::Overflow));
            },
        }
        is.push(Instr::Select(d + 7, Opd::Reg(m), Opd::Reg(ng), Opd::Reg(q)));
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

/// Compile `e`, whose temporaries are below `base`, with scratch registers
/// from `n` up; `None` if registers run out.
pub fn compile_exp(e: &Exp, base: Reg, n: Reg, mode: Mode) -> (r: Option<
    ExpCode,
>)
    requires
        exp_below(*e, base),
        base <= n,
    ensures
        r matches Some(c) ==> exp_code_ok(
            *e,
            c.instrs@,
            c.opd,
            base,
            n,
            c.next,
            mode,
        ),
    decreases *e,
{
    match e {
        Exp::Const(k) => {
            proof {
                lemma_const_code(*k, base, n, mode);
            }
            Some(ExpCode { instrs: Vec::new(), opd: Opd::Imm(*k), next: n })
        },
        Exp::Temp(t) => {
            proof {
                lemma_temp_code(*t, base, n, mode);
            }
            Some(ExpCode { instrs: Vec::new(), opd: Opd::Reg(*t), next: n })
        },
        Exp::BinOp(op, a, b) => {
            let ca = compile_exp(a, base, n, mode)?;
            let cb = compile_exp(b, base, ca.next, mode)?;
            let (iop, o, n3) = op_code(
                *op,
                ca.opd,
                cb.opd,
                cb.next,
                cb.next,
                mode,
            )?;
            proof {
                lemma_bin_code(
                    *op,
                    **a,
                    **b,
                    ca.instrs@,
                    cb.instrs@,
                    iop@,
                    ca.opd,
                    cb.opd,
                    o,
                    base,
                    n,
                    ca.next,
                    cb.next,
                    n3,
                    mode,
                );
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
        Exp::PtrEq(p, q) => {
            let cp = compile_pexp(p, base, n, mode)?;
            let cq = compile_pexp(q, base, cp.next, mode)?;
            let d = cq.next;
            if d == u32::MAX {
                return None;
            }
            let ghost (ip, iq) = (cp.instrs@, cq.instrs@);
            let cmp = Instr::PtrEq(d, cp.opd, cq.opd);
            proof {
                lemma_ptr_eq_code(
                    **p,
                    **q,
                    ip,
                    iq,
                    cp.opd,
                    cq.opd,
                    d,
                    base,
                    n,
                    cp.next,
                    mode,
                );
                assert(*e == Exp::PtrEq(Box::new(**p), Box::new(**q)));
            }
            let mut is = cp.instrs;
            let mut iq2 = cq.instrs;
            is.append(&mut iq2);
            is.push(cmp);
            proof {
                assert(is@ =~= ip + iq + seq![cmp]);
            }
            Some(ExpCode { instrs: is, opd: Opd::Reg(d), next: d + 1 })
        },
        // not reached: `exp_below` is false for it
        Exp::Load(_) => None,
    }
}

// ===== straight-line statements =========================================

/// Statements without control flow: they compile to one basic block.
pub open spec fn straight(s: Stm) -> bool
    decreases s,
{
    match s {
        Stm::Nop => true,
        Stm::Move(_, _) => true,
        Stm::PMove(_, _) => true,
        Stm::Seq(a, b) => straight(*a) && straight(*b),
        _ => false,
    }
}

/// Statements that compile to a control-flow graph (`cfg.rs`):
/// straight-line code, `If`, `While` and `Break`.  Calls, the runtime
/// library and memory come later.
pub open spec fn cfg_stm(s: Stm) -> bool
    decreases s,
{
    match s {
        Stm::Nop => true,
        Stm::Move(_, _) => true,
        Stm::PMove(_, _) => true,
        Stm::Break(_) => true,
        Stm::Seq(a, b) => cfg_stm(*a) && cfg_stm(*b),
        Stm::If(_, a, b) => cfg_stm(*a) && cfg_stm(*b),
        Stm::While(_, b) => cfg_stm(*b),
        _ => false,
    }
}

pub proof fn lemma_straight_cfg_stm(s: Stm)
    requires
        straight(s),
    ensures
        cfg_stm(s),
    decreases s,
{
    if let Stm::Seq(a, b) = s {
        lemma_straight_cfg_stm(*a);
        lemma_straight_cfg_stm(*b);
    }
}

pub fn is_straight(s: &Stm) -> (r: bool)
    ensures
        r == straight(*s),
    decreases *s,
{
    match s {
        Stm::Nop | Stm::Move(_, _) | Stm::PMove(_, _) => true,
        Stm::Seq(a, b) => is_straight(a) && is_straight(b),
        _ => false,
    }
}

pub fn is_cfg_stm(s: &Stm) -> (r: bool)
    ensures
        r == cfg_stm(*s),
    decreases *s,
{
    match s {
        Stm::Nop | Stm::Move(_, _) | Stm::PMove(_, _) | Stm::Break(_) => true,
        Stm::Seq(a, b) | Stm::If(_, a, b) => is_cfg_stm(a) && is_cfg_stm(b),
        Stm::While(_, b) => is_cfg_stm(b),
        _ => false,
    }
}

/// The Hoare triple of statement code, for a certificate `cert` under
/// which `s` is well-typed, a heap typing `ht`, and a state `env` of the
/// IR and a machine state `st` that agree below `base`:
///
/// - if `s` ends in `env2`:   `{ st } is { agree_grown(env2, ·) }`
/// - if `s` faults with `f`:  `{ st } is { fault f }`
///
/// Straight-line code neither breaks, exits nor times out.
pub open spec fn stm_code_ok_at(
    s: Stm,
    is: Seq<Instr>,
    base: Reg,
    mode: Mode,
    cert: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    f: nat,
    fs: Seq<Fun>,
) -> bool {
    let w = mode.width;
    match exec(s, env, f, mode, fs) {
        Outcome::Done(env2) => {
            &&& run(is, st, w) is Ok
            &&& agree_grown(
                cert,
                lits,
                g,
                ht,
                env2,
                run(is, st, w)->Ok_0,
                base,
                w,
            )
        },
        Outcome::Fault(e, _) => run(is, st, w) == LRes::Fault(e),
        _ => false,
    }
}

pub open spec fn stm_code_ok(
    s: Stm,
    is: Seq<Instr>,
    base: Reg,
    mode: Mode,
) -> bool {
    let w = mode.width;
    forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState, f: nat, fs: Seq<Fun>|
        stm_ok(s, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
            ==> #[trigger] stm_code_ok_at(
            s, is, base, mode, cert, lits, g, ht, env, st, f, fs,
        )
}

/// `t := e`: the code for `e`, then a copy into `t`.
proof fn lemma_move_code(
    t: Temp,
    e: Exp,
    ie: Seq<Instr>,
    o: Opd,
    base: Reg,
    n2: Reg,
    mode: Mode,
)
    requires
        exp_code_ok(e, ie, o, base, base, n2, mode),
    ensures
        stm_code_ok(Stm::Move(t, e), ie + seq![Instr::Mov(t, o)], base, mode),
{
    let w = mode.width;
    let s = Stm::Move(t, e);
    let mv = seq![Instr::Mov(t, o)];
    let is = ie + mv;
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState, f: nat, fs: Seq<Fun>|
        stm_ok(s, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies #[trigger] stm_code_ok_at(
        s, is, base, mode, cert, lits, g, ht, env, st, f, fs,
    ) by {
        lemma_run_append(ie, mv, st, w);
        // { exp_ok(e) }
        assert(computes(ie, st, o, eval(e, env, mode), base, w));
        if let Ev::Val(v) = eval(e, env, mode) {
            let s1 = run(ie, st, w)->Ok_0;
            // { o = v, agree(env, ·) }
            lemma_agree_same(cert, lits, g, ht, env, st, s1, base, w);
            lemma_run_one(mv[0], s1, w);
            // { t = v }: agrees with the IR's  env[t := v]
            lemma_agree_set(cert, lits, g, ht, env, s1, t, v, base, w);
            let (env2, s2) = (set_temp(env, t, v), set_reg(s1, t, v));
            lemma_agree_grown(cert, lits, g, ht, env2, s2, base, w);
        }
    }
}

/// `x := p` for a pointer temporary `x`: the code for `p`, then a copy
/// into `x`.  The pointer has `x`'s type, so the IR's state stays
/// well-typed.
proof fn lemma_pmove_code(
    x: Temp,
    p: PExp,
    ip: Seq<Instr>,
    o: POpd,
    base: Reg,
    n2: Reg,
    mode: Mode,
)
    requires
        pexp_code_ok(p, ip, o, base, base, n2, mode),
    ensures
        stm_code_ok(Stm::PMove(x, p), ip + seq![Instr::PMov(x, o)], base, mode),
{
    let w = mode.width;
    let s = Stm::PMove(x, p);
    let mv = seq![Instr::PMov(x, o)];
    let is = ip + mv;
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState, f: nat, fs: Seq<Fun>|
        stm_ok(s, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies #[trigger] stm_code_ok_at(
        s, is, base, mode, cert, lits, g, ht, env, st, f, fs,
    ) by {
        lemma_run_append(ip, mv, st, w);
        // { x has a pointer type t, and p has type t }
        let t = ptr_ty(g, x)->Some_0;
        lemma_p_has(p, t, cert, lits, g, ht, env, mode);
        assert(pcomputes(ip, st, o, peval(p, env, mode), base, w));
        if let PEv::Val(v) = peval(p, env, mode) {
            let s1 = run(ip, st, w)->Ok_0;
            // { o = v, agree(env, ·) },  v has type t
            lemma_agree_same(cert, lits, g, ht, env, st, s1, base, w);
            lemma_run_one(mv[0], s1, w);
            // { x = v }: agrees with the IR's  env[x := v]
            lemma_agree_set_ptr(cert, lits, g, ht, env, s1, x, v, base, w);
            let (env2, s2) = (set_ptr(env, x, v), set_preg(s1, x, v));
            lemma_agree_grown(cert, lits, g, ht, env2, s2, base, w);
        }
    }
}

/// `a; b`: the code for `a`, then for `b`.
proof fn lemma_seq_code(
    a: Stm,
    b: Stm,
    ia: Seq<Instr>,
    ib: Seq<Instr>,
    base: Reg,
    mode: Mode,
)
    requires
        stm_code_ok(a, ia, base, mode),
        stm_code_ok(b, ib, base, mode),
    ensures
        stm_code_ok(Stm::Seq(Box::new(a), Box::new(b)), ia + ib, base, mode),
{
    let w = mode.width;
    let s = Stm::Seq(Box::new(a), Box::new(b));
    let is = ia + ib;
    assert forall|cert: Cert, lits: nat, g: Seq<Ty>, ht: HeapTys, env: Env,
        st: LState, f: nat, fs: Seq<Fun>|
        stm_ok(s, cert, lits, g) && agree(cert, lits, g, ht, env, st, base, w)
        implies #[trigger] stm_code_ok_at(
        s, is, base, mode, cert, lits, g, ht, env, st, f, fs,
    ) by {
        lemma_run_append(ia, ib, st, w);
        assert(stm_code_ok_at(
            a, ia, base, mode, cert, lits, g, ht, env, st, f, fs,
        ));
        if let Outcome::Done(env1) = exec(a, env, f, mode, fs) {
            let s1 = run(ia, st, w)->Ok_0;
            // { agree(env1, ·) for a heap typing ht1 that extends ht }
            let ht1 = choose|ht1: HeapTys|
                grows(ht, ht1) && agree(cert, lits, g, ht1, env1, s1, base, w);
            assert(stm_code_ok_at(
                b, ib, base, mode, cert, lits, g, ht1, env1, s1, f, fs,
            ));
            if let Outcome::Done(env2) = exec(b, env1, f, mode, fs) {
                let s2 = run(ib, s1, w)->Ok_0;
                // { agree(env2, ·) for a heap typing ht2 that extends ht1 }
                let ht2 = choose|ht2: HeapTys|
                    grows(ht1, ht2)
                        && agree(cert, lits, g, ht2, env2, s2, base, w);
                lemma_grows_trans(ht, ht1, ht2);
                assert(agree(cert, lits, g, ht2, env2, s2, base, w));
            }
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
            let ce = compile_exp(e, base, base, mode)?;
            let ghost ie = ce.instrs@;
            proof {
                lemma_move_code(*t, *e, ie, ce.opd, base, ce.next, mode);
            }
            let mut is = ce.instrs;
            is.push(Instr::Mov(*t, ce.opd));
            proof {
                assert(is@ =~= ie + seq![Instr::Mov(*t, ce.opd)]);
            }
            Some(is)
        },
        Stm::PMove(x, p) => {
            let cp = compile_pexp(p, base, base, mode)?;
            let ghost ip = cp.instrs@;
            proof {
                lemma_pmove_code(*x, *p, ip, cp.opd, base, cp.next, mode);
            }
            let mut is = cp.instrs;
            is.push(Instr::PMov(*x, cp.opd));
            proof {
                assert(is@ =~= ip + seq![Instr::PMov(*x, cp.opd)]);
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

// ===== whole straight-line programs =====================================

fn max_reg(x: Reg, y: Reg) -> (r: Reg)
    ensures
        r >= x,
        r >= y,
{
    if x < y {
        y
    } else {
        x
    }
}

/// A register bound for the temporaries of `p`.
fn pexp_bound(p: &PExp) -> (r: Option<Reg>)
    ensures
        r matches Some(n) ==> pexp_below(*p, n),
{
    match p {
        PExp::Temp(x) => if *x < u32::MAX {
            Some(*x + 1)
        } else {
            None
        },
        PExp::Load(_) => None,
        _ => Some(0),
    }
}

/// A register bound for the temporaries of `e`.
fn exp_bound(e: &Exp) -> (r: Option<Reg>)
    ensures
        r matches Some(n) ==> exp_below(*e, n),
    decreases *e,
{
    match e {
        Exp::Const(_) => Some(0),
        Exp::Temp(t) => if *t < u32::MAX {
            Some(*t + 1)
        } else {
            None
        },
        Exp::BinOp(_, a, b) => {
            let (x, y) = (exp_bound(a)?, exp_bound(b)?);
            let m = max_reg(x, y);
            proof {
                lemma_exp_below_mono(**a, x, m);
                lemma_exp_below_mono(**b, y, m);
            }
            Some(m)
        },
        Exp::PtrEq(p, q) => {
            let (x, y) = (pexp_bound(p)?, pexp_bound(q)?);
            Some(max_reg(x, y))
        },
        Exp::Load(_) => None,
    }
}

/// A register bound for the temporaries of `s`, if `s` compiles to a
/// control-flow graph.
pub fn stm_bound(s: &Stm) -> (r: Option<Reg>)
    ensures
        r matches Some(n) ==> cfg_stm(*s) ==> stm_below(*s, n),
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
        Stm::PMove(x, p) => {
            let y = pexp_bound(p)?;
            if *x == u32::MAX {
                return None;
            }
            Some(max_reg(y, *x + 1))
        },
        Stm::Seq(a, b) => {
            let (x, y) = (stm_bound(a)?, stm_bound(b)?);
            let m = max_reg(x, y);
            proof {
                if cfg_stm(*s) {
                    lemma_stm_below_mono(**a, x, m);
                    lemma_stm_below_mono(**b, y, m);
                }
            }
            Some(m)
        },
        Stm::If(c, a, b) => {
            let (x, y, z) = (exp_bound(c)?, stm_bound(a)?, stm_bound(b)?);
            let m = max_reg(x, max_reg(y, z));
            proof {
                if cfg_stm(*s) {
                    lemma_exp_below_mono(*c, x, m);
                    lemma_stm_below_mono(**a, y, m);
                    lemma_stm_below_mono(**b, z, m);
                }
            }
            Some(m)
        },
        Stm::While(c, b) => {
            let (x, y) = (exp_bound(c)?, stm_bound(b)?);
            let m = max_reg(x, y);
            proof {
                if cfg_stm(*s) {
                    lemma_exp_below_mono(*c, x, m);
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
    proof {
        lemma_straight_cfg_stm(*s);
    }
    let instrs = compile_stm(s, base, mode)?;
    Some(Block { instrs, base })
}

/// **Correctness of the block.**  Let the statement be well-typed under
/// certificate `cert`, and let the machine start in a state that agrees
/// with the IR's under heap typing `ht`.  Then the block never has
/// undefined behaviour; it ends in a state that agrees with the IR's end
/// state, for a heap typing that extends `ht`, or faults with the same
/// error.
pub proof fn theorem_block_correct(
    s: Stm,
    b: Block,
    mode: Mode,
    cert: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    f: nat,
    fs: Seq<Fun>,
)
    requires
        stm_code_ok(s, b.instrs@, b.base, mode),
        stm_ok(s, cert, lits, g),
        agree(cert, lits, g, ht, env, st, b.base, mode.width),
    ensures
        ({
            let w = mode.width;
            let ir = exec(s, env, f, mode, fs);
            let ll = run(b.instrs@, st, w);
            &&& ll != LRes::UB
            &&& ir matches Outcome::Done(env2) ==> ll matches LRes::Ok(st2)
                && agree_grown(cert, lits, g, ht, env2, st2, b.base, w)
            &&& ir matches Outcome::Fault(x, _) ==> ll == LRes::Fault(x)
        }),
{
    assert(stm_code_ok_at(
        s, b.instrs@, b.base, mode, cert, lits, g, ht, env, st, f, fs,
    ));
}

} // verus!
