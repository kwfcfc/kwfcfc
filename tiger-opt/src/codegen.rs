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
use crate::ir::*;
use crate::lir::*;
use crate::sem::*;
#[allow(unused_imports)] // used only in specifications and proofs
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

// ----- register bounds and agreement ----------------------------------------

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
    }
}

pub open spec fn opd_below(o: Opd, n: Reg) -> bool {
    match o {
        Opd::Reg(r) => r < n,
        Opd::Imm(_) => true,
    }
}

/// `a` and `b` have the same registers below `n` and the same memory.
pub open spec fn agree(a: Env, b: Env, n: Reg) -> bool {
    &&& forall|r: Reg| r < n ==> (#[trigger] a.temps.dom().contains(r) <==> b.temps.dom().contains(r))
    &&& forall|r: Reg| r < n && a.temps.dom().contains(r) ==> #[trigger] a.temps[r] == b.temps[r]
    &&& a.mem == b.mem
}

proof fn lemma_agree_refl(a: Env, n: Reg)
    ensures
        agree(a, a, n),
{
}

proof fn lemma_agree_trans(a: Env, b: Env, c: Env, n: Reg)
    requires
        agree(a, b, n),
        agree(b, c, n),
    ensures
        agree(a, c, n),
{
}

proof fn lemma_agree_mono(a: Env, b: Env, n: Reg, m: Reg)
    requires
        agree(a, b, n),
        m <= n,
    ensures
        agree(a, b, m),
{
}

/// Writing a register at or above `n` keeps agreement below `n`.
proof fn lemma_agree_set_above(st: Env, d: Reg, v: int, n: Reg)
    requires
        d >= n,
    ensures
        agree(st, set_temp(st, d, v), n),
{
}

/// Writing the same value to the same register on both sides keeps
/// agreement.
proof fn lemma_agree_set_both(a: Env, b: Env, t: Reg, v: int, n: Reg)
    requires
        agree(a, b, n),
    ensures
        agree(set_temp(a, t, v), set_temp(b, t, v), n),
{
}

proof fn lemma_agree_store_both(a: Env, b: Env, x: int, v: int, n: Reg)
    requires
        agree(a, b, n),
    ensures
        agree(set_mem(a, x, v), set_mem(b, x, v), n),
{
}

proof fn lemma_eval_agree(e: Exp, a: Env, b: Env, n: Reg, mode: Mode)
    requires
        exp_below(e, n),
        agree(a, b, n),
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

proof fn lemma_opd_agree(o: Opd, a: Env, b: Env, n: Reg, w: Width)
    requires
        opd_below(o, n),
        agree(a, b, n),
    ensures
        opd_val(o, a, w) == opd_val(o, b, w),
{
}

/// A value in range survives being stored in a register.
proof fn lemma_read_set(st: Env, d: Reg, v: int, w: Width)
    requires
        in_range(v, w),
    ensures
        read_temp(set_temp(st, d, v), d, w) == v,
{
    assert(-0x8000_0000_0000_0000 <= v <= 0x7fff_ffff_ffff_ffff);
    lemma_wrap_id(v, w);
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

// ----- correctness of expression code ---------------------------------------

/// Running `is` from `st` computes `e` into `o` -- or faults as `e` does --
/// and changes no register below `n`.
pub open spec fn exp_code_ok_at(e: Exp, is: Seq<Instr>, o: Opd, n: Reg, mode: Mode, st: Env) -> bool {
    match eval(e, st, mode) {
        Ev::Val(v) => match run(is, st, mode.width) {
            LRes::Ok(st2) => opd_val(o, st2, mode.width) == v && agree(st, st2, n),
            _ => false,
        },
        Ev::Err(f) => run(is, st, mode.width) == LRes::Fault(f),
    }
}

/// Code for `e`, using scratch registers from `n` up to `n2`.
pub open spec fn exp_code_ok(e: Exp, is: Seq<Instr>, o: Opd, n: Reg, n2: Reg, mode: Mode) -> bool {
    &&& n <= n2
    &&& opd_below(o, n2)
    &&& forall|st: Env| #[trigger] exp_code_ok_at(e, is, o, n, mode, st)
}

/// Code for an operator: from `oa` and `ob` (registers below `n`), compute
/// `eval_binop` into `o`, using scratch registers from `n` up to `n2`.
pub open spec fn op_code_ok_at(
    op: BinOp,
    is: Seq<Instr>,
    oa: Opd,
    ob: Opd,
    o: Opd,
    n: Reg,
    mode: Mode,
    st: Env,
) -> bool {
    let w = mode.width;
    match eval_binop(op, opd_val(oa, st, w), opd_val(ob, st, w), mode) {
        Ev::Val(v) => match run(is, st, w) {
            LRes::Ok(st2) => opd_val(o, st2, w) == v && agree(st, st2, n),
            _ => false,
        },
        Ev::Err(f) => run(is, st, w) == LRes::Fault(f),
    }
}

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
    &&& n <= n2
    &&& opd_below(o, n2)
    &&& forall|st: Env| #[trigger] op_code_ok_at(op, is, oa, ob, o, n, mode, st)
}

/// Code for `a` then code for `b` then code for the operator computes
/// `a op b`.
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
    assert forall|st: Env| #[trigger] exp_code_ok_at(mk_bin(op, a, b), is, o, n, mode, st) by {
        lemma_run_append(ia + ib, iop, st, w);
        lemma_run_append(ia, ib, st, w);
        assert(exp_code_ok_at(a, ia, oa, n, mode, st));
        if let Ev::Val(x) = eval(a, st, mode) {
            let st1 = run(ia, st, w)->Ok_0;
            lemma_eval_agree(b, st, st1, n, mode);
            assert(exp_code_ok_at(b, ib, ob, n1, mode, st1));
            if let Ev::Val(y) = eval(b, st, mode) {
                let st2 = run(ib, st1, w)->Ok_0;
                lemma_opd_agree(oa, st1, st2, n1, w);
                assert(op_code_ok_at(op, iop, oa, ob, o, n2, mode, st2));
                if let Ev::Val(v) = eval_binop(op, x, y, mode) {
                    let st3 = run(iop, st2, w)->Ok_0;
                    lemma_agree_mono(st1, st2, n1, n);
                    lemma_agree_mono(st2, st3, n2, n);
                    lemma_agree_trans(st, st1, st2, n);
                    lemma_agree_trans(st, st2, st3, n);
                }
            }
        }
    }
}

proof fn lemma_mem_code(a: Exp, ia: Seq<Instr>, oa: Opd, d: Reg, n: Reg, n1: Reg, mode: Mode)
    requires
        exp_code_ok(a, ia, oa, n, n1, mode),
        d >= n1,
        d < u32::MAX,
    ensures
        exp_code_ok(
            Exp::Mem(Box::new(a)),
            ia + seq![Instr::Load(d, oa)],
            Opd::Reg(d),
            n,
            (d + 1) as Reg,
            mode,
        ),
{
    let w = mode.width;
    let i = Instr::Load(d, oa);
    let is = ia + seq![i];
    assert forall|st: Env| #[trigger]
        exp_code_ok_at(Exp::Mem(Box::new(a)), is, Opd::Reg(d), n, mode, st) by {
        lemma_run_append(ia, seq![i], st, w);
        assert(exp_code_ok_at(a, ia, oa, n, mode, st));
        if let Ev::Val(x) = eval(a, st, mode) {
            let st1 = run(ia, st, w)->Ok_0;
            lemma_run_one(i, st1, w);
            let v = read_mem(st1, x, w);
            if st1.mem.dom().contains(x as i64) {
                lemma_wrap_in_range(st1.mem[x as i64] as int, w);
            }
            lemma_read_set(st1, d, v, w);
            lemma_agree_set_above(st1, d, v, n);
            lemma_agree_trans(st, st1, set_temp(st1, d, v), n);
        }
    }
}

// ----- operator code ---------------------------------------------------------

/// `+ - *` with wrapping overflow: one instruction without `nsw`.
proof fn lemma_arith_wrap(op: BinOp, aop: Arith, oa: Opd, ob: Opd, d: Reg, n: Reg, mode: Mode)
    requires
        mode.overflow == Overflow::Wrap,
        (op == BinOp::Add && aop == Arith::Add) || (op == BinOp::Sub && aop == Arith::Sub) || (op
            == BinOp::Mul && aop == Arith::Mul),
        d >= n,
        d < u32::MAX,
    ensures
        op_code_ok(op, seq![Instr::Bin(aop, d, oa, ob)], oa, ob, Opd::Reg(d), n, (d + 1) as Reg, mode),
{
    let w = mode.width;
    let i = Instr::Bin(aop, d, oa, ob);
    let is = seq![i];
    assert forall|st: Env| #[trigger]
        op_code_ok_at(op, is, oa, ob, Opd::Reg(d), n, mode, st) by {
        lemma_run_one(i, st, w);
        let r = arith(aop, opd_val(oa, st, w), opd_val(ob, st, w));
        lemma_wrap_in_range(r, w);
        if in_range(r, w) {
            lemma_wrap_id(r, w);
        }
        lemma_read_set(st, d, wrap(r, w), w);
        lemma_agree_set_above(st, d, wrap(r, w), n);
    }
}

/// `+ - *` with trapping overflow: `llvm.s*.with.overflow` and a guard.
proof fn lemma_arith_trap(op: BinOp, aop: Arith, oa: Opd, ob: Opd, d: Reg, n: Reg, mode: Mode)
    requires
        mode.overflow == Overflow::Trap,
        (op == BinOp::Add && aop == Arith::Add) || (op == BinOp::Sub && aop == Arith::Sub) || (op
            == BinOp::Mul && aop == Arith::Mul),
        d >= n,
        d + 2 <= u32::MAX,
    ensures
        op_code_ok(
            op,
            seq![
                Instr::BinOvf(aop, d, (d + 1) as Reg, oa, ob),
                Instr::Guard(Opd::Reg((d + 1) as Reg), Fault::Overflow),
            ],
            oa,
            ob,
            Opd::Reg(d),
            n,
            (d + 2) as Reg,
            mode,
        ),
{
    let w = mode.width;
    let ov = (d + 1) as Reg;
    let i1 = Instr::BinOvf(aop, d, ov, oa, ob);
    let i2 = Instr::Guard(Opd::Reg(ov), Fault::Overflow);
    let is = seq![i1, i2];
    assert forall|st: Env| #[trigger]
        op_code_ok_at(op, is, oa, ob, Opd::Reg(d), n, mode, st) by {
        assert(seq![i1, i2] =~= seq![i1] + seq![i2]);
        lemma_run_append(seq![i1], seq![i2], st, w);
        lemma_run_one(i1, st, w);
        let r = arith(aop, opd_val(oa, st, w), opd_val(ob, st, w));
        let st1 = set_temp(set_temp(st, d, wrap(r, w)), ov, bool_val(!in_range(r, w)));
        lemma_run_one(i2, st1, w);
        lemma_wrap_in_range(r, w);
        assert(in_range(bool_val(!in_range(r, w)), w));
        lemma_read_set(set_temp(st, d, wrap(r, w)), ov, bool_val(!in_range(r, w)), w);
        if in_range(r, w) {
            lemma_wrap_id(r, w);
            lemma_read_set(st, d, r, w);
            assert(read_temp(st1, d, w) == read_temp(set_temp(st, d, r), d, w));
            lemma_agree_set_above(st, d, r, n);
            lemma_agree_set_above(set_temp(st, d, r), ov, 0, n);
            lemma_agree_trans(st, set_temp(st, d, r), st1, n);
        }
    }
}

/// Comparisons: `icmp` + `zext`.
proof fn lemma_cmp_code(op: BinOp, p: Pred, oa: Opd, ob: Opd, d: Reg, n: Reg, mode: Mode)
    requires
        (op == BinOp::Lt && p == Pred::Slt) || (op == BinOp::Le && p == Pred::Sle) || (op
            == BinOp::Eq && p == Pred::Eq) || (op == BinOp::Ne && p == Pred::Ne),
        d >= n,
        d < u32::MAX,
    ensures
        op_code_ok(op, seq![Instr::Cmp(p, d, oa, ob)], oa, ob, Opd::Reg(d), n, (d + 1) as Reg, mode),
{
    let w = mode.width;
    let i = Instr::Cmp(p, d, oa, ob);
    let is = seq![i];
    assert forall|st: Env| #[trigger]
        op_code_ok_at(op, is, oa, ob, Opd::Reg(d), n, mode, st) by {
        lemma_run_one(i, st, w);
        let v = bool_val(pred(p, opd_val(oa, st, w), opd_val(ob, st, w)));
        assert(in_range(v, w));
        lemma_read_set(st, d, v, w);
        lemma_agree_set_above(st, d, v, n);
    }
}

proof fn lemma_trunc_div_neg_one(x: int)
    ensures
        trunc_div(x, -1) == -x,
{
    lemma_div_by_multiple(abs(x), 1);
}

/// `sdiv` is defined, and the quotient in range, when the divisor is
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
    assert(abs(x) <= h);
    if abs(y) == 1 {
        assert(y == 1);
        lemma_div_by_multiple(abs(x), 1);
    } else {
        lemma_div_is_ordered_by_denominator(abs(x), 2, abs(y));
        lemma_div_is_ordered(abs(x), h, 2);
        assert(h / 2 <= h - 1);
        assert(abs(x) / abs(y) >= 0) by {
            lemma_div_pos_is_pos(abs(x), abs(y));
        }
    }
}

/// The registers of the division sequence, from `d` up.
pub open spec fn div_seq(oa: Opd, ob: Opd, d: Reg, mode: Mode) -> Seq<Instr> {
    let (z, m, b1, q, ng, ov, bad) = (
        d,
        (d + 1) as Reg,
        (d + 2) as Reg,
        (d + 3) as Reg,
        (d + 4) as Reg,
        (d + 5) as Reg,
        (d + 6) as Reg,
    );
    let res = (d + 7) as Reg;
    let head = seq![
        Instr::Cmp(Pred::Eq, z, ob, Opd::Imm(0)),
        Instr::Guard(Opd::Reg(z), Fault::DivByZero),
        Instr::Cmp(Pred::Eq, m, ob, Opd::Imm(-1i64)),
        Instr::Select(b1, Opd::Reg(m), Opd::Imm(1), ob),
        Instr::SDiv(q, oa, Opd::Reg(b1)),
    ];
    let neg = match mode.overflow {
        Overflow::Wrap => seq![Instr::Bin(Arith::Sub, ng, Opd::Imm(0), oa)],
        Overflow::Trap => seq![
            Instr::BinOvf(Arith::Sub, ng, ov, Opd::Imm(0), oa),
            Instr::Select(bad, Opd::Reg(m), Opd::Reg(ov), Opd::Imm(0)),
            Instr::Guard(Opd::Reg(bad), Fault::Overflow),
        ],
    };
    head + neg + seq![Instr::Select(res, Opd::Reg(m), Opd::Reg(ng), Opd::Reg(q))]
}

/// Division: fault on `0`, never execute `sdiv` on `-1` (`MIN / -1` is
/// undefined in LLVM), and compute `x / -1` as `0 - x` instead, which wraps
/// or traps like any other overflow.
#[verifier::rlimit(40)]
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
    reveal_with_fuel(run, 12);
    let is = div_seq(oa, ob, d, mode);
    let o = Opd::Reg((d + 7) as Reg);
    assert forall|st: Env| #[trigger] op_code_ok_at(BinOp::Div, is, oa, ob, o, n, mode, st) by {
        lemma_div_code_at(oa, ob, d, n, mode, st);
    }
}

#[verifier::rlimit(80)]
proof fn lemma_div_code_at(oa: Opd, ob: Opd, d: Reg, n: Reg, mode: Mode, st: Env)
    requires
        opd_below(oa, n),
        opd_below(ob, n),
        d >= n,
        d + 8 <= u32::MAX,
    ensures
        op_code_ok_at(BinOp::Div, div_seq(oa, ob, d, mode), oa, ob, Opd::Reg((d + 7) as Reg), n, mode, st),
{
    let w = mode.width;
    let (z, m, b1, q, ng, ov, bad) = (
        d,
        (d + 1) as Reg,
        (d + 2) as Reg,
        (d + 3) as Reg,
        (d + 4) as Reg,
        (d + 5) as Reg,
        (d + 6) as Reg,
    );
    let res = (d + 7) as Reg;
    let x = opd_val(oa, st, w);
    let y = opd_val(ob, st, w);
    lemma_opd_in_range(oa, st, w);
    lemma_opd_in_range(ob, st, w);
    lemma_wrap_id(0, w);
    lemma_wrap_id(1, w);
    lemma_wrap_id(-1, w);
    let i0 = Instr::Cmp(Pred::Eq, z, ob, Opd::Imm(0));
    let i1 = Instr::Guard(Opd::Reg(z), Fault::DivByZero);
    let i2 = Instr::Cmp(Pred::Eq, m, ob, Opd::Imm(-1i64));
    let i3 = Instr::Select(b1, Opd::Reg(m), Opd::Imm(1), ob);
    let i4 = Instr::SDiv(q, oa, Opd::Reg(b1));
    let last = seq![Instr::Select(res, Opd::Reg(m), Opd::Reg(ng), Opd::Reg(q))];
    let head = seq![i0, i1, i2, i3, i4];
    let neg = match mode.overflow {
        Overflow::Wrap => seq![Instr::Bin(Arith::Sub, ng, Opd::Imm(0), oa)],
        Overflow::Trap => seq![
            Instr::BinOvf(Arith::Sub, ng, ov, Opd::Imm(0), oa),
            Instr::Select(bad, Opd::Reg(m), Opd::Reg(ov), Opd::Imm(0)),
            Instr::Guard(Opd::Reg(bad), Fault::Overflow),
        ],
    };
    assert(div_seq(oa, ob, d, mode) == head + neg + last);
    lemma_run_append(head + neg, last, st, w);
    lemma_run_append(head, neg, st, w);
    // i0, i1: the zero check
    let s0 = set_temp(st, z, bool_val(y == 0));
    lemma_read_set(st, z, bool_val(y == 0), w);
    lemma_agree_set_above(st, z, bool_val(y == 0), n);
    assert(head == seq![i0] + seq![i1, i2, i3, i4]);
    lemma_run_append(seq![i0], seq![i1, i2, i3, i4], st, w);
    lemma_run_one(i0, st, w);
    assert(seq![i1, i2, i3, i4] == seq![i1] + seq![i2, i3, i4]);
    lemma_run_append(seq![i1], seq![i2, i3, i4], s0, w);
    lemma_run_one(i1, s0, w);
    if y == 0 {
        assert(run(head, st, w) == LRes::Fault(Fault::DivByZero));
        return;
    }
    // operands are untouched by the scratch writes
    lemma_opd_agree(oa, st, s0, n, w);
    lemma_opd_agree(ob, st, s0, n, w);
    // i2, i3: the divisor, with -1 replaced by 1
    let s1 = set_temp(s0, m, bool_val(y == -1));
    lemma_read_set(s0, m, bool_val(y == -1), w);
    lemma_agree_set_above(s0, m, bool_val(y == -1), n);
    lemma_opd_agree(oa, s0, s1, n, w);
    lemma_opd_agree(ob, s0, s1, n, w);
    let y1 = if y == -1 { 1 } else { y };
    let s2 = set_temp(s1, b1, y1);
    assert(read_temp(s1, m, w) == bool_val(y == -1));
    lemma_read_set(s1, b1, y1, w);
    lemma_agree_set_above(s1, b1, y1, n);
    lemma_opd_agree(oa, s1, s2, n, w);
    assert(read_temp(s2, m, w) == bool_val(y == -1));
    // i4: sdiv, which is defined since y1 is neither 0 nor -1
    lemma_sdiv_safe(x, y1, w);
    let qv = trunc_div(x, y1);
    let s3 = set_temp(s2, q, qv);
    lemma_read_set(s2, q, qv, w);
    lemma_agree_set_above(s2, q, qv, n);
    lemma_opd_agree(oa, s2, s3, n, w);
    assert(read_temp(s3, m, w) == bool_val(y == -1));
    assert(seq![i2, i3, i4] == seq![i2] + seq![i3, i4]);
    lemma_run_append(seq![i2], seq![i3, i4], s0, w);
    lemma_run_one(i2, s0, w);
    assert(seq![i3, i4] == seq![i3] + seq![i4]);
    lemma_run_append(seq![i3], seq![i4], s1, w);
    lemma_run_one(i3, s1, w);
    lemma_run_one(i4, s2, w);
    assert(run(head, st, w) == LRes::Ok(s3));
    lemma_agree_trans(st, s0, s1, n);
    lemma_agree_trans(st, s1, s2, n);
    lemma_agree_trans(st, s2, s3, n);
    lemma_trunc_div_neg_one(x);
    let r = 0 - x;
    lemma_wrap_in_range(r, w);
    if in_range(r, w) {
        lemma_wrap_id(r, w);
    }
    // the negation, then the final select
    match mode.overflow {
        Overflow::Wrap => {
            let i5 = Instr::Bin(Arith::Sub, ng, Opd::Imm(0), oa);
            lemma_run_one(i5, s3, w);
            let s4 = set_temp(s3, ng, wrap(r, w));
            lemma_read_set(s3, ng, wrap(r, w), w);
            lemma_agree_set_above(s3, ng, wrap(r, w), n);
            assert(read_temp(s4, m, w) == bool_val(y == -1));
            assert(read_temp(s4, q, w) == qv);
            let fin = if y == -1 { wrap(r, w) } else { qv };
            let s5 = set_temp(s4, res, fin);
            lemma_run_one(last[0], s4, w);
            assert(last == seq![last[0]]);
            lemma_read_set(s4, res, fin, w);
            lemma_agree_set_above(s4, res, fin, n);
            lemma_agree_trans(st, s3, s4, n);
            lemma_agree_trans(st, s4, s5, n);
        },
        Overflow::Trap => {
            let i5 = Instr::BinOvf(Arith::Sub, ng, ov, Opd::Imm(0), oa);
            let i6 = Instr::Select(bad, Opd::Reg(m), Opd::Reg(ov), Opd::Imm(0));
            let i7 = Instr::Guard(Opd::Reg(bad), Fault::Overflow);
            let o = bool_val(!in_range(r, w));
            let s4a = set_temp(s3, ng, wrap(r, w));
            let s4 = set_temp(s4a, ov, o);
            lemma_read_set(s3, ng, wrap(r, w), w);
            lemma_read_set(s4a, ov, o, w);
            assert(read_temp(s4, ng, w) == wrap(r, w));
            assert(read_temp(s4, m, w) == bool_val(y == -1));
            assert(read_temp(s4, q, w) == qv);
            let bv = if y == -1 { o } else { 0 };
            let s5 = set_temp(s4, bad, bv);
            lemma_read_set(s4, bad, bv, w);
            assert(read_temp(s5, ng, w) == wrap(r, w));
            assert(read_temp(s5, m, w) == bool_val(y == -1));
            assert(read_temp(s5, q, w) == qv);
            assert(neg == seq![i5] + seq![i6, i7]);
            assert(seq![i6, i7] == seq![i6] + seq![i7]);
            lemma_run_append(seq![i5], seq![i6, i7], s3, w);
            lemma_run_append(seq![i6], seq![i7], s4, w);
            lemma_run_one(i5, s3, w);
            lemma_run_one(i6, s4, w);
            lemma_run_one(i7, s5, w);
            if bv == 0 {
                let fin = if y == -1 { wrap(r, w) } else { qv };
                let s6 = set_temp(s5, res, fin);
                lemma_run_one(last[0], s5, w);
                assert(last == seq![last[0]]);
                lemma_read_set(s5, res, fin, w);
                lemma_agree_set_above(s3, ng, wrap(r, w), n);
                lemma_agree_set_above(s4a, ov, o, n);
                lemma_agree_set_above(s4, bad, bv, n);
                lemma_agree_set_above(s5, res, fin, n);
                lemma_agree_trans(st, s3, s4a, n);
                lemma_agree_trans(st, s4a, s4, n);
                lemma_agree_trans(st, s4, s5, n);
                lemma_agree_trans(st, s5, s6, n);
            }
        },
    }
}

// ----- the expression compiler ---------------------------------------------

pub struct ExpCode {
    pub instrs: Vec<Instr>,
    pub opd: Opd,
    /// First scratch register not used.
    pub next: Reg,
}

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
    let arith = match op {
        BinOp::Add => Some(Arith::Add),
        BinOp::Sub => Some(Arith::Sub),
        BinOp::Mul => Some(Arith::Mul),
        _ => None,
    };
    if let Some(aop) = arith {
        match mode.overflow {
            Overflow::Wrap => {
                proof {
                    lemma_arith_wrap(op, aop, oa, ob, d, n, mode);
                }
                let mut is = Vec::new();
                is.push(Instr::Bin(aop, d, oa, ob));
                proof {
                    assert(is@ =~= seq![Instr::Bin(aop, d, oa, ob)]);
                }
                Some((is, Opd::Reg(d), d + 1))
            },
            Overflow::Trap => {
                proof {
                    lemma_arith_trap(op, aop, oa, ob, d, n, mode);
                }
                let mut is = Vec::new();
                is.push(Instr::BinOvf(aop, d, d + 1, oa, ob));
                is.push(Instr::Guard(Opd::Reg(d + 1), Fault::Overflow));
                proof {
                    assert(is@ =~= seq![
                        Instr::BinOvf(aop, d, (d + 1) as Reg, oa, ob),
                        Instr::Guard(Opd::Reg((d + 1) as Reg), Fault::Overflow),
                    ]);
                }
                Some((is, Opd::Reg(d), d + 2))
            },
        }
    } else if matches!(op, BinOp::Div) {
        proof {
            lemma_div_code(oa, ob, d, n, mode);
        }
        let mut is = Vec::new();
        is.push(Instr::Cmp(Pred::Eq, d, ob, Opd::Imm(0)));
        is.push(Instr::Guard(Opd::Reg(d), Fault::DivByZero));
        is.push(Instr::Cmp(Pred::Eq, d + 1, ob, Opd::Imm(-1i64)));
        is.push(Instr::Select(d + 2, Opd::Reg(d + 1), Opd::Imm(1), ob));
        is.push(Instr::SDiv(d + 3, oa, Opd::Reg(d + 2)));
        match mode.overflow {
            Overflow::Wrap => {
                is.push(Instr::Bin(Arith::Sub, d + 4, Opd::Imm(0), oa));
            },
            Overflow::Trap => {
                is.push(Instr::BinOvf(Arith::Sub, d + 4, d + 5, Opd::Imm(0), oa));
                is.push(Instr::Select(d + 6, Opd::Reg(d + 1), Opd::Reg(d + 5), Opd::Imm(0)));
                is.push(Instr::Guard(Opd::Reg(d + 6), Fault::Overflow));
            },
        }
        is.push(Instr::Select(d + 7, Opd::Reg(d + 1), Opd::Reg(d + 4), Opd::Reg(d + 3)));
        proof {
            assert(is@ =~= div_seq(oa, ob, d, mode));
        }
        Some((is, Opd::Reg(d + 7), d + 8))
    } else {
        let p = match op {
            BinOp::Lt => Pred::Slt,
            BinOp::Le => Pred::Sle,
            BinOp::Eq => Pred::Eq,
            _ => Pred::Ne,
        };
        proof {
            lemma_cmp_code(op, p, oa, ob, d, n, mode);
        }
        let mut is = Vec::new();
        is.push(Instr::Cmp(p, d, oa, ob));
        proof {
            assert(is@ =~= seq![Instr::Cmp(p, d, oa, ob)]);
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
        Exp::Const(c) => {
            proof {
                assert forall|st: Env| #[trigger]
                    exp_code_ok_at(*e, Seq::<Instr>::empty(), Opd::Imm(*c), n, mode, st) by {
                    lemma_agree_refl(st, n);
                }
            }
            Some(ExpCode { instrs: Vec::new(), opd: Opd::Imm(*c), next: n })
        },
        Exp::Temp(t) => {
            proof {
                assert forall|st: Env| #[trigger]
                    exp_code_ok_at(*e, Seq::<Instr>::empty(), Opd::Reg(*t), n, mode, st) by {
                    lemma_agree_refl(st, n);
                }
            }
            Some(ExpCode { instrs: Vec::new(), opd: Opd::Reg(*t), next: n })
        },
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

// ----- straight-line statements ---------------------------------------------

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

/// Running `is` from a state `st` that agrees with `env` below `base` does
/// what `s` does from `env`: it ends in a state that agrees with the IR's
/// below `base`, or faults the same way.
pub open spec fn stm_code_ok_at(s: Stm, is: Seq<Instr>, base: Reg, mode: Mode, env: Env, st: Env, f: nat) -> bool {
    match exec(s, env, f, mode) {
        Outcome::Done(env2) => match run(is, st, mode.width) {
            LRes::Ok(st2) => agree(env2, st2, base),
            _ => false,
        },
        Outcome::Fault(e) => run(is, st, mode.width) == LRes::Fault(e),
        Outcome::Timeout => false,
    }
}

pub open spec fn stm_code_ok(s: Stm, is: Seq<Instr>, base: Reg, mode: Mode) -> bool {
    forall|env: Env, st: Env, f: nat|
        agree(env, st, base) ==> #[trigger] stm_code_ok_at(s, is, base, mode, env, st, f)
}

proof fn lemma_move_code(t: Temp, e: Exp, ie: Seq<Instr>, o: Opd, base: Reg, n2: Reg, mode: Mode)
    requires
        t < base,
        exp_below(e, base),
        exp_code_ok(e, ie, o, base, n2, mode),
    ensures
        stm_code_ok(Stm::Move(t, e), ie + seq![Instr::Mov(t, o)], base, mode),
{
    let w = mode.width;
    let i = Instr::Mov(t, o);
    let is = ie + seq![i];
    assert forall|env: Env, st: Env, f: nat| agree(env, st, base) implies #[trigger] stm_code_ok_at(
        Stm::Move(t, e),
        is,
        base,
        mode,
        env,
        st,
        f,
    ) by {
        lemma_run_append(ie, seq![i], st, w);
        lemma_eval_agree(e, env, st, base, mode);
        assert(exp_code_ok_at(e, ie, o, base, mode, st));
        if let Ev::Val(v) = eval(e, env, mode) {
            let st1 = run(ie, st, w)->Ok_0;
            lemma_run_one(i, st1, w);
            lemma_agree_trans(env, st, st1, base);
            lemma_agree_set_both(env, st1, t, v, base);
        }
    }
}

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
    let i = Instr::Store(oa, ov);
    let is = ia + iv + seq![i];
    assert forall|env: Env, st: Env, f: nat| agree(env, st, base) implies #[trigger] stm_code_ok_at(
        Stm::Store(a, v),
        is,
        base,
        mode,
        env,
        st,
        f,
    ) by {
        lemma_run_append(ia + iv, seq![i], st, w);
        lemma_run_append(ia, iv, st, w);
        lemma_eval_agree(a, env, st, base, mode);
        assert(exp_code_ok_at(a, ia, oa, base, mode, st));
        if let Ev::Val(x) = eval(a, env, mode) {
            let st1 = run(ia, st, w)->Ok_0;
            lemma_agree_trans(env, st, st1, base);
            lemma_eval_agree(v, env, st1, base, mode);
            assert(exp_code_ok_at(v, iv, ov, n1, mode, st1));
            if let Ev::Val(y) = eval(v, env, mode) {
                let st2 = run(iv, st1, w)->Ok_0;
                lemma_opd_agree(oa, st1, st2, n1, w);
                lemma_run_one(i, st2, w);
                lemma_agree_mono(st1, st2, n1, base);
                lemma_agree_trans(env, st1, st2, base);
                lemma_agree_store_both(env, st2, x, y, base);
            }
        }
    }
}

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
    assert forall|env: Env, st: Env, f: nat| agree(env, st, base) implies #[trigger] stm_code_ok_at(
        s,
        is,
        base,
        mode,
        env,
        st,
        f,
    ) by {
        lemma_run_append(ia, ib, st, w);
        assert(stm_code_ok_at(a, ia, base, mode, env, st, f));
        if let Outcome::Done(env1) = exec(a, env, f, mode) {
            let st1 = run(ia, st, w)->Ok_0;
            assert(stm_code_ok_at(b, ib, base, mode, env1, st1, f));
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
        Stm::Nop => {
            proof {
                assert forall|env: Env, st: Env, f: nat| agree(env, st, base) implies #[trigger] stm_code_ok_at(
                    *s,
                    Seq::<Instr>::empty(),
                    base,
                    mode,
                    env,
                    st,
                    f,
                ) by {}
            }
            Some(Vec::new())
        },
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

// ----- whole straight-line programs -------------------------------------------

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
        Exp::Mem(a) => exp_bound(a),
        Exp::BinOp(_, a, b) => {
            let x = exp_bound(a)?;
            let y = exp_bound(b)?;
            proof {
                lemma_exp_below_mono(**a, x, if x < y { y } else { x });
                lemma_exp_below_mono(**b, y, if x < y { y } else { x });
            }
            Some(if x < y { y } else { x })
        },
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
        _ => {},
    }
}

/// A register bound for the temporaries of `s`.
pub fn stm_bound(s: &Stm) -> (r: Option<Reg>)
    ensures
        r matches Some(n) ==> stm_below(*s, n),
    decreases *s,
{
    match s {
        Stm::Nop => Some(0),
        Stm::Move(t, e) => {
            let x = exp_bound(e)?;
            if *t == u32::MAX {
                return None;
            }
            let y = *t + 1;
            proof {
                lemma_exp_below_mono(*e, x, if x < y { y } else { x });
            }
            Some(if x < y { y } else { x })
        },
        Stm::Store(a, v) => {
            let x = exp_bound(a)?;
            let y = exp_bound(v)?;
            proof {
                lemma_exp_below_mono(*a, x, if x < y { y } else { x });
                lemma_exp_below_mono(*v, y, if x < y { y } else { x });
            }
            Some(if x < y { y } else { x })
        },
        Stm::Seq(a, b) => {
            let x = stm_bound(a)?;
            let y = stm_bound(b)?;
            let m = if x < y { y } else { x };
            proof {
                lemma_stm_below_mono(**a, x, m);
                lemma_stm_below_mono(**b, y, m);
            }
            Some(m)
        },
        Stm::If(c, a, b) => {
            let x = stm_bound(a)?;
            let y = stm_bound(b)?;
            let z = exp_bound(c)?;
            let m = if x < y { y } else { x };
            let m = if m < z { z } else { m };
            proof {
                lemma_stm_below_mono(**a, x, m);
                lemma_stm_below_mono(**b, y, m);
                lemma_exp_below_mono(*c, z, m);
            }
            Some(m)
        },
        Stm::While(c, b) => {
            let x = exp_bound(c)?;
            let y = stm_bound(b)?;
            proof {
                lemma_exp_below_mono(*c, x, if x < y { y } else { x });
                lemma_stm_below_mono(**b, y, if x < y { y } else { x });
            }
            Some(if x < y { y } else { x })
        },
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

proof fn lemma_straight_loop_free(s: Stm)
    requires
        straight(s),
    ensures
        loop_free(s),
    decreases s,
{
    if let Stm::Seq(a, b) = s {
        lemma_straight_loop_free(*a);
        lemma_straight_loop_free(*b);
    }
}

/// **Correctness of the block.**  Started from the IR's state, the block
/// never has undefined behaviour; it ends in a state that agrees with the
/// IR's on every temporary and on memory, or faults with the same error.
pub proof fn theorem_block_correct(s: Stm, b: Block, mode: Mode, env: Env, f: nat)
    requires
        straight(s),
        stm_code_ok(s, b.instrs@, b.base, mode),
    ensures
        run(b.instrs@, env, mode.width) != LRes::UB,
        exec(s, env, f, mode) is Done ==> run(b.instrs@, env, mode.width) is Ok && agree(
            exec(s, env, f, mode)->Done_0,
            run(b.instrs@, env, mode.width)->Ok_0,
            b.base,
        ),
        exec(s, env, f, mode) is Fault ==> run(b.instrs@, env, mode.width) == LRes::Fault(
            exec(s, env, f, mode)->Fault_0,
        ),
{
    lemma_agree_refl(env, b.base);
    lemma_straight_loop_free(s);
    lemma_loop_free_no_timeout(s, env, f, mode);
    assert(stm_code_ok_at(s, b.instrs@, b.base, mode, env, env, f));
}

} // verus!
