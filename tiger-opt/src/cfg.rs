//! Verified translation of structured statements to a control-flow graph
//! of basic blocks (`lir::BasicBlock`).
//!
//! The code for a statement takes `nblocks(s)` consecutive blocks:
//!
//! - straight-line code is one block (`codegen::compile_stm`) that ends
//!   by jumping on;
//! - `If(c, a, b)` is a block that computes `c` and branches to the code
//!   for `a` or for `b`, which follow it;
//! - `While(c, b)` is a block that computes `c` and branches to the code
//!   for `b`, which follows it and jumps back, or out of the loop;
//! - `Break(n)` is a jump to the exit of the `n + 1`-th enclosing loop.
//!
//! As in CompCert, the proof has two steps.  `stm_cfg_ok(s, bs, e, next,
//! brk)` says what the blocks hold: code for `s` from block `e` that jumps
//! to `next` when `s` finishes and to `brk[n]` on `Break(n)`.
//! `compile_cfg` builds blocks of which this holds (the structure), and
//! `lemma_cfg` shows that such blocks run as `s` does (the meaning).
//!
//! The IR and the control-flow graph need different fuel.  `While` uses a
//! unit per iteration, and the body gets what is left, so fuel bounds the
//! iterations of each loop; the graph uses a unit per jump, so fuel bounds
//! the jumps in total.  `theorem_cfg_correct` therefore relates them in
//! both directions: the graph never has undefined behaviour; when it ends
//! with some fuel, the IR ends the same way with that fuel; and when the
//! IR ends, the graph ends the same way with enough fuel.  So the two also
//! diverge together.
//!
//! The graph may also run out of memory, where the runtime has no room
//! for an object.  It does so only at a point the IR's run gets to, so its
//! events then are a prefix of the IR's (`ooms_after`); `lemma_cfg` says
//! which of the two it proves.
//!
//! A run that never ends is observed through its events, so the timeouts
//! keep them too (decision 41 of `OPT_HANDOFF.md`).  When the IR runs out
//! of fuel `f`, the graph runs out of every fuel up to `f` with a prefix
//! of the IR's events, and with enough fuel it gets past them
//! (`times_out`, `passes`).  So the graph prints nothing the IR does not,
//! and leaves out nothing the IR prints, unless it runs out of memory
//! first: on every target and under every cap, what it prints is a prefix
//! of what the IR prints.
//!
//! As in `codegen.rs`, the run starts from a machine state that agrees
//! with a well-typed state of the IR, under a certificate and a heap
//! typing; `lemma_cfg` carries the heap typing along and returns the one
//! the end states agree for (`ends_agree`).
use crate::codegen::*;
use crate::ir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::layout::*;
use crate::lir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::sem::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::shape::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::shape_sound::*;
use vstd::prelude::*;

verus! {

// ===== where the code goes ==============================================

/// How many blocks the code for `s` takes.
pub open spec fn nblocks(s: Stm) -> nat
    decreases s,
{
    if straight(s) {
        1
    } else {
        match s {
            Stm::Seq(a, b) => nblocks(*a) + nblocks(*b),
            Stm::If(_, a, b) => 1 + nblocks(*a) + nblocks(*b),
            Stm::While(_, b) => 1 + nblocks(*b),
            _ => 1,
        }
    }
}

/// From every machine state that agrees with a state of the IR in which
/// `cond` is well-typed, the instructions `is` compute `cond` into `o`.
pub open spec fn cond_ok(
    cond: Exp,
    is: Seq<Instr>,
    o: Opd,
    base: Reg,
    mode: Mode,
) -> bool {
    exp_computes(cond, is, o, base, base, mode)
}

/// The blocks `bs` hold code for `s` from block `e` on: it jumps to `next`
/// when `s` finishes, and to `brk[n]` on `Break(n)`.  The temporaries of
/// `s` are the registers below `base`.
pub open spec fn stm_cfg_ok(
    s: Stm,
    bs: Seq<BasicBlock>,
    e: Label,
    next: Label,
    brk: Seq<Label>,
    base: Reg,
    mode: Mode,
) -> bool
    decreases s,
{
    let blk = bs[e as int];
    &&& (e as int) < bs.len()
    &&& if straight(s) {
        blk.term == Term::Br(next) && stm_code_ok(s, blk.instrs@, base, mode)
    } else {
        match s {
            Stm::Seq(a, b) => {
                let m = e as nat + nblocks(*a);
                &&& m <= u32::MAX
                &&& stm_cfg_ok(*a, bs, e, m as Label, brk, base, mode)
                &&& stm_cfg_ok(*b, bs, m as Label, next, brk, base, mode)
            },
            Stm::If(c, a, b) => {
                let (la, lb) = (e as nat + 1, e as nat + 1 + nblocks(*a));
                &&& lb <= u32::MAX
                &&& exp_below(c, base)
                &&& match blk.term {
                    Term::CondBr(o, l1, l2) => {
                        &&& l1 == la as Label
                        &&& l2 == lb as Label
                        &&& cond_ok(c, blk.instrs@, o, base, mode)
                    },
                    _ => false,
                }
                &&& stm_cfg_ok(*a, bs, la as Label, next, brk, base, mode)
                &&& stm_cfg_ok(*b, bs, lb as Label, next, brk, base, mode)
            },
            Stm::While(c, b) => {
                let lb = e as nat + 1;
                // the body jumps back to `e` when it finishes, and its
                // `Break(0)` leaves the loop
                let brk2 = seq![next] + brk;
                &&& lb <= u32::MAX
                &&& exp_below(c, base)
                &&& match blk.term {
                    Term::CondBr(o, l1, l2) => {
                        &&& l1 == lb as Label
                        &&& l2 == next
                        &&& cond_ok(c, blk.instrs@, o, base, mode)
                    },
                    _ => false,
                }
                &&& stm_cfg_ok(*b, bs, lb as Label, e, brk2, base, mode)
            },
            Stm::Break(n) => {
                &&& (n as int) < brk.len()
                &&& blk.instrs@.len() == 0
                &&& blk.term == Term::Br(brk[n as int])
            },
            _ => false,
        }
    }
}

/// Code at blocks that `bs2` keeps is still there.
pub proof fn lemma_cfg_ok_extend(
    s: Stm,
    bs: Seq<BasicBlock>,
    bs2: Seq<BasicBlock>,
    e: Label,
    next: Label,
    brk: Seq<Label>,
    base: Reg,
    mode: Mode,
)
    requires
        stm_cfg_ok(s, bs, e, next, brk, base, mode),
        bs2.len() >= bs.len(),
        forall|l: int| 0 <= l < bs.len() ==> bs2[l] == bs[l],
    ensures
        stm_cfg_ok(s, bs2, e, next, brk, base, mode),
    decreases s,
{
    assert(bs2[e as int] == bs[e as int]);
    if !straight(s) {
        match s {
            Stm::Seq(a, b) => {
                let m = (e as nat + nblocks(*a)) as Label;
                lemma_cfg_ok_extend(*a, bs, bs2, e, m, brk, base, mode);
                lemma_cfg_ok_extend(*b, bs, bs2, m, next, brk, base, mode);
            },
            Stm::If(_, a, b) => {
                let la = (e as nat + 1) as Label;
                let lb = (e as nat + 1 + nblocks(*a)) as Label;
                lemma_cfg_ok_extend(*a, bs, bs2, la, next, brk, base, mode);
                lemma_cfg_ok_extend(*b, bs, bs2, lb, next, brk, base, mode);
            },
            Stm::While(_, b) => {
                let lb = (e as nat + 1) as Label;
                let brk2 = seq![next] + brk;
                lemma_cfg_ok_extend(*b, bs, bs2, lb, e, brk2, base, mode);
            },
            _ => {},
        }
    }
}

// ===== how the code runs ================================================

/// From block `e` in state `st`, the code gets to block `l` in state `st2`
/// after `k` jumps: with fuel `g >= k`, running from `e` is running from
/// `l` with fuel `g - k`.
pub open spec fn reaches(
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k: nat,
    l: Label,
    st2: LState,
    w: Width,
) -> bool {
    forall|g: nat|
        g >= k ==> #[trigger] run_cfg(bs, e, st, g, w) == run_cfg(
            bs,
            l,
            st2,
            (g - k) as nat,
            w,
        )
}

/// From block `e` in state `st`, the code ends with `r` (a fault or an
/// `exit`) given fuel `k` or more.
pub open spec fn ends_after(
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k: nat,
    r: CRes,
    w: Width,
) -> bool {
    forall|g: nat| g >= k ==> #[trigger] run_cfg(bs, e, st, g, w) == r
}

/// `r` is the end for want of room for an object, with events that are a
/// prefix of `evs`.
pub open spec fn cres_oom(r: CRes, evs: Seq<Event>) -> bool {
    r matches CRes::OutOfMemory(wd) && prefix(wd.events, evs)
}

/// From block `e` in state `st`, the code runs out of memory given fuel
/// `k` or more, with events that are a prefix of `evs`.
pub open spec fn ooms_after(
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k: nat,
    evs: Seq<Event>,
    w: Width,
) -> bool {
    forall|g: nat| g >= k ==> cres_oom(#[trigger] run_cfg(bs, e, st, g, w), evs)
}

/// `r` is out of fuel, with events that are a prefix of `evs`.
pub open spec fn ctimeout_within(r: CRes, evs: Seq<Event>) -> bool {
    r matches CRes::Timeout(wd) && prefix(wd.events, evs)
}

/// From block `e` in state `st`, the code runs out of fuel `f` or less,
/// with events that are a prefix of `evs`.
pub open spec fn times_out(
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    f: nat,
    evs: Seq<Event>,
    w: Width,
) -> bool {
    forall|g: nat|
        g <= f ==> ctimeout_within(#[trigger] run_cfg(bs, e, st, g, w), evs)
}

/// From block `e` in state `st`, given fuel `k` or more, the code gets past
/// the events `evs`: however it ends, its events extend them (or it has
/// undefined behaviour, which the theorems rule out).
pub open spec fn passes(
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k: nat,
    evs: Seq<Event>,
    w: Width,
) -> bool {
    forall|g: nat|
        g >= k ==> (#[trigger] run_cfg(bs, e, st, g, w) is UB || prefix(
            evs,
            cres_events(run_cfg(bs, e, st, g, w)),
        ))
}

/// The code from block `e`, started in `st`, goes where the IR outcome `o`
/// with fuel `f` says: it reaches `next` (or `brk[n]`) after `k` jumps in
/// state `st2`, faults or exits the same way, in the same world, or runs
/// out of fuel `f` or less with a prefix of the IR's events, and gets past
/// them with fuel `k` or more.
pub open spec fn follows(
    o: Outcome,
    bs: Seq<BasicBlock>,
    e: Label,
    next: Label,
    brk: Seq<Label>,
    st: LState,
    f: nat,
    k: nat,
    st2: LState,
    w: Width,
) -> bool {
    match o {
        Outcome::Done(_) => reaches(bs, e, st, k, next, st2, w),
        Outcome::Break(n, _) => {
            &&& n < brk.len()
            &&& reaches(bs, e, st, k, brk[n as int], st2, w)
        },
        Outcome::Fault(x, wd) => {
            ends_after(bs, e, st, k, CRes::Fault(x, wd), w)
        },
        Outcome::Exit(c, wd) => {
            ends_after(bs, e, st, k, CRes::Exit(c, wd), w)
        },
        Outcome::Timeout(wd) => {
            &&& times_out(bs, e, st, f, wd.events, w)
            &&& passes(bs, e, st, k, wd.events, w)
        },
    }
}

/// When the IR outcome `o` ends normally or by a `break`, the machine
/// state `st2` agrees with its end state, for a heap typing `ht2` that
/// extends `ht`.
pub open spec fn ends_agree(
    o: Outcome,
    st2: LState,
    cert: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    ht2: HeapTys,
    base: Reg,
    w: Width,
) -> bool {
    end_env(o) matches Some(env2) ==> {
        &&& grows(ht, ht2)
        &&& agree(cert, lits, g, ht2, env2, st2, base, w)
    }
}

/// A block that ends in `st1` and jumps: one jump on, at its target.
proof fn lemma_jump(
    bs: Seq<BasicBlock>,
    l: Label,
    st: LState,
    st1: LState,
    w: Width,
)
    requires
        (l as int) < bs.len(),
        run(bs[l as int].instrs@, st, w) == LRes::Ok(st1),
        !(bs[l as int].term is Ret),
    ensures
        reaches(bs, l, st, 1, target(bs[l as int].term, st1, w), st1, w),
        run_cfg(bs, l, st, 0, w) == CRes::Timeout(st1.world),
{
}

proof fn lemma_reaches_trans(
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k1: nat,
    m: Label,
    st1: LState,
    k2: nat,
    l: Label,
    st2: LState,
    w: Width,
)
    requires
        reaches(bs, e, st, k1, m, st1, w),
        reaches(bs, m, st1, k2, l, st2, w),
    ensures
        reaches(bs, e, st, k1 + k2, l, st2, w),
{
    assert forall|g: nat| g >= k1 + k2 implies #[trigger] run_cfg(
        bs,
        e,
        st,
        g,
        w,
    ) == run_cfg(bs, l, st2, (g - (k1 + k2)) as nat, w) by {
        let (g1, g2) = ((g - k1) as nat, (g - k1 - k2) as nat);
        assert(run_cfg(bs, e, st, g, w) == run_cfg(bs, m, st1, g1, w));
        assert(run_cfg(bs, m, st1, g1, w) == run_cfg(bs, l, st2, g2, w));
    }
}

/// The code from `e` gets to `m` in `k1` jumps, and from there it runs out
/// of fuel `f2` or less with a prefix of `evs`: then it runs out of fuel
/// `f <= f2 + k1` or less from `e`, with a prefix of `evs` too.
proof fn lemma_reaches_timeout(
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k1: nat,
    m: Label,
    st1: LState,
    f2: nat,
    f: nat,
    evs: Seq<Event>,
    w: Width,
)
    requires
        reaches(bs, e, st, k1, m, st1, w),
        times_out(bs, m, st1, f2, evs, w),
        f <= f2 + k1,
    ensures
        times_out(bs, e, st, f, evs, w),
{
    assert forall|g: nat| g <= f implies ctimeout_within(
        #[trigger] run_cfg(bs, e, st, g, w),
        evs,
    ) by {
        if g >= k1 {
            // { at `m` with fuel g - k1 <= f2 }
            let g1 = (g - k1) as nat;
            assert(run_cfg(bs, e, st, g, w) == run_cfg(bs, m, st1, g1, w));
            assert(ctimeout_within(run_cfg(bs, m, st1, g1, w), evs));
        } else {
            // with k1 it is at `m` with no fuel left, out of fuel with a
            // prefix of evs
            let r1 = run_cfg(bs, e, st, k1, w);
            assert(r1 == run_cfg(bs, m, st1, 0, w));
            assert(ctimeout_within(run_cfg(bs, m, st1, 0, w), evs));
            if !(run_cfg(bs, e, st, g, w) is Timeout) {
                // a run that ended with g would end the same way with k1
                lemma_run_cfg_mono(bs, e, st, g, k1, w);
            }
            // { out of fuel with g, with a prefix of what it has with k1 }
            lemma_run_cfg_events_mono(bs, e, st, g, k1, w);
            let wg = run_cfg(bs, e, st, g, w)->Timeout_0;
            let w1 = r1->Timeout_0;
            lemma_prefix_trans(wg.events, w1.events, evs);
        }
    }
}

/// The code from `e` gets to `m` in `k1` jumps, and from there it gets
/// past `evs` with fuel `k`: then from `e` it does with fuel `k1 + k`.
proof fn lemma_passes_after(
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k1: nat,
    m: Label,
    st1: LState,
    k: nat,
    evs: Seq<Event>,
    w: Width,
)
    requires
        reaches(bs, e, st, k1, m, st1, w),
        passes(bs, m, st1, k, evs, w),
    ensures
        passes(bs, e, st, k1 + k, evs, w),
{
    assert forall|g: nat| g >= k1 + k implies (#[trigger] run_cfg(
        bs,
        e,
        st,
        g,
        w,
    ) is UB || prefix(evs, cres_events(run_cfg(bs, e, st, g, w)))) by {
        let g1 = (g - k1) as nat;
        assert(run_cfg(bs, e, st, g, w) == run_cfg(bs, m, st1, g1, w));
        assert(run_cfg(bs, m, st1, g1, w) is UB || prefix(
            evs,
            cres_events(run_cfg(bs, m, st1, g1, w)),
        ));
    }
}

/// After `k1` jumps from `e` to `m`, the code from `m` ends with `r`; then
/// so does the code from `e`, `k1` jumps later.
proof fn lemma_ends_after(
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k1: nat,
    m: Label,
    st1: LState,
    k: nat,
    r: CRes,
    w: Width,
)
    requires
        reaches(bs, e, st, k1, m, st1, w),
        ends_after(bs, m, st1, k, r, w),
    ensures
        ends_after(bs, e, st, k1 + k, r, w),
{
    assert forall|g: nat| g >= k1 + k implies #[trigger] run_cfg(
        bs,
        e,
        st,
        g,
        w,
    ) == r by {
        let g1 = (g - k1) as nat;
        assert(run_cfg(bs, e, st, g, w) == run_cfg(bs, m, st1, g1, w));
        assert(run_cfg(bs, m, st1, g1, w) == r);
    }
}

/// After `k1` jumps from `e` to `m`, the code from `m` runs out of memory;
/// then so does the code from `e`, `k1` jumps later.
proof fn lemma_ooms_after(
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k1: nat,
    m: Label,
    st1: LState,
    k: nat,
    evs: Seq<Event>,
    w: Width,
)
    requires
        reaches(bs, e, st, k1, m, st1, w),
        ooms_after(bs, m, st1, k, evs, w),
    ensures
        ooms_after(bs, e, st, k1 + k, evs, w),
{
    assert forall|g: nat| g >= k1 + k implies cres_oom(
        #[trigger] run_cfg(bs, e, st, g, w),
        evs,
    ) by {
        let g1 = (g - k1) as nat;
        assert(run_cfg(bs, e, st, g, w) == run_cfg(bs, m, st1, g1, w));
        assert(cres_oom(run_cfg(bs, m, st1, g1, w), evs));
    }
}

/// Running out of memory with a prefix of `evs` is running out of memory
/// with a prefix of `evs2`, which `evs` is a prefix of.
proof fn lemma_ooms_grow(
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k: nat,
    evs: Seq<Event>,
    evs2: Seq<Event>,
    w: Width,
)
    requires
        ooms_after(bs, e, st, k, evs, w),
        prefix(evs, evs2),
    ensures
        ooms_after(bs, e, st, k, evs2, w),
{
    assert forall|g: nat| g >= k implies cres_oom(
        #[trigger] run_cfg(bs, e, st, g, w),
        evs2,
    ) by {
        assert(cres_oom(run_cfg(bs, e, st, g, w), evs));
        let wd = run_cfg(bs, e, st, g, w)->OutOfMemory_0;
        lemma_prefix_trans(wd.events, evs, evs2);
    }
}

/// After `k1` jumps from `e` to `m`, the code from `m` follows `o`; then
/// the code from `e` follows `o` too, `k1` jumps later, with fuel up to
/// `f <= f2 + k1`.
proof fn lemma_follows_after(
    o: Outcome,
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k1: nat,
    m: Label,
    st1: LState,
    next: Label,
    brk: Seq<Label>,
    f2: nat,
    f: nat,
    k: nat,
    st2: LState,
    w: Width,
)
    requires
        reaches(bs, e, st, k1, m, st1, w),
        follows(o, bs, m, next, brk, st1, f2, k, st2, w),
        f <= f2 + k1,
    ensures
        follows(o, bs, e, next, brk, st, f, k1 + k, st2, w),
{
    match o {
        Outcome::Done(_) => {
            lemma_reaches_trans(bs, e, st, k1, m, st1, k, next, st2, w);
        },
        Outcome::Break(n, _) => {
            let l = brk[n as int];
            lemma_reaches_trans(bs, e, st, k1, m, st1, k, l, st2, w);
        },
        Outcome::Fault(x, wd) => {
            let r = CRes::Fault(x, wd);
            lemma_ends_after(bs, e, st, k1, m, st1, k, r, w);
        },
        Outcome::Exit(c, wd) => {
            let r = CRes::Exit(c, wd);
            lemma_ends_after(bs, e, st, k1, m, st1, k, r, w);
        },
        Outcome::Timeout(wd) => {
            let evs = wd.events;
            lemma_reaches_timeout(bs, e, st, k1, m, st1, f2, f, evs, w);
            lemma_passes_after(bs, e, st, k1, m, st1, k, evs, w);
        },
    }
}

/// **Blocks that hold code for `s` run as `s` does**: from a machine state
/// that agrees with the IR's, the run from `e` follows the IR's outcome
/// with fuel `f` (`follows`), and ends, if the IR's run ends normally or by
/// a `break`, in a state that agrees with the IR's (`ends_agree`).  Or, if
/// the result's last part is `true`, it runs out of memory after a number
/// of jumps, with a prefix of the IR's events (`ooms_after`).  The result
/// is the number of jumps, the state in which the code reaches `next` or
/// `brk[n]`, the heap typing it agrees for, and whether it ran out of
/// memory.
pub proof fn lemma_cfg(
    s: Stm,
    bs: Seq<BasicBlock>,
    e: Label,
    next: Label,
    brk: Seq<Label>,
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
) -> (r: (nat, LState, HeapTys, bool))
    requires
        stm_cfg_ok(s, bs, e, next, brk, base, mode),
        stm_ok(s, cert, lits, g),
        agree(cert, lits, g, ht, env, st, base, mode.width),
    ensures
        r.3 ==> ooms_after(
            bs,
            e,
            st,
            r.0,
            events_of(exec(s, env, f, mode, fs)),
            mode.width,
        ),
        !r.3 ==> follows(
            exec(s, env, f, mode, fs),
            bs,
            e,
            next,
            brk,
            st,
            f,
            r.0,
            r.1,
            mode.width,
        ),
        !r.3 ==> ends_agree(
            exec(s, env, f, mode, fs),
            r.1,
            cert,
            lits,
            g,
            ht,
            r.2,
            base,
            mode.width,
        ),
    decreases f, s,
{
    let w = mode.width;
    let blk = bs[e as int];
    if straight(s) {
        // one block, then a jump to `next`
        assert(stm_code_ok_at(
            s, blk.instrs@, base, mode, cert, lits, g, ht, env, st, f, fs,
        ));
        if run(blk.instrs@, st, w) is OutOfMemory {
            // out of memory in the block, whatever the fuel
            return (0, st, ht, true);
        }
        if let Outcome::Done(env2) = exec(s, env, f, mode, fs) {
            let st2 = run(blk.instrs@, st, w)->Ok_0;
            let ht2 = choose|ht2: HeapTys|
                grows(ht, ht2) && agree(cert, lits, g, ht2, env2, st2, base, w);
            lemma_jump(bs, e, st, st2, w);
            return (1, st2, ht2, false);
        }
        return (0, st, ht, false);
    }
    match s {
        Stm::Seq(a, b) => {
            let m = (e as nat + nblocks(*a)) as Label;
            let (ka, sa, hta, oa) = lemma_cfg(
                *a,
                bs,
                e,
                m,
                brk,
                base,
                mode,
                cert,
                lits,
                g,
                ht,
                env,
                st,
                f,
                fs,
            );
            let o1 = exec(*a, env, f, mode, fs);
            if oa {
                // out of memory in `a`, with a prefix of a's events, which
                // lead to those of `a; b`
                if let Outcome::Done(env1) = o1 {
                    let o2 = exec(*b, env1, f, mode, fs);
                    lemma_events_grow(*b, env1, f, mode, fs);
                    let (ev1, ev2) = (events_of(o1), events_of(o2));
                    lemma_ooms_grow(bs, e, st, ka, ev1, ev2, w);
                }
                return (ka, sa, hta, true);
            }
            if let Outcome::Done(env1) = o1 {
                // { at `m` in sa, which agrees with env1 }; then `b`
                let (kb, sb, htb, ob) = lemma_cfg(
                    *b,
                    bs,
                    m,
                    next,
                    brk,
                    base,
                    mode,
                    cert,
                    lits,
                    g,
                    hta,
                    env1,
                    sa,
                    f,
                    fs,
                );
                let o = exec(*b, env1, f, mode, fs);
                if ob {
                    // out of memory in `b`
                    let ev = events_of(o);
                    lemma_ooms_after(bs, e, st, ka, m, sa, kb, ev, w);
                    return (ka + kb, sb, htb, true);
                }
                lemma_follows_after(
                    o,
                    bs,
                    e,
                    st,
                    ka,
                    m,
                    sa,
                    next,
                    brk,
                    f,
                    f,
                    kb,
                    sb,
                    w,
                );
                if end_env(o) is Some {
                    lemma_grows_trans(ht, hta, htb);
                }
                (ka + kb, sb, htb, false)
            } else {
                // a `break`, a fault, an `exit` or a timeout in `a` ends the
                // sequence
                (ka, sa, hta, false)
            }
        },
        Stm::If(cond, a, b) => {
            let (ic, o) = (blk.instrs@, blk.term->CondBr_0);
            assert(computes(ic, st, o, eval(cond, env, mode), base, w));
            if let Ev::Val(v) = eval(cond, env, mode) {
                // { o = v, agree(env, st1) }; then the branch taken
                let st1 = run(blk.instrs@, st, w)->Ok_0;
                lemma_agree_same(cert, lits, g, ht, env, st, st1, base, w);
                lemma_jump(bs, e, st, st1, w);
                let (sub, l) = if v != 0 {
                    (*a, (e as nat + 1) as Label)
                } else {
                    (*b, (e as nat + 1 + nblocks(*a)) as Label)
                };
                let (k, st2, ht2, osub) = lemma_cfg(
                    sub,
                    bs,
                    l,
                    next,
                    brk,
                    base,
                    mode,
                    cert,
                    lits,
                    g,
                    ht,
                    env,
                    st1,
                    f,
                    fs,
                );
                let ob = exec(sub, env, f, mode, fs);
                if osub {
                    // out of memory in the branch
                    let ev = events_of(ob);
                    lemma_ooms_after(bs, e, st, 1, l, st1, k, ev, w);
                    return (1 + k, st2, ht2, true);
                }
                lemma_follows_after(
                    ob,
                    bs,
                    e,
                    st,
                    1,
                    l,
                    st1,
                    next,
                    brk,
                    f,
                    f,
                    k,
                    st2,
                    w,
                );
                (1 + k, st2, ht2, false)
            } else {
                // the condition faults
                (0, st, ht, false)
            }
        },
        Stm::While(cond, b) => {
            let (ic, o) = (blk.instrs@, blk.term->CondBr_0);
            let lb = (e as nat + 1) as Label;
            let brk2 = seq![next] + brk;
            assert(computes(ic, st, o, eval(cond, env, mode), base, w));
            if let Ev::Val(v) = eval(cond, env, mode) {
                let st1 = run(blk.instrs@, st, w)->Ok_0;
                lemma_agree_same(cert, lits, g, ht, env, st, st1, base, w);
                lemma_jump(bs, e, st, st1, w);
                assert(grows(ht, ht));
                if v == 0 {
                    // the loop ends in st1
                    return (1, st1, ht, false);
                }
                if f == 0 {
                    // out of fuel here, in env's world, as the IR; and
                    // from here on, every run gets past its events
                    let ev = env.world.events;
                    assert(ctimeout_within(run_cfg(bs, e, st, 0, w), ev));
                    assert forall|g: nat| g >= 0 implies (#[trigger] run_cfg(
                        bs,
                        e,
                        st,
                        g,
                        w,
                    ) is UB || prefix(
                        env.world.events,
                        cres_events(run_cfg(bs, e, st, g, w)),
                    )) by {
                        lemma_run_cfg_events(bs, e, st, g, w);
                    }
                    return (0, st, ht, false);
                }
                // { at the body, in st1 }
                let f1 = (f - 1) as nat;
                let (kb, sb, htb, oom) = lemma_cfg(
                    *b,
                    bs,
                    lb,
                    e,
                    brk2,
                    base,
                    mode,
                    cert,
                    lits,
                    g,
                    ht,
                    env,
                    st1,
                    f1,
                    fs,
                );
                let ob = exec(*b, env, f1, mode, fs);
                if oom {
                    // out of memory in the body, with a prefix of its
                    // events, which lead to the loop's
                    let ev = events_of(ob);
                    lemma_ooms_after(bs, e, st, 1, lb, st1, kb, ev, w);
                    if let Outcome::Done(env1) = ob {
                        let or = exec(s, env1, f1, mode, fs);
                        lemma_events_grow(s, env1, f1, mode, fs);
                        let ev2 = events_of(or);
                        lemma_ooms_grow(bs, e, st, 1 + kb, ev, ev2, w);
                    }
                    return (1 + kb, sb, htb, true);
                }
                match ob {
                    Outcome::Done(env1) => {
                        // { back at `e`, in sb }; then the rest of the loop
                        lemma_reaches_trans(
                            bs,
                            e,
                            st,
                            1,
                            lb,
                            st1,
                            kb,
                            e,
                            sb,
                            w,
                        );
                        let (kr, sr, htr, orest) = lemma_cfg(
                            s,
                            bs,
                            e,
                            next,
                            brk,
                            base,
                            mode,
                            cert,
                            lits,
                            g,
                            htb,
                            env1,
                            sb,
                            f1,
                            fs,
                        );
                        let or = exec(s, env1, f1, mode, fs);
                        if orest {
                            // out of memory in the rest of the loop
                            let ev = events_of(or);
                            let k1 = 1 + kb;
                            lemma_ooms_after(bs, e, st, k1, e, sb, kr, ev, w);
                            return (1 + kb + kr, sr, htr, true);
                        }
                        lemma_follows_after(
                            or,
                            bs,
                            e,
                            st,
                            1 + kb,
                            e,
                            sb,
                            next,
                            brk,
                            f1,
                            f,
                            kr,
                            sr,
                            w,
                        );
                        if end_env(or) is Some {
                            lemma_grows_trans(ht, htb, htr);
                        }
                        (1 + kb + kr, sr, htr, false)
                    },
                    Outcome::Break(n, _) => {
                        // `Break(0)` jumps to `next`, `Break(n + 1)` to
                        // `brk[n]`
                        let l = brk2[n as int];
                        lemma_reaches_trans(
                            bs,
                            e,
                            st,
                            1,
                            lb,
                            st1,
                            kb,
                            l,
                            sb,
                            w,
                        );
                        (1 + kb, sb, htb, false)
                    },
                    _ => {
                        lemma_follows_after(
                            ob,
                            bs,
                            e,
                            st,
                            1,
                            lb,
                            st1,
                            e,
                            brk2,
                            f1,
                            f,
                            kb,
                            sb,
                            w,
                        );
                        (1 + kb, sb, htb, false)
                    },
                }
            } else {
                (0, st, ht, false)
            }
        },
        Stm::Break(_) => {
            // an empty block that jumps to `brk[n]`
            assert(run(blk.instrs@, st, w) == LRes::Ok(st));
            assert(grows(ht, ht));
            lemma_jump(bs, e, st, st, w);
            (1, st, ht, false)
        },
        _ => (0, st, ht, false),
    }
}

// ===== the compiler =====================================================

pub fn nblocks_of(s: &Stm) -> (r: Option<u32>)
    ensures
        r matches Some(n) ==> n as nat == nblocks(*s),
    decreases *s,
{
    if is_straight(s) {
        return Some(1);
    }
    match s {
        Stm::Seq(a, b) => {
            let (x, y) = (nblocks_of(a)?, nblocks_of(b)?);
            if x > u32::MAX - y {
                return None;
            }
            Some(x + y)
        },
        Stm::If(_, a, b) => {
            let (x, y) = (nblocks_of(a)?, nblocks_of(b)?);
            if x >= u32::MAX - y {
                return None;
            }
            Some(1 + x + y)
        },
        Stm::While(_, b) => {
            let x = nblocks_of(b)?;
            if x == u32::MAX {
                return None;
            }
            Some(1 + x)
        },
        _ => Some(1),
    }
}

/// `next`, then `brk`.
fn push_front(next: Label, brk: &Vec<Label>) -> (r: Vec<Label>)
    ensures
        r@ == seq![next] + brk@,
{
    let mut r = Vec::new();
    r.push(next);
    let mut i: usize = 0;
    while i < brk.len()
        invariant
            i <= brk@.len(),
            r@ == seq![next] + brk@.subrange(0, i as int),
        decreases brk@.len() - i,
    {
        r.push(brk[i]);
        i = i + 1;
        proof {
            assert(r@ =~= seq![next] + brk@.subrange(0, i as int));
        }
    }
    proof {
        assert(brk@.subrange(0, brk@.len() as int) =~= brk@);
    }
    r
}

/// `bs1` is `bs0` with code for `s` appended, from block `bs0.len()` on,
/// if `ok`; the blocks of `bs0` stay either way.
pub open spec fn appended(
    s: Stm,
    bs0: Seq<BasicBlock>,
    bs1: Seq<BasicBlock>,
    ok: bool,
    next: Label,
    brk: Seq<Label>,
    base: Reg,
    mode: Mode,
) -> bool {
    &&& bs1.len() >= bs0.len()
    &&& forall|l: int| 0 <= l < bs0.len() ==> bs1[l] == bs0[l]
    &&& ok ==> {
        &&& bs1.len() == bs0.len() + nblocks(s)
        &&& bs0.len() <= u32::MAX
        &&& stm_cfg_ok(s, bs1, bs0.len() as Label, next, brk, base, mode)
    }
}

/// Compile `s` into blocks appended to `bs`, with temporaries below
/// `base`; `false` if a label or a register runs out, or `s` does not
/// compile to a control-flow graph.
pub fn compile_cfg(
    s: &Stm,
    next: Label,
    brk: &Vec<Label>,
    base: Reg,
    mode: Mode,
    bs: &mut Vec<BasicBlock>,
) -> (ok: bool)
    requires
        stm_below(*s, base),
    ensures
        appended(*s, old(bs)@, final(bs)@, ok, next, brk@, base, mode),
    decreases *s, 1nat,
{
    if bs.len() >= u32::MAX as usize {
        return false;
    }
    if is_straight(s) {
        return compile_straight(s, next, base, mode, bs);
    }
    match s {
        Stm::Seq(_, _) => compile_seq(s, next, brk, base, mode, bs),
        Stm::If(_, _, _) => compile_if(s, next, brk, base, mode, bs),
        Stm::While(_, _) => compile_while(s, next, brk, base, mode, bs),
        Stm::Break(_) => compile_break(s, brk, base, mode, bs),
        _ => false,
    }
}

/// Straight-line code: one block, then a jump to `next`.
fn compile_straight(
    s: &Stm,
    next: Label,
    base: Reg,
    mode: Mode,
    bs: &mut Vec<BasicBlock>,
) -> (ok: bool)
    requires
        straight(*s),
        stm_below(*s, base),
        old(bs)@.len() < u32::MAX,
    ensures
        forall|brk: Seq<Label>|
            appended(*s, old(bs)@, final(bs)@, ok, next, brk, base, mode),
{
    let is = match compile_stm(s, base, mode) {
        Some(is) => is,
        None => return false,
    };
    bs.push(BasicBlock { instrs: is, term: Term::Br(next) });
    true
}

/// `a; b`: the code for `a`, which goes on to the code for `b`.
fn compile_seq(
    s: &Stm,
    next: Label,
    brk: &Vec<Label>,
    base: Reg,
    mode: Mode,
    bs: &mut Vec<BasicBlock>,
) -> (ok: bool)
    requires
        s is Seq,
        !straight(*s),
        stm_below(*s, base),
        old(bs)@.len() < u32::MAX,
    ensures
        appended(*s, old(bs)@, final(bs)@, ok, next, brk@, base, mode),
    decreases *s, 0nat,
{
    let (a, b) = match s {
        Stm::Seq(a, b) => (a, b),
        _ => return false,
    };
    let e = bs.len() as Label;
    let na = match nblocks_of(a) {
        Some(n) => n,
        None => return false,
    };
    if na > u32::MAX - e {
        return false;
    }
    let m = e + na;
    if !compile_cfg(a, m, brk, base, mode, bs) {
        return false;
    }
    let ghost bs1 = bs@;
    if !compile_cfg(b, next, brk, base, mode, bs) {
        return false;
    }
    proof {
        lemma_cfg_ok_extend(**a, bs1, bs@, e, m, brk@, base, mode);
    }
    true
}

/// `if c then a else b`: a block that computes `c` and branches to the
/// code for `a` or for `b`, which follow it.
fn compile_if(
    s: &Stm,
    next: Label,
    brk: &Vec<Label>,
    base: Reg,
    mode: Mode,
    bs: &mut Vec<BasicBlock>,
) -> (ok: bool)
    requires
        s is If,
        stm_below(*s, base),
        old(bs)@.len() < u32::MAX,
    ensures
        appended(*s, old(bs)@, final(bs)@, ok, next, brk@, base, mode),
    decreases *s, 0nat,
{
    let (c, a, b) = match s {
        Stm::If(c, a, b) => (c, a, b),
        _ => return false,
    };
    let e = bs.len() as Label;
    let ce = match compile_exp(c, base, base, mode) {
        Some(ce) => ce,
        None => return false,
    };
    let na = match nblocks_of(a) {
        Some(n) => n,
        None => return false,
    };
    if na >= u32::MAX - e {
        return false;
    }
    let (la, lb) = (e + 1, e + 1 + na);
    let ghost (ic, o) = (ce.instrs@, ce.opd);
    let term = Term::CondBr(ce.opd, la, lb);
    bs.push(BasicBlock { instrs: ce.instrs, term });
    let ghost bs1 = bs@;
    if !compile_cfg(a, next, brk, base, mode, bs) {
        return false;
    }
    let ghost bs2 = bs@;
    if !compile_cfg(b, next, brk, base, mode, bs) {
        return false;
    }
    proof {
        assert(bs@[e as int] == bs1[e as int]);
        assert(cond_ok(*c, ic, o, base, mode));
        lemma_cfg_ok_extend(**a, bs2, bs@, la, next, brk@, base, mode);
    }
    true
}

/// `while c do b`: a block that computes `c` and branches to the code for
/// `b`, which follows it and jumps back, or to `next`.  In `b`, `Break(0)`
/// jumps to `next`.
fn compile_while(
    s: &Stm,
    next: Label,
    brk: &Vec<Label>,
    base: Reg,
    mode: Mode,
    bs: &mut Vec<BasicBlock>,
) -> (ok: bool)
    requires
        s is While,
        stm_below(*s, base),
        old(bs)@.len() < u32::MAX,
    ensures
        appended(*s, old(bs)@, final(bs)@, ok, next, brk@, base, mode),
    decreases *s, 0nat,
{
    let (c, b) = match s {
        Stm::While(c, b) => (c, b),
        _ => return false,
    };
    let e = bs.len() as Label;
    let ce = match compile_exp(c, base, base, mode) {
        Some(ce) => ce,
        None => return false,
    };
    let ghost (ic, o) = (ce.instrs@, ce.opd);
    let term = Term::CondBr(ce.opd, e + 1, next);
    bs.push(BasicBlock { instrs: ce.instrs, term });
    let ghost bs1 = bs@;
    let brk2 = push_front(next, brk);
    if !compile_cfg(b, e, &brk2, base, mode, bs) {
        return false;
    }
    proof {
        assert(bs@[e as int] == bs1[e as int]);
        assert(cond_ok(*c, ic, o, base, mode));
    }
    true
}

/// `Break(n)`: an empty block that jumps to `brk[n]`.
#[allow(unused_variables)] // `base` and `mode` appear only in the contract
fn compile_break(
    s: &Stm,
    brk: &Vec<Label>,
    base: Reg,
    mode: Mode,
    bs: &mut Vec<BasicBlock>,
) -> (ok: bool)
    requires
        s is Break,
        old(bs)@.len() < u32::MAX,
    ensures
        forall|next: Label|
            appended(*s, old(bs)@, final(bs)@, ok, next, brk@, base, mode),
{
    let n = match s {
        Stm::Break(n) => *n,
        _ => return false,
    };
    if n as usize >= brk.len() {
        return false;
    }
    let term = Term::Br(brk[n as usize]);
    bs.push(BasicBlock { instrs: Vec::new(), term });
    true
}

/// The control-flow graph of a statement: blocks `0` to `end - 1` hold its
/// code, which starts at block `0`, and block `end` returns.  Its
/// temporaries are the registers below `base`.
pub struct Cfg {
    pub blocks: Vec<BasicBlock>,
    pub base: Reg,
}

pub open spec fn cfg_ok(s: Stm, c: Cfg, mode: Mode) -> bool {
    let end = nblocks(s);
    let bs = c.blocks@;
    &&& bs.len() == end + 1
    &&& end <= u32::MAX
    &&& stm_cfg_ok(s, bs, 0, end as Label, Seq::empty(), c.base, mode)
    &&& bs[end as int].instrs@.len() == 0
    &&& bs[end as int].term == Term::Ret
}

/// Compile a statement to a control-flow graph; `None` if it uses calls,
/// the runtime library or memory, or if labels or registers run out.
pub fn compile_body(s: &Stm, mode: Mode) -> (r: Option<Cfg>)
    ensures
        r matches Some(c) ==> cfg_ok(*s, c, mode),
{
    if !is_cfg_stm(s) {
        return None;
    }
    let base = stm_bound(s)?;
    let end = nblocks_of(s)?;
    let mut bs: Vec<BasicBlock> = Vec::new();
    let brk: Vec<Label> = Vec::new();
    proof {
        assert(brk@ =~= Seq::<Label>::empty());
    }
    if !compile_cfg(s, end, &brk, base, mode, &mut bs) {
        return None;
    }
    let ghost bs1 = bs@;
    bs.push(BasicBlock { instrs: Vec::new(), term: Term::Ret });
    proof {
        lemma_cfg_ok_extend(*s, bs1, bs@, 0, end, Seq::empty(), base, mode);
    }
    Some(Cfg { blocks: bs, base })
}

/// From block `e` in state `st`, given fuel `k` or more, the code runs out
/// of memory or gets past the events `evs`.
pub open spec fn gets_past(
    bs: Seq<BasicBlock>,
    e: Label,
    st: LState,
    k: nat,
    evs: Seq<Event>,
    w: Width,
) -> bool {
    forall|g: nat|
        g >= k ==> (#[trigger] run_cfg(bs, e, st, g, w) is OutOfMemory
            || prefix(evs, cres_events(run_cfg(bs, e, st, g, w))))
}

/// The graph of a well-typed statement, started in a state that agrees
/// with the IR's, never has undefined behaviour, whatever the fuel: with
/// `fuel + k` it has ended (or run out of memory) as `lemma_cfg` says, and
/// with `fuel` it has ended the same way or run out of fuel.
proof fn lemma_cfg_defined(
    s: Stm,
    c: Cfg,
    mode: Mode,
    cert: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    fuel: nat,
    fs: Seq<Fun>,
)
    requires
        cfg_ok(s, c, mode),
        stm_ok(s, cert, lits, g),
        agree(cert, lits, g, ht, env, st, c.base, mode.width),
    ensures
        run_cfg(c.blocks@, 0, st, fuel, mode.width) != CRes::UB,
{
    let (w, bs, base) = (mode.width, c.blocks@, c.base);
    let end = nblocks(s) as Label;
    let none = Seq::empty();
    let (k, st2, ht2, oom) = lemma_cfg(
        s,
        bs,
        0,
        end,
        none,
        base,
        mode,
        cert,
        lits,
        g,
        ht,
        env,
        st,
        fuel,
        fs,
    );
    let r = run_cfg(bs, 0, st, fuel, w);
    if oom {
        let ev = events_of(exec(s, env, fuel, mode, fs));
        assert(cres_oom(run_cfg(bs, 0, st, fuel + k, w), ev));
    } else if let Outcome::Done(env2) = exec(s, env, fuel, mode, fs) {
        assert(run(bs[end as int].instrs@, st2, w) == LRes::Ok(st2));
        assert(run_cfg(bs, 0, st, fuel + k, w)
            == run_cfg(bs, end, st2, fuel, w));
    }
    if !(r is Timeout) {
        lemma_run_cfg_mono(bs, 0, st, fuel, fuel + k, w);
    }
}

/// **Correctness of the control-flow graph.**  Let the statement be
/// well-typed under certificate `cert`, and let the graph start in a
/// machine state that agrees with the IR's under heap typing `ht`.  Then
/// the graph never has undefined behaviour.  When it ends with fuel
/// `fuel`, the IR ends the same way with that fuel: it returns in a state
/// that agrees with the IR's end state, for a heap typing that extends
/// `ht`, or faults or exits as the IR does, in the same world.  When the
/// IR ends, the graph ends the same way with enough fuel, and when the IR
/// runs out of fuel, so does the graph.  Either may instead stop because
/// the runtime has no room for an object; its events are then a prefix of
/// the IR's.
///
/// The events of a run that does not end correspond as prefixes
/// (decision 41): with the same fuel, the graph's events are a prefix of
/// the IR's however it stops, and when the IR runs out of fuel, the graph
/// gets past the IR's events with enough fuel, or runs out of memory.
pub proof fn theorem_cfg_correct(
    s: Stm,
    c: Cfg,
    mode: Mode,
    cert: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    fuel: nat,
    fs: Seq<Fun>,
)
    requires
        cfg_ok(s, c, mode),
        stm_ok(s, cert, lits, g),
        agree(cert, lits, g, ht, env, st, c.base, mode.width),
    ensures
        ({
            let (bs, w, base) = (c.blocks@, mode.width, c.base);
            let ir = exec(s, env, fuel, mode, fs);
            let ll = run_cfg(bs, 0, st, fuel, w);
            &&& ll != CRes::UB
            // what the graph does with this fuel, the IR does with it
            &&& ll matches CRes::Ret(st2) ==> ir matches Outcome::Done(env2)
                && agree_grown(cert, lits, g, ht, env2, st2, base, w)
            &&& ll matches CRes::Fault(x, wd) ==> ir == Outcome::Fault(x, wd)
            &&& ll matches CRes::Exit(x, wd) ==> ir == Outcome::Exit(x, wd)
            &&& ll matches CRes::OutOfMemory(wd) ==> prefix(
                wd.events,
                events_of(ir),
            )
            &&& ll matches CRes::Timeout(wd) ==> prefix(
                wd.events,
                events_of(ir),
            )
            // what the IR does, the graph does with enough fuel, unless it
            // runs out of memory
            &&& ir matches Outcome::Done(env2) ==> exists|f2: nat|
                #[trigger] run_cfg(bs, 0, st, f2, w) is OutOfMemory || (run_cfg(
                    bs,
                    0,
                    st,
                    f2,
                    w,
                ) matches CRes::Ret(st2) && agree_grown(
                    cert,
                    lits,
                    g,
                    ht,
                    env2,
                    st2,
                    base,
                    w,
                ))
            &&& ir matches Outcome::Fault(x, wd) ==> exists|f2: nat|
                #[trigger] run_cfg(bs, 0, st, f2, w) is OutOfMemory || run_cfg(
                    bs,
                    0,
                    st,
                    f2,
                    w,
                ) == CRes::Fault(x, wd)
            &&& ir matches Outcome::Exit(x, wd) ==> exists|f2: nat|
                #[trigger] run_cfg(bs, 0, st, f2, w) is OutOfMemory || run_cfg(
                    bs,
                    0,
                    st,
                    f2,
                    w,
                ) == CRes::Exit(x, wd)
            &&& ir is Timeout ==> ll is Timeout || ll is OutOfMemory
            &&& ir matches Outcome::Timeout(wd) ==> exists|k: nat|
                #[trigger] gets_past(bs, 0, st, k, wd.events, w)
        }),
{
    let w = mode.width;
    let bs = c.blocks@;
    let end = nblocks(s) as Label;
    let none = Seq::empty();
    let base = c.base;
    let (k, st2, ht2, oom) = lemma_cfg(
        s,
        bs,
        0,
        end,
        none,
        base,
        mode,
        cert,
        lits,
        g,
        ht,
        env,
        st,
        fuel,
        fs,
    );
    let r = run_cfg(bs, 0, st, fuel, w);
    let ir = exec(s, env, fuel, mode, fs);
    lemma_cfg_defined(s, c, mode, cert, lits, g, ht, env, st, fuel, fs);
    if oom {
        // out of memory given fuel k or more, and so with this fuel unless
        // it runs out of fuel first, with a prefix of what it has then
        let ev = events_of(ir);
        assert(cres_oom(run_cfg(bs, 0, st, fuel + k, w), ev));
        assert(cres_oom(run_cfg(bs, 0, st, k, w), ev));
        if !(r is Timeout) {
            lemma_run_cfg_mono(bs, 0, st, fuel, fuel + k, w);
        } else {
            lemma_run_cfg_events_mono(bs, 0, st, fuel, fuel + k, w);
            let wo = run_cfg(bs, 0, st, fuel + k, w)->OutOfMemory_0;
            lemma_prefix_trans(r->Timeout_0.events, wo.events, ev);
        }
        if ir is Timeout {
            assert(gets_past(bs, 0, st, k, ev, w));
        }
        return ;
    }
    match ir {
        Outcome::Done(env2) => {
            // { at `end` after k jumps, in st2 }: it returns
            assert(agree(cert, lits, g, ht2, env2, st2, base, w));
            assert(run(bs[end as int].instrs@, st2, w) == LRes::Ok(st2));
            assert(run_cfg(bs, end, st2, fuel, w) == CRes::Ret(st2));
            assert(run_cfg(bs, 0, st, fuel + k, w)
                == run_cfg(bs, end, st2, fuel, w));
            assert(run_cfg(bs, 0, st, k, w) == run_cfg(bs, end, st2, 0, w));
            if !(r is Timeout) {
                lemma_run_cfg_mono(bs, 0, st, fuel, fuel + k, w);
            } else {
                // { out of fuel on the way, with a prefix of env2's events }
                lemma_run_cfg_events_mono(bs, 0, st, fuel, fuel + k, w);
            }
        },
        Outcome::Fault(x, wd) => {
            let e = CRes::Fault(x, wd);
            assert(run_cfg(bs, 0, st, fuel + k, w) == e);
            assert(run_cfg(bs, 0, st, k, w) == e);
            if !(r is Timeout) {
                lemma_run_cfg_mono(bs, 0, st, fuel, fuel + k, w);
            } else {
                lemma_run_cfg_events_mono(bs, 0, st, fuel, fuel + k, w);
            }
        },
        Outcome::Exit(x, wd) => {
            let e = CRes::Exit(x, wd);
            assert(run_cfg(bs, 0, st, fuel + k, w) == e);
            assert(run_cfg(bs, 0, st, k, w) == e);
            if !(r is Timeout) {
                lemma_run_cfg_mono(bs, 0, st, fuel, fuel + k, w);
            } else {
                lemma_run_cfg_events_mono(bs, 0, st, fuel, fuel + k, w);
            }
        },
        Outcome::Timeout(wd) => {
            // out of fuel with a prefix of the IR's events; and with fuel k
            // or more it gets past them, as it is never undefined
            assert(ctimeout_within(r, wd.events));
            assert forall|f2: nat| f2 >= k implies (#[trigger] run_cfg(
                bs,
                0,
                st,
                f2,
                w,
            ) is OutOfMemory || prefix(
                wd.events,
                cres_events(run_cfg(bs, 0, st, f2, w)),
            )) by {
                lemma_cfg_defined(
                    s, c, mode, cert, lits, g, ht, env, st, f2, fs,
                );
            }
            assert(gets_past(bs, 0, st, k, wd.events, w));
        },
        _ => {
            // no `break` leaves the statement (`brk` is empty)
        },
    }
}

} // verus!
