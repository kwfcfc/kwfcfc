//! Correctness criterion: equivalence.
//!
//! The IR has no undefined behaviour, so an optimisation must preserve
//! behaviour exactly.  `equiv(p, q, mode)` says that, under every table of
//! functions and from every state, every run of either statement is matched
//! by a run of the other that gets at least as far (`approx`): a finished
//! run (terminated, left by a `break`, faulted or exited) by one that
//! finishes the same way, and a run that ran out of fuel by one with at
//! least its events.  `theorem_equiv_sound` spells out what this means: the
//! two terminate with the same states, break with the same states, fault
//! and exit the same way after the same events, diverge together, and
//! produce the same finite sequences of events, so a loop that prints
//! forever is not equivalent to one that loops silently.
#[allow(unused_imports)] // used only in specifications and proofs
use crate::ir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::sem::*;
use vstd::prelude::*;

verus! {

/// Every run of `p` is matched by a run of `q` that gets at least as far.
/// Opaque: `matches(p, q)` and `matches(q, p)` would trigger each other;
/// use `use_matches` and `intro_matches`.
#[verifier::opaque]
pub open spec fn matches(p: Stm, q: Stm, mode: Mode) -> bool {
    forall|fs: Seq<Fun>, env: Env, f: nat|
        #![trigger exec(p, env, f, mode, fs)]
        exists|f2: nat| #[trigger] approx(exec(p, env, f, mode, fs), exec(q, env, f2, mode, fs))
}

pub open spec fn equiv(p: Stm, q: Stm, mode: Mode) -> bool {
    matches(p, q, mode) && matches(q, p, mode)
}

/// The fuel with which `q` matches the run of `p` with fuel `f`.
pub open spec fn match_fuel(p: Stm, q: Stm, mode: Mode, env: Env, f: nat, fs: Seq<Fun>) -> nat {
    choose|f2: nat| #[trigger] approx(exec(p, env, f, mode, fs), exec(q, env, f2, mode, fs))
}

/// If the run of `p` finishes, the matching run of `q` is the same.
pub proof fn use_matches(p: Stm, q: Stm, mode: Mode, env: Env, f: nat, fs: Seq<Fun>)
    requires
        matches(p, q, mode),
    ensures
        approx(exec(p, env, f, mode, fs), exec(q, env, match_fuel(p, q, mode, env, f, fs), mode, fs)),
{
    reveal(matches);
}

pub proof fn intro_matches(p: Stm, q: Stm, mode: Mode)
    requires
        forall|fs: Seq<Fun>, env: Env, f: nat|
            #![trigger exec(p, env, f, mode, fs)]
            exists|f2: nat| #[trigger] approx(exec(p, env, f, mode, fs), exec(q, env, f2, mode, fs)),
    ensures
        matches(p, q, mode),
{
    reveal(matches);
}

pub proof fn lemma_approx_refl(o: Outcome)
    ensures
        approx(o, o),
{
}

pub open spec fn terminates_with(p: Stm, env: Env, r: Env, mode: Mode, fs: Seq<Fun>) -> bool {
    exists|f: nat| #[trigger] exec(p, env, f, mode, fs) == Outcome::Done(r)
}

/// A `break` leaves `p` in state `r`, with `n` more loops to leave after the
/// innermost enclosing one.  (In a whole program the type checker rules this
/// out; inside a loop body it ends loops.)
pub open spec fn breaks_with(p: Stm, env: Env, n: nat, r: Env, mode: Mode, fs: Seq<Fun>) -> bool {
    exists|f: nat| #[trigger] exec(p, env, f, mode, fs) == Outcome::Break(n, r)
}

/// `p` faults with `e`, after the events of `w`.
pub open spec fn faults_with(p: Stm, env: Env, e: Fault, w: World, mode: Mode, fs: Seq<Fun>) -> bool {
    exists|f: nat| #[trigger] exec(p, env, f, mode, fs) == Outcome::Fault(e, w)
}

/// `p` calls `exit(code)`, after the events of `w`.
pub open spec fn exits_with(p: Stm, env: Env, code: int, w: World, mode: Mode, fs: Seq<Fun>) -> bool {
    exists|f: nat| #[trigger] exec(p, env, f, mode, fs) == Outcome::Exit(code, w)
}

pub open spec fn diverges(p: Stm, env: Env, mode: Mode, fs: Seq<Fun>) -> bool {
    forall|f: nat| #[trigger] exec(p, env, f, mode, fs) is Timeout
}

/// `p` gets through the events `t`, whether or not it finishes.
pub open spec fn produces(p: Stm, env: Env, t: Seq<Event>, mode: Mode, fs: Seq<Fun>) -> bool {
    exists|f: nat| prefix(t, #[trigger] events_of(exec(p, env, f, mode, fs)))
}

/// One direction of `theorem_equiv_sound`.
proof fn lemma_matches_sound(p: Stm, q: Stm, mode: Mode, env: Env, fs: Seq<Fun>)
    requires
        matches(p, q, mode),
    ensures
        forall|r: Env| terminates_with(p, env, r, mode, fs) ==> terminates_with(q, env, r, mode, fs),
        forall|n: nat, r: Env| breaks_with(p, env, n, r, mode, fs) ==> breaks_with(q, env, n, r, mode, fs),
        forall|e: Fault, w: World| faults_with(p, env, e, w, mode, fs) ==> faults_with(q, env, e, w, mode, fs),
        forall|c: int, w: World| exits_with(p, env, c, w, mode, fs) ==> exits_with(q, env, c, w, mode, fs),
        diverges(q, env, mode, fs) ==> diverges(p, env, mode, fs),
        forall|t: Seq<Event>| produces(p, env, t, mode, fs) ==> produces(q, env, t, mode, fs),
{
    assert forall|r: Env| terminates_with(p, env, r, mode, fs) implies terminates_with(
        q,
        env,
        r,
        mode,
        fs,
    ) by {
        let f = choose|f: nat| #[trigger] exec(p, env, f, mode, fs) == Outcome::Done(r);
        use_matches(p, q, mode, env, f, fs);
    }
    assert forall|n: nat, r: Env| breaks_with(p, env, n, r, mode, fs) implies breaks_with(
        q,
        env,
        n,
        r,
        mode,
        fs,
    ) by {
        let f = choose|f: nat| #[trigger] exec(p, env, f, mode, fs) == Outcome::Break(n, r);
        use_matches(p, q, mode, env, f, fs);
    }
    assert forall|e: Fault, w: World| faults_with(p, env, e, w, mode, fs) implies faults_with(
        q,
        env,
        e,
        w,
        mode,
        fs,
    ) by {
        let f = choose|f: nat| #[trigger] exec(p, env, f, mode, fs) == Outcome::Fault(e, w);
        use_matches(p, q, mode, env, f, fs);
    }
    assert forall|c: int, w: World| exits_with(p, env, c, w, mode, fs) implies exits_with(
        q,
        env,
        c,
        w,
        mode,
        fs,
    ) by {
        let f = choose|f: nat| #[trigger] exec(p, env, f, mode, fs) == Outcome::Exit(c, w);
        use_matches(p, q, mode, env, f, fs);
    }
    if diverges(q, env, mode, fs) && !diverges(p, env, mode, fs) {
        let f = choose|f: nat| !(#[trigger] exec(p, env, f, mode, fs) is Timeout);
        use_matches(p, q, mode, env, f, fs);
        assert(exec(q, env, match_fuel(p, q, mode, env, f, fs), mode, fs) is Timeout);
    }
    assert forall|t: Seq<Event>| produces(p, env, t, mode, fs) implies produces(q, env, t, mode, fs) by {
        let f = choose|f: nat| prefix(t, #[trigger] events_of(exec(p, env, f, mode, fs)));
        use_matches(p, q, mode, env, f, fs);
        let f2 = match_fuel(p, q, mode, env, f, fs);
        let (op, oq) = (exec(p, env, f, mode, fs), exec(q, env, f2, mode, fs));
        if let Outcome::Timeout(w) = op {
            lemma_prefix_trans(t, w.events, events_of(oq));
        }
        assert(prefix(t, events_of(oq)));
    }
}

/// Equivalent programs have the same observable behaviour from every state:
/// they terminate with the same states, break with the same states, fault
/// and exit the same way after the same events, diverge together, and get
/// through the same finite sequences of events.
pub proof fn theorem_equiv_sound(p: Stm, q: Stm, mode: Mode, env: Env, fs: Seq<Fun>)
    requires
        equiv(p, q, mode),
    ensures
        forall|r: Env| terminates_with(p, env, r, mode, fs) <==> terminates_with(q, env, r, mode, fs),
        forall|n: nat, r: Env| breaks_with(p, env, n, r, mode, fs) <==> breaks_with(q, env, n, r, mode, fs),
        forall|e: Fault, w: World| faults_with(p, env, e, w, mode, fs) <==> faults_with(q, env, e, w, mode, fs),
        forall|c: int, w: World| exits_with(p, env, c, w, mode, fs) <==> exits_with(q, env, c, w, mode, fs),
        diverges(p, env, mode, fs) <==> diverges(q, env, mode, fs),
        forall|t: Seq<Event>| produces(p, env, t, mode, fs) <==> produces(q, env, t, mode, fs),
{
    lemma_matches_sound(p, q, mode, env, fs);
    lemma_matches_sound(q, p, mode, env, fs);
}

pub proof fn lemma_equiv_refl(p: Stm, mode: Mode)
    ensures
        equiv(p, p, mode),
{
    assert forall|fs: Seq<Fun>, env: Env, f: nat|
        #![trigger exec(p, env, f, mode, fs)]
        exists|f2: nat| #[trigger] approx(exec(p, env, f, mode, fs), exec(p, env, f2, mode, fs)) by {
        lemma_approx_refl(exec(p, env, f, mode, fs));
    }
    intro_matches(p, p, mode);
}

pub proof fn lemma_equiv_sym(p: Stm, q: Stm, mode: Mode)
    requires
        equiv(p, q, mode),
    ensures
        equiv(q, p, mode),
{
}

proof fn lemma_matches_trans(p: Stm, q: Stm, r: Stm, mode: Mode)
    requires
        matches(p, q, mode),
        matches(q, r, mode),
    ensures
        matches(p, r, mode),
{
    assert forall|fs: Seq<Fun>, env: Env, f: nat|
        #![trigger exec(p, env, f, mode, fs)]
        exists|f2: nat| #[trigger] approx(exec(p, env, f, mode, fs), exec(r, env, f2, mode, fs)) by {
        use_matches(p, q, mode, env, f, fs);
        let f1 = match_fuel(p, q, mode, env, f, fs);
        use_matches(q, r, mode, env, f1, fs);
        let f2 = match_fuel(q, r, mode, env, f1, fs);
        lemma_approx_trans(exec(p, env, f, mode, fs), exec(q, env, f1, mode, fs), exec(r, env, f2, mode, fs));
    }
    intro_matches(p, r, mode);
}

pub proof fn lemma_equiv_trans(p: Stm, q: Stm, r: Stm, mode: Mode)
    requires
        equiv(p, q, mode),
        equiv(q, r, mode),
    ensures
        equiv(p, r, mode),
{
    lemma_matches_trans(p, q, r, mode);
    lemma_matches_trans(r, q, p, mode);
}

// ----- lock-step equivalence ---------------------------------------------

/// `q` behaves exactly like `p` for every table, state and fuel.
pub open spec fn lockstep(p: Stm, q: Stm, mode: Mode) -> bool {
    forall|fs: Seq<Fun>, env: Env, f: nat| #[trigger] exec(q, env, f, mode, fs) == exec(p, env, f, mode, fs)
}

pub proof fn lemma_lockstep_equiv(p: Stm, q: Stm, mode: Mode)
    requires
        lockstep(p, q, mode),
    ensures
        equiv(p, q, mode),
{
    assert forall|fs: Seq<Fun>, env: Env, f: nat|
        #![trigger exec(p, env, f, mode, fs)]
        exists|f2: nat| #[trigger] approx(exec(p, env, f, mode, fs), exec(q, env, f2, mode, fs)) by {
        assert(exec(q, env, f, mode, fs) == exec(p, env, f, mode, fs));
        lemma_approx_refl(exec(p, env, f, mode, fs));
    }
    intro_matches(p, q, mode);
    assert forall|fs: Seq<Fun>, env: Env, f: nat|
        #![trigger exec(q, env, f, mode, fs)]
        exists|f2: nat| #[trigger] approx(exec(q, env, f, mode, fs), exec(p, env, f2, mode, fs)) by {
        assert(exec(q, env, f, mode, fs) == exec(p, env, f, mode, fs));
        lemma_approx_refl(exec(q, env, f, mode, fs));
    }
    intro_matches(q, p, mode);
}

/// `e2` evaluates exactly like `e`, faults included.
pub open spec fn exp_equiv(e: Exp, e2: Exp, mode: Mode) -> bool {
    forall|env: Env| #[trigger] eval(e2, env, mode) == eval(e, env, mode)
}

pub proof fn lemma_exp_equiv_refl(e: Exp, mode: Mode)
    ensures
        exp_equiv(e, e, mode),
{
}

pub proof fn lemma_exp_equiv_trans(e1: Exp, e2: Exp, e3: Exp, mode: Mode)
    requires
        exp_equiv(e1, e2, mode),
        exp_equiv(e2, e3, mode),
    ensures
        exp_equiv(e1, e3, mode),
{
    assert forall|env: Env| #[trigger] eval(e3, env, mode) == eval(e1, env, mode) by {
        assert(eval(e2, env, mode) == eval(e1, env, mode));
        assert(eval(e3, env, mode) == eval(e2, env, mode));
    }
}

pub proof fn lemma_exp_equiv_mem(a: Exp, a2: Exp, mode: Mode)
    requires
        exp_equiv(a, a2, mode),
    ensures
        exp_equiv(Exp::Mem(Box::new(a)), Exp::Mem(Box::new(a2)), mode),
{
    assert forall|env: Env| #[trigger]
        eval(Exp::Mem(Box::new(a2)), env, mode) == eval(Exp::Mem(Box::new(a)), env, mode) by {
        assert(eval(a2, env, mode) == eval(a, env, mode));
    }
}

pub proof fn lemma_exp_equiv_bin(op: BinOp, a: Exp, a2: Exp, b: Exp, b2: Exp, mode: Mode)
    requires
        exp_equiv(a, a2, mode),
        exp_equiv(b, b2, mode),
    ensures
        exp_equiv(mk_bin(op, a, b), mk_bin(op, a2, b2), mode),
{
    assert forall|env: Env| #[trigger]
        eval(mk_bin(op, a2, b2), env, mode) == eval(mk_bin(op, a, b), env, mode) by {
        assert(eval(a2, env, mode) == eval(a, env, mode));
        assert(eval(b2, env, mode) == eval(b, env, mode));
    }
}

/// `a2` evaluates exactly like `a`, faults included.
pub open spec fn args_equiv(a: Args, a2: Args, mode: Mode) -> bool {
    forall|env: Env| #[trigger] eval_args(a2, env, mode) == eval_args(a, env, mode)
}

pub proof fn lemma_args_equiv_cons(e: Exp, e2: Exp, r: Args, r2: Args, mode: Mode)
    requires
        exp_equiv(e, e2, mode),
        args_equiv(r, r2, mode),
    ensures
        args_equiv(Args::Cons(e, Box::new(r)), Args::Cons(e2, Box::new(r2)), mode),
{
    assert forall|env: Env| #[trigger]
        eval_args(Args::Cons(e2, Box::new(r2)), env, mode) == eval_args(
            Args::Cons(e, Box::new(r)),
            env,
            mode,
        ) by {
        assert(eval(e2, env, mode) == eval(e, env, mode));
        assert(eval_args(r2, env, mode) == eval_args(r, env, mode));
    }
}

// ----- congruence of lock-step equivalence -------------------------------

pub proof fn lemma_lockstep_refl(s: Stm, mode: Mode)
    ensures
        lockstep(s, s, mode),
{
}

pub proof fn lemma_lockstep_trans(p: Stm, q: Stm, r: Stm, mode: Mode)
    requires
        lockstep(p, q, mode),
        lockstep(q, r, mode),
    ensures
        lockstep(p, r, mode),
{
    assert forall|fs: Seq<Fun>, env: Env, f: nat| #[trigger] exec(r, env, f, mode, fs) == exec(p, env, f, mode, fs) by {
        assert(exec(q, env, f, mode, fs) == exec(p, env, f, mode, fs));
        assert(exec(r, env, f, mode, fs) == exec(q, env, f, mode, fs));
    }
}

pub proof fn lemma_lockstep_move(t: Temp, e: Exp, e2: Exp, mode: Mode)
    requires
        exp_equiv(e, e2, mode),
    ensures
        lockstep(Stm::Move(t, e), Stm::Move(t, e2), mode),
{
    assert forall|fs: Seq<Fun>, env: Env, f: nat| #[trigger]
        exec(Stm::Move(t, e2), env, f, mode, fs) == exec(Stm::Move(t, e), env, f, mode, fs) by {
        assert(eval(e2, env, mode) == eval(e, env, mode));
    }
}

pub proof fn lemma_lockstep_store(a: Exp, a2: Exp, v: Exp, v2: Exp, mode: Mode)
    requires
        exp_equiv(a, a2, mode),
        exp_equiv(v, v2, mode),
    ensures
        lockstep(Stm::Store(a, v), Stm::Store(a2, v2), mode),
{
    assert forall|fs: Seq<Fun>, env: Env, f: nat| #[trigger]
        exec(Stm::Store(a2, v2), env, f, mode, fs) == exec(Stm::Store(a, v), env, f, mode, fs) by {
        assert(eval(a2, env, mode) == eval(a, env, mode));
        assert(eval(v2, env, mode) == eval(v, env, mode));
    }
}

pub proof fn lemma_lockstep_seq(a: Stm, a2: Stm, b: Stm, b2: Stm, mode: Mode)
    requires
        lockstep(a, a2, mode),
        lockstep(b, b2, mode),
    ensures
        lockstep(Stm::Seq(Box::new(a), Box::new(b)), Stm::Seq(Box::new(a2), Box::new(b2)), mode),
{
    let p = Stm::Seq(Box::new(a), Box::new(b));
    let q = Stm::Seq(Box::new(a2), Box::new(b2));
    assert forall|fs: Seq<Fun>, env: Env, f: nat| #[trigger] exec(q, env, f, mode, fs) == exec(p, env, f, mode, fs) by {
        assert(exec(a2, env, f, mode, fs) == exec(a, env, f, mode, fs));
        if let Outcome::Done(env1) = exec(a, env, f, mode, fs) {
            assert(exec(b2, env1, f, mode, fs) == exec(b, env1, f, mode, fs));
        }
    }
}

pub proof fn lemma_lockstep_if(c: Exp, c2: Exp, a: Stm, a2: Stm, b: Stm, b2: Stm, mode: Mode)
    requires
        exp_equiv(c, c2, mode),
        lockstep(a, a2, mode),
        lockstep(b, b2, mode),
    ensures
        lockstep(
            Stm::If(c, Box::new(a), Box::new(b)),
            Stm::If(c2, Box::new(a2), Box::new(b2)),
            mode,
        ),
{
    let p = Stm::If(c, Box::new(a), Box::new(b));
    let q = Stm::If(c2, Box::new(a2), Box::new(b2));
    assert forall|fs: Seq<Fun>, env: Env, f: nat| #[trigger] exec(q, env, f, mode, fs) == exec(p, env, f, mode, fs) by {
        assert(eval(c2, env, mode) == eval(c, env, mode));
        assert(exec(a2, env, f, mode, fs) == exec(a, env, f, mode, fs));
        assert(exec(b2, env, f, mode, fs) == exec(b, env, f, mode, fs));
    }
}

pub proof fn lemma_lockstep_call(d: Option<Temp>, k: FunId, a: Args, a2: Args, mode: Mode)
    requires
        args_equiv(a, a2, mode),
    ensures
        lockstep(Stm::Call(d, k, a), Stm::Call(d, k, a2), mode),
{
    assert forall|fs: Seq<Fun>, env: Env, f: nat| #[trigger]
        exec(Stm::Call(d, k, a2), env, f, mode, fs) == exec(Stm::Call(d, k, a), env, f, mode, fs) by {
        assert(eval_args(a2, env, mode) == eval_args(a, env, mode));
    }
}

pub proof fn lemma_lockstep_rtcall(d: Option<Temp>, f: Rt, a: Args, a2: Args, mode: Mode)
    requires
        args_equiv(a, a2, mode),
    ensures
        lockstep(Stm::RtCall(d, f, a), Stm::RtCall(d, f, a2), mode),
{
    assert forall|fs: Seq<Fun>, env: Env, k: nat| #[trigger]
        exec(Stm::RtCall(d, f, a2), env, k, mode, fs) == exec(Stm::RtCall(d, f, a), env, k, mode, fs) by {
        assert(eval_args(a2, env, mode) == eval_args(a, env, mode));
    }
}

proof fn lemma_lockstep_while_at(c: Exp, c2: Exp, b: Stm, b2: Stm, mode: Mode, env: Env, f: nat, fs: Seq<Fun>)
    requires
        exp_equiv(c, c2, mode),
        lockstep(b, b2, mode),
    ensures
        exec(Stm::While(c2, Box::new(b2)), env, f, mode, fs) == exec(
            Stm::While(c, Box::new(b)),
            env,
            f,
            mode,
            fs,
        ),
    decreases f,
{
    assert(eval(c2, env, mode) == eval(c, env, mode));
    if f > 0 {
        let f1 = (f - 1) as nat;
        assert(exec(b2, env, f1, mode, fs) == exec(b, env, f1, mode, fs));
        if let Outcome::Done(env1) = exec(b, env, f1, mode, fs) {
            lemma_lockstep_while_at(c, c2, b, b2, mode, env1, f1, fs);
        }
    }
}

pub proof fn lemma_lockstep_while(c: Exp, c2: Exp, b: Stm, b2: Stm, mode: Mode)
    requires
        exp_equiv(c, c2, mode),
        lockstep(b, b2, mode),
    ensures
        lockstep(Stm::While(c, Box::new(b)), Stm::While(c2, Box::new(b2)), mode),
{
    let p = Stm::While(c, Box::new(b));
    let q = Stm::While(c2, Box::new(b2));
    assert forall|fs: Seq<Fun>, env: Env, f: nat| #[trigger] exec(q, env, f, mode, fs) == exec(p, env, f, mode, fs) by {
        lemma_lockstep_while_at(c, c2, b, b2, mode, env, f, fs);
    }
}

} // verus!
