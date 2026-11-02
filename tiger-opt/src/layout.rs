//! How a machine state of the LLVM model represents a state of the IR
//! (specification).
//!
//! The heap has the IR's blocks, under the same numbers.  Each block is
//! laid out by its type in a heap typing (`shape_sound.rs`): a string as
//! its bytes, a record as its fields, field `k` in word `k`, and an array
//! as its length in word `0` and element `i` in word `i + 1` (`lay_out`).
//! So the relation between the IR's memory and the heap (`mem_rel`) takes
//! the certificate and a heap typing.  Every block of words fits in the
//! address space as well: its size in bytes is at most `max_int(W)`, so
//! that the byte offset of each of its words is an `iW`.  (The runtime
//! caps the heap below that, `RUNTIME_SPEC.md` §6.)
//!
//! A machine state agrees with a state of the IR (`agree`) when the IR's
//! state is well-typed (`state_has`), every register below the scratch
//! base holds what the temporary of that number holds, integer and
//! pointer alike, the heap lays out the IR's memory, and the outside world
//! is the same.  Code that allocates makes the heap typing grow; after it,
//! the states agree for an extension of the heap typing (`agree_grown`).
//!
//! A program starts in states that agree (`lemma_init_agree`).
#[allow(unused_imports)] // used only in specifications and proofs
use crate::ir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::lir::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::prog::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::sem::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::shape::*;
#[allow(unused_imports)] // used only in specifications and proofs
use crate::shape_sound::*;
use vstd::prelude::*;

verus! {

// ===== the layout of blocks =============================================

/// How a block of type `t` holding `o` is laid out in the heap.
pub open spec fn lay_out(c: Cert, t: Ty, o: Obj) -> Obj {
    match o {
        Obj::Words(ws) => match shape_of(c, t) {
            Some(Shape::Array(_)) => {
                Obj::Words(seq![Val::Int(ws.len() as int)] + ws)
            },
            _ => Obj::Words(ws),
        },
        Obj::Bytes(s) => Obj::Bytes(s),
    }
}

/// The heap `h` lays out the blocks of `m` that `ht` covers, and allocates
/// next where `m` does.  Each of these blocks fits in the address space.
pub open spec fn mem_rel(
    c: Cert,
    ht: HeapTys,
    m: Mem,
    h: Heap,
    w: Width,
) -> bool {
    &&& h.next == m.next
    &&& forall|b: Block|
        #[trigger] ht.dom().contains(b) ==> {
            &&& h.blocks.dom().contains(b)
            &&& h.blocks[b] == lay_out(c, ht[b], m.blocks[b])
            &&& words_len(h, b) * word_bytes(w) <= max_int(w)
        }
}

// ===== agreement ========================================================

/// Machine state `st` agrees with state `env` of the IR, for a function
/// whose temporaries are below `base` and whose pointer temporaries have
/// the types `g`, in a program of `lits` string literals.
pub open spec fn agree(
    c: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    base: Reg,
    w: Width,
) -> bool {
    &&& state_has(c, lits, ht, env, g)
    &&& forall|r: Reg|
        r < base ==> #[trigger] read_reg(st, r, w) == read_temp(env, r, w)
    &&& forall|r: Reg|
        r < base ==> #[trigger] read_preg(st, r) == read_ptr(env, r)
    &&& mem_rel(c, ht, env.mem, st.heap, w)
    &&& st.world == env.world
}

/// `st` agrees with `env` for a heap typing that extends `ht`.
pub open spec fn agree_grown(
    c: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    base: Reg,
    w: Width,
) -> bool {
    exists|ht2: HeapTys|
        grows(ht, ht2) && #[trigger] agree(c, lits, g, ht2, env, st, base, w)
}

/// Agreement with `ht` itself.
pub proof fn lemma_agree_grown(
    c: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    base: Reg,
    w: Width,
)
    requires
        agree(c, lits, g, ht, env, st, base, w),
    ensures
        agree_grown(c, lits, g, ht, env, st, base, w),
{
    assert(grows(ht, ht));
}

/// Code that keeps the registers below `base`, the heap and the world
/// keeps agreement.
pub proof fn lemma_agree_same(
    c: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    st2: LState,
    base: Reg,
    w: Width,
)
    requires
        agree(c, lits, g, ht, env, st, base, w),
        same_below(st, st2, base, w),
    ensures
        agree(c, lits, g, ht, env, st2, base, w),
{
    assert forall|r: Reg| r < base implies #[trigger] read_reg(st2, r, w)
        == read_temp(env, r, w) by {
        assert(read_reg(st, r, w) == read_reg(st2, r, w));
    }
    assert forall|r: Reg| r < base implies #[trigger] read_preg(st2, r)
        == read_ptr(env, r) by {
        assert(read_preg(st, r) == read_preg(st2, r));
    }
}

/// Writing the same integer to temporary `t` and register `t` keeps
/// agreement.
pub proof fn lemma_agree_set(
    c: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    t: Temp,
    v: int,
    base: Reg,
    w: Width,
)
    requires
        agree(c, lits, g, ht, env, st, base, w),
    ensures
        agree(c, lits, g, ht, set_temp(env, t, v), set_reg(st, t, v), base, w),
{
    reveal(set_temp);
    reveal(set_reg);
    let (env2, st2) = (set_temp(env, t, v), set_reg(st, t, v));
    // { an integer temporary: the pointers and memory are as they were }
    lemma_temps_same(ht, env, env2, g);
    assert forall|r: Reg| r < base implies #[trigger] read_reg(st2, r, w)
        == read_temp(env2, r, w) by {
        if r != t {
            assert(read_reg(st, r, w) == read_temp(env, r, w));
        }
    }
    assert forall|r: Reg| r < base implies #[trigger] read_preg(st2, r)
        == read_ptr(env2, r) by {
        assert(read_preg(st, r) == read_ptr(env, r));
    }
}

/// Writing the same pointer to pointer temporary `x` and pointer register
/// `x` keeps agreement, when the pointer has the temporary's type.
pub proof fn lemma_agree_set_ptr(
    c: Cert,
    lits: nat,
    g: Seq<Ty>,
    ht: HeapTys,
    env: Env,
    st: LState,
    x: Temp,
    p: Ptr,
    base: Reg,
    w: Width,
)
    requires
        agree(c, lits, g, ht, env, st, base, w),
        ptr_ty(g, x) matches Some(t) ==> val_has(ht, Val::Ptr(p), t),
    ensures
        agree(c, lits, g, ht, set_ptr(env, x, p), set_preg(st, x, p), base, w),
{
    reveal(set_preg);
    let (env2, st2) = (set_ptr(env, x, p), set_preg(st, x, p));
    // { x now holds p, of its type; the other temporaries are as they were }
    assert forall|y: Temp| #[trigger] temp_has(ht, env2, g, y) by {
        assert(temp_has(ht, env, g, y));
    }
    assert forall|r: Reg| r < base implies #[trigger] read_reg(st2, r, w)
        == read_temp(env2, r, w) by {
        assert(read_reg(st, r, w) == read_temp(env, r, w));
    }
    assert forall|r: Reg| r < base implies #[trigger] read_preg(st2, r)
        == read_ptr(env2, r) by {
        if r != x {
            assert(read_preg(st, r) == read_ptr(env, r));
        }
    }
}

// ===== where a program starts ===========================================

/// A program starts in states that agree, whatever the scratch base: no
/// temporary or register is set, and the string literals are the same
/// blocks of bytes.
pub proof fn lemma_init_agree(
    p: Prog,
    c: Cert,
    input: Seq<u8>,
    base: Reg,
    w: Width,
)
    ensures
        agree(
            c,
            p.strs@.len(),
            c.main@,
            init_tys(p.strs@.len()),
            init_env(p, input),
            init_state(p.strs@, input),
            base,
            w,
        ),
{
    let n = p.strs@.len();
    let ht = init_tys(n);
    let env = init_env(p, input);
    let h = init_state(p.strs@, input).heap;
    lemma_init_has(p, c, input);
    vstd::set_lib::range_set_properties(0, n);
    // { literal b is block b of bytes, of type Str: laid out as it is }
    assert forall|b: Block| #[trigger] ht.dom().contains(b) implies {
        &&& h.blocks.dom().contains(b)
        &&& h.blocks[b] == lay_out(c, ht[b], env.mem.blocks[b])
        &&& words_len(h, b) * word_bytes(w) <= max_int(w)
    } by {}
}

} // verus!
