//! The verified intermediate representation of the Tiger compiler, an
//! optional optimiser on it, and verified code generation to a model of
//! LLVM IR.
//!
//! - [`ir`]: the IR and its size measure
//! - [`sem`]: the reference semantics (specification)
//! - [`refine`]: the correctness criterion and its soundness theorem
//! - [`tiger`]: the interface from the Tiger AST: what lowering builds for
//!   each construct, and the constructs built from IR nodes (`>`, `>=`,
//!   `<>` on pointers, `while` with statements in its condition, `for`)
//!   with their meaning
//! - [`simplify`], [`fold`], [`unroll`]: the optimisation passes
//! - [`pipeline`]: running passes in sequence, with per-step guarantees
//! - [`prog`]: whole programs (functions and a main statement), and
//!   optimising all of them
//! - [`wf`]: what the type checker guarantees, stated on the IR, with a
//!   checker for lowered programs
//! - [`shape`]: the types of a program, which lowering hands over beside
//!   it as a certificate, with a checker
//! - [`shape_sound`]: what the certificate guarantees of a run: a typing
//!   of the heap that every run keeps
//! - [`lir`]: a model of the LLVM IR subset that code generation emits,
//!   with a machine state of its own
//! - [`layout`]: how a machine state represents a state of the IR: the
//!   layout of blocks in the heap by their types, and agreement
//! - [`codegen`]: translation from the IR to that model: expressions,
//!   loads and stores, and straight-line code to basic blocks
//! - [`cfg`]: translation of structured control flow (`If`, `While`,
//!   `Break`) and calls of Tiger functions to control-flow graphs of
//!   those blocks, one for each function
//! - [`compile`]: whole programs, and the compiler from the IR on (the
//!   optimiser, then code generation), with its end-to-end theorem
//!
//! See `README.md` for what is proved.
pub mod cfg;
pub mod codegen;
pub mod compile;
pub mod fold;
pub mod ir;
pub mod layout;
pub mod lir;
pub mod pipeline;
pub mod prog;
pub mod refine;
pub mod sem;
pub mod shape;
pub mod shape_sound;
pub mod simplify;
pub mod tiger;
pub mod unroll;
pub mod wf;
