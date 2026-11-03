//! The verified IR of the Tiger compiler, an optional optimiser on it, and
//! verified code generation to a model of LLVM IR.
//!
//! `README.md` describes what the proofs show.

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
