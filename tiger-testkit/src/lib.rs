//! Support shared by the tests of the workspace's crates, and by nothing
//! else: no crate of the compiler depends on it, so it is not part of the
//! trusted base.
//!
//! - [`interp`]: an interpreter of the IR of `tiger-opt`, with a runtime
//!   written from `RUNTIME_SPEC.md`, to run what lowering produces.
//!
//! For now it is temporary: the interpreter is a copy of the one in
//! `tiger-opt/tests/codegen.rs`, which is to move here, with the LIR
//! interpreter and the random program generators, when the emitter's tests
//! need them.

pub mod interp;
