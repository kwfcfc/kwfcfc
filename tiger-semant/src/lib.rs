//! Semantic analysis of Tiger programs from [`tiger_ast::ast`].
//!
//! - [`check`] gives the type of a program, or its first semantic error.
//! - [`find_escapes`] marks the variables that nested functions use.
//! - [`lower`] checks a program and translates it to the IR of `tiger-opt`.

mod check;
pub mod diagnostic;
mod env;
mod escape;
mod translate;
pub mod types;

pub use check::{CheckReport, Lowered, check, lower};
pub use escape::find_escapes;
