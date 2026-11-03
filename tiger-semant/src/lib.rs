//! Semantic analysis for Tiger programs represented by [`tiger_ast::ast`].
//!
//! [`check`] returns a program's type or its first semantic error, together
//! with earlier warnings and the type store needed to inspect the result.
//! [`find_escapes`] marks the variables that nested functions use.
//! [`lower`] also lowers a checked program to the IR of `tiger-opt`.
//! Parsing is provided by `tiger-ast`.
//!
//! ```
//! use tiger_ast::{lexer::Lexer, tiger::ExpParser};
//! use tiger_semant::{check, types::TypeId};
//!
//! let program = ExpParser::new().parse(Lexer::new("1 + 2")).unwrap();
//! let report = check(&program);
//! assert_eq!(report.result, Ok(TypeId::INT));
//! assert!(report.warnings.is_empty());
//! ```

mod check;
pub mod diagnostic;
mod env;
mod escape;
mod translate;
pub mod types;

pub use check::{CheckReport, Lowered, check, lower};
pub use escape::find_escapes;
