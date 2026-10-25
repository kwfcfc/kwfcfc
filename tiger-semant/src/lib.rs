//! Semantic analysis for Tiger programs represented by [`tiger_ast::ast`].
//!
//! This crate is currently a library scaffold. Type storage, scoped
//! environments, checking, and structured diagnostics will be added as their
//! implementations become available. Parsing is provided by `tiger-ast`.
//!
//! The first milestone is type checking independently of IR translation.
//! Escape analysis, frame allocation, and translation follow in later stages.
