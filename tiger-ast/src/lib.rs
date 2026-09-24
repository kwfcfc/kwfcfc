use lalrpop_util::lalrpop_mod;

pub mod ast;
pub mod lexer;
pub mod string_escapes;
pub mod token;

lalrpop_mod!(
    #[rustfmt::skip]
    pub tiger
);
