#![allow(dead_code)]

use lalrpop_util::ParseError;
use tiger_ast::ast::{Expr, ExprAnnotated, Opcode, Pos, Var, VarAnnotated};
use tiger_ast::lexer::{Lexer, LexicalError};
use tiger_ast::token::Token;

pub fn parse(
    input: &str,
) -> Result<ExprAnnotated, ParseError<usize, Token<'_>, LexicalError>> {
    tiger_ast::tiger::ExpParser::new().parse(Lexer::new(input))
}

pub fn expr(node: Expr, pos: Pos) -> ExprAnnotated {
    ExprAnnotated { node, pos }
}

pub fn int(value: i64, pos: Pos) -> ExprAnnotated {
    expr(Expr::Int(value), pos)
}

pub fn op(
    left: ExprAnnotated,
    code: Opcode,
    right: ExprAnnotated,
    pos: Pos,
) -> ExprAnnotated {
    expr(Expr::Op(Box::new(left), code, Box::new(right)), pos)
}

pub fn var(node: Var, pos: Pos) -> VarAnnotated {
    VarAnnotated { node, pos }
}

pub fn name(id: &str, pos: Pos) -> VarAnnotated {
    var(Var::Name(id.into()), pos)
}

pub fn read(value: VarAnnotated) -> ExprAnnotated {
    let pos = value.pos;
    expr(Expr::Var(Box::new(value)), pos)
}

pub fn assign(
    target: VarAnnotated,
    value: ExprAnnotated,
    pos: Pos,
) -> ExprAnnotated {
    expr(
        Expr::Assign {
            var: Box::new(target),
            value: Box::new(value),
        },
        pos,
    )
}

pub fn call(
    function: &str,
    args: Vec<ExprAnnotated>,
    pos: Pos,
) -> ExprAnnotated {
    expr(
        Expr::Call {
            function: function.into(),
            args,
        },
        pos,
    )
}

pub fn if_expr(
    test: ExprAnnotated,
    then_clause: ExprAnnotated,
    else_clause: Option<ExprAnnotated>,
    pos: Pos,
) -> ExprAnnotated {
    expr(
        Expr::If {
            test: Box::new(test),
            then_clause: Box::new(then_clause),
            else_clause: else_clause.map(Box::new),
        },
        pos,
    )
}
