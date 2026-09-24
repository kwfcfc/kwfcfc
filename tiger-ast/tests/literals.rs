//! Literals and the parentheses/negation branches of Term.
mod common;
use common::{expr, int, op, parse};
use lalrpop_util::ParseError;
use tiger_ast::ast::{Expr, Opcode};
use tiger_ast::lexer::LexicalError;

#[test]
fn integer_literals_include_zero_leading_zeroes_and_i64_max() {
    for (input, value) in [
        ("0", 0),
        ("42", 42),
        ("0007", 7),
        ("9223372036854775807", i64::MAX),
    ] {
        assert_eq!(parse(input), Ok(int(value, (0, input.len()))));
    }
}

#[test]
fn overflowing_integer_reports_its_start() {
    assert_eq!(
        parse(" 9223372036854775808"),
        Err(ParseError::User {
            error: LexicalError::IntegerOverflow { at: 1 },
        })
    );
}

#[test]
fn nil_and_empty_string_are_literals() {
    assert_eq!(parse("nil"), Ok(expr(Expr::Nil, (0, 3))));
    assert_eq!(parse("\"\""), Ok(expr(Expr::Str(vec![]), (0, 2))));
}

#[test]
fn literal_spans_exclude_surrounding_whitespace_and_comments() {
    assert_eq!(parse(" /* c */ 42  "), Ok(int(42, (9, 11))));
    assert_eq!(parse("  nil /* c */"), Ok(expr(Expr::Nil, (2, 5))));
}

#[test]
fn minus_builds_negation_and_binds_more_tightly_than_multiplication() {
    assert_eq!(
        parse("-2 * 3"),
        Ok(op(
            expr(Expr::Neg(Box::new(int(2, (1, 2)))), (0, 2)),
            Opcode::Mul,
            int(3, (5, 6)),
            (0, 6)
        ))
    );
    assert_eq!(
        parse("--2"),
        Ok(expr(
            Expr::Neg(Box::new(expr(
                Expr::Neg(Box::new(int(2, (2, 3)))),
                (1, 3)
            ))),
            (0, 3)
        ))
    );
}

#[test]
fn empty_parentheses_produce_an_empty_sequence() {
    assert_eq!(parse(" () "), Ok(expr(Expr::Seq(vec![]), (1, 3))));
    assert_eq!(parse("(/* c */)"), Ok(expr(Expr::Seq(vec![]), (0, 9))));
}

#[test]
fn single_parenthesized_expression_keeps_its_inner_node_and_span() {
    assert_eq!(parse("((42))"), Ok(int(42, (2, 4))));
}

#[test]
fn multiple_expressions_produce_a_sequence_spanning_parentheses() {
    assert_eq!(
        parse("(1; nil; \"x\")"),
        Ok(expr(
            Expr::Seq(vec![
                int(1, (1, 2)),
                expr(Expr::Nil, (4, 7)),
                expr(Expr::Str(b"x".to_vec()), (9, 12)),
            ]),
            (0, 13)
        ))
    );
    assert_eq!(
        parse("((); 1)"),
        Ok(expr(
            Expr::Seq(vec![expr(Expr::Seq(vec![]), (1, 3)), int(1, (5, 6)),]),
            (0, 7)
        ))
    );
}

#[test]
fn malformed_literals_and_sequences_are_rejected() {
    for input in [
        "", "1 2", "1.5", "(1;)", "(;1)", "(1;;2)", "(1,2)", "(1", "1)", "-",
    ] {
        assert!(parse(input).is_err(), "{input:?}");
    }
}
