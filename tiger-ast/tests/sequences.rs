//! Parenthesized sequences, grouping, nesting, and expression boundaries.
mod common;
use common::{assign, expr, int, name, op, parse, read};
use tiger_ast::ast::{Expr, Opcode};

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
fn nested_sequences_preserve_order_and_structure() {
    assert_eq!(
        parse("(1; (2; 3); 4)"),
        Ok(expr(
            Expr::Seq(vec![
                int(1, (1, 2)),
                expr(Expr::Seq(vec![int(2, (5, 6)), int(3, (8, 9))]), (4, 10)),
                int(4, (12, 13)),
            ]),
            (0, 14)
        ))
    );
}

#[test]
fn sequence_elements_accept_assignments_calls_and_binary_expressions() {
    assert_eq!(
        parse("(x := 1; f(); x + 2)"),
        Ok(expr(
            Expr::Seq(vec![
                assign(name("x", (1, 2)), int(1, (6, 7)), (1, 7)),
                expr(
                    Expr::Call {
                        function: "f".into(),
                        args: vec![]
                    },
                    (9, 12)
                ),
                op(
                    read(name("x", (14, 15))),
                    Opcode::Add,
                    int(2, (18, 19)),
                    (14, 19)
                ),
            ]),
            (0, 20)
        ))
    );
}

#[test]
fn sequence_can_be_an_operand_or_a_call_argument() {
    assert_eq!(
        parse("(1; 2) + 3"),
        Ok(op(
            expr(Expr::Seq(vec![int(1, (1, 2)), int(2, (4, 5))]), (0, 6)),
            Opcode::Add,
            int(3, (9, 10)),
            (0, 10)
        ))
    );
    assert_eq!(
        parse("f((1; 2), 3)"),
        Ok(expr(
            Expr::Call {
                function: "f".into(),
                args: vec![
                    expr(
                        Expr::Seq(vec![int(1, (3, 4)), int(2, (6, 7))]),
                        (2, 8)
                    ),
                    int(3, (10, 11)),
                ],
            },
            (0, 12)
        ))
    );
}

#[test]
fn comments_do_not_change_sequence_boundaries() {
    assert_eq!(
        parse(" /*x*/ (1;/*y*/2) "),
        Ok(expr(
            Expr::Seq(vec![int(1, (8, 9)), int(2, (15, 16)),]),
            (7, 17)
        ))
    );
}

#[test]
fn sequences_require_parentheses_and_nonempty_elements() {
    for input in [
        "",
        "/* empty */",
        "1; 2",
        ";",
        "(1;)",
        "(;1)",
        "(1;;2)",
        "(1,2)",
        "(1",
        "1)",
        "f(1; 2)",
        "1 +",
        "(1 +; 2)",
    ] {
        assert!(parse(input).is_err(), "{input:?}");
    }
}
