//! `while` and `for` loops: their parts, how far a body reaches, and how an
//! open or closed body settles a dangling `else`.
mod common;
use common::{assign, call, expr, if_expr, int, name, op, parse, read};
use tiger_ast::ast::{Expr, ExprAnnotated, Opcode, Pos};

fn while_loop(
    test: ExprAnnotated,
    body: ExprAnnotated,
    pos: Pos,
) -> ExprAnnotated {
    expr(
        Expr::While {
            test: Box::new(test),
            body: Box::new(body),
        },
        pos,
    )
}

fn for_loop(
    iter_id: &str,
    iter_init: ExprAnnotated,
    iter_end: ExprAnnotated,
    body: ExprAnnotated,
    pos: Pos,
) -> ExprAnnotated {
    expr(
        Expr::For {
            iter_id: iter_id.into(),
            iter_init: Box::new(iter_init),
            iter_end: Box::new(iter_end),
            body: Box::new(body),
        },
        pos,
    )
}

#[test]
fn while_loop_has_a_test_and_a_body() {
    assert_eq!(
        parse("while x do y"),
        Ok(while_loop(
            read(name("x", (6, 7))),
            read(name("y", (11, 12))),
            (0, 12)
        ))
    );
}

#[test]
fn for_loop_has_an_index_bounds_and_a_body() {
    assert_eq!(
        parse("for i := 0 to 10 do f(i)"),
        Ok(for_loop(
            "i",
            int(0, (9, 10)),
            int(10, (14, 16)),
            call("f", vec![read(name("i", (22, 23)))], (20, 24)),
            (0, 24)
        ))
    );
}

#[test]
fn loop_tests_and_bounds_accept_binary_expressions() {
    assert_eq!(
        parse("while i < 10 do i := i + 1"),
        Ok(while_loop(
            op(
                read(name("i", (6, 7))),
                Opcode::Lt,
                int(10, (10, 12)),
                (6, 12)
            ),
            assign(
                name("i", (16, 17)),
                op(
                    read(name("i", (21, 22))),
                    Opcode::Add,
                    int(1, (25, 26)),
                    (21, 26)
                ),
                (16, 26)
            ),
            (0, 26)
        ))
    );
    assert_eq!(
        parse("for i := a + 1 to f(n) * 2 do ()"),
        Ok(for_loop(
            "i",
            op(
                read(name("a", (9, 10))),
                Opcode::Add,
                int(1, (13, 14)),
                (9, 14)
            ),
            op(
                call("f", vec![read(name("n", (20, 21)))], (18, 22)),
                Opcode::Mul,
                int(2, (25, 26)),
                (18, 26)
            ),
            expr(Expr::Seq(vec![]), (30, 32)),
            (0, 32)
        ))
    );
}

#[test]
fn loop_body_extends_as_far_as_possible() {
    // A body ends with an expression, so a trailing operator belongs to the
    // body rather than making the whole loop an operand.
    assert_eq!(
        parse("while a do b + 1"),
        Ok(while_loop(
            read(name("a", (6, 7))),
            op(
                read(name("b", (11, 12))),
                Opcode::Add,
                int(1, (15, 16)),
                (11, 16)
            ),
            (0, 16)
        ))
    );
    assert_eq!(
        parse("while a do x := x + 1"),
        Ok(while_loop(
            read(name("a", (6, 7))),
            assign(
                name("x", (11, 12)),
                op(
                    read(name("x", (16, 17))),
                    Opcode::Add,
                    int(1, (20, 21)),
                    (16, 21)
                ),
                (11, 21)
            ),
            (0, 21)
        ))
    );
}

#[test]
fn nested_for_loops_keep_their_own_indices() {
    assert_eq!(
        parse("for i := 0 to n do for j := i to n do f(i, j)"),
        Ok(for_loop(
            "i",
            int(0, (9, 10)),
            read(name("n", (14, 15))),
            for_loop(
                "j",
                read(name("i", (28, 29))),
                read(name("n", (33, 34))),
                call(
                    "f",
                    vec![read(name("i", (40, 41))), read(name("j", (43, 44)))],
                    (38, 45)
                ),
                (19, 45)
            ),
            (0, 45)
        ))
    );
}

#[test]
fn break_is_an_ordinary_expression_in_or_out_of_a_loop() {
    // Whether a `break` sits inside a loop is checked by semantic analysis,
    // not by the grammar.
    assert_eq!(
        parse("while 1 do break"),
        Ok(while_loop(
            int(1, (6, 7)),
            expr(Expr::Break, (11, 16)),
            (0, 16)
        ))
    );
    assert_eq!(
        parse("for i := 0 to 1 do break"),
        Ok(for_loop(
            "i",
            int(0, (9, 10)),
            int(1, (14, 15)),
            expr(Expr::Break, (19, 24)),
            (0, 24)
        ))
    );
    assert_eq!(
        parse("if a then break"),
        Ok(if_expr(
            read(name("a", (3, 4))),
            expr(Expr::Break, (10, 15)),
            None,
            (0, 15)
        ))
    );
}

#[test]
fn loop_body_can_be_a_sequence_ending_in_break() {
    assert_eq!(
        parse("while 1 do (f(); break)"),
        Ok(while_loop(
            int(1, (6, 7)),
            expr(
                Expr::Seq(vec![
                    call("f", vec![], (12, 15)),
                    expr(Expr::Break, (17, 22)),
                ]),
                (11, 23)
            ),
            (0, 23)
        ))
    );
}

#[test]
fn else_after_a_closed_loop_body_belongs_to_the_outer_if() {
    assert_eq!(
        parse("if a then while b do c else d"),
        Ok(if_expr(
            read(name("a", (3, 4))),
            while_loop(
                read(name("b", (16, 17))),
                read(name("c", (21, 22))),
                (10, 22)
            ),
            Some(read(name("d", (28, 29)))),
            (0, 29)
        ))
    );
    assert_eq!(
        parse("if a then for i := 0 to 1 do b else c"),
        Ok(if_expr(
            read(name("a", (3, 4))),
            for_loop(
                "i",
                int(0, (19, 20)),
                int(1, (24, 25)),
                read(name("b", (29, 30))),
                (10, 30)
            ),
            Some(read(name("c", (36, 37)))),
            (0, 37)
        ))
    );
}

#[test]
fn else_inside_a_loop_body_belongs_to_the_nearest_if() {
    assert_eq!(
        parse("if a then while b do if c then d else e"),
        Ok(if_expr(
            read(name("a", (3, 4))),
            while_loop(
                read(name("b", (16, 17))),
                if_expr(
                    read(name("c", (24, 25))),
                    read(name("d", (31, 32))),
                    Some(read(name("e", (38, 39)))),
                    (21, 39)
                ),
                (10, 39)
            ),
            None,
            (0, 39)
        ))
    );
}

#[test]
fn loop_body_can_be_an_if_without_else() {
    assert_eq!(
        parse("for i := 0 to 1 do if a then b"),
        Ok(for_loop(
            "i",
            int(0, (9, 10)),
            int(1, (14, 15)),
            if_expr(
                read(name("a", (22, 23))),
                read(name("b", (29, 30))),
                None,
                (19, 30)
            ),
            (0, 30)
        ))
    );
}

#[test]
fn loops_can_be_sequence_elements_and_call_arguments() {
    assert_eq!(
        parse("(while a do b; c)"),
        Ok(expr(
            Expr::Seq(vec![
                while_loop(
                    read(name("a", (7, 8))),
                    read(name("b", (12, 13))),
                    (1, 13)
                ),
                read(name("c", (15, 16))),
            ]),
            (0, 17)
        ))
    );
    assert_eq!(
        parse("f(for i := 0 to 1 do ())"),
        Ok(call(
            "f",
            vec![for_loop(
                "i",
                int(0, (11, 12)),
                int(1, (16, 17)),
                expr(Expr::Seq(vec![]), (21, 23)),
                (2, 23)
            )],
            (0, 24)
        ))
    );
}

#[test]
fn loop_can_be_an_assignment_value() {
    // A loop produces no value; rejecting this is left to type checking.
    assert_eq!(
        parse("x := while a do b"),
        Ok(assign(
            name("x", (0, 1)),
            while_loop(
                read(name("a", (11, 12))),
                read(name("b", (16, 17))),
                (5, 17)
            ),
            (0, 17)
        ))
    );
}

#[test]
fn comments_between_loop_tokens_preserve_source_spans() {
    assert_eq!(
        parse("while/*c*/x/*c*/do/*c*/y "),
        Ok(while_loop(
            read(name("x", (10, 11))),
            read(name("y", (23, 24))),
            (0, 24)
        ))
    );
}

#[test]
fn malformed_loops_and_unparenthesized_loop_operands_are_rejected() {
    for input in [
        "while",
        "while a",
        "while a do",
        "while do b",
        "while a b",
        "do b",
        "while a do b do c",
        "while a do b end",
        "for",
        "for i",
        "for i :=",
        "for i := 0",
        "for i := 0 to",
        "for i := 0 to 1",
        "for i := 0 to 1 do",
        "for i = 0 to 1 do x",
        "for := 0 to 1 do x",
        "for i to 1 do x",
        "for i := 0 do x",
        "for i := 0 to 1 x",
        "for 1 := 0 to 1 do x",
        "for a.b := 0 to 1 do x",
        "for a[0] := 0 to 1 do x",
        "1 + while a do b",
        "-while a do b",
        "1 + for i := 0 to 1 do x",
    ] {
        assert!(parse(input).is_err(), "{input:?}");
    }
}
