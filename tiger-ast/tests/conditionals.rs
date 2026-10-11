//! `if-then` and `if-then-else`: their parts, how far a branch reaches, and
//! which `if` a dangling `else` belongs to.
mod common;
use common::{and, assign, call, expr, if_expr, int, name, op, parse, read};
use tiger_ast::ast::{Expr, Opcode};

#[test]
fn if_then_else_has_a_test_and_two_branches() {
    assert_eq!(
        parse("if a then b else c"),
        Ok(if_expr(
            read(name("a", (3, 4))),
            read(name("b", (10, 11))),
            Some(read(name("c", (17, 18)))),
            (0, 18)
        ))
    );
}

#[test]
fn if_then_has_no_else_branch() {
    assert_eq!(
        parse("if a then b"),
        Ok(if_expr(
            read(name("a", (3, 4))),
            read(name("b", (10, 11))),
            None,
            (0, 11)
        ))
    );
}

#[test]
fn tests_and_branches_accept_binary_expressions_and_assignments() {
    assert_eq!(
        parse("if a < b & c then x := 1 else x := 2"),
        Ok(if_expr(
            and(
                op(
                    read(name("a", (3, 4))),
                    Opcode::Lt,
                    read(name("b", (7, 8))),
                    (3, 8)
                ),
                read(name("c", (11, 12))),
                (9, 10),
                (3, 12)
            ),
            assign(name("x", (18, 19)), int(1, (23, 24)), (18, 24)),
            Some(assign(name("x", (30, 31)), int(2, (35, 36)), (30, 36))),
            (0, 36)
        ))
    );
}

#[test]
fn else_branch_extends_as_far_as_possible() {
    // A branch ends with an expression, so a trailing operator belongs to the
    // branch rather than making the whole `if` an operand.
    assert_eq!(
        parse("if a then b else c + 1"),
        Ok(if_expr(
            read(name("a", (3, 4))),
            read(name("b", (10, 11))),
            Some(op(
                read(name("c", (17, 18))),
                Opcode::Add,
                int(1, (21, 22)),
                (17, 22)
            )),
            (0, 22)
        ))
    );
}

#[test]
fn test_can_itself_be_an_if() {
    assert_eq!(
        parse("if if a then b else c then d"),
        Ok(if_expr(
            if_expr(
                read(name("a", (6, 7))),
                read(name("b", (13, 14))),
                Some(read(name("c", (20, 21)))),
                (3, 21)
            ),
            read(name("d", (27, 28))),
            None,
            (0, 28)
        ))
    );
}

#[test]
fn dangling_else_belongs_to_the_nearest_if() {
    assert_eq!(
        parse("if a then if b then c else d"),
        Ok(if_expr(
            read(name("a", (3, 4))),
            if_expr(
                read(name("b", (13, 14))),
                read(name("c", (20, 21))),
                Some(read(name("d", (27, 28)))),
                (10, 28)
            ),
            None,
            (0, 28)
        ))
    );
}

#[test]
fn each_else_pairs_with_the_nearest_unmatched_if() {
    assert_eq!(
        parse("if a then if b then if c then d else e else f"),
        Ok(if_expr(
            read(name("a", (3, 4))),
            if_expr(
                read(name("b", (13, 14))),
                if_expr(
                    read(name("c", (23, 24))),
                    read(name("d", (30, 31))),
                    Some(read(name("e", (37, 38)))),
                    (20, 38)
                ),
                Some(read(name("f", (44, 45)))),
                (10, 45)
            ),
            None,
            (0, 45)
        ))
    );
}

#[test]
fn closed_if_in_the_then_branch_leaves_the_else_to_the_outer_if() {
    assert_eq!(
        parse("if a then if b then c else d else e"),
        Ok(if_expr(
            read(name("a", (3, 4))),
            if_expr(
                read(name("b", (13, 14))),
                read(name("c", (20, 21))),
                Some(read(name("d", (27, 28)))),
                (10, 28)
            ),
            Some(read(name("e", (34, 35)))),
            (0, 35)
        ))
    );
}

#[test]
fn else_if_chains_nest_in_the_else_branch() {
    assert_eq!(
        parse("if a then b else if c then d else e"),
        Ok(if_expr(
            read(name("a", (3, 4))),
            read(name("b", (10, 11))),
            Some(if_expr(
                read(name("c", (20, 21))),
                read(name("d", (27, 28))),
                Some(read(name("e", (34, 35)))),
                (17, 35)
            )),
            (0, 35)
        ))
    );
    // The chain may end open: the last `if` has no `else`.
    assert_eq!(
        parse("if a then b else if c then d"),
        Ok(if_expr(
            read(name("a", (3, 4))),
            read(name("b", (10, 11))),
            Some(if_expr(
                read(name("c", (20, 21))),
                read(name("d", (27, 28))),
                None,
                (17, 28)
            )),
            (0, 28)
        ))
    );
}

#[test]
fn dangling_else_reaches_through_an_assignment() {
    // An assignment ending in an open `if` is open, so the `else` goes to the
    // `if` inside the assignment.
    assert_eq!(
        parse("if a then x := if b then c else d"),
        Ok(if_expr(
            read(name("a", (3, 4))),
            assign(
                name("x", (10, 11)),
                if_expr(
                    read(name("b", (18, 19))),
                    read(name("c", (25, 26))),
                    Some(read(name("d", (32, 33)))),
                    (15, 33)
                ),
                (10, 33)
            ),
            None,
            (0, 33)
        ))
    );
    // An assignment ending in a plain value is closed, so the `else` goes to
    // the outer `if`.
    assert_eq!(
        parse("if a then x := b else c"),
        Ok(if_expr(
            read(name("a", (3, 4))),
            assign(name("x", (10, 11)), read(name("b", (15, 16))), (10, 16)),
            Some(read(name("c", (22, 23)))),
            (0, 23)
        ))
    );
}

#[test]
fn parentheses_close_an_open_if() {
    assert_eq!(
        parse("if a then (if b then c) else d"),
        Ok(if_expr(
            read(name("a", (3, 4))),
            if_expr(
                read(name("b", (14, 15))),
                read(name("c", (21, 22))),
                None,
                (11, 22)
            ),
            Some(read(name("d", (29, 30)))),
            (0, 30)
        ))
    );
}

#[test]
fn parenthesized_if_can_be_an_operand() {
    assert_eq!(
        parse("(if a then b else c) + 1"),
        Ok(op(
            if_expr(
                read(name("a", (4, 5))),
                read(name("b", (11, 12))),
                Some(read(name("c", (18, 19)))),
                (1, 19)
            ),
            Opcode::Add,
            int(1, (23, 24)),
            (0, 24)
        ))
    );
}

#[test]
fn ifs_can_be_sequence_elements_and_call_arguments() {
    assert_eq!(
        parse("(if a then b; c)"),
        Ok(expr(
            Expr::Seq(vec![
                if_expr(
                    read(name("a", (4, 5))),
                    read(name("b", (11, 12))),
                    None,
                    (1, 12)
                ),
                read(name("c", (14, 15))),
            ]),
            (0, 16)
        ))
    );
    assert_eq!(
        parse("f(if a then b else c, d)"),
        Ok(call(
            "f",
            vec![
                if_expr(
                    read(name("a", (5, 6))),
                    read(name("b", (12, 13))),
                    Some(read(name("c", (19, 20)))),
                    (2, 20)
                ),
                read(name("d", (22, 23))),
            ],
            (0, 24)
        ))
    );
}

#[test]
fn comments_between_if_tokens_preserve_source_spans() {
    assert_eq!(
        parse("if/*c*/a/*c*/then/*c*/b/*c*/else/*c*/c "),
        Ok(if_expr(
            read(name("a", (7, 8))),
            read(name("b", (22, 23))),
            Some(read(name("c", (37, 38)))),
            (0, 38)
        ))
    );
}

#[test]
fn malformed_ifs_and_unparenthesized_if_operands_are_rejected() {
    for input in [
        "if",
        "if a",
        "if a then",
        "if then b",
        "if a b",
        "then b",
        "else b",
        "if a else b",
        "if a then b else",
        "if a then b else c else d",
        "if a then b then c",
        "if a then b c",
        "if a then b; c",
        "1 + if a then b else c",
        "-if a then b",
    ] {
        assert!(parse(input).is_err(), "{input:?}");
    }
}
