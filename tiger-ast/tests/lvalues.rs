//! Variables, chained field/subscript access, and assignment targets.
mod common;
use common::{assign, expr, if_expr, int, name, op, or, parse, read, var};
use tiger_ast::ast::{Expr, Opcode, Var};

#[test]
fn names_are_variable_expressions() {
    for input in ["x", "value_2", "nil_value"] {
        assert_eq!(parse(input), Ok(read(name(input, (0, input.len())))));
    }
    assert_eq!(parse("  x /* c */"), Ok(read(name("x", (2, 3)))));
}

#[test]
fn fields_and_subscripts_preserve_their_base_and_spans() {
    assert_eq!(
        parse("a.b"),
        Ok(read(var(
            Var::Ref(Box::new(name("a", (0, 1))), "b".into()),
            (0, 3)
        )))
    );
    assert_eq!(
        parse("a[2]"),
        Ok(read(var(
            Var::Subscript(
                Box::new(name("a", (0, 1))),
                Box::new(int(2, (2, 3)))
            ),
            (0, 4)
        )))
    );
}

#[test]
fn mixed_accesses_nest_from_left_to_right() {
    let field = var(Var::Ref(Box::new(name("a", (0, 1))), "b".into()), (0, 3));
    let index = var(
        Var::Subscript(Box::new(field), Box::new(int(2, (4, 5)))),
        (0, 6),
    );
    let field = var(Var::Ref(Box::new(index), "c".into()), (0, 8));
    let index = var(
        Var::Subscript(Box::new(field), Box::new(int(3, (9, 10)))),
        (0, 11),
    );
    assert_eq!(parse("a.b[2].c[3]"), Ok(read(index)));
    let index = var(
        Var::Subscript(Box::new(name("a", (0, 1))), Box::new(int(1, (2, 3)))),
        (0, 4),
    );
    assert_eq!(
        parse("a[1][2]"),
        Ok(read(var(
            Var::Subscript(Box::new(index), Box::new(int(2, (5, 6)))),
            (0, 7)
        )))
    );
}

#[test]
fn subscript_accepts_a_binary_expression() {
    assert_eq!(
        parse("a[i + 1]"),
        Ok(read(var(
            Var::Subscript(
                Box::new(name("a", (0, 1))),
                Box::new(op(
                    read(name("i", (2, 3))),
                    Opcode::Add,
                    int(1, (6, 7)),
                    (2, 7)
                ))
            ),
            (0, 8)
        )))
    );
}

#[test]
fn assignments_accept_each_kind_of_lvalue() {
    assert_eq!(
        parse("x := 1"),
        Ok(assign(name("x", (0, 1)), int(1, (5, 6)), (0, 6)))
    );
    let field = var(Var::Ref(Box::new(name("a", (0, 1))), "b".into()), (0, 3));
    assert_eq!(parse("a.b := 1"), Ok(assign(field, int(1, (7, 8)), (0, 8))));
    let index = var(
        Var::Subscript(Box::new(name("a", (0, 1))), Box::new(int(0, (2, 3)))),
        (0, 4),
    );
    assert_eq!(
        parse("a[0] := 1"),
        Ok(assign(index, int(1, (8, 9)), (0, 9)))
    );
}

#[test]
fn assignment_binds_below_binary_operators_and_associates_right() {
    assert_eq!(
        parse("x := 1 | 2"),
        Ok(assign(
            name("x", (0, 1)),
            or(int(1, (5, 6)), int(2, (9, 10)), (7, 8), (5, 10)),
            (0, 10)
        ))
    );
    assert_eq!(
        parse("x := y := 1"),
        Ok(assign(
            name("x", (0, 1)),
            assign(name("y", (5, 6)), int(1, (10, 11)), (5, 11)),
            (0, 11)
        ))
    );
}

#[test]
fn calls_and_variable_reads_remain_distinct() {
    assert_eq!(
        parse("f()"),
        Ok(expr(
            Expr::Call {
                function: "f".into(),
                args: vec![],
            },
            (0, 3)
        ))
    );
    assert_eq!(
        parse("f(x, y := 1)"),
        Ok(expr(
            Expr::Call {
                function: "f".into(),
                args: vec![
                    read(name("x", (2, 3))),
                    assign(name("y", (5, 6)), int(1, (10, 11)), (5, 11))
                ],
            },
            (0, 12)
        ))
    );
}

#[test]
fn subscript_accepts_assignments_and_ifs_without_parentheses() {
    // `]` closes the index, so nothing inside it can be cut short.
    assert_eq!(
        parse("a[i := 1]"),
        Ok(read(var(
            Var::Subscript(
                Box::new(name("a", (0, 1))),
                Box::new(assign(name("i", (2, 3)), int(1, (7, 8)), (2, 8)))
            ),
            (0, 9)
        )))
    );
    assert_eq!(
        parse("a[if c then 1 else 2]"),
        Ok(read(var(
            Var::Subscript(
                Box::new(name("a", (0, 1))),
                Box::new(if_expr(
                    read(name("c", (5, 6))),
                    int(1, (12, 13)),
                    Some(int(2, (19, 20))),
                    (2, 20)
                ))
            ),
            (0, 21)
        )))
    );
    assert_eq!(
        parse("a[if c then 1]"),
        Ok(read(var(
            Var::Subscript(
                Box::new(name("a", (0, 1))),
                Box::new(if_expr(
                    read(name("c", (5, 6))),
                    int(1, (12, 13)),
                    None,
                    (2, 13)
                ))
            ),
            (0, 14)
        )))
    );
    assert_eq!(
        parse("a[(i := 1)]"),
        Ok(read(var(
            Var::Subscript(
                Box::new(name("a", (0, 1))),
                Box::new(assign(name("i", (3, 4)), int(1, (8, 9)), (3, 9)))
            ),
            (0, 11)
        )))
    );
}

#[test]
fn non_lvalues_cannot_be_assignment_targets() {
    for input in [
        "1 := 2",
        "nil := 2",
        "\"x\" := 2",
        "f() := 2",
        "(x) := 2",
        "x + y := 2",
        "-x := 2",
        "() := 2",
    ] {
        assert!(parse(input).is_err(), "{input}");
    }
}

#[test]
fn incomplete_accesses_and_assignments_are_rejected() {
    for input in [
        "a.", "a.1", "a[]", "a[1", "a[1,2]", "x :=", ":= 1", "f().x", "f()[0]",
        "a.(b)", "f(1,)",
    ] {
        assert!(parse(input).is_err(), "{input}");
    }
}
