//! Record construction uses comma-separated field initializers (name = Exp).
mod common;
use common::{assign, expr, int, name, op, parse, read};
use tiger_ast::ast::{Entry, Expr, ExprAnnotated, Opcode, Pos};

fn record(
    type_id: &str,
    fields: Vec<(&str, ExprAnnotated)>,
    pos: Pos,
) -> ExprAnnotated {
    expr(
        Expr::Record {
            type_id: type_id.into(),
            fields: fields
                .into_iter()
                .map(|(id, value)| Entry {
                    id: id.into(),
                    value,
                })
                .collect(),
        },
        pos,
    )
}

#[test]
fn empty_record_has_a_type_name_and_no_fields() {
    assert_eq!(parse("point{}"), Ok(record("point", vec![], (0, 7))));
    assert_eq!(
        parse(" point { /* empty */ } "),
        Ok(record("point", vec![], (1, 22)))
    );
}

#[test]
fn field_initializers_preserve_names_order_values_and_spans() {
    assert_eq!(
        parse("point{x=1}"),
        Ok(record("point", vec![("x", int(1, (8, 9)))], (0, 10)))
    );
    assert_eq!(
        parse("point{x=1,y=2}"),
        Ok(record(
            "point",
            vec![("x", int(1, (8, 9))), ("y", int(2, (12, 13))),],
            (0, 14)
        ))
    );
}

#[test]
fn fields_accept_expressions_and_equality_is_not_a_field_separator() {
    assert_eq!(
        parse("r{x=1+2,y=3=4}"),
        Ok(record(
            "r",
            vec![
                ("x", op(int(1, (4, 5)), Opcode::Add, int(2, (6, 7)), (4, 7))),
                (
                    "y",
                    op(
                        int(3, (10, 11)),
                        Opcode::Eq,
                        int(4, (12, 13)),
                        (10, 13)
                    )
                ),
            ],
            (0, 14)
        ))
    );
}

#[test]
fn fields_accept_assignments_and_parenthesized_sequences() {
    assert_eq!(
        parse("r{x=a:=1,y=(2;3)}"),
        Ok(record(
            "r",
            vec![
                ("x", assign(name("a", (4, 5)), int(1, (7, 8)), (4, 8))),
                (
                    "y",
                    expr(
                        Expr::Seq(vec![int(2, (12, 13)), int(3, (14, 15))]),
                        (11, 16)
                    )
                ),
            ],
            (0, 17)
        ))
    );
}

#[test]
fn nested_records_and_call_arguments_keep_their_own_commas() {
    assert_eq!(
        parse("r{x=s{y=1,z=2},w=f(3,4)}"),
        Ok(record(
            "r",
            vec![
                (
                    "x",
                    record(
                        "s",
                        vec![("y", int(1, (8, 9))), ("z", int(2, (12, 13)))],
                        (4, 14)
                    )
                ),
                (
                    "w",
                    expr(
                        Expr::Call {
                            function: "f".into(),
                            args: vec![int(3, (19, 20)), int(4, (21, 22))]
                        },
                        (17, 23)
                    )
                ),
            ],
            (0, 24)
        ))
    );
}

#[test]
fn record_can_be_an_assignment_value_and_sequence_element() {
    assert_eq!(
        parse("(a:=r{x=1};a)"),
        Ok(expr(
            Expr::Seq(vec![
                assign(
                    name("a", (1, 2)),
                    record("r", vec![("x", int(1, (8, 9)))], (4, 10)),
                    (1, 10)
                ),
                read(name("a", (11, 12))),
            ]),
            (0, 13)
        ))
    );
}

#[test]
fn comments_between_record_tokens_preserve_source_spans() {
    assert_eq!(
        parse(" r/*c*/{x/*c*/=/*c*/1} "),
        Ok(record("r", vec![("x", int(1, (20, 21))),], (1, 22)))
    );
}

#[test]
fn duplicate_fields_are_preserved_for_semantic_analysis() {
    // Parsing does not resolve record types or validate their field sets.
    assert_eq!(
        parse("r{x=1,x=2}"),
        Ok(record(
            "r",
            vec![("x", int(1, (4, 5))), ("x", int(2, (8, 9))),],
            (0, 10)
        ))
    );
}

#[test]
fn malformed_records_and_type_declaration_syntax_are_rejected() {
    for input in [
        "{}",
        "r{",
        "r{x}",
        "r{x=}",
        "r{=1}",
        "r{1=2}",
        "r{x: int}",
        "r{x:=1}",
        "r{x=1;y=2}",
        "r{x=1,}",
        "r{,x=1}",
        "r{x=1,,y=2}",
        "r{x=1 y=2}",
        "r{x=1",
        "r{x=1}}",
        "r{x=1;2}",
        "r{} := 1",
        "r{}.x",
    ] {
        assert!(parse(input).is_err(), "{input:?}");
    }
}
