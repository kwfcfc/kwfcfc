//! `let` expressions: the three kinds of declaration, and how adjacent
//! function or type declarations form a group.
mod common;
use common::{call, expr, int, name, parse, read};
use tiger_ast::ast::{
    Declaration, Expr, ExprAnnotated, FuncDec, NameTypePair, Pos, Ty,
    TypeDec, VarDec,
};

fn let_expr(
    decs: Vec<Declaration>,
    body: Vec<ExprAnnotated>,
    pos: Pos,
) -> ExprAnnotated {
    expr(Expr::Let { decs, body }, pos)
}

fn var_dec(
    name: &str,
    type_id: Option<&str>,
    init: ExprAnnotated,
) -> Declaration {
    Declaration::Var(VarDec {
        name: name.into(),
        type_id: type_id.map(Into::into),
        init,
    })
}

fn func(
    name: &str,
    params: Vec<NameTypePair>,
    return_type: Option<&str>,
    body: ExprAnnotated,
) -> FuncDec {
    FuncDec {
        name: name.into(),
        params,
        return_type: return_type.map(Into::into),
        body,
    }
}

fn ty(id: &str, value: Ty) -> TypeDec {
    TypeDec {
        id: id.into(),
        value,
    }
}

fn field(name: &str, type_id: &str) -> NameTypePair {
    NameTypePair {
        name: name.into(),
        type_id: type_id.into(),
    }
}

#[test]
fn variable_declaration_has_a_name_and_an_initial_value() {
    assert_eq!(
        parse("let var x := 1 in x end"),
        Ok(let_expr(
            vec![var_dec("x", None, int(1, (13, 14)))],
            vec![read(name("x", (18, 19)))],
            (0, 23)
        ))
    );
}

#[test]
fn variable_declaration_may_name_its_type() {
    assert_eq!(
        parse("let var x : int := 0 in end"),
        Ok(let_expr(
            vec![var_dec("x", Some("int"), int(0, (19, 20)))],
            vec![],
            (0, 27)
        ))
    );
}

#[test]
fn function_declaration_has_parameters_a_result_type_and_a_body() {
    assert_eq!(
        parse("let function f(a: int, b: s): int = a in end"),
        Ok(let_expr(
            vec![Declaration::Function(vec![func(
                "f",
                vec![field("a", "int"), field("b", "s")],
                Some("int"),
                read(name("a", (36, 37)))
            )])],
            vec![],
            (0, 44)
        ))
    );
}

#[test]
fn type_declarations_name_an_alias_a_record_or_an_array() {
    assert_eq!(
        parse(
            "let type a = int type r = {x: int, y: a} type l = array of r \
             in end"
        ),
        Ok(let_expr(
            vec![Declaration::Type(vec![
                ty("a", Ty::ID("int".into())),
                ty("r", Ty::Record(vec![field("x", "int"), field("y", "a")])),
                ty("l", Ty::Array("r".into())),
            ])],
            vec![],
            (0, 67)
        ))
    );
}

#[test]
fn each_run_of_adjacent_declarations_of_one_kind_is_one_group() {
    assert_eq!(
        parse(
            "let type a = b var x := 0 function f() = g() function g() = f() \
             type b = int in end"
        ),
        Ok(let_expr(
            vec![
                Declaration::Type(vec![ty("a", Ty::ID("b".into()))]),
                var_dec("x", None, int(0, (24, 25))),
                Declaration::Function(vec![
                    func("f", vec![], None, call("g", vec![], (41, 44))),
                    func("g", vec![], None, call("f", vec![], (60, 63))),
                ]),
                Declaration::Type(vec![ty("b", Ty::ID("int".into()))]),
            ],
            vec![],
            (0, 83)
        ))
    );
}

#[test]
fn let_body_is_a_sequence_that_may_be_empty() {
    assert_eq!(
        parse("let in a; b end"),
        Ok(let_expr(
            vec![],
            vec![read(name("a", (7, 8))), read(name("b", (10, 11)))],
            (0, 15)
        ))
    );
}

#[test]
fn malformed_declarations_and_lets_are_rejected() {
    for input in [
        "let in",
        "let var x := 1 end",
        "let var x in end",
        "let var := 1 in end",
        "let type a in end",
        "let type a = in end",
        "let function f = 1 in end",
        "let function f() in end",
        "let x := 1 in end",
    ] {
        assert!(parse(input).is_err(), "{input:?}");
    }
}
