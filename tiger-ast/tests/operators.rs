//! Binary opcode mapping, precedence, associativity, and malformed operands.
mod common;
use common::{int, op, parse};
use tiger_ast::ast::Opcode;

const OPERATORS: &[(&str, Opcode)] = &[
    ("*", Opcode::Mul),
    ("/", Opcode::Div),
    ("+", Opcode::Add),
    ("-", Opcode::Sub),
    ("=", Opcode::Eq),
    ("<>", Opcode::Neq),
    (">", Opcode::Gt),
    ("<", Opcode::Lt),
    (">=", Opcode::Ge),
    ("<=", Opcode::Le),
    ("&", Opcode::And),
    ("|", Opcode::Or),
];

#[test]
fn every_binary_operator_maps_to_its_opcode() {
    for &(text, code) in OPERATORS {
        let input = format!("12 {text} 34");
        let end = input.len();
        assert_eq!(
            parse(&input),
            Ok(op(int(12, (0, 2)), code, int(34, (end - 2, end)), (0, end))),
            "{input}"
        );
    }
}

#[test]
fn each_recursive_tier_associates_to_the_left() {
    for &(text, code) in OPERATORS.iter().filter(|(_, code)| {
        matches!(
            code,
            Opcode::Mul
                | Opcode::Div
                | Opcode::Add
                | Opcode::Sub
                | Opcode::And
                | Opcode::Or
        )
    }) {
        let input = format!("8 {text} 4 {text} 2");
        assert_eq!(
            parse(&input),
            Ok(op(
                op(int(8, (0, 1)), code, int(4, (4, 5)), (0, 5)),
                code,
                int(2, (8, 9)),
                (0, 9)
            )),
            "{input}"
        );
    }
    assert_eq!(
        parse("8 - 4 + 2"),
        Ok(op(
            op(int(8, (0, 1)), Opcode::Sub, int(4, (4, 5)), (0, 5)),
            Opcode::Add,
            int(2, (8, 9)),
            (0, 9)
        ))
    );
    assert_eq!(
        parse("8 / 4 * 2"),
        Ok(op(
            op(int(8, (0, 1)), Opcode::Div, int(4, (4, 5)), (0, 5)),
            Opcode::Mul,
            int(2, (8, 9)),
            (0, 9)
        ))
    );
}

#[test]
fn adjacent_precedence_tiers_bind_in_both_operand_positions() {
    for (lo, low, hi, high) in [
        ("+", Opcode::Add, "*", Opcode::Mul),
        ("<", Opcode::Lt, "+", Opcode::Add),
        ("&", Opcode::And, "<", Opcode::Lt),
        ("|", Opcode::Or, "&", Opcode::And),
    ] {
        let input = format!("1 {lo} 2 {hi} 3");
        assert_eq!(
            parse(&input),
            Ok(op(
                int(1, (0, 1)),
                low,
                op(int(2, (4, 5)), high, int(3, (8, 9)), (4, 9)),
                (0, 9)
            )),
            "{input}"
        );
        let input = format!("1 {hi} 2 {lo} 3");
        assert_eq!(
            parse(&input),
            Ok(op(
                op(int(1, (0, 1)), high, int(2, (4, 5)), (0, 5)),
                low,
                int(3, (8, 9)),
                (0, 9)
            )),
            "{input}"
        );
    }
}

#[test]
fn parentheses_override_precedence() {
    assert_eq!(
        parse("(1 + 2) * 3"),
        Ok(op(
            op(int(1, (1, 2)), Opcode::Add, int(2, (5, 6)), (1, 6)),
            Opcode::Mul,
            int(3, (10, 11)),
            (0, 11)
        ))
    );
    assert_eq!(
        parse("1 < (2 < 3)"),
        Ok(op(
            int(1, (0, 1)),
            Opcode::Lt,
            op(int(2, (5, 6)), Opcode::Lt, int(3, (9, 10)), (5, 10)),
            (0, 11)
        ))
    );
}

#[test]
fn comparisons_cannot_be_chained_without_parentheses() {
    for first in ["=", "<>", ">", "<", ">=", "<="] {
        for second in ["=", "<>", ">", "<", ">=", "<="] {
            let input = format!("1 {first} 2 {second} 3");
            assert!(parse(&input).is_err(), "{input}");
        }
    }
}

#[test]
fn binary_operators_require_both_operands() {
    for &(text, _) in OPERATORS {
        let input = format!("1 {text}");
        assert!(parse(&input).is_err(), "{input}");
        // A leading minus is a valid unary expression.
        if text != "-" {
            let input = format!("{text} 1");
            assert!(parse(&input).is_err(), "{input}");
        }
    }
}
