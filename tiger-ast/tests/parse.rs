//! End-to-end checks that the hand-written lexer drives the generated parser:
//! comments disappear before the grammar sees them, and string literals arrive
//! with their escapes already applied.

use lalrpop_util::ParseError;

use tiger_ast::ast::{Expr, Opcode};
use tiger_ast::lexer::{Lexer, LexicalError};
use tiger_ast::string_escapes::EscapeErrorKind;
use tiger_ast::token::Token;

fn parse(
    input: &str,
) -> Result<Box<Expr>, ParseError<usize, Token<'_>, LexicalError>> {
    tiger_ast::tiger::ExpParser::new().parse(Lexer::new(input))
}

fn string(
    bytes: &[u8],
) -> Result<Box<Expr>, ParseError<usize, Token<'static>, LexicalError>> {
    Ok(Box::new(Expr::Str(bytes.to_vec())))
}

#[test]
fn comments_are_invisible_to_the_grammar() {
    // The grammar has no rule for a comment, so the only reason these parse is
    // that the lexer leaves nothing behind for one.
    assert_eq!(parse(r#""x""#), string(b"x"));
    assert_eq!(parse(r#"/* a string */ "x""#), string(b"x"));
    assert_eq!(parse(r#""x" /* a string */"#), string(b"x"));
    assert_eq!(
        parse(r#"/* nested /* comments */ count as one */ "x""#),
        string(b"x")
    );
    assert_eq!(parse(r#"/*"not a string"*/ "x""#), string(b"x"));
}

#[test]
fn string_literals_arrive_decoded() {
    assert_eq!(parse(r#""plain""#), string(b"plain"));
    assert_eq!(
        parse(r#""tab:\t nl:\n q:\" bs:\\ A:\065 nul:\^@""#),
        string(b"tab:\t nl:\n q:\" bs:\\ A:A nul:\0")
    );
    assert_eq!(parse("\"one\\\n    \\ line\""), string(b"one line"));
    // Bytes, not text, and one of them per character: four escapes here are
    // four bytes, whatever an encoding might have made of them.
    assert_eq!(
        parse(r#""\000\001\065\127""#),
        Ok(Box::new(Expr::Str(vec![0x00, 0x01, 0x41, 0x7f])))
    );
}

#[test]
fn a_string_is_never_read_as_code() {
    // Raw delimited content: the literal swallows comment syntax and its own
    // escaped quotes alike, and only the closing quote ends it.
    assert_eq!(
        parse(r#""/* not a comment */""#),
        string(b"/* not a comment */")
    );
    assert_eq!(
        parse(r#""a \"quoted\" word""#),
        string(b"a \"quoted\" word")
    );
}

#[test]
fn lexical_errors_surface_as_parse_errors() {
    assert_eq!(
        parse(r#""x" /* unterminated"#),
        Err(ParseError::User {
            error: LexicalError::UnterminatedComment { at: 4, depth: 1 }
        })
    );
    assert_eq!(
        parse(r#""unterminated"#),
        Err(ParseError::User {
            error: LexicalError::UnterminatedString { at: 0 }
        })
    );
    assert_eq!(
        parse(r#""bad \escape""#),
        Err(ParseError::User {
            error: LexicalError::BadStringEscape {
                at: 5,
                kind: EscapeErrorKind::UnknownEscape('e')
            }
        })
    );
}

#[test]
fn syntax_errors_report_a_token_and_a_span() {
    let error = parse(r#""one" /* hole */ "two""#)
        .expect_err("an expression is one string");
    match error {
        ParseError::UnrecognizedToken {
            token: (start, token, end),
            ..
        } => {
            // The span points past the comment, at the second literal.
            assert_eq!((start, end), (17, 22));
            assert_eq!(token.to_string(), r#""two""#);
        }
        other => panic!("expected an unrecognized token, got {other:?}"),
    }
}

#[test]
fn additive_operators_associate_to_the_left() {
    let str = |bytes: &[u8]| Box::new(Expr::Str(bytes.to_vec()));
    let op = |l, o, r| Box::new(Expr::Op(l, o, r));

    assert_eq!(
        parse(r#""a" + "b""#),
        Ok(op(str(b"a"), Opcode::Add, str(b"b")))
    );
    // `a - b + c` is `(a - b) + c`, not `a - (b + c)`.
    assert_eq!(
        parse(r#""a" - "b" /* ! */ + "c""#),
        Ok(op(
            op(str(b"a"), Opcode::Sub, str(b"b")),
            Opcode::Add,
            str(b"c")
        ))
    );
    assert!(parse(r#""a" +"#).is_err());
    assert!(parse(r#"+ "a""#).is_err());
}
