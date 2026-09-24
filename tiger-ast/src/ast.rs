#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    Op(Box<Expr>, Opcode, Box<Expr>),
    /// A string is a sequence of bytes: Tiger's `ord`, `chr` and `getchar`
    /// work a byte at a time, and no encoding is assumed of either the source
    /// or the value.
    Str(Vec<u8>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Opcode {
    Mul,
    Div,
    Add,
    Sub,
}
