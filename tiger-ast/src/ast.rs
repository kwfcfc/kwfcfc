pub type Symbol = String;
pub type Pos = (usize, usize);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExprAnnotated {
    pub node: Expr,
    pub pos: Pos,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    Nil,
    Int(i64),
    /// A string is a sequence of bytes: Tiger's `ord`, `chr` and `getchar`
    /// work a byte at a time, and no encoding is assumed of either the source
    /// or the value.
    Str(Vec<u8>),
    Call {
        function: Symbol,
        args: Vec<Expr>,
    },
    Var(Box<VarAnnotated>),
    Assign {
        var: Box<Var>,
        value: Box<Expr>,
    },
    Record {
        type_id: Symbol,
        fields: Vec<Entry>,
    },
    Seq(Vec<Expr>),
    Array {
        type_id: Symbol,
        size: Box<Expr>,
        init: Box<Expr>,
    },
    Op(Box<Expr>, Opcode, Box<Expr>),
    Neg(Box<Expr>),
    If {
        test: Box<Expr>,
        then_clause: Box<Expr>,
        else_clause: Option<Box<Expr>>,
    },
    While {
        test: Box<Expr>,
        body: Box<Expr>,
    },
    For {
        iter_id: Symbol,
        iter_init: Box<Expr>,
        iter_end: Box<Expr>,
        body: Box<Expr>,
    },
    Break(Pos),
    Let {
        decs: Vec<Declaration>,
        body: Box<Expr>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Opcode {
    Mul,
    Div,
    Add,
    Sub,
    Eq,
    Neq,
    Gt,
    Lt,
    Ge,
    Le,
    And,
    Or,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VarAnnotated {
    pub node: Var,
    pub pos: Pos,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Var {
    Name(Symbol),
    Ref(Box<Var>, Symbol),
    Subscript(Box<Var>, Box<Expr>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ty {
    ID(Symbol),
    Record(Vec<NameTypePair>),
    Array(Symbol),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NameTypePair {
    pub name: Symbol,
    pub type_id: Symbol,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    pub id: Symbol,
    pub value: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Declaration {
    Var(VarDec),
    // vectors of function declarations and type declarations may contain
    // recursive or mutually recursive declartions.
    Function(Vec<FuncDec>),
    Type(Vec<TypeDec>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VarDec {
    pub name: Symbol,
    pub type_id: Option<Symbol>,
    pub init: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FuncDec {
    pub name: Symbol,
    pub params: Vec<NameTypePair>,
    pub return_type: Option<Symbol>,
    pub body: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeDec {
    pub id: Symbol,
    pub value: Ty,
}
