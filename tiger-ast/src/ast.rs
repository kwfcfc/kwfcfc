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
        args: Vec<ExprAnnotated>,
    },
    Var(Box<VarAnnotated>),
    Assign {
        var: Box<VarAnnotated>,
        value: Box<ExprAnnotated>,
    },
    Record {
        type_id: Symbol,
        fields: Vec<Entry>,
    },
    Seq(Vec<ExprAnnotated>),
    Array {
        type_id: Symbol,
        size: Box<ExprAnnotated>,
        init: Box<ExprAnnotated>,
    },
    Op(Box<ExprAnnotated>, Opcode, Box<ExprAnnotated>),
    Neg(Box<ExprAnnotated>),
    If {
        test: Box<ExprAnnotated>,
        then_clause: Box<ExprAnnotated>,
        else_clause: Option<Box<ExprAnnotated>>,
    },
    While {
        test: Box<ExprAnnotated>,
        body: Box<ExprAnnotated>,
    },
    For {
        iter_id: Symbol,
        iter_init: Box<ExprAnnotated>,
        iter_end: Box<ExprAnnotated>,
        body: Box<ExprAnnotated>,
    },
    Break,
    Let {
        decs: Vec<Declaration>,
        body: Vec<ExprAnnotated>,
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
    Ref(Box<VarAnnotated>, Symbol),
    Subscript(Box<VarAnnotated>, Box<ExprAnnotated>),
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
    pub value: ExprAnnotated,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Declaration {
    Var(VarDec),
    // vectors of function declarations and type declarations may contain
    // recursive or mutually recursive declartions.
    Function(Vec<FuncDec>),
    Type(Vec<TypeDec>),
}

/// Merges each run of adjacent function or type declarations into one group,
/// the unit of mutual recursion (Tiger manual, A.2). The parser yields every
/// declaration on its own, since the grammar has no way to tell where a run
/// of them ends and another begins.
pub fn group_declarations(decs: Vec<Declaration>) -> Vec<Declaration> {
    let mut groups: Vec<Declaration> = Vec::new();
    for dec in decs {
        let rest = match (groups.last_mut(), dec) {
            (Some(Declaration::Function(fs)), Declaration::Function(f)) => {
                fs.extend(f);
                None
            }
            (Some(Declaration::Type(ts)), Declaration::Type(t)) => {
                ts.extend(t);
                None
            }
            (_, dec) => Some(dec),
        };
        groups.extend(rest);
    }
    groups
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VarDec {
    pub name: Symbol,
    pub type_id: Option<Symbol>,
    pub init: ExprAnnotated,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FuncDec {
    pub name: Symbol,
    pub params: Vec<NameTypePair>,
    pub return_type: Option<Symbol>,
    pub body: ExprAnnotated,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeDec {
    pub id: Symbol,
    pub value: Ty,
}
