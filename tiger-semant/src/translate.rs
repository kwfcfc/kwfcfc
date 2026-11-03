//! Translation to the IR of `tiger-opt` (Appel's Translate, chapter 7).
//!
//! The type checker calls one function here for each construct it has
//! checked, with the fragments of its parts, so a program is lowered in
//! the same pass that checks it.  What each construct becomes is the table
//! at the top of `tiger_opt::tiger`.
//!
//! IR expressions are pure: calls, of Tiger functions and of the runtime,
//! are statements.  So an expression becomes a fragment (`Frag`): the
//! statements to run first, then a pure value.  Tiger evaluates left to
//! right, and which fault comes first can be observed, so when a later
//! operand has statements of its own, the values of the earlier ones are
//! saved in temporaries before them, unless they are constants.  A value
//! that is not used is still evaluated, if evaluating it may fault.
//!
//! Temporaries are numbered per function, integers and pointers apart, and
//! never reused.  A pointer temporary has the type of what it holds, for
//! the certificate (`tiger_opt::shape::Cert`), which this module builds
//! beside the program: a shape for each record and array type, numbered in
//! the order lowering meets them.
use std::collections::HashMap;
use std::mem;

use tiger_ast::ast::Opcode;
use tiger_opt::ir::{
    Addr, Alloc, Arg, Args, BinOp, Dst, Exp, FunId, Lib, PExp, Prog, Rt, Stm,
    Temp,
};
use tiger_opt::shape::{Cert, Shape, Ty};
use tiger_opt::tiger::{mk_for, mk_ge, mk_gt, mk_ptr_ne, mk_while_pre};

use crate::types::{Type, TypeId, TypeStore};

/// The value of a fragment, once its statements have run.
#[derive(Debug)]
pub(crate) enum Val {
    Int(Exp),
    /// A pointer of this type: a string, a record or an array.
    Ptr(PExp, Ty),
    /// `nil`, which has every record type.
    Nil,
    /// No value: `()`, an assignment, a loop, a call of a procedure.
    Unit,
    /// Control does not get here: the statements end in a `break`, or the
    /// fragment is dead code after one (an expression of type `BREAK`).
    Never,
}

/// A lowered expression: statements, then a pure value.
#[derive(Debug)]
pub(crate) struct Frag {
    pub pre: Vec<Stm>,
    pub val: Val,
}

impl Frag {
    pub fn of(val: Val) -> Self {
        Frag { pre: vec![], val }
    }

    pub fn unit() -> Self {
        Frag::of(Val::Unit)
    }

    fn never(pre: Vec<Stm>) -> Self {
        Frag {
            pre,
            val: Val::Never,
        }
    }
}

/// Where a variable lives.
#[derive(Debug, Clone)]
pub(crate) enum Access {
    Int(Temp),
    Ptr(Temp, Ty),
    /// A variable of type `unit` has no storage.
    Unit,
    /// Nor has one of type `BREAK`: its initializer never finishes.
    Never,
}

/// What a call calls.
#[derive(Debug, Clone, Copy)]
pub(crate) enum Callee {
    Rt(Rt),
    Fun(FunId),
}

/// A variable, as the target of an assignment or to be read.
pub(crate) enum Place {
    Var(Access),
    /// A field of a record or an element of an array, after `pre`.
    Mem {
        pre: Vec<Stm>,
        base: PExp,
        base_ty: Ty,
        sel: Sel,
        ty: Ty,
    },
    /// Dead code: the index ends in a `break`.
    Never(Vec<Stm>),
}

pub(crate) enum Sel {
    Field(u32),
    Elem(Exp),
}

/// The operands of a binary operator, by the type the checker joined.
#[derive(Clone, Copy)]
pub(crate) enum Operands {
    Int,
    Str,
    /// Records and arrays, and `nil`.
    Ptr,
}

/// The temporaries of the function being lowered.
#[derive(Default)]
struct Level {
    ints: Temp,
    /// The type of each pointer temporary.
    ptrs: Vec<Ty>,
}

#[derive(Default)]
pub(crate) struct Translate {
    strs: Vec<Vec<u8>>,
    str_ids: HashMap<Vec<u8>, u32>,
    shapes: Vec<Option<Shape>>,
    shape_ids: HashMap<TypeId, u32>,
    /// The function being lowered is last; main is first.
    levels: Vec<Level>,
    next_fun: FunId,
    /// Whether the program declares functions (lowered in stage L2).
    pub has_funs: bool,
}

impl Translate {
    pub fn new() -> Self {
        Translate {
            levels: vec![Level::default()],
            ..Translate::default()
        }
    }

    // ----- tables -------------------------------------------------------

    fn level(&mut self) -> &mut Level {
        self.levels.last_mut().unwrap()
    }

    fn int_temp(&mut self) -> Temp {
        let level = self.level();
        level.ints += 1;
        level.ints - 1
    }

    fn ptr_temp(&mut self, ty: Ty) -> Temp {
        let level = self.level();
        level.ptrs.push(ty);
        (level.ptrs.len() - 1) as Temp
    }

    /// A new temporary for a value of type `ty`.
    fn dst(&mut self, ty: Ty) -> Dst {
        match ty {
            Ty::Int => Dst::Int(self.int_temp()),
            _ => Dst::Ptr(self.ptr_temp(ty)),
        }
    }

    /// Storage for a new variable of type `ty`.
    pub fn local(&mut self, types: &TypeStore, ty: TypeId) -> Access {
        match self.ty(types, ty) {
            Some(Ty::Int) => Access::Int(self.int_temp()),
            Some(ty) => Access::Ptr(self.ptr_temp(ty), ty),
            None if types.actual(ty) == TypeId::BREAK => Access::Never,
            None => Access::Unit,
        }
    }

    /// The certificate's type of values of type `id`: `None` for `unit`,
    /// `nil` and `BREAK`, which no temporary holds.
    pub fn ty(&mut self, types: &TypeStore, id: TypeId) -> Option<Ty> {
        let id = types.actual(id);
        match types.get(id) {
            Type::Int => Some(Ty::Int),
            Type::String => Some(Ty::Str),
            Type::Record(_) | Type::Array(_) => {
                Some(Ty::Ref(self.shape(types, id)))
            }
            _ => None,
        }
    }

    /// The number of the shape of record or array type `id`, an actual
    /// type.  A type can refer to itself, so its number is taken before
    /// its fields are.
    fn shape(&mut self, types: &TypeStore, id: TypeId) -> u32 {
        if let Some(&k) = self.shape_ids.get(&id) {
            return k;
        }
        let k = self.shapes.len() as u32;
        self.shape_ids.insert(id, k);
        self.shapes.push(None);
        let mut ty = |id| self.ty(types, id).unwrap_or(Ty::Int);
        let shape = match types.get(id) {
            Type::Record(fields) => {
                Shape::Record(fields.iter().map(|&(_, f)| ty(f)).collect())
            }
            Type::Array(element) => Shape::Array(ty(*element)),
            _ => unreachable!("only records and arrays have shapes"),
        };
        self.shapes[k as usize] = Some(shape);
        k
    }

    /// A new function: its number, for calls.
    pub fn new_fun(&mut self) -> FunId {
        self.has_funs = true;
        self.next_fun += 1;
        self.next_fun - 1
    }

    /// Lower a function body with temporaries of its own.  Functions are
    /// put in the program in stage L2; until then the body is dropped.
    pub fn begin_fun(&mut self) {
        self.levels.push(Level::default());
    }

    pub fn end_fun(&mut self, _body: Frag) {
        self.levels.pop();
    }

    /// The program whose main statement is `body`, and its certificate.
    pub fn finish(mut self, body: Frag) -> (Prog, Cert) {
        let mut pre = body.pre;
        self.discard(&mut pre, body.val);
        let main = self.levels.pop().unwrap();
        let shapes = self.shapes.into_iter().map(Option::unwrap).collect();
        let prog = Prog {
            strs: self.strs,
            funs: vec![],
            main: stm(pre),
        };
        let cert = Cert {
            shapes,
            funs: vec![],
            main: main.ptrs,
        };
        (prog, cert)
    }

    // ----- values -------------------------------------------------------

    /// Run the statements of each fragment, left to right, and return
    /// their values, saving each value whose operand is followed by
    /// statements; or, if one does not finish, the statements up to it.
    fn operands(
        &mut self,
        frags: Vec<Frag>,
    ) -> Result<(Vec<Stm>, Vec<Val>), Vec<Stm>> {
        let mut pre = vec![];
        let mut vals: Vec<Val> = vec![];
        let mut saved = 0;
        for frag in frags {
            if !frag.pre.is_empty() {
                for val in &mut vals[saved..] {
                    self.save(&mut pre, val);
                }
                saved = vals.len();
                pre.extend(frag.pre);
            }
            match frag.val {
                Val::Never => return Err(pre),
                val => vals.push(val),
            }
        }
        Ok((pre, vals))
    }

    /// Keep `val` in a new temporary, unless it is a constant.
    fn save(&mut self, pre: &mut Vec<Stm>, val: &mut Val) {
        match val {
            Val::Int(e) => *e = self.save_int(pre, mem::replace(e, NOTHING)),
            Val::Ptr(p, ty) => {
                *p = self.save_ptr(pre, mem::replace(p, PExp::Nil), *ty);
            }
            Val::Nil | Val::Unit | Val::Never => {}
        }
    }

    fn save_int(&mut self, pre: &mut Vec<Stm>, e: Exp) -> Exp {
        if let Exp::Const(_) = e {
            return e;
        }
        let t = self.int_temp();
        pre.push(Stm::Move(t, e));
        Exp::Temp(t)
    }

    fn save_ptr(&mut self, pre: &mut Vec<Stm>, p: PExp, ty: Ty) -> PExp {
        if let PExp::Nil | PExp::Str(_) = p {
            return p;
        }
        let t = self.ptr_temp(ty);
        pre.push(Stm::PMove(t, p));
        PExp::Temp(t)
    }

    /// Evaluate a value that is not used, if evaluating it may fault.
    fn discard(&mut self, pre: &mut Vec<Stm>, val: Val) {
        match val {
            Val::Int(Exp::Const(_) | Exp::Temp(_)) => {}
            Val::Int(e) => {
                let t = self.int_temp();
                pre.push(Stm::Move(t, e));
            }
            Val::Ptr(p @ PExp::Load(_), ty) => {
                let t = self.ptr_temp(ty);
                pre.push(Stm::PMove(t, p));
            }
            Val::Ptr(..) | Val::Nil | Val::Unit | Val::Never => {}
        }
    }

    /// A statement for a branch or a body: its statements, then its value
    /// put in `dst`, or discarded.
    fn block(&mut self, frag: Frag, dst: Option<Dst>) -> Stm {
        let mut pre = frag.pre;
        match (dst, frag.val) {
            (_, Val::Never) => {}
            (Some(d), val) => pre.push(put(d, val)),
            (None, val) => self.discard(&mut pre, val),
        }
        stm(pre)
    }

    // ----- constructs ---------------------------------------------------

    pub fn int(&mut self, c: i64) -> Frag {
        Frag::of(Val::Int(Exp::Const(c)))
    }

    /// String literal `s`: one entry of the table for each distinct one.
    pub fn string(&mut self, s: &[u8]) -> Frag {
        let k = match self.str_ids.get(s) {
            Some(&k) => k,
            None => {
                let k = self.strs.len() as u32;
                self.strs.push(s.to_vec());
                self.str_ids.insert(s.to_vec(), k);
                k
            }
        };
        Frag::of(Val::Ptr(PExp::Str(k), Ty::Str))
    }

    pub fn nil(&mut self) -> Frag {
        Frag::of(Val::Nil)
    }

    pub fn break_(&mut self, level: u32) -> Frag {
        Frag::never(vec![Stm::Break(level)])
    }

    /// `left op right`, on operands of the kind the checker found.
    pub fn op(
        &mut self,
        op: Opcode,
        kind: Operands,
        left: Frag,
        right: Frag,
    ) -> Frag {
        let (mut pre, vals) = match self.operands(vec![left, right]) {
            Ok(x) => x,
            Err(pre) => return Frag::never(pre),
        };
        let [a, b] = <[Val; 2]>::try_from(vals).unwrap();
        let e = match kind {
            Operands::Int => int_op(op, int_exp(a), int_exp(b)),
            Operands::Ptr => {
                let (p, q) = (ptr_exp(a), ptr_exp(b));
                match op {
                    Opcode::Eq => Exp::PtrEq(Box::new(p), Box::new(q)),
                    Opcode::Neq => mk_ptr_ne(p, q),
                    _ => unreachable!("records are only compared for equality"),
                }
            }
            Operands::Str => {
                let lib = match op {
                    Opcode::Eq | Opcode::Neq => Lib::StringEq,
                    _ => Lib::StringCmp,
                };
                let t = self.int_temp();
                let args =
                    args(vec![Arg::Ptr(ptr_exp(a)), Arg::Ptr(ptr_exp(b))]);
                pre.push(Stm::RtCall(Some(Dst::Int(t)), Rt::Lib(lib), args));
                match op {
                    Opcode::Eq => Exp::Temp(t),
                    Opcode::Neq => bin(BinOp::Eq, Exp::Temp(t), Exp::Const(0)),
                    _ => int_op(op, Exp::Temp(t), Exp::Const(0)),
                }
            }
        };
        Frag {
            pre,
            val: Val::Int(e),
        }
    }

    /// A call of the runtime or of a Tiger function, with a result of type
    /// `result`, if any.
    pub fn call(
        &mut self,
        callee: Callee,
        frags: Vec<Frag>,
        result: Option<Ty>,
    ) -> Frag {
        let (mut pre, vals) = match self.operands(frags) {
            Ok(x) => x,
            Err(pre) => return Frag::never(pre),
        };
        let args = args(vals.into_iter().map(arg).collect());
        let dst = result.map(|ty| self.dst(ty));
        pre.push(match callee {
            Callee::Rt(rt) => Stm::RtCall(dst, rt, args),
            Callee::Fun(f) => Stm::Call(dst, f, args),
        });
        let val = match (dst, result) {
            (Some(d), Some(ty)) => dst_val(d, ty),
            _ => Val::Unit,
        };
        Frag { pre, val }
    }

    /// A new record of type `ty` with these field values.
    pub fn record(&mut self, ty: Ty, fields: Vec<Frag>) -> Frag {
        let (mut pre, vals) = match self.operands(fields) {
            Ok(x) => x,
            Err(pre) => return Frag::never(pre),
        };
        let t = self.ptr_temp(ty);
        let args = args(vals.into_iter().map(arg).collect());
        let alloc = Rt::Alloc(Alloc::Record);
        pre.push(Stm::RtCall(Some(Dst::Ptr(t)), alloc, args));
        Frag {
            pre,
            val: Val::Ptr(PExp::Temp(t), ty),
        }
    }

    /// A new array of type `ty`, of `size` copies of `init`, an `element`.
    pub fn array(
        &mut self,
        ty: Ty,
        element: Ty,
        size: Frag,
        init: Frag,
    ) -> Frag {
        let (mut pre, vals) = match self.operands(vec![size, init]) {
            Ok(x) => x,
            Err(pre) => return Frag::never(pre),
        };
        let kind = match element {
            Ty::Int => Alloc::Array,
            _ => Alloc::ArrayPtr,
        };
        let t = self.ptr_temp(ty);
        let args = args(vals.into_iter().map(arg).collect());
        pre.push(Stm::RtCall(Some(Dst::Ptr(t)), Rt::Alloc(kind), args));
        Frag {
            pre,
            val: Val::Ptr(PExp::Temp(t), ty),
        }
    }

    /// `(e1; ...; en)`: the value of the last.
    pub fn seq(&mut self, frags: Vec<Frag>) -> Frag {
        let mut pre = vec![];
        let mut last = Val::Unit;
        for frag in frags {
            self.discard(&mut pre, mem::replace(&mut last, Val::Unit));
            pre.extend(frag.pre);
            match frag.val {
                Val::Never => return Frag::never(pre),
                val => last = val,
            }
        }
        Frag { pre, val: last }
    }

    /// `if test then a else b`, with a result of type `result`, if any.
    /// Without one, the value is `nil` if a branch is `nil` (both are, or
    /// break), and nothing otherwise.
    pub fn if_(
        &mut self,
        test: Frag,
        a: Frag,
        b: Option<Frag>,
        result: Option<Ty>,
    ) -> Frag {
        let mut pre = test.pre;
        let c = match test.val {
            Val::Never => return Frag::never(pre),
            val => int_exp(val),
        };
        let b = b.unwrap_or_else(Frag::unit);
        let never = matches!((&a.val, &b.val), (Val::Never, Val::Never));
        let nil = matches!(a.val, Val::Nil) || matches!(b.val, Val::Nil);
        let dst = result.map(|ty| self.dst(ty));
        let (a, b) = (self.block(a, dst), self.block(b, dst));
        pre.push(Stm::If(c, Box::new(a), Box::new(b)));
        let val = match (dst, result) {
            _ if never => Val::Never,
            (Some(d), Some(ty)) => dst_val(d, ty),
            _ if nil => Val::Nil,
            _ => Val::Unit,
        };
        Frag { pre, val }
    }

    /// `while test do body`.  A `break` in `test` belongs to the enclosing
    /// loop, so the checker lowers `test` one IR loop deeper: with
    /// statements, the test runs inside the `while`'s own IR loop
    /// (`mk_while_pre`); without, it has no `break`.
    pub fn while_(&mut self, test: Frag, body: Frag) -> Frag {
        let body = self.block(body, None);
        let stm = match test.val {
            Val::Never => mk_while_pre(stm(test.pre), Exp::Const(0), body),
            val if test.pre.is_empty() => {
                Stm::While(int_exp(val), Box::new(body))
            }
            val => mk_while_pre(stm(test.pre), int_exp(val), body),
        };
        Frag {
            pre: vec![stm],
            val: Val::Unit,
        }
    }

    /// The counter of a `for` loop.
    pub fn for_var(&mut self) -> Access {
        Access::Int(self.int_temp())
    }

    /// `for i := lo to hi do body`, counting in `i`, from `for_var`.  Its
    /// bounds are outside the loop.
    pub fn for_(&mut self, i: &Access, lo: Frag, hi: Frag, body: Frag) -> Frag {
        let (mut pre, vals) = match self.operands(vec![lo, hi]) {
            Ok(x) => x,
            Err(pre) => return Frag::never(pre),
        };
        let [lo, hi] = <[Val; 2]>::try_from(vals).unwrap();
        let Access::Int(i) = *i else {
            unreachable!("a loop counter is an integer temporary")
        };
        let h = self.int_temp();
        let body = self.block(body, None);
        pre.push(mk_for(i, h, int_exp(lo), int_exp(hi), body));
        Frag {
            pre,
            val: Val::Unit,
        }
    }

    /// `var x := init`, with `x` stored at `access`.
    pub fn var_dec(&mut self, access: &Access, init: Frag) -> Frag {
        let mut pre = init.pre;
        match init.val {
            Val::Never => return Frag::never(pre),
            val => self.store_var(&mut pre, access, val),
        }
        Frag {
            pre,
            val: Val::Unit,
        }
    }

    fn store_var(&mut self, pre: &mut Vec<Stm>, access: &Access, val: Val) {
        match *access {
            Access::Int(t) => pre.push(Stm::Move(t, int_exp(val))),
            Access::Ptr(t, _) => pre.push(Stm::PMove(t, ptr_exp(val))),
            Access::Unit | Access::Never => self.discard(pre, val),
        }
    }

    // ----- variables ----------------------------------------------------

    /// Field `k`, of type `ty`, of the record `base` of type `base_ty`.
    pub fn field_var(
        &mut self,
        base: Frag,
        base_ty: Ty,
        k: u32,
        ty: Ty,
    ) -> Place {
        match base.val {
            Val::Never => Place::Never(base.pre),
            val => Place::Mem {
                pre: base.pre,
                base: ptr_exp(val),
                base_ty,
                sel: Sel::Field(k),
                ty,
            },
        }
    }

    /// Element `index`, of type `ty`, of the array `base` of type
    /// `base_ty`.
    pub fn subscript_var(
        &mut self,
        base: Frag,
        base_ty: Ty,
        index: Frag,
        ty: Ty,
    ) -> Place {
        let (pre, vals) = match self.operands(vec![base, index]) {
            Ok(x) => x,
            Err(pre) => return Place::Never(pre),
        };
        let [base, index] = <[Val; 2]>::try_from(vals).unwrap();
        Place::Mem {
            pre,
            base: ptr_exp(base),
            base_ty,
            sel: Sel::Elem(int_exp(index)),
            ty,
        }
    }

    /// The value of a variable.
    pub fn read(&mut self, place: Place) -> Frag {
        match place {
            Place::Var(Access::Int(t)) => Frag::of(Val::Int(Exp::Temp(t))),
            Place::Var(Access::Ptr(t, ty)) => {
                Frag::of(Val::Ptr(PExp::Temp(t), ty))
            }
            Place::Var(Access::Unit) => Frag::unit(),
            Place::Var(Access::Never) => Frag::never(vec![]),
            Place::Mem {
                pre, base, sel, ty, ..
            } => Frag {
                pre,
                val: load(addr(base, sel), ty),
            },
            Place::Never(pre) => Frag::never(pre),
        }
    }

    /// `place := value`.  The place comes first, as the manual says: with
    /// statements in `value`, a field or element is found, and checked for
    /// `nil` and the bounds, before them (decision 18).  The check is a load
    /// of the place into a temporary that is not used.
    pub fn assign(&mut self, place: Place, value: Frag) -> Frag {
        let pre = match place {
            Place::Never(pre) => return Frag::never(pre),
            Place::Var(access) => {
                let mut pre = value.pre;
                match value.val {
                    Val::Never => return Frag::never(pre),
                    val => self.store_var(&mut pre, &access, val),
                }
                pre
            }
            Place::Mem {
                mut pre,
                base,
                base_ty,
                sel,
                ty,
            } if !value.pre.is_empty() => {
                let base = self.save_ptr(&mut pre, base, base_ty);
                let sel = match sel {
                    Sel::Field(k) => Sel::Field(k),
                    Sel::Elem(i) => Sel::Elem(self.save_int(&mut pre, i)),
                };
                let check = load(addr(copy_ptr(&base), copy_sel(&sel)), ty);
                self.discard(&mut pre, check);
                pre.extend(value.pre);
                match value.val {
                    Val::Never => return Frag::never(pre),
                    val => pre.push(Stm::Store(addr(base, sel), arg(val))),
                }
                pre
            }
            Place::Mem {
                mut pre, base, sel, ..
            } => {
                match value.val {
                    Val::Never => return Frag::never(pre),
                    val => pre.push(Stm::Store(addr(base, sel), arg(val))),
                }
                pre
            }
        };
        Frag {
            pre,
            val: Val::Unit,
        }
    }
}

/// A placeholder for an expression moved out of a value.
const NOTHING: Exp = Exp::Const(0);

/// The statements in order.
fn stm(stms: Vec<Stm>) -> Stm {
    stms.into_iter()
        .rev()
        .reduce(|rest, s| Stm::Seq(Box::new(s), Box::new(rest)))
        .unwrap_or(Stm::Nop)
}

fn args(args: Vec<Arg>) -> Args {
    args.into_iter()
        .rev()
        .fold(Args::Nil, |rest, a| Args::Cons(a, Box::new(rest)))
}

fn bin(op: BinOp, a: Exp, b: Exp) -> Exp {
    Exp::BinOp(op, Box::new(a), Box::new(b))
}

fn int_op(op: Opcode, a: Exp, b: Exp) -> Exp {
    match op {
        Opcode::Add => bin(BinOp::Add, a, b),
        Opcode::Sub => bin(BinOp::Sub, a, b),
        Opcode::Mul => bin(BinOp::Mul, a, b),
        Opcode::Div => bin(BinOp::Div, a, b),
        Opcode::Eq => bin(BinOp::Eq, a, b),
        Opcode::Neq => bin(BinOp::Ne, a, b),
        Opcode::Lt => bin(BinOp::Lt, a, b),
        Opcode::Le => bin(BinOp::Le, a, b),
        Opcode::Gt => mk_gt(a, b),
        Opcode::Ge => mk_ge(a, b),
    }
}

/// The integer of a well-typed value.
fn int_exp(val: Val) -> Exp {
    match val {
        Val::Int(e) => e,
        _ => unreachable!("not an integer: {val:?}"),
    }
}

/// The pointer of a well-typed value.
fn ptr_exp(val: Val) -> PExp {
    match val {
        Val::Ptr(p, _) => p,
        Val::Nil => PExp::Nil,
        _ => unreachable!("not a pointer: {val:?}"),
    }
}

fn arg(val: Val) -> Arg {
    match val {
        Val::Int(e) => Arg::Int(e),
        val => Arg::Ptr(ptr_exp(val)),
    }
}

/// The value in temporary `d`, of type `ty`.
fn dst_val(d: Dst, ty: Ty) -> Val {
    match d {
        Dst::Int(t) => Val::Int(Exp::Temp(t)),
        Dst::Ptr(t) => Val::Ptr(PExp::Temp(t), ty),
    }
}

/// Put `val` in temporary `d`.
fn put(d: Dst, val: Val) -> Stm {
    match d {
        Dst::Int(t) => Stm::Move(t, int_exp(val)),
        Dst::Ptr(t) => Stm::PMove(t, ptr_exp(val)),
    }
}

fn addr(base: PExp, sel: Sel) -> Addr {
    match sel {
        Sel::Field(k) => Addr::Field(base, k),
        Sel::Elem(i) => Addr::Elem(base, i),
    }
}

/// The value at `a`, of type `ty`.
fn load(a: Addr, ty: Ty) -> Val {
    match ty {
        Ty::Int => Val::Int(Exp::Load(Box::new(a))),
        _ => Val::Ptr(PExp::Load(Box::new(a)), ty),
    }
}

/// A copy of a saved pointer: a temporary or a constant.
fn copy_ptr(p: &PExp) -> PExp {
    match *p {
        PExp::Nil => PExp::Nil,
        PExp::Temp(t) => PExp::Temp(t),
        PExp::Str(k) => PExp::Str(k),
        PExp::Load(_) => unreachable!("a saved pointer"),
    }
}

fn copy_sel(sel: &Sel) -> Sel {
    match sel {
        Sel::Field(k) => Sel::Field(*k),
        Sel::Elem(Exp::Const(c)) => Sel::Elem(Exp::Const(*c)),
        Sel::Elem(Exp::Temp(t)) => Sel::Elem(Exp::Temp(*t)),
        Sel::Elem(_) => unreachable!("a saved index"),
    }
}
