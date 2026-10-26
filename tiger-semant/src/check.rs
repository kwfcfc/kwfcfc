use std::collections::HashSet;

use tiger_ast::ast::{
    Declaration, Expr, Field, FuncDec, Opcode, Pos, Symbol, Ty, TypeDec, Var,
    VarDec,
};

use crate::diagnostic::{Diagnostic, DiagnosticKind as Kind, DuplicateKind};
use crate::env::{ScopedEnv, ValueEntry, base_types, base_values};
use crate::types::{Type, TypeId, TypeStore};

type Result<T> = std::result::Result<T, Diagnostic>;

/// The result and all diagnostic type IDs belong to `types`, even on failure.
/// Warnings precede the first error; checking stops at that error.
#[derive(Debug)]
pub struct CheckReport {
    pub types: TypeStore,
    pub result: Result<TypeId>,
    pub warnings: Vec<Diagnostic>,
}

impl CheckReport {
    pub fn diagnostics(&self) -> impl Iterator<Item = &Diagnostic> {
        self.warnings.iter().chain(self.result.as_ref().err())
    }
}

/// Check an already parsed program. No parsing, IR translation, output, or
/// mutation of the AST is performed by this entry point.
pub fn check(program: &Expr) -> CheckReport {
    let mut checker = Checker {
        types: TypeStore::new(),
        tenv: base_types(),
        venv: base_values(),
        in_loop: false,
        warnings: vec![],
    };
    let result = checker.expr(program);
    CheckReport {
        types: checker.types,
        result,
        warnings: checker.warnings,
    }
}

struct Checker {
    types: TypeStore,
    tenv: ScopedEnv<TypeId>,
    venv: ScopedEnv<ValueEntry>,
    /// Whether `break` exits a loop of the function being checked.
    in_loop: bool,
    warnings: Vec<Diagnostic>,
}

impl Checker {
    /// Restore scopes on both success and an early Result return.
    fn with_scope<T>(
        &mut self,
        action: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        self.tenv.begin_scope();
        self.venv.begin_scope();
        let result = action(self);
        self.venv.end_scope();
        self.tenv.end_scope();
        result
    }

    /// Check a loop body or a function body, like SML's
    /// `transExp (venv, tenv, in_loop) body`.
    fn body(&mut self, body: &Expr, in_loop: bool) -> Result<TypeId> {
        let outer = std::mem::replace(&mut self.in_loop, in_loop);
        let result = self.expr(body);
        self.in_loop = outer;
        result
    }

    fn expect(&self, actual: TypeId, expected: TypeId, pos: Pos) -> Result<()> {
        ensure(self.types.is_assignable(actual, expected), || {
            Kind::TypeMismatch { expected, actual }.at(pos)
        })
    }

    /// SML's `checkType (trexp expr, expected, pos)`.
    fn check_expr(&mut self, expr: &Expr, ty: TypeId, pos: Pos) -> Result<()> {
        let actual = self.expr(expr)?;
        self.expect(actual, ty, pos)
    }

    // Each lookup takes the diagnostic for its context, as a variant
    // constructor such as `Kind::UndefinedRecord`.

    fn lookup_type(
        &self,
        name: &str,
        pos: Pos,
        undefined: fn(Symbol) -> Kind,
    ) -> Result<TypeId> {
        let ty = self.tenv.get(name).copied();
        ty.ok_or_else(|| undefined(name.into()).at(pos))
    }

    fn lookup_value(
        &self,
        name: &str,
        pos: Pos,
        undefined: fn(Symbol) -> Kind,
    ) -> Result<&ValueEntry> {
        let value = self.venv.get(name);
        value.ok_or_else(|| undefined(name.into()).at(pos))
    }

    fn record_fields(
        &self,
        ty: TypeId,
        pos: Pos,
        not_record: fn(TypeId) -> Kind,
    ) -> Result<&[(Symbol, TypeId)]> {
        match self.types.get(self.types.actual(ty)) {
            Type::Record(fields) => Ok(fields),
            _ => Err(not_record(ty).at(pos)),
        }
    }

    fn array_element(
        &self,
        ty: TypeId,
        pos: Pos,
        not_array: fn(TypeId) -> Kind,
    ) -> Result<TypeId> {
        match self.types.get(self.types.actual(ty)) {
            Type::Array(element) => Ok(*element),
            _ => Err(not_array(ty).at(pos)),
        }
    }

    /// The declared types of record fields or function parameters, in order.
    fn field_types(&self, fields: &[Field]) -> Result<Vec<TypeId>> {
        fields
            .iter()
            .map(|f| self.lookup_type(&f.type_id, f.pos, Kind::UndefinedType))
            .collect()
    }

    fn bind_var(&mut self, name: &str, ty: TypeId, assignable: bool) {
        let entry = ValueEntry::Variable { ty, assignable };
        self.venv.insert(name.into(), entry);
    }

    fn expr(&mut self, expr: &Expr) -> Result<TypeId> {
        match expr {
            Expr::Nil => Ok(TypeId::NIL),
            Expr::Int(_) => Ok(TypeId::INT),
            Expr::Str(..) => Ok(TypeId::STRING),
            Expr::Var(var) => self.var(var),
            Expr::Op {
                left,
                oper,
                right,
                pos,
            } => {
                let left = self.expr(left)?;
                let right = self.expr(right)?;
                let joined = self.types.actual(self.types.join(left, right));
                ensure(operator_allows(*oper, self.types.get(joined)), || {
                    Kind::InvalidOperands {
                        operator: *oper,
                        left,
                        right,
                    }
                    .at(*pos)
                })?;
                Ok(TypeId::INT)
            }
            Expr::Call {
                function,
                args,
                pos,
            } => {
                let entry =
                    self.lookup_value(function, *pos, Kind::UndefinedFunction)?;
                let ValueEntry::Function { params, result } = entry.clone()
                else {
                    return Err(Kind::NotFunction(function.clone()).at(*pos));
                };
                // Like SML's List.map, check every argument before comparing
                // arity and types. An argument error takes precedence.
                let actual = args
                    .iter()
                    .map(|arg| self.expr(arg))
                    .collect::<Result<Vec<_>>>()?;
                let accepted = actual.len() == params.len()
                    && actual
                        .iter()
                        .zip(&params)
                        .all(|(&a, &e)| self.types.is_assignable(a, e));
                ensure(accepted, || {
                    Kind::ArgumentsMismatch {
                        function: function.clone(),
                        expected: params,
                        actual,
                    }
                    .at(*pos)
                })?;
                Ok(result)
            }
            Expr::Record {
                type_id,
                fields,
                pos,
            } => {
                let ty =
                    self.lookup_type(type_id, *pos, Kind::UndefinedRecord)?;
                let expected =
                    self.record_fields(ty, *pos, Kind::NotRecordType)?.to_vec();
                // ListPair.allEq checks each paired field before discovering
                // unequal lengths; unpaired initializer expressions are not
                // checked. This also determines the first diagnostic.
                for (field, (name, field_ty)) in fields.iter().zip(&expected) {
                    ensure(field.id == *name, || {
                        Kind::UnexpectedField {
                            expected: name.clone(),
                            actual: field.id.clone(),
                        }
                        .at(field.pos)
                    })?;
                    self.check_expr(&field.value, *field_ty, field.pos)?;
                }
                ensure(fields.len() == expected.len(), || {
                    Kind::RecordFieldCount {
                        expected: expected.len(),
                        actual: fields.len(),
                    }
                    .at(*pos)
                })?;
                Ok(ty)
            }
            Expr::Seq(items) => {
                let Some(((last, _), init)) = items.split_last() else {
                    return Ok(TypeId::UNIT);
                };
                for (expr, pos) in init {
                    let ty = self.expr(expr)?;
                    if !self.types.is_assignable(ty, TypeId::UNIT) {
                        self.warnings.push(Kind::DroppedValue(ty).at(*pos));
                    }
                }
                self.expr(last)
            }
            Expr::Assign { var, value, pos } => {
                self.check_assignable(var)?;
                let expected = self.var(var)?;
                self.check_expr(value, expected, *pos)?;
                Ok(TypeId::UNIT)
            }
            Expr::If {
                test,
                then_clause,
                else_clause,
                pos,
            } => {
                self.check_expr(test, TypeId::INT, *pos)?;
                let then_type = self.expr(then_clause)?;
                let else_type = match else_clause {
                    Some(expr) => self.expr(expr)?,
                    None => TypeId::UNIT,
                };
                let joined = self.types.join(then_type, else_type);
                ensure(self.types.actual(joined) != TypeId::ERROR, || {
                    Kind::BranchTypeMismatch {
                        then_type,
                        else_type,
                    }
                    .at(*pos)
                })?;
                Ok(joined)
            }
            Expr::While { test, body, pos } => {
                self.check_expr(test, TypeId::INT, *pos)?;
                let body_ty = self.body(body, true)?;
                self.expect(body_ty, TypeId::UNIT, *pos)?;
                Ok(TypeId::UNIT)
            }
            Expr::For {
                iter_id,
                iter_init,
                iter_end,
                body,
                pos,
                ..
            } => {
                // The loop variable and this loop's break target are only
                // in scope in the body, not in either bound.
                self.check_expr(iter_init, TypeId::INT, *pos)?;
                self.check_expr(iter_end, TypeId::INT, *pos)?;
                self.with_scope(|this| {
                    this.bind_var(iter_id, TypeId::INT, false);
                    let body_ty = this.body(body, true)?;
                    this.expect(body_ty, TypeId::UNIT, *pos)
                })?;
                Ok(TypeId::UNIT)
            }
            Expr::Break(pos) => {
                ensure(self.in_loop, || Kind::BreakOutsideLoop.at(*pos))?;
                Ok(TypeId::BREAK)
            }
            Expr::Let { decs, body, .. } => self.with_scope(|this| {
                decs.iter().try_for_each(|dec| this.declaration(dec))?;
                this.expr(body)
            }),
            Expr::Array {
                type_id,
                size,
                init,
                pos,
            } => {
                let ty =
                    self.lookup_type(type_id, *pos, Kind::UndefinedArray)?;
                let element =
                    self.array_element(ty, *pos, Kind::NotArrayType)?;
                // The reference checks both expressions before comparing
                // their types, preserving diagnostics from init.
                let size_ty = self.expr(size)?;
                let init_ty = self.expr(init)?;
                self.expect(size_ty, TypeId::INT, *pos)?;
                self.expect(init_ty, element, *pos)?;
                Ok(ty)
            }
        }
    }

    fn var(&mut self, var: &Var) -> Result<TypeId> {
        match var {
            Var::Simple(name, pos) => {
                match self.lookup_value(name, *pos, Kind::UndefinedVariable)? {
                    ValueEntry::Variable { ty, .. } => Ok(*ty),
                    ValueEntry::Function { .. } => {
                        Err(Kind::NotVariable(name.clone()).at(*pos))
                    }
                }
            }
            Var::Field(base, name, pos) => {
                let ty = self.var(base)?;
                self.record_fields(ty, *pos, Kind::ExpectedRecord)?
                    .iter()
                    .find(|(field, _)| field == name)
                    .map(|&(_, ty)| ty)
                    .ok_or_else(|| Kind::MissingField(name.clone()).at(*pos))
            }
            Var::Subscript(base, index, pos) => {
                let ty = self.var(base)?;
                let element =
                    self.array_element(ty, *pos, Kind::ExpectedArray)?;
                self.check_expr(index, TypeId::INT, *pos)?;
                Ok(element)
            }
        }
    }

    /// A for loop variable is always a simple variable, so only that case
    /// needs the check.
    fn check_assignable(&self, var: &Var) -> Result<()> {
        if let Var::Simple(name, pos) = var
            && let Some(ValueEntry::Variable { assignable, .. }) =
                self.venv.get(name)
            && !assignable
        {
            return Err(Kind::CannotAssignLoopVariable(name.clone()).at(*pos));
        }
        Ok(())
    }

    fn declaration(&mut self, dec: &Declaration) -> Result<()> {
        match dec {
            Declaration::Var(var) => self.var_dec(var),
            Declaration::Type(decs) => self.type_group(decs),
            Declaration::Function(decs) => self.function_group(decs),
        }
    }

    fn var_dec(&mut self, var: &VarDec) -> Result<()> {
        // The initializer sees the previous binding of this name.
        let init = self.expr(&var.init)?;
        let ty = match (&var.type_id, init) {
            (Some((name, pos)), _) => {
                self.lookup_type(name, *pos, Kind::UndefinedVariableType)?
            }
            (None, TypeId::NIL) => return Err(Kind::AmbiguousNil.at(var.pos)),
            (None, TypeId::UNIT) => {
                let warning = Kind::UnitVariable(var.name.clone()).at(var.pos);
                self.warnings.push(warning);
                TypeId::UNIT
            }
            (None, ty) => ty,
        };
        self.expect(init, ty, var.pos)?;
        self.bind_var(&var.name, ty, true);
        Ok(())
    }

    fn ast_type(&mut self, ty: &Ty) -> Result<TypeId> {
        match ty {
            Ty::Name(name, pos) => {
                self.lookup_type(name, *pos, Kind::UndefinedType)
            }
            Ty::Array(name, pos) => {
                let element =
                    self.lookup_type(name, *pos, Kind::UndefinedType)?;
                Ok(self.types.insert(Type::Array(element)))
            }
            Ty::Record(fields) => {
                check_fields(fields, DuplicateKind::Field)?;
                let names = fields.iter().map(|field| field.name.clone());
                let fields = names.zip(self.field_types(fields)?).collect();
                Ok(self.types.insert(Type::Record(fields)))
            }
        }
    }

    fn type_group(&mut self, decs: &[TypeDec]) -> Result<()> {
        check_duplicates(
            DuplicateKind::Type,
            decs.iter().map(|dec| (dec.id.as_str(), dec.pos)),
        )?;
        let headers =
            self.types.new_names(decs.iter().map(|dec| dec.id.clone()));
        for (dec, &header) in decs.iter().zip(&headers) {
            self.tenv.insert(dec.id.clone(), header);
        }
        for (dec, &header) in decs.iter().zip(&headers) {
            let target = self.ast_type(&dec.value)?;
            self.types.define_name(header, target);
        }
        let cycle = headers.iter().find_map(|&id| self.types.alias_cycle(id));
        if let Some(member) = cycle {
            self.types.define_name(member, TypeId::ERROR);
            let index = headers.iter().position(|&id| id == member).unwrap();
            let dec = &decs[index];
            return Err(Kind::IllegalTypeCycle(dec.id.clone()).at(dec.pos));
        }
        Ok(())
    }

    fn signature(&self, dec: &FuncDec) -> Result<(Vec<TypeId>, TypeId)> {
        let params = self.field_types(&dec.params)?;
        let result = match &dec.return_type {
            Some((name, pos)) => {
                self.lookup_type(name, *pos, Kind::UndefinedType)?
            }
            None => TypeId::UNIT,
        };
        Ok((params, result))
    }

    fn function_group(&mut self, decs: &[FuncDec]) -> Result<()> {
        check_duplicates(
            DuplicateKind::Function,
            decs.iter().map(|dec| (dec.name.as_str(), dec.pos)),
        )?;
        for dec in decs {
            check_fields(&dec.params, DuplicateKind::Parameter)?;
        }
        let signatures = decs
            .iter()
            .map(|dec| self.signature(dec))
            .collect::<Result<Vec<_>>>()?;
        for (dec, (params, result)) in decs.iter().zip(signatures.clone()) {
            let entry = ValueEntry::Function { params, result };
            self.venv.insert(dec.name.clone(), entry);
        }
        for (dec, (params, result)) in decs.iter().zip(&signatures) {
            self.with_scope(|this| {
                for (param, &ty) in dec.params.iter().zip(params) {
                    this.bind_var(&param.name, ty, true);
                }
                // A nested function cannot break out of its caller's loop.
                let actual = this.body(&dec.body, false)?;
                ensure(this.types.is_assignable(actual, *result), || {
                    let kind = match dec.return_type {
                        None => Kind::ProcedureBodyMismatch(actual),
                        Some(_) => Kind::FunctionBodyMismatch {
                            expected: *result,
                            actual,
                        },
                    };
                    kind.at(dec.pos)
                })
            })?;
        }
        Ok(())
    }
}

/// SML's `if ok then () else ErrorMsg.error ...`, stopping at the error.
fn ensure(ok: bool, error: impl FnOnce() -> Diagnostic) -> Result<()> {
    if ok { Ok(()) } else { Err(error()) }
}

/// SML's `checkOp`: every operator applies to integers, comparisons also to
/// strings, and only equality to records and arrays.
fn operator_allows(oper: Opcode, ty: &Type) -> bool {
    use Opcode::*;
    match ty {
        Type::Int => true,
        Type::String => matches!(oper, Eq | Neq | Lt | Le | Gt | Ge),
        Type::Record(_) | Type::Array(_) => matches!(oper, Eq | Neq),
        _ => false,
    }
}

fn check_duplicates<'a>(
    kind: DuplicateKind,
    names: impl IntoIterator<Item = (&'a str, Pos)>,
) -> Result<()> {
    let mut seen = HashSet::new();
    names.into_iter().try_for_each(|(name, pos)| {
        ensure(seen.insert(name), || {
            Kind::Duplicate {
                kind,
                name: name.into(),
            }
            .at(pos)
        })
    })
}

fn check_fields(fields: &[Field], kind: DuplicateKind) -> Result<()> {
    check_duplicates(
        kind,
        fields.iter().map(|field| (field.name.as_str(), field.pos)),
    )
}
