# tiger-semant

Semantic analysis library for the Tiger compiler workspace. It depends on
`tiger-ast` for the AST and on `tiger-opt` for the IR it lowers to, and shares
the workspace's build and test commands.

The `check(&Expr)` entry point checks a parsed program and returns a
`CheckReport` containing:

- `result`: the program's `TypeId`, or its first semantic `Diagnostic`.
- `warnings`: warnings encountered before completion or that first error.
- `types`: the owning `TypeStore` for the result and diagnostic type IDs.

`report.diagnostics()` iterates over warnings followed by the error, if any.
`diagnostic.render(source)` produces a line/byte-column message. Diagnostic
kinds also retain names, expected/actual types, operators, and other context for
richer presentation.

`find_escapes(&mut Expr)` sets the `escape` flag of every variable, parameter,
and loop variable. A variable escapes only when a function nested deeper than
its declaration uses it. A use in an inner `let` or loop of the same function
does not count. Like Appel's `FindEscape`, it runs on the parsed program and
does not need the type checker.

`lower(&mut Expr)` finds the escapes, checks the program, and lowers it in the
same pass to the IR of `tiger-opt`: a `Lowered` holding the `Prog` and its
shape certificate `Cert`, when the check succeeds, beside the `CheckReport`.
What each construct becomes is the table in `tiger-opt/src/tiger.rs`. The
output is meant for `tiger-opt`'s verified checkers, `check_prog` and
`check_shapes`; lowering itself is not verified. Nested functions become
functions of the program, and escaping variables live in heap frame records
reached through static links, so the IR needs nothing for either.

## Implementation

- `types.rs`: type identities, alias resolution, compatibility, and joins.
  Record and array types have nominal identity. Recursive definitions use
  indices into one store rather than shared mutable references. The store
  allocates each type group's headers, so it finds pure alias cycles by
  following at most n alias links for a group of n headers; paths into
  earlier, checked groups stop. The reported cycle member can differ from
  SML's Floyd walk.
- `env.rs`: separate scoped type and variable/function namespaces, including
  the ten standard library functions. Each is the imperative symbol table of
  Appel's section 5.1: a hash table whose buckets list bindings newest first,
  and a stack of insertions that `end_scope` pops back to the scope's mark.
- `check.rs`: expressions, lvalues, and declaration groups. Types and functions
  are registered in two passes to support mutual recursion, and pure alias
  cycles are rejected. Loop variables are read-only and break cannot cross a
  function boundary. Like SML's `transExp`, each expression yields its type
  and its IR, built by `translate.rs` once its checks pass, so the checks and
  their order are unchanged.
- `translate.rs`: the IR of each construct (Appel's Translate). IR expressions
  are pure, so an expression becomes statements followed by a pure value.
  When a later operand has statements, earlier values are saved in
  temporaries first, keeping Tiger's left-to-right order and its first fault;
  an unused value that may fault is still evaluated. An assignment finds and
  checks its place before the statements of its value. Temporaries are
  numbered per function, integers and pointers apart, and a pointer
  temporary's type goes into the certificate with one shape per record or
  array type. As in Appel, every function takes a static link as parameter 0:
  the frame record of the function it is declared in. A function makes its
  own record on entry if anything uses it: the static link in field 0 (main
  has none), then its escaping parameters and variables, the variables
  holding placeholders (`0`, `nil`, or a pointer never assigned) until they
  are declared. Outer variables, and the static link a call passes, are
  reached by loading field 0 along the chain.
- `escape.rs`: escape analysis (Appel, section 6.2). It walks one scoped
  environment of variables tagged with their function depth. Each flag stays
  on a stack while its scope is open and is written back to the AST when the
  scope closes, since the declaring node is still borrowed while its uses are
  visited.
- `diagnostic.rs`: structured errors and warnings with source presentation.

The semantics follow the Tiger Language Reference Manual, A.2–A.4, and the SML
`3-type-checker` implementation at commit
`82ad3fcd1f3acaba85c2b188e8211812a91c4e82`. The reference's BREAK bottom type,
ERROR top type, warning policy, and first-error order are preserved. Record
initializers must supply fields in declaration order, as specified by the
manual. Their paired checks precede the final field-count check, preserving the
SML [`ListPair.allEq`](https://smlfamily.github.io/Basis/list-pair.html)
evaluation order.

The test suite includes 75 programs whose expected diagnostics come from the
pinned SML type checker (74 semantic cases and one syntax error), focused
semantic and escape tests, and the workspace's existing Tiger programs. See
[the fixture notes](tests/fixtures/sml/README.md) for provenance and the parser
and cycle diagnostic differences. Tests do not require the sibling project or
an SML runtime.

The lowering tests (`tests/lower.rs`) pass every lowered program through both
checkers and run it on the interpreter of the IR in the test-only crate
`tiger-testkit`, comparing the output and how the program ends: faults,
`exit`, and the order of effects. Every SML fixture that checks passes both
checkers, and `tests/testcases.rs` runs each case of `testcases/cases.json`
and compares its output.

`check` does not mutate the AST, and the IR it builds is dropped;
`find_escapes` changes only the escape flags.

## Development

Run these commands from the workspace root:

```sh
cargo check -p tiger-semant
cargo test --workspace
cargo doc -p tiger-semant --no-deps
```
