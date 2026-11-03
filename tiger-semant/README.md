# tiger-semant

Semantic analysis library for the Tiger compiler workspace. It depends on
`tiger-ast` for the AST and shares the workspace's build and test commands.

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
  function boundary.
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
initializers must supply fields in declaration order, as specified by the manual.
Their paired checks precede the final field-count check, preserving the SML
[`ListPair.allEq`](https://smlfamily.github.io/Basis/list-pair.html) evaluation
order.

The test suite includes 81 pinned SML programs (80 semantic cases and one syntax
error), focused semantic and escape tests, and the workspace's existing Tiger
programs. See [the fixture notes](tests/fixtures/sml/README.md) for provenance
and the parser and cycle diagnostic differences. Tests do not require the
sibling project or an SML runtime.

Frame allocation, optimization, and LLVM IR generation remain later milestones.
The checker does not mutate the AST or produce a placeholder IR expression;
`find_escapes` changes only the escape flags.

## Development

Run these commands from the workspace root:

```sh
cargo check -p tiger-semant
cargo test --workspace
cargo doc -p tiger-semant --no-deps
```
