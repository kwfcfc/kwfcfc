# tiger-semant

Semantic analysis library for the Tiger compiler workspace. It depends on
`tiger-ast` for the AST and shares the workspace's build and test commands.

The crate currently provides the library scaffold; semantic checking is not
implemented yet.

## Implementation order

Add each module with its implementation:

1. `types.rs`: type storage, type identity, aliases, and type compatibility.
2. `env.rs`: scoped type/value environments and built-in functions.
3. `diagnostic.rs` and `check.rs`: structured diagnostics and checking of
   expressions, lvalues, and declaration groups.
4. Tests ported from the SML type checker's fixtures, including warnings and
   the first error in reporting order.

The first milestone is type checking. Escape analysis, IR, frame allocation,
translation, and canonicalization are later milestones. Introduce a translation
result when IR translation is implemented.

## Development

Run these commands from the workspace root:

```sh
cargo check -p tiger-semant
cargo test --workspace
cargo doc -p tiger-semant --no-deps
```
