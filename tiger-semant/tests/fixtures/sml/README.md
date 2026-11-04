# SML reference fixtures

The expected diagnostics come from `ml-tiger-compiler`'s `type-checker` branch
at commit `82ad3fcd1f3acaba85c2b188e8211812a91c4e82`:

- `programs/*.tig`: written for this repository. Each one checks one rule of
  the type checker, or is a larger program that checks. The `.errors` files
  are the output of that SML type checker, collected as its `test.sml` does.
- `semant/*`: copied without change from `3-type-checker/tests/*` (30
  programs and their diagnostics).

The fixture runner compares all warnings followed by the first error, including
their messages and one-based line/byte columns. Missing `.errors` means no
diagnostics are expected. Each test runs without the sibling repository or an
SML installation.

`programs/nil_after_type_name.tig` is malformed syntax. It must fail parsing,
but its diagnostic text is not compared: ML-Yacc repairs the input whereas the
Rust parser returns its first error. The other 74 programs exercise semantic
checking.

Intentional diagnostic differences are recorded separately under
`../rust/<suite>/`, leaving the SML output intact. Currently
`programs/type_alias_cycle.errors` reports the cycle through `x` at line 4:
Rust uses the current group's size as a traversal bound, while SML's Floyd walk
selects `z` at line 6. Both names belong to the same illegal alias cycle.

To make the `.errors` of a new program, extract that commit (for example with
`git archive`), load `3-type-checker/sources.cm` in SML/NJ from the root of the
extracted tree, and collect the diagnostics of each program as
`SemantTest.check` does.
