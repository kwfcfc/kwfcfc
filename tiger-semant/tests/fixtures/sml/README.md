# SML reference fixtures

These files are copied without modification from `ml-tiger-compiler`'s
`type-checker` branch at commit
`82ad3fcd1f3acaba85c2b188e8211812a91c4e82`:

- `shared/*.tig`: `testcases/*.tig` (51 programs).
- `shared/*.errors`: `3-type-checker/tests/testcases/*.errors`.
- `semant/*`: `3-type-checker/tests/*` (30 programs and their diagnostics).

The fixture runner compares all warnings followed by the first error, including
their messages and one-based line/byte columns. Missing `.errors` means no
diagnostics are expected. Each test runs without the sibling repository or an
SML installation.

`shared/test49.tig` is malformed syntax. It must fail parsing, but its diagnostic
text is not compared: ML-Yacc repairs the input whereas the Rust parser returns
its first error. The other 80 programs exercise semantic checking.

Intentional diagnostic differences are recorded separately under
`../rust/<suite>/`, leaving these original fixtures intact. Currently
`shared/test16.errors` reports the cycle through `c` at line 6: Rust uses the
current group's size as a traversal bound, while SML's Floyd walk selects `a`
at line 4. Both names belong to the same illegal alias cycle.
