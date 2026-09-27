# Tiger Compiled Program Correctness Tests

This directory contains **12 standalone Tiger programs and 19 input/output cases** for verifying the runtime behavior of compiled programs once the compiler is complete. The cases cover algorithm results, data structure operations, control flow, and input/output.

For now, this directory stores only test programs, fixtures, and documentation. It contains no test runner of its own; the only Rust integration test that reads it, `tiger-ast/tests/programs.rs`, checks that every `.tig` file here parses. Future integration tests can compile these `.tig` files, execute the generated programs, and compare their exit codes and standard output. All source programs are intended to be valid; none deliberately contains syntax or type errors.

The programs follow the language and standard library rules in sections A.1–A.4 of `../../appendix-tiger-language-reference-manual.pdf`. They also draw on the array, recursive record, function, and `nil` examples in `../../ml-tiger-compiler/testcases/`, including `merge.tig` and `queens.tig`. The integer output helpers use the manual's approach of printing one digit at a time.

## Directory Layout

```text
testcases/
  algorithms/       Algorithm and data structure examples requiring no input
  interactive/      Utility programs that read standard input
  fixtures/         .in input samples and exact .out expected output
  cases.json        Mappings between programs, inputs, and expected outputs
  README.md
```

Each `.tig` file is a complete `let ... in ... end` program with no dependencies on custom runtime libraries, other source files, or `include` directives. Files that print integers each define their own `printint`, since standard Tiger has no built-in function of that name.

## Algorithms and Data Structures

| File | Implementation | Cases Covered |
| --- | --- | --- |
| [quicksort.tig](algorithms/quicksort.tig) | In-place quicksort with Lomuto partitioning | Negative values, duplicates, empty ranges, singleton ranges |
| [heap_sort.tig](algorithms/heap_sort.tig) | Max heap, sift-down, bottom-up heap construction, heapsort | Maximum lookup, duplicates, negative values |
| [stack.tig](algorithms/stack.tig) | Linked stack using recursive records | Push, peek, pop, empty checks, reuse after draining |
| [queue.tig](algorithms/queue.tig) | Fixed-capacity circular queue using an array | Rejected insertion into a full queue, FIFO order, head and tail wraparound |
| [graph_traversal.tig](algorithms/graph_traversal.tig) | Undirected adjacency-list graph with DFS and BFS | Cycles, isolated vertices, shortest distances measured in edges |
| [priority_queue.tig](algorithms/priority_queue.tig) | Task priority queue using a min heap | FIFO order for equal priorities, reuse after draining |
| [greedy_activity.tig](algorithms/greedy_activity.tig) | Greedy activity selection after sorting by finish time | Unsorted input, conflicting activities, compatible adjacent activities |
| [dp_knapsack.tig](algorithms/dp_knapsack.tig) | 0/1 knapsack with a one-dimensional DP array | Descending capacity updates, zero capacity, each item used at most once |
| [dp_lcs.tig](algorithms/dp_lcs.tig) | Longest common subsequence with reconstruction | Separately allocated matrix rows, empty prefixes, deterministic tie-breaking |

The algorithm programs use fixed data in their source files, terminate normally, and produce output matching the `.out` file with the same base name. Selected results include:

```text
quicksort:        -7 -3 0 1 2 4 5 5 8 9
knapsack optimum: 12
LCS:              BCBA, length 4
```

The graph has vertices `0..6`; vertex 6 is unreachable and has distance `-1`. Adjacency-list insertion order determines DFS and BFS traversal order. Activity selection uses half-open intervals `[start, finish)` and maximizes the number of activities, rather than a weighted reward. Quicksort takes O(n log n) time on average and O(n²) in the worst case. The greedy example uses O(n²) insertion sort followed by O(n) selection. Other complexity notes appear in the source file comments.

Removing an item from an empty stack or queue, or removing from an empty priority queue or inserting into a full one, prints a diagnostic and calls `exit(1)`. The supplied cases do not trigger these failure paths. Inserting into a full circular queue instead returns `0` and leaves the queue unchanged.

## Interactive Programs

| File | Purpose and Input | Output and Error Handling |
| --- | --- | --- |
| [integer_stats.tig](interactive/integer_stats.tig) | Read whitespace-separated signed integers; finish with `q` or EOF | Count, sum, minimum, maximum, integer mean; skip invalid integers |
| [calculator.tig](interactive/calculator.tig) | Repeatedly read `integer operator integer`, such as `12 + 30`; quit when the first token is `q` or EOF | Support `+ - * /`; handle invalid integers, unsupported operators, division by zero, and incomplete input |
| [todo_list.tig](interactive/todo_list.tig) | Read one command per line: `add TEXT`, `list`, `done ID`, or `quit` | Add tasks, display the list, mark tasks complete; handle unknown commands and missing IDs |

All three programs call `flush()` before reading input and support both terminal interaction and redirected input. They use standard input and output only. The task list is stored in memory and does not persist after the program exits.

The calculator reads tokens, so whitespace must separate all three parts of a request. It does not parse parentheses or chained expressions; `1+2` is not supported input. A request may span multiple lines, but evaluation requires all three tokens. Integer division truncates toward zero, for example `-20 / 3 = -6`.

The statistics program and calculator accept integers in `[-10000, 10000]`, with an optional leading `+` or `-`. The statistics program accepts at most 1000 values to keep the sum from overflowing. The product of two calculator inputs also fits in a signed 32-bit integer. Invalid or out-of-range integer tokens produce an error message. Task IDs range from `1..10000`, with a new ID assigned on each addition.

For example, the task list accepts this input:

```text
add read Tiger manual
add implement parser
done 1
list
quit
```

Additional fixtures cover empty input, EOF without a trailing newline, invalid input, integer boundaries, and CRLF line endings. `.out` files contain **only program stdout, not the terminal's echo of keyboard input**, so consecutive prompts may appear on the same line. Spaces, prompts, and trailing newlines are all part of the expected output. `todo_list_crlf.in` deliberately preserves CRLF line endings, and empty input files are intentional.

## Data Conventions for Future Integration Tests

`cases.json` records fixture mappings only; it does not prescribe how the Rust test framework should be implemented. All paths are relative to `testcases/`:

| Field | Meaning |
| --- | --- |
| `name` | Unique test case name |
| `source` | Tiger source program to compile |
| `stdin` | Input file for the generated program; use empty input when omitted |
| `stdout` | Expected output from the generated program |

Each future test should successfully compile the source and then execute the compiled program. It should send the input file's raw bytes to stdin and close stdin afterward so the program can observe EOF. All listed cases should terminate normally with exit code `0`, and stdout should match the corresponding `.out` file byte for byte. Compiler diagnostics are not part of the program's expected output.

One source program may have multiple input cases. For example, the calculator covers ordinary arithmetic, integer boundaries, empty input, and incomplete input. Even when an input triggers the program's own error message, these cases should terminate normally as designed.

The compiler project is not yet complete. These cases are stored here for future use; the runtime behavior of this project's compiled output has not yet been verified against them.

## Language Details

- `nil` is used only for records. Variables initialized with `nil` explicitly declare their record type.
- Array indices start at zero. An array initializer is evaluated only once, so each row of the LCS matrix is allocated separately.
- `for` indices are never assigned to. Descending loops use `while`, and loop bodies and procedures without return values produce unit.
- Integer output uses `print`, `chr`, and `ord`. Input uses `getchar()`, with the empty string indicating EOF.
- Tiger has no `%`, `return`, `continue`, or built-in `readint`. Carriage returns use the decimal escape `\013`, not the nonstandard `\r`.
- Short-circuit evaluation of `&` and `|` guards substring operations. Record and array arguments share the underlying objects.
