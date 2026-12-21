# The elaborator's crates

These crates elaborate the language of this specification, from the tree of a declaration group to the bytes that the kernel judges (`../kernel/wire.md`).
`antt-elab` drives them (`s1-pipeline.md`): it reads the text, lowers each group to a tree, and words what comes back.
None is trusted for "this term has this type": what they write is judged by `antt-judge`.
They are trusted for what an elaborator is trusted for: that a statement means what its text says, that the cache is told all that a group read, and that no text ends the process.
None opens a file or keeps global state.
Refusals are data, which the host words; most codes are those under `codes/`, and a fault of the crates' own carries a short sentence.

| crate | what it is | what it links |
|---|---|---|
| `antt-tree` | the data that the others hand each other | `antt-matches` |
| `antt-values` | evaluation, conversion and read-back, with blanks | `libc`, `num-bigint` |
| `antt-refiner` | from the tree of a group to what the kernel is given (§4 to §6) | `antt-tree`, `antt-values`, `antt-matches` |
| `antt-tactics` | the prelude's tactics (§4.13) | `antt-refiner`, `antt-tree`, `antt-values`, `num-bigint` |

Two crates stand beside them. They too open no file and keep no global state, but a yes rests on antt-bytes' `wire.rs`, and the cache on both: `antt-bytes` has the bytes of terms and links `antt-appendvec` alone; `antt-formats` has the layouts of checked files and interfaces, and links `antt-bytes` and `serde_json`.

**`antt-tree`.**
A declaration group is one flat tree, with names resolved and operators parsed.
The names that the core makes are printed and parsed by antt-bytes' one file on segments, which this crate compiles by its path.
