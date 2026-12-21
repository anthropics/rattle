# AnTT's folder, its gate and its commands

Paths are from AnTT's folder. What AnTT has today is in `docs/overview.md`.
`mathlib/` holds Mathlib as a library, and the translator from Lean with the GRH demo; that folder has its own README and notices.

## Layout

- `docs/` — everything longer, one topic per file, indexed by `docs/README.md`.
  To write AnTT, start at `docs/primer.md`.
  Read the file you need, not the directory.
- `crates/` and `kernels/` — shared crates, the elaborator, the programs, and a folder for each kernel. The kernels take frames of bytes and answer yes or no (`docs/kernel/wire.md`); the two that are published link no other crate of AnTT.
  - `kernels/judge/` — the main kernel, which decides in `antt check` (`docs/kernel/judge.md`); `unsafe` code in one file and four calls of it;
  - `kernels/proved/` — the kernel with a proof, in four crates, which rechecks in `antt-core` and in a build by `tools/cfg/recheck.toml` (`docs/kernel/proved.md`); the proof is not published;
  - `crates/antt-appendvec/` — the append-only reserved tables under the session's term arena, and SHA-256's compression function by the CPU's instructions: a dozen small `unsafe` blocks, each with its SAFETY argument, checked under Miri (`crates/antt-appendvec/miri.sh`; the gate holds the crate to what Miri last passed; `docs/parallelism.md` "The session arena");
  - `crates/antt-bytes/`, `crates/antt-formats/` — the bytes in which builds of AnTT meet: terms, names, places, sums, the kernels' one interface and the rewriting of a file's items for it (`straight.rs`) in the first, checked files, parts and interfaces in the second;
  - `crates/antt-terms/` — a session's terms, levels, declarations and tables, which admit, name and order items; it has no checker, no `unsafe`, and the gate checks what it links;
  - `crates/antt-text/` — the textual core format (its grammar is in that crate's `lib.rs` doc):
    parser, scope checker into kernel terms, printing, and its editor front end; and the content
    hashes of items, and `door`, which hands items to a kernel;
  - `crates/antt-elab/` — the surface language (`docs/surface-syntax.md`, specified in
    `docs/elaborator/`): lexer, layout rule, parser, scope checking with mixfix resolution, the session that drives the crates below, the words of messages, the formatter `antt fmt`,
    the editor front end, the cache and plug-ins; a program that calls it as a
    library (`session::check_modules`, `check_with`) reads a result's `Verdict` through
    `builds()` or `is_rejected()`, the two rejected values being `RejectedUser` and
    `RejectedElaboratorBug`; `OutOfMemory`, `OutOfStack`, `MemoryLimit`, `StepLimit`, `BodyNotHanded` and `NoModule` neither
    build nor are rejected;
  - `crates/antt-tree/` — what crosses between front end, core, tactics and session: trees, rows, tasks, findings;
  - `crates/antt-values/` — the elaborator's copy of the main kernel's evaluator and conversion, with blanks (`unsafe` code in one file);
  - `crates/antt-refiner/` — the core of the elaborator: from the tree of a declaration to the terms that the kernel is given;
  - `crates/antt-tactics/` (these four link no kernel: `docs/elaborator/crates.md`) — the tactics, each a function from a call's task to a term;
  - `crates/antt-matches/` — the compiler of matches, which `antt-refiner` calls; it names no other crate, and cannot read a core term;
  - `crates/antt-process-sys/` — the system calls that std does not offer safely (such as an exit status where memory runs out), with `unsafe` blocks; the binary links it;
  - `crates/antt-ide/`, `crates/antt-lsp/` — what a front end tells the editor, and the
    language server `antt lsp` that serves it (`docs/tooling.md`);
  - `crates/antt-meter/` — one limit on what a run holds: the thread that waits for the work
    watches the resident memory of the process (`--process-memory`),
    for a binary that runs antt;
  - `crates/antt-native/` — the native extensions (`nat`, `list`, `char`, `string`) behind the
    `NativeExtension` trait, enabled per run by `--allow-native-ext` or per project by its file's
    `"native-extensions"`: `nat` is naturals of any size, `char` and
    `string` are Unicode's characters and texts, `list` is a name
    only; within AnTT the binaries `antt`, `antt-core` and `antt-export` link it, and outside AnTT Rattle's driver may;
  - `crates/antt-export/` — what a session's tables hold, written out as the bytes under
    AnTT's content hashes, for checkers outside AnTT (`docs/export-format.md`); its library uses the
    public API of `antt-terms` and antt-text's hashes alone (its command also links the front ends, to make a session from
    core files or from a library's sources);
  - `crates/antt-core/` — the program `antt-core`, in which the proved kernel checks finished files again with no elaborator (`docs/core-checker.md`);
  - `crates/antt-cli/` — the commands of `antt` (`antt help` lists them), as a library;
  - `crates/antt/` — the program `antt`, and the fixture gate.
- `lib/` — the surface library `std` (`Path`, `Identity`, …) and five more in its folders (`native`, `native-text`, `reals`, `reals-classical`, `solver`): library trees per `docs/packaging.md` §2.2,
  every module gated as must-accept (`lib/README.md`).
- `fixtures/` — accept/reject test programs with pinned verdicts; the contract is
  `fixtures/README.md`.
- `bench/` — programs for measuring the evaluator, with how they were run and what they gave.
- `tools/agda2antt/` — the translator from Agda's cubical library (its elaborated internal
  syntax, dumped through Agda's own reflection) to AnTT surface modules; `port/cubical/` is the
  library tree it generates (its own project file; `src/` the generated modules pruned to what
  AnTT admits plus the hand-written `Cubical/Core/` support modules, `overrides/` the hand
  repairs; what AnTT does not yet admit, and why, is never
  committed — `tools/agda2antt/README.md`).
- `port/` — library trees ported from elsewhere, each gated as must-accept by
  `crates/antt/tests/port_gate.rs`: `port/cubical/` above, `port/collections/`, a slice of Lean's
  mathlib re-written in the surface language, on no axiom (`port/collections/README.md`), and `port/seplogic/`,
  an Iris-style separation-logic framework, re-stated from Lean over
  that slice, which it mounts (`port/seplogic/README.md`).
- `tools/par-tests/` — runs the workspace's test programs side by side for `devloop.sh`, which `cargo test` runs in a row
  (its header says what it does as cargo does and what otherwise).
- `tools/private-exposure/` — the gate's warn-only audit of private names (those without `pub`) that `pub` signatures mention
  (its docstring says why that matters and how it counts).
- `tools/invisible-characters/` — writes `crates/antt-text/src/invisible_table.rs`, the table of
  characters no AnTT text may hold because a reader cannot count on seeing them where they stand, from Unicode data
  (its README says which, and how to move to a later version); the gate runs it with `--check`.
- `tools/words/` — `words.json`, the lexer's reserved words, declaration marks and delimiters, which a unit test keeps equal to the lexer; and `words.py`,
  which runs `tools/antt_words.py`: several Python tools import that, and it writes the grammar `editors/antt.tmLanguage.json`. The gate runs `words.py --check`.
