







    `"native-extensions"`: `nat` is naturals of any size, `char` and
    `builds()` or `is_rejected()`, the two rejected values being `RejectedUser` and
    `docs/elaborator/`): lexer, layout rule, parser, scope checking with mixfix resolution, the session that drives the crates below, the words of messages, the formatter `antt fmt`,
    `NativeExtension` trait, enabled per run by `--allow-native-ext` or per project by its file's
    `RejectedElaboratorBug`; `OutOfMemory`, `OutOfStack`, `MemoryLimit`, `StepLimit`, `BodyNotHanded` and `NoModule` neither
    `string` are Unicode's characters and texts, `list` is a name
    AnTT's content hashes, for checkers outside AnTT (`docs/export-format.md`); its library uses the
    build nor are rejected;
    core files or from a library's sources);
    for a binary that runs antt;
    hashes of items, and `door`, which hands items to a kernel;
    language server `antt lsp` that serves it (`docs/tooling.md`);
    library (`session::check_modules`, `check_with`) reads a result's `Verdict` through
    only; within AnTT the binaries `antt`, `antt-core` and `antt-export` link it, and outside AnTT Rattle's driver may;
    parser, scope checker into kernel terms, printing, and its editor front end; and the content
    public API of `antt-terms` and antt-text's hashes alone (its command also links the front ends, to make a session from
    the editor front end, the cache and plug-ins; a program that calls it as a
    watches the resident memory of the process (`--process-memory`),
  (its docstring says why that matters and how it counts).
  (its header says what it does as cargo does and what otherwise).
  (its README says which, and how to move to a later version); the gate runs it with `--check`.
  - `crates/antt-appendvec/` — the append-only reserved tables under the session's term arena, and SHA-256's compression function by the CPU's instructions: a dozen small `unsafe` blocks, each with its SAFETY argument, checked under Miri (`crates/antt-appendvec/miri.sh`; the gate holds the crate to what Miri last passed; `docs/parallelism.md` "The session arena");
  - `crates/antt-bytes/`, `crates/antt-formats/` — the bytes in which builds of AnTT meet: terms, names, places, sums, the kernels' one interface and the rewriting of a file's items for it (`straight.rs`) in the first, checked files, parts and interfaces in the second;
  - `crates/antt-cli/` — the commands of `antt` (`antt help` lists them), as a library;
  - `crates/antt-core/` — the program `antt-core`, in which the proved kernel checks finished files again with no elaborator (`docs/core-checker.md`);
  - `crates/antt-elab/` — the surface language (`docs/surface-syntax.md`, specified in
  - `crates/antt-export/` — what a session's tables hold, written out as the bytes under
  - `crates/antt-ide/`, `crates/antt-lsp/` — what a front end tells the editor, and the
  - `crates/antt-matches/` — the compiler of matches, which `antt-refiner` calls; it names no other crate, and cannot read a core term;
  - `crates/antt-meter/` — one limit on what a run holds: the thread that waits for the work
  - `crates/antt-native/` — the native extensions (`nat`, `list`, `char`, `string`) behind the
  - `crates/antt-process-sys/` — the system calls that std does not offer safely (such as an exit status where memory runs out), with `unsafe` blocks; the binary links it;
  - `crates/antt-refiner/` — the core of the elaborator: from the tree of a declaration to the terms that the kernel is given;
  - `crates/antt-tactics/` (these four link no kernel: `docs/elaborator/crates.md`) — the tactics, each a function from a call's task to a term;
  - `crates/antt-terms/` — a session's terms, levels, declarations and tables, which admit, name and order items; it has no checker, no `unsafe`, and the gate checks what it links;
  - `crates/antt-text/` — the textual core format (its grammar is in that crate's `lib.rs` doc):
  - `crates/antt-tree/` — what crosses between front end, core, tactics and session: trees, rows, tasks, findings;
  - `crates/antt-values/` — the elaborator's copy of the main kernel's evaluator and conversion, with blanks (`unsafe` code in one file);
  - `crates/antt/` — the program `antt`, and the fixture gate.
  - `kernels/judge/` — the main kernel, which decides in `antt check` (`docs/kernel/judge.md`); `unsafe` code in one file and four calls of it;
  - `kernels/proved/` — the kernel with a proof, in four crates, which rechecks in `antt-core` and in a build by `tools/cfg/recheck.toml` (`docs/kernel/proved.md`); the proof is not published;
  `--check` over AnTT's folder except `mathlib/`.
  `crates/antt/tests/port_gate.rs`: `port/cubical/` above, `port/collections/`, a slice of Lean's
  `fixtures/README.md`.
  `tools/workspace/workspace.toml`. Its `[workspace.dependencies]` table is the third-party allowlist.
  a sweep which checked nothing fails too. The gate runs only its own cases; a run needs a build with debug assertions.
  an Iris-style separation-logic framework, re-stated from Lean over
  AnTT admits plus the hand-written `Cubical/Core/` support modules, `overrides/` the hand
  be asked after a landing.
  changes how a refusal is worded or cut. The gate runs only its own cases; a run needs a release build, and for
  characters no AnTT text may hold because a reader cannot count on seeing them where they stand, from Unicode data
  checks that `docs/debug-only-checks.md` has a row for each; the gate runs it with `--check`.
  committed — `tools/agda2antt/README.md`).
  every module gated as must-accept (`lib/README.md`).
  gate runs it.
  it of the dev build under test, where it sees only large growth. It makes no release build of AnTT, which is to
  it shows the place where its two sides differ; `again` and `compare` hold two builds to the same slips. For whoever
  library tree it generates (its own project file; `src/` the generated modules pruned to what
  mathlib re-written in the surface language, on no axiom (`port/collections/README.md`), and `port/seplogic/`,
  Most sources of `lib` and the ports lie there: check a file by the link's path, and copy with `cp -rL`.
  nor are excused with a reason, from the compiler's own call graph (its README says what it cannot see); the
  Read the file you need, not the directory.
  repairs; what AnTT does not yet admit, and why, is never
  rule that looks a path's first name up in the module that writes it. It needs no antt. The gate runs its own cases, and its
  slack, under how deep a text may nest before the stack runs out; `--edge` finds how deep it gets. The gate asks
  small limits, and fails if AnTT calls one refused: under a limit a right text ends in 0 or in 3. It carries its controls, so that
  syntax, dumped through Agda's own reflection) to AnTT surface modules; `port/cubical/` is the
  that slice, which it mounts (`port/seplogic/README.md`).
  the runs before and after a change. The gate runs only its own cases; a run needs a release build and ten minutes.
  the two sides written out whole a second one whose caps are raised.
  To write AnTT, start at `docs/primer.md`.
  where it was printed, over `lib`, the ports or a consumer's texts, and counts what AnTT refuses; `compare` joins
  which runs `tools/antt_words.py`: several Python tools import that, and it writes the grammar `editors/antt.tmLanguage.json`. The gate runs `words.py --check`.
# AnTT's folder, its gate and its commands
## Build, test, try
## Layout
- `bench/` — programs for measuring the evaluator, with how they were run and what they gave.
- `Cargo.toml` — the manifest of AnTT's own Cargo workspace. Where a larger workspace holds AnTT's crates, it is
- `crates/` and `kernels/` — shared crates, the elaborator, the programs, and a folder for each kernel. The kernels take frames of bytes and answer yes or no (`docs/kernel/wire.md`); the two that are published link no other crate of AnTT.
- `docs/` — everything longer, one topic per file, indexed by `docs/README.md`.
- `editors/tree-sitter/` — a tree-sitter grammar of tokens, brackets and declarations, which reads `words.json`. No gate builds or runs it.
- `fixtures/` — accept/reject test programs with pinned verdicts; the contract is
- `lib/` — the surface library `std` (`Path`, `Identity`, …) and five more in its folders (`native`, `native-text`, `reals`, `reals-classical`, `solver`): library trees per `docs/packaging.md` §2.2,
- `NOTICE.md`, `third_party/` — the list of work by others that AnTT ports, follows or links, the license texts, and the files that are ported or copied; a link to each stands at its place in `lib/`, `port/`, `bench/`, `fixtures/`, `crates/` and `tools/`.
- `port/` — library trees ported from elsewhere, each gated as must-accept by
- `tools/agda2antt/` — the translator from Agda's cubical library (its elaborated internal
- `tools/american/` — checks that the spelling is American, and rewrites files and patches that are not.
- `tools/cfg/` — one file for each build that tests AnTT: `cargo build --config tools/cfg/NAME.toml`.
- `tools/debug-only-places/` — lists every `debug_assert!` and `debug_assertions` in the crates and
- `tools/front-page/` — counts the lines, fixtures and faults that `docs/overview.md` quotes, and writes them there (`--write`).
- `tools/invisible-characters/` — writes `crates/antt-text/src/invisible_table.rs`, the table of
- `tools/limit-ladder/` — runs texts that are right (the accept fixtures; `lib`, the ports, Rattle's logic) under ladders of
- `tools/long-mismatches/` — plants one small slip at a time in admitted texts, keeps AnTT's refusal, and measures whether
- `tools/match-laws/` — generated texts that ask the two laws of the compiler of matches (one verdict at types that convert; stability under substitution), and their scorers; run by hand.
- `tools/nesting-floor/` — checks that a build of AnTT admits a nest of 56,000 recursive calls: a floor, with
- `tools/own-library-paths/` — writes the `use` paths of a project's texts whole, `from c.Top use T` for `from Top use T`, for the
- `tools/par-tests/` — runs the workspace's test programs side by side for `devloop.sh`, which `cargo test` runs in a row
- `tools/paste-back/` — pastes what AnTT prints (signatures, goals with their contexts, the terms of refusals) back
- `tools/pgo/` — `build.sh` makes a faster build: it builds AnTT with counters, has it check `lib` and the ports, and builds again with the counts.
- `tools/private-exposure/` — the gate's warn-only audit of private names (those without `pub`) that `pub` signatures mention
- `tools/recursion-audit/` — lists the recursions, in the crates that its README names, that neither check the stack budget
- `tools/second-reading/` — reads texts twice, the second time with accidents of reading turned, and has the kernel hold the two together.
- `tools/words/` — `words.json`, the lexer's reserved words, declaration marks and delimiters, which a unit test keeps equal to the lexer; and `words.py`,
- `tools/workspace/` — where AnTT's crates are members of a larger Cargo workspace, put `tools/workspace/run` before the cargo commands below and before a tool that calls cargo: it gives them AnTT's own profiles, lints and lock. The gate does so by itself.
- The other folders of `tools/` say what they do in a README or at the head of their script.
./devloop.sh               # the whole gate: fmt → clippy -D warnings → the release profile compiles → test (incl. fixtures) → antt-appendvec and the kernels' unsafe code are unchanged since Miri last passed them → dependency checks → private-name audit (warn-only)
./devloop.sh --landing     # an ordinary landing's gate (some minutes shorter than the whole gate): the same, leaving out what the top of the script lists: the long test programs, the long tests that tools/par-tests/landing-skip-tests.txt names, antt-elab's audit builds, antt-judge's three test builds and the steps for a change to a kernel; its last line says what it left out; the top of the script names the changes for which the whole gate is the gate
./devloop.sh --landing --kernel   # the same, and the steps for a change to a kernel
./devloop.sh antt-terms   # one crate
```
```
`mathlib/` holds Mathlib as a library, and the translator from Lean with the GRH demo; that folder has its own README and notices.
cargo run -p antt -- --version           # the version and the build's stamp, for a bug report
cargo run -p antt -- check --no-cache FILE|DIR   # the same from scratch: nothing is read from the cache or written to it, everything is elaborated and checked in this run
cargo run -p antt -- check DIR           # check every module of the library of DIR/antt-project.json and of all that it mounts, in one session; or, with DIR the source root of one library, that library and what it reaches (docs/tooling.md "Checking a library")
cargo run -p antt -- check FILE          # check a file of definitions (.antt: surface language, and then a module of a library that an antt-project.json above it names, or else the nearest one in or above the working directory: docs/packaging.md §2.2; .core.antt: core format; -j N: up to N threads, for checking a core file's items; a long surface file's proofs go to idle jobs, and up to N modules go side by side, on threads (the modules of DIR's libraries; the modules that FILE's imports reach): docs/parallelism.md; --timings: per-item rows and phases, core files only (for a surface file use `report`); --step-limit N: the most kernel steps one item may take, also for print/nf/type/report; --memory-limit SIZE: the most memory one item's values may take, a whole number with its unit, as in 16GiB or 512MiB (default 8GiB), for the same commands; the cache stays on under both: a cached module states the limits it was checked under, and serves a run that has the same step limit and at least that memory limit (that very one, if its check met it): docs/packaging.md §4.3a)
cargo run -p antt -- fmt FILE…           # rewrite surface files in the canonical layout (--check, --stdout)
cargo run -p antt -- info FILE           # the same for every `_` and omitted implicit argument of the file, with the edits that write them in, checked all together (docs/tooling.md)
cargo run -p antt -- info FILE:LINE:COL  # what the editor shows there (token, type, definition site), and what antt filled in for a `_` or an omitted implicit argument (--json)
cargo run -p antt -- info FILE:LINE:COL-LINE:COL  # the type of the term in that stretch of the file (--json)
cargo run -p antt -- interface DIR FILE  # check DIR and write what its modules show into FILE, for a build in steps (docs/tooling.md)
cargo run -p antt -- lsp                 # the language server
cargo run -p antt -- nf FILE NAME        # …and print NAME's normal form, proofs left as written (--proofs computes them)
cargo run -p antt -- print FILE [NAME]   # …and print FILE's declarations, or NAME alone, as core text with nothing unfolded: of a surface file, the terms that its text was taken for (--standalone adds all that they rest on, as a core file that checks by itself unless it rests on a native extension: docs/primer-goals.md §3)
cargo run -p antt -- report FILE|DIR     # (DIR: all that `check DIR` counts) a surface file's verdicts, goals, obligations, per-declaration steps and times, as one JSON object (docs/elaborator/s7-report-and-formatter.md §7.1, which lists the values of "verdict"; rejected:elaborator-bug means a bug in antt, not in the file)
cargo run -p antt -- tokens FILE         # as JSON, what `info` shows at each token that the editor colors: kind, type, definition site (docs/tooling.md)
cargo run -p antt -- type FILE NAME      # …or its type
directory uses it. The green of `./devloop.sh` is what green means.
FMT_CHECK=1 ./devloop.sh   # check formatting instead of rewriting it (reviewers)
For a first try, `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 cargo build --release -p antt` takes some 3 minutes at 24 jobs and 9 GB, and gives a program about a tenth slower.
For long checks, `tools/pgo/build.sh` takes some 11 minutes at 12 jobs and 10 GiB, needs `llvm-profdata`, and gives one about a tenth faster, in `target/pgo/release`.
Paths are from AnTT's folder. What AnTT has today is in `docs/overview.md`.
The crates themselves use no unstable feature of Rust 1.99; we have not built them on a stable release.
The script needs Linux, a C compiler, Python 3.13 (one step compares its Unicode tables) and the nightly that `crates/antt-appendvec/miri-checked` names (another step compares the compiler's version).
tools/limit-ladder/limit_ladder.py fixtures --antt BINARY --work OUT_DIR   # not part of the gate: every accept fixture under a ladder of step limits; `projects` in its place: lib, the ports and Rattle's logic under ladders of three limits (tools/limit-ladder/README.md)
tools/long-mismatches/long_mismatches.py --antt BINARY --whole-antt UNCAPPED --tree . --out OUT_DIR plant   # not part of the gate: long type mismatches, made by planted slips, and whether each refusal shows where its sides differ (tools/long-mismatches/README.md)
tools/nesting-floor/floor.py BINARY 112000 --edge   # on a RELEASE build, which the gate does not make: how deep a nest of recursive calls it admits (a minute or two)
tools/paste-back/paste_back.py --antt BINARY --tree . --out OUT_DIR signatures goals refusals   # not part of the gate: what antt prints, pasted back where it was printed (tools/paste-back/README.md; ten minutes at 12 jobs)
Where the repository has a `rust-toolchain.toml` at its root, it pins the toolchain, and plain `cargo` inside this
