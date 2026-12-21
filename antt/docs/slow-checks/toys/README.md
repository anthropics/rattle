# The toys of docs/slow-checks.md

Small AnTT files that each show one cause of a slow check, its cures, and what is no cure.
[`../../slow-checks.md`](../../slow-checks.md) and the entries beside this folder quote their figures.
They are a project of their own (library `toys`) and use nothing but each other and AnTT's prelude.
A file's second line (below the license head, where there is one) says which page it serves and what is meant to be slow.

**Verdicts.**
A file's first line (so counted) is the header of AnTT's fixtures ([`fixtures/README.md`](../../../fixtures/README.md)), and states the verdict under `--step-limit 10000000`, a fifth of the default.
`crates/antt/tests/project_gate.rs` holds the files to it.
Nothing holds their steps.

**One toy:** `antt report --no-cache --step-limit 10000000 src/E1Fun.antt`, in this folder.

