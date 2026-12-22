# `python/` — the package manager prototype, carried over

The programs from [`Zdgsd/rattle-pm`](https://github.com/Zdgsd/rattle-pm),
copied in and coupled to this repository. **This is the one that runs today.**
`../src/*.rt` is the Rattle port of the same thing, and it cannot be compiled
until the compiler in this repository is rebuilt — see
[`../README.md`](../README.md).

Nothing here was rewritten: the files are the upstream ones, with the `.git`
directory left out, the executable bit restored on `verify-upgrade`, and one
program left out — see [the archive half](#the-archive-half-is-stackcargo-rattle-not-here)
below.

## What is here

| File | Lines | What |
| --- | --- | --- |
| `rattle-pm` | 567 | The CLI: `new`, `add`, `install`, `path`, `proof-status`, `check` |
| `contract-diff` | 434 | Diffs *contracts* between versions, and checks the semver obligations |
| `contract-census` | 279 | Counts and classifies the contracts the shipped examples carry |
| `contract-mutate` | 272 | Contract mutation testing |
| `contract-mutate-rt` | 255 | The same, over `.rt` block contracts, with the prover as the verdict |
| `contract-read` | 198 | Reads `.rt` block contracts into structured records |
| `verify-upgrade` | 132 | Does an upgrade preserve the old guarantee? |
| `tests/` | 75 | 4 tests: the content hash |
| `docs/receipt-format.md` | 123 | RFC: the proof receipt, schema v1 |
| `examples/` | — | Contract and upgrade demos, each a small AnTT project |
| `STRATEGY.md`, `PORTING.md` | 247 | The design, and the four-rung porting ladder |

2,212 lines of Python, plus the docs.

## The archive half is `stack/cargo-rattle`, not here

The upstream prototype also carried an archive half — `pack`, `add`, `update`,
`audit`, `proof-status` — under an invented name, a nickname of a small
rattlesnake. This fork retired that name on 2026-12-21; the record is
`MISTAKES.yaml`'s `invented-name` entry, `NAMING.yaml` and RFC
`0000-packages.md`. The package manager is `cargo rattle`, its manifest is
`Rattle.json`, its Bazel extension is `crates.bzl`. `naming.py --check` in the
repo checks job enforces it, and it refused this folder until the copy went.

Nothing is lost by leaving it out. `stack/cargo-rattle` in this repository is
that same program, grown past the prototype: 3,569 lines with `pack`, `add`,
`proof-status`, `metadata`, `tree`, `lock`, `vendor`, `publish`, `yank`, `test`,
`update`, `search`, `install` and `uninstall`, and eleven test files. The RFC
says so itself: the `rattle-pm` README is "the prototype that `stack/cargo-rattle`
grew from" (`rfcs/0000-package-index.md`). Its `add NAME` and `audit` are the
index steps (#405), and the index reader is being written there against
`.github/scripts/crate_index_vectors/`, whose format `.github/scripts/crate_index.py`
already reads.

So what stays is the part `stack/cargo-rattle` does not have: the lockfile-first
prototype (`rattle.toml`, `rattle.lock`, `.rattle/store`) and the contract
tools.

## Running it

Python ≥ 3.11, `git`, and nothing else. The `check` command also wants an `antt`
binary (`RATTLE_PM_ANN`, then `PATH`, then `~/.local/bin/antt`).

```sh
cd rattle-pm/python
./rattle-pm --version          # rattle-pm 0.1.0
./rattle-pm new greeter --lib  # scaffold a crate, git init + tag included
python3 -m unittest discover -s tests
```

Verified here: 4 tests pass, and `new greeter --lib` produces
`rattle.toml`, `BUILD.bazel`, `src/lib.rt`, `specs/Lib.antt`, `proofs/Lib.antt`
and a repo tagged `v0.1.0`.

## How the two halves relate

| | `python/` | `../src/*.rt` |
| --- | --- | --- |
| Runs today | **yes** | no — the compiler predates the merged Windows work |
| Rung (PORTING.md) | 0/1: the tool as it is | 2: `.rt` with contracts |
| Process spawn | `subprocess` | the FFI boundary in `../src/git.rt` |
| SHA-256 | `hashlib` | `../src/sha256.rt`, written out |
| TOML | `tomllib` | `../src/toml.rt`, the subset |
| License | Apache-2.0, by Zdgsd | MITNC-1.0, like the rest of this fork |

The port is a translation of this, not a replacement for it: the lock format,
the length-framed tree hash and the six commands are the same, so a lock
written by one is read by the other.

## What is deliberately not here

The upstream `.git` directory, and the `tests.yml` workflow under `.github/`
inside this folder — this repository has its own CI, and a nested workflow
would not run anyway.
