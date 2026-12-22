# rattle-pm — the package manager, in Rattle

A port of [`rattle-pm`](https://github.com/Zdgsd/rattle-pm), the Python v0
prototype of Rattle's package manager, to Rattle itself.

**Two halves, and the one that runs is `python/`.** The upstream programs are
carried over whole in [`python/`](python/README.md) — 2,907 lines, 13 tests
passing, `new`/`add`/`install`/`path`/`proof-status`/`check` all working. The
`.rt` files beside them are the Rattle translation of the same thing, and they
cannot be compiled until the compiler in this repository is rebuilt.

> **Status: written, not yet compiled.** See [Not verified](#not-verified) —
> the compiler checked into this repository predates the merged Windows work,
> so nothing here has been through `rattle build`. The Python original is the
> reference for behaviour; this is the Rattle translation of it.

## What it does

The same six commands as the prototype, with the same file formats:

| Command | Does |
| --- | --- |
| `new NAME [--lib]` | Scaffold `rattle.toml`, `BUILD.bazel`, `src/`, `specs/`, `proofs/`, git init + tag |
| `add URL[@TAG]` | Edit `rattle.toml`, resolve via `git ls-remote`, fetch into `.rattle/store/`, write `rattle.lock` |
| `install [--frozen]` | Resolve + fetch everything; write or verify the lock |
| `path NAME` | Print a locked package's store directory |
| `proof-status [--json]` | Render the verdict table: what proved what |
| `check [FILES...]` | Run the prebuilt `antt` over every AnTT twin, record receipts |

The lock pins the exact revision *and* a canonical package-tree hash: each file
is framed as `length(path) ‖ path ‖ length(contents) ‖ contents`, paths are
POSIX, git metadata is excluded, and the digest is the full SHA-256. That is
the part with an exact specification, and it is ported literally — `src/lock.rt`
and `src/sha256.rt`.

## Layout

| File | What |
| --- | --- |
| `src/main.rt` | Argument parsing and the six commands |
| `src/toml.rt` | The subset of TOML the manifest and the lock use: tables, arrays of tables, strings, booleans, arrays |
| `src/sha256.rt` | SHA-256 over bytes, and the length-framed tree hash |
| `src/lock.rt` | `rattle.toml` and `rattle.lock`: read, write, and the store layout |
| `src/git.rt` | `git ls-remote`, `git clone`, `git checkout` — behind the FFI boundary below |
| `specs/Lib.antt` | The AnTT twins: what the functions are specified to do |
| `proofs/Lib.antt` | The proofs, where they are written |

## The ladder, and where this sits

[PORTING.md](https://github.com/Zdgsd/rattle-pm/blob/main/PORTING.md) gives four
rungs. This port is **Rung 2**: `.rt` files with contracts on the public
functions, safe by contract, with the proofs written where the compiler leaves
goals. It is not Rung 3 — the proofs are not complete, and `proved = false` in
`rattle.toml` says so.

## Three things the standard library does not have

These are why the port is shaped the way it is. Each is a real gap, not a
choice.

| Need | What Rattle has | What this port does |
| --- | --- | --- |
| **Run `git`** | `std::process` has `exit`, `id` and `ExitCode` — **no `Command`** | `src/git.rt` is the FFI boundary: `fork`/`execve`/`waitpid` through a shim, with the foreign contract taken as an axiom. PORTING.md names process spawn as the first gap |
| **SHA-256** | `core::hash::Hash` traits, no SHA-256 | `src/sha256.rt`, written out: the compression function, the padding, the length framing |
| **TOML** | nothing | `src/toml.rt`, the subset the two files use |

The FFI boundary is the one place a contract is an axiom rather than a proof.
`rattle/docs/THREAT_MODEL.md` says what that means: a verdict with axioms
refuses an `extern "C" fn`, and the axiom report prints the source text where a
type alias or a pattern wildcard can hide a false assumption. Keep `git.rt`
small and keep it the only such file.

## Build

```sh
# The compiler must know every lang item the merged tree declares. The one
# checked in here does not: see "Not verified".
cd rattle && ./bootstrap.sh          # hours, 32 GiB, ~100 GB
cd ..

bazel build //rattle-pm:rattle-pm    # or: rattle build --unproved
```

## Not verified

`rattle/build/rattle` is the compiler the last bootstrap produced, and it
predates the merged Open Rattle branch. The merged tree declares a lang item it
does not know:

```
$ bazel build //tests/programs/helloworld
error: unknown lang item
  --> library/core/src/ffi/function.rt:27:1
   |
27 | #[lang = "win64_fn"]
   | ^^^^^^^^^^^^^^^^^^^^
```

`win64_fn` is in `rattle/compiler/types/src/lang.rt` in the source and absent
from the binary's strings, so the source and the compiler disagree. Until the
compiler is rebuilt, **no Rattle program in this repository compiles** — not
this one, not `tests/programs/helloworld`, not the examples.

So this port has been read, not run. What is checked:

- the algorithms are the Python original's, line for line, including the
  length-framed hash and the lock's exact text;
- the Rattle follows the shapes the repository's own programs use
  (`requires`/`ensures`, `Result`, `Option`, `wrapping_add`);
- `cargo fmt` and the repository's own checks are not applicable to a crate
  that cannot be compiled.

The first thing to do once a compiler exists: `rattle build --unproved` on
`src/sha256.rt` alone, and check the digest of a known tree against the Python
`content_hash`.
