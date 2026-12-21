# Third-party notices

This page lists work by others that AnTT's folder ports, transcribes, follows or links, and where each license text is kept.
A file that is ported or copied lies under `third_party/PROJECT/`, with upstream's header where it has one, and a link stands at its place in the tree. Some files of ours lie among them, in `third_party/cubical` and `third_party/mathlib`, since they belong to those ports; they have our header. The table names the main places, not every file that cites an upstream.
Each license file under `third_party/` is kept as we received it: do not edit it. The files named `COPYRIGHT`, but for Isabelle's and Rust's, gather the copyright and author lines of the upstream files that are ported or cited.

| upstream | license | version | where in AnTT | file |
|---|---|---|---|---|
| Agda's cubical library | MIT; one file, `Cubical/Tactics/Reflection.agda`, is BSD-3-Clause and is not ported | 0.9 | `third_party/cubical` (`src`, translated by `tools/agda2antt`, is `port/cubical`); statements of `lib/src`, `bench` and the fixtures | `third_party/cubical/LICENSE` |
| Agda's built-in modules | MIT | 2.8.0 | `third_party/agda`, `third_party/cubical/src/Agda`; the helpers for `%` and `/` in `lib/src` | `third_party/agda/LICENSE` |
| mathlib | Apache-2.0 | 51e6992e | `third_party/mathlib`, for `port/collections`, two files of `port/seplogic` and files of `lib/src`: statements transcribed | `third_party/mathlib/LICENSE`, `COPYRIGHT` |
| Lean core | Apache-2.0 | 4.33.0-rc2 | `third_party/lean4`, for `lib` and the fixtures: statements transcribed | `third_party/lean4/LICENSE`, `COPYRIGHT` |
| Batteries | Apache-2.0 | 76e1c118, which mathlib 51e6992e pins | `third_party/batteries`, and `lib/src/List.antt`: statements transcribed | `third_party/batteries/LICENSE`, `COPYRIGHT` |
| iris-lean | Apache-2.0, with a NOTICE | c2485783 (the port's own headers say a09be69) | `third_party/iris-lean`, for the files of `port/seplogic/src/Bi` and `ProofMode` that restate it, by way of the port below | `third_party/iris-lean/LICENSE`, `NOTICE`, `COPYRIGHT` |
| Iris | BSD-3-Clause | b3495ef9 has the license | `third_party/iris`, for four files of `port/seplogic` (names, statements and steps of proofs, by way of the port below); names and single laws in other files there | `third_party/iris/LICENSE`, `LICENSE-CODE` |
| std++ | BSD-3-Clause | d510b616 has the license | `third_party/stdpp`, for `port/seplogic/src/Util/Namespace.antt`, by the same way | `third_party/stdpp/LICENSE` |
| a separation logic in Lean, not published | Anthropic's, released here under Apache-2.0, but for the three rows above and two files of mathlib's | | `port/seplogic`, module for module | none |
| crates of Rattle, not published | Anthropic's, released here under Apache-2.0 | | ℚ, the solvers and parts of the analysis in `lib` | none |
| cctt | MIT | ba16f375 | the evaluator of an older kernel, a port that is not published; the files that cite cctt, and those named below; `third_party/cctt/bench` | `third_party/cctt/LICENSE.txt` |
| smalltt | MIT | ea99b0f4 | the unfolding scheme of conversion, in the files named below; programs of `bench/cross` and of tests, in `third_party/smalltt` | `third_party/smalltt/LICENSE.txt` |
| redtt | Apache-2.0, with a NOTICE | ae766588 | proofs in `third_party/redtt` and `port/cubical`; rules of the kernel that cite redtt | `third_party/redtt/LICENSE`, `third_party/redtt/NOTICE` |
| cooltt | Apache-2.0 | b39bf299 | the design of typed conversion, of cofibrations, composite types, unfolding and tactics, in the files of `crates/antt-terms` and `crates/antt-elab` that cite cooltt, and in those named below; the proof of `path_j_refl` in `lib/src` | `third_party/cooltt/LICENSE` |
| elaboration-zoo | BSD-3-Clause | 9626d6c7 | the rules of unification in `crates/antt-refiner/src/unify`; the form of levels in `crates/antt-terms/src/level.rs` | `third_party/elaboration-zoo/LICENSE` |
| kado | Apache-2.0 with LLVM's exceptions | f8905efb | the test of entailment in `crates/antt-terms/src/interval.rs` | `third_party/kado/LICENSE` |
| Unicode Character Database | Unicode License v3 | 15.1.0 | `third_party/unicode/invisible_table.rs`, and the ranges in `invisible_characters.py` (`third_party/unicode/tools/invisible-characters`) | `third_party/unicode/LICENSE-UNICODE` |

`kernels/judge` was written from AnTT's own pages and code (the rule pages, a reference checker that is not published, `crates/antt-native`). Through those pages it follows cctt's and redtt's forms of the Kan rules (`kan.rs`, `cube.rs`, `data.rs`), cooltt's design of typed conversion, cofibrations, composite types and unfolding (`conv.rs`, `cof.rs`, `cube.rs`, `held.rs`), smalltt's unfolding scheme (`conv.rs`, `eval.rs`, `force.rs`) and elaboration-zoo's form of levels (`level.rs`).

`kernels/proved`, four crates, is a port of `kernels/judge`, so it follows the same designs.

`crates/antt-values` is a copy of `kernels/judge` with metavariables, so its files of those names follow the same designs. `crates/antt-refiner` was written from AnTT's specification (`docs/elaborator`). Through those pages it follows elaboration-zoo's rules of unification (`unify/`) and cooltt's design of cofibrations and unfolding (`cube.rs`, `face.rs`, `seal.rs`).

## Files with a part that follows upstream's code

Each file below has a part that follows a program or a proof of the project that is named. The file is kept whole under that project's license, in `third_party/PROJECT/` at its own path, though the part may be one short function or proof; it is built through a link at the path that is named. A file that follows two projects lies under the first.

| project | license; holder | folder | files |
|---|---|---|---|
| redtt | Apache-2.0, with a NOTICE; the RedPRL Development Team | `third_party/redtt` | `crates/antt/tests/formers/Opens.antt` |
| cctt | MIT; András Kovács | `third_party/cctt` | `crates/antt-terms/src/interval.rs` |
| Agda's cubical library | MIT; its contributors | `third_party/cubical` | `crates/antt-core/built-in/prim.core.antt`, `crates/antt-elab/prelude/Derive.antt`, `fixtures/accept/hits/SetTruncElimIntoSets.core.antt`, `lib/reals-classical/src/Classical.antt`, `lib/src/M/Indexed/Lambek.antt`, `lib/src/Quot/FinMap.antt`, `lib/src/Quot/Int.antt` |
| Agda | MIT; its authors | `third_party/agda` | `crates/antt-core/built-in/nat.core.antt`, `crates/antt-elab/src/scope/blocks.rs`, `crates/antt-native/modules/Nat.antt`, `tools/agda2antt/src/agda.rs` |
| Lean 4 | Apache-2.0; as each header says | `third_party/lean4` | `crates/antt/tests/small_texts/grind_found.txt`, `lib/solver/src/NatOrder.antt`, `lib/solver/src/NormNum/Root.antt` |
| mathlib | Apache-2.0; as each header says | `third_party/mathlib` | `lib/solver/src/NormNum/Prime.antt`, `lib/solver/src/Poly.antt` |
| XZ Utils, as in liblzma-sys 0.4.9 (after Crypto++ 5.5.1) | 0BSD; by Wei Dai and Lasse Collin | `third_party/xz` | `crates/antt-bytes/src/hash.rs` |
| sha2 0.11.0 | MIT or Apache-2.0; the RustCrypto Project Developers, Artyom Pavlov | `third_party/sha2` | `crates/antt-appendvec/src/sha_ni.rs` |
| rust-analyzer (lsp-server 0.10.0) | MIT or Apache-2.0; none is named | `third_party/lsp-server` | `crates/antt-lsp/src/framing.rs` |
| Rust (rustc, 76af58f6) | MIT or Apache-2.0; the Rust Project Contributors | `third_party/rust` | `crates/antt-elab/src/nearest.rs` |
| gcd 2.3.0, and num-integer 0.1.47 (`third_party/num-integer`) | MIT or Apache-2.0; Corey Farwell; the Rust Project Developers | `third_party/gcd` | `crates/antt-tactics/src/int.rs` |
| pytudes (`lis.py`) | MIT, by its README; Peter Norvig | `third_party/pytudes` | `crates/antt-terms/src/sexp.rs` |

Also: `Derive.antt` and its print have proofs of redtt's library, and the same terms stand in cctt's tests; `SetTruncElimIntoSets.core.antt` has a term of cctt's; `grind_found.txt` has some proofs of redtt's; `nearest.rs`, `Nat.antt` and its print follow files of Lean 4 too, and carry their headers, whose license file is `third_party/lean4/LICENSE`.

## Other works

The crates that `Cargo.lock` takes from outside state these licenses in their manifests: MIT (`libmimalloc-sys`, `mimalloc`, `zmij`); Unlicense or MIT (`memchr`); MIT or Apache-2.0, with the Unicode License v3 (`unicode-ident`); MIT or Apache-2.0 (all others).

Beside the papers in `docs/sources.md`, AnTT follows or cites these works. A license file that is named here lies under `third_party/`.

| work | license | what follows or cites it |
|---|---|---|
| the HoTT book | CC BY-SA 3.0 | `lib/reals` follows its chapter 11, the integers of `lib/native` its §6.10, and files of `lib/src` cite it; a proof that we port from redtt names an issue of its repository as its source |
| GMP 6.3.0 | LGPL-3.0-or-later or GPL-2.0-or-later | the sizes in `crates/antt-native/tests/nat_second_oracle` were chosen with its methods in view |
| xxHash's specification | its library is BSD-2-Clause (`xxhash/LICENSE`) | `crates/antt-bytes/src/checksum.rs` |
| cubicaltt, yacctt, RedPRL | MIT (`cubicaltt/LICENSE`, `yacctt/LICENSE`, `redprl/LICENSE`) | the form of proofs in `lib/src`, in part by way of redtt |
| Agda's standard library 2.3 | MIT (`agda-stdlib/LICENCE`) | the plan of two proofs on `%` and `/` |
| the Rocq artifact of Gratzer, Møller and Birkedal's paper, a fork of Iris | BSD-3-Clause, by those who used it; its file was not at hand | two statements in `port/seplogic/src/Bi/Persistently/AtRa.antt`, and the precedences of the logic's operators |
