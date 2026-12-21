# Third-party notices

This page lists work by others that this folder follows or reads, and where each license text is kept.
The rest of this folder is under Apache-2.0. Each license file under `third_party/` is kept as we received it: do not edit it.

| upstream | license | version | what we do with it | file |
|---|---|---|---|---|
| [Lean](https://github.com/leanprover/lean4) | Apache-2.0 | v4.35.0 | translated; followed in the files named below | `third_party/lean4/LICENSE` |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | Apache-2.0 | 56a005855ea17e0b0958f73ec801ae140b0a1679 | the same | `third_party/mathlib/LICENSE` |
| [Batteries](https://github.com/leanprover-community/batteries) | Apache-2.0 | 66e469188fe07963e5cf666c7d4433f45b8131c5 | the same | `third_party/batteries/LICENSE` |
| [Aesop](https://github.com/leanprover-community/aesop) | Apache-2.0 | 4a174c490d8707121c4a9290800489f105d85e07 | one file translated (`src/Aesop/`) | `third_party/aesop/LICENSE` |
| [Qq](https://github.com/leanprover-community/quote4) | Apache-2.0 | dce0ad79c486cb1fb504af04f953c3466b0c6db8 | read on the user's machine, with Mathlib | `third_party/qq/LICENSE` |
| [lean4lean](https://github.com/digama0/lean4lean) | Apache-2.0 | a copy for Lean v4.29.0, whose commit isn't recorded; the license file is that copy's | followed in `kernel.rs`, as said below | `third_party/lean4lean/LICENSE` |
| [grh-lean](https://github.com/lsernau/grh-lean), folder `grh` | Apache-2.0, with a NOTICE and an ATTRIBUTION.md | 72fead10 | translated on the user's machine; `grh/` and `tools/` name its five theorems, and `grh/` imports its module `Main` and restates one statement | `third_party/grh-lean/LICENSE`, `third_party/grh-lean/NOTICE` |
| [nanoda](https://github.com/ammkrn/nanoda_lib), by Chris Bailey | Apache-2.0 | the license file is of 0.4.17 | its design is followed, as said below | `third_party/nanoda/LICENSE` |
| [lean4export](https://github.com/leanprover/lean4export) | Apache-2.0 | the license file is of v4.35.0 | its design is followed, as said below | `third_party/lean4export/LICENSE` |
| [rustc-hash](https://github.com/rust-lang/rustc-hash) | Apache-2.0 or MIT | 2.1.3 (multiplier, license files), 1.1.0 (mix) | followed in the hash functions, as said below | `third_party/rustc-hash/LICENSE-APACHE`, `LICENSE-MIT` |
| degski's "invertible hash functions", one file on GitHub | MIT | 2018 | one multiplier, as said below | `third_party/degski/LICENSE`, that file's head as the page showed it |

The credit lines of grh-lean: "The proof is Levent Alpöge's, with Claude." "The Lean text in this repository was written by Claude (AI)."

The library in `src/` is a translation of Mathlib and of parts of Lean's core, Batteries and Aesop. It lies in `third_party/mathlib/src`, and `src` is a link to that folder. Each file that is translated from theirs begins with the headers of the Lean files that it comes from, and a line that says that we modified it; the file `LICENSE` that a header names is the one in the table, and a copy lies in `src/Core`, `src/Algebra/Arithmetic`, `src/Batteries` and `src/Aesop`. The library's other files lie beside these, since they import each other, and begin with our header, which in the five folders named below has a third line that points to this page. The library's comments follow theirs, but for three passages that quoted or adapted a book, Wikipedia and a blog post, with names turned to this library's; the keys that they cite are those of `third_party/mathlib/references.bib`. The tables in `names/` list their names.

The text that `tools/run.sh` writes follows its input declaration by declaration and carries no notices. If you distribute it, add the input's license, copyright lines and notices.

The files in `coded/`, `src/Base/`, `src/Instances/`, `src/Rules/`, `src/SolverAdapter/`, `src/Underlying/`, `tools/translate/base/` and `tools/port/base/` restate definitions or statements of Lean's core, Mathlib or Batteries, with changes. The overrides also copy proofs and definitions, with changes: they lie in `third_party/mathlib/overrides` and `third_party/lean4/overrides`, with the headers of the files that they follow, and `tools/port/base/ov` and both `TrOv.lean` are links to them. Four of Mathlib's folder, `TrOvBools`, `TrOvInt`, `TrOvCodesa` and `TrOvRat`, follow files of Lean's core.
The other such files, in `coded/` and the tools, and `env.rs`, `term.rs` and `util.rs`, have that third line too. The files named `COPYRIGHT` under `third_party/` gather copyright and author lines of upstream files that these follow. Where such a file follows a declaration that `src/` translates, the lines stand at the head of the translated file.
The iterative sets of the bases follow Gratzer, Gylterud, Mörtberg and Stenholm, "The category of iterative sets in homotopy type theory and univalent foundations".

`src/kernel.rs` of both translators (inference, weak head normal forms, definitional equality) is a link into `third_party/lean4/kernel`. It has the headers of Lean's files, and follows two sources in the order of its steps:

- lean4lean, by Mario Carneiro, through our close adaptation of its `TypeChecker.lean`, `Inductive/Reduce.lean`, `EquivManager.lean` and `Quot.lean` (these have no copyright line), which also drew on its `Expr.lean`, `Instantiate.lean`, `LocalContext.lean`, `PtrEq.lean` and `Level.lean`;
- `type_checker.cpp` in Lean's `src/kernel`, function by function, with `inductive.cpp`, `quot.cpp` and `equiv_manager.cpp`. Their copyright lines are those of v4.30.0.

The rules for universe levels in `env.rs` and `term.rs` follow `mk_max`, `mk_imax` and `is_never_zero` of Lean's `src/kernel/level.cpp`. To compare two levels, `kernel.rs` splits a parameter into zero or not zero, as nanoda does. The term store follows nanoda's design, and the dump that of lean4export.

Hash functions in both translators use the constants of FNV-1a (public domain), the multiplier 2⁶⁴/φ of Fibonacci hashing and that of rustc-hash, and follow the shape of rustc-hash's one-line mix (rotate, xor, multiply). `dump.c` uses 2⁶⁴/φ, and `tools/port/src/util.rs` multiplies by degski's 0xD6E8FEB86659FD93.

Some procedures follow the literature: the simplex method of Dutertre and de Moura with Bland's rule, Buchberger's algorithm and Fourier–Motzkin elimination in `SolverAdapter`, normal forms for rings and fields after Grégoire and Mahboubi in `tools/port/base/solve/`, and Knuth's division and Karatsuba's product in `big.rs`.

## What Mathlib's and Lean's files credit
