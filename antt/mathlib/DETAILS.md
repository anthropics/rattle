# Details

`src/` is the library `mathlib`: Mathlib, with the parts of Lean's core, Batteries and Aesop that it rests on, checked by AnTT. Outside its tactics, meta code and deprecated names, it has all but 88 of Mathlib's 230,940 theorems and all but 183 of its 39,425 definitions and types. [`GUIDE.md`](GUIDE.md) says how to read and use it, and [`TRUST.md`](TRUST.md) what it rests on.

`tools/run.sh grh` translates the Lean proof of the Generalized Riemann Hypothesis for Dirichlet L-functions at <https://github.com/lsernau/grh-lean>, with all of Lean and Mathlib that it needs, and has AnTT check it.
The proof is the existing one. Nothing here is new mathematics.
The translation has 1.4 GB of proof terms, so it is made on your machine and not stored.

| path | what it holds |
|---|---|
| `src/`, `names/` | the library, and the names that Lean's names have in it |
| `coded/` | a small library that the first one mounts: truth values, coded types, and the axiom `eps` |
| `examples/`, `tools/find.py` | short files that use the library, and a look-up from a Lean name, a word of a statement or a class to import lines and statements |
| `tools/reach.py` | replaces `OUT/src` by the modules that a project imports, for a build that would otherwise check the whole library (`GUIDE.md`) |
| `tools/translate/` | a translator from compiled Lean 4 (its core, Mathlib, and what is built on them) to AnTT terms that are quick to check, over a small base of its own (`base/src`); its README has the design |
| `tools/port/` | the translator that wrote the library; here it serves the targets `client` and `held` |
| `tools/run.sh`, `tools/check.py` | translate, check, and print a verdict |
| `grh/` | both hypotheses over AnTT's reals, and the bridge to them from the Lean proof; it has no project file, since it imports the translation. `tools/run.sh grh` copies `grh/src` to `WORK/bridge` and checks it there |

AnTT's `port/collections` is a small library on no axiom, ported by hand from Mathlib, on which `port/seplogic` and Rattle's logic stand. Its types are not this library's; a project can mount both.

## Run it

[`README.md`](README.md) has what you need and the commands. The script looks for AnTT's folder next to this one or around it, or takes it from `ANTT`.
The script fetches nothing. It runs Lean on the checkout's compiled files, with your rights.

| target | what it does |
|---|---|
| `grh` | the five theorems of `Main`, the short statement in `grh/src`, and all that they need |
| `mathlib` | all of Mathlib but its tactics; what fails is left out with all that uses it, and counted |
| `small` | a few modules, as a test |
| `base` | checks the base's constants against the types that Lean gives them |
| `library` | checks the library and its examples; it needs no Lean, so give `-` for the checkout |
| `client` | as `grh`, but over the library: only what it lacks is translated |
| `held` | compares the library's types and bodies with Lean's; `tools/port/README.md` says how far |

The first four targets don't use the library. But for `library`, the script dumps the compiled declarations, translates them, lays them out over a base or the library, and checks that in batches with `antt` over a cache that starts empty.
Last, `antt-core` has each of AnTT's two kernels check every item again, with no elaborator.
The run ends with `PASSED` and exit status 0 only if that check passes, and `grh` prints each theorem with its axioms. `client` checks the five theorems too, and prints only the theorem `grh` and the step before it.
`WORK/statements/` (`WORK` is the last argument) has the axioms and every definition that a statement mentions, as the kernel read them.

## What was run

On 32 threads (16 cores), from an empty folder, with the AnTT of this release:

| target | result | time | largest process | disk |
|---|---|---|---|---|
| `grh` | passed: 194,674 declarations, none left out; the five theorems and `grh` rest on `lem` and `eps` | 10 minutes | 26 GiB | 9 GB |
| `mathlib` | passed: 532,624 declarations, none left out; see the differences from Lean below | 12 minutes | 25 GiB | 13 GB |
| `small`, `base` | passed | under a minute | | |
| `library` | passed: 401,565 declarations in 11,162 modules | 6 minutes | 13 GiB | 9 GB |
| `client` | passed: 57,964 declarations over the library; `grh` rests on `lem` and `eps` | 24 minutes | 25 GiB | 19 GB |
| `held` | passed: 562,741 texts, on 277,889 statements, 63,755 bodies and 3,946 types | 22 minutes | 25 GiB | 26 GB |

