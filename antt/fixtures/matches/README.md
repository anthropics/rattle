# Terms written by hand, and texts that the rules refuse

441 small projects that hold the compiler of matches to its rules, `docs/elaborator/matches/`. `crates/antt/tests/matches_terms.rs` runs them all on every gate (half a minute of one core's work; with its eight workers, 5 to 40 seconds, by the machine's load).

**The test.** The compiler's term for a function's clauses must CONVERT, by `refl` at open arguments, with a term for the same function that the compiler did not make. The kernel compares stuck eliminators whole, motives and methods too, so another order of binders, another side of an equation or another set of entries bound again shows.

**Where the terms come from.** Before any code of the compiler existed, readers of the rules lowered small functions by them, step by step, and let the kernel judge each term, and each clause of it by `refl`. "By hand" here means that: written out from the rules by a reader of them, with no program between. What these folders are worth is that independence, so each `meta.json` says exactly who wrote its term (`term_by`):

| `term_by` | folders | what it means |
|---|---|---|
| `a hand` | 184 | written out from the rules by a reader of them |
| `a program` | 81 | emitted by a small program of the rules, written by another hand than the compiler's |
| `one model call` | 4 | written by one call of a model that held the rules, judged by the kernel |
| `none` | 172 | no term: a text that the rules refuse, a remedy that is only held to be admitted, or a text that was refused once |

`C3` in nine preludes carries a third index by the rule of §9.2; the terms that use it are as they were written.
For 76 of the hand's terms the program's term for the same clauses converts with them.

## A folder

Each is an AnTT project: `antt check fixtures/matches/NAME` runs it as it lies.

| file | what it holds |
|---|---|
| `Prelude.antt` | the data and record declarations, and helpers that both sides share |
| `src.antt` | the function AS AN AUTHOR WRITES IT: `abbrev pub f` and its clauses; nothing lowered |
| `hand.antt` | the term that the compiler did not make, as `f·hand` (`abbrev pub`, so that `refl` sees through it), then each clause stated of it at open pattern variables, by `refl` |
| `stated.antt` | the same statements, said of `src`'s `f` |
| `agree.antt` | `f args ≡ f·hand args` at open arguments, by `refl` |
| `law.antt` | (twelve folders) Law 1 or Law 2 of the rules' 1.3 between two such terms, by `refl` |
| `DERIVATION.txt` | (a few) the steps at length |
| `Lib.antt`, `antt-project.json` | the module list; the project file |
