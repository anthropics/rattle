# O3

O3 compiles one function at a time from MIR to x86-64, through two IRs called Mid and Low.
`../../passes/optimize` specializes and inlines first, and `../../build` builds the executable. `rattle build -O3` calls that, and so does a verdict with `-O3`. The code has the same ABI as the baseline generator's.

| Folder | What it has |
|---|---|
| `../common/interface/` | The theorem about one function, and what each half proves. Read its README first |
| `../common/graph/` | What lowering gives the optimizer, and what that means |
| `homes/` | A search for where each large local lives. `lowering/` checks the plan, and falls back to one that shares nothing |
| `lowering/` | MIR to Mid. `../common/tracking/`, `../common/rules/` and `../common/lanes/` have the theory for its proof |
| `../common/words/` | What operators on integers compute in words. `../quick` cites it too |
| `ir/`, `run/`, `assumed/` | Mid and Low, what it means for a function of either to run, and what the passes assume |
| `passes/` | The passes from Mid to Low, and the crate that runs them. `x86/` has those for x86-64, and `theory/` their lemmas |
| `emit/` | Low to bytes. `emission/` has its theory |
| `pipeline/`, `src/` | Join these into `optimize` and `compile` |
| `../common/refinement/` | The halves add up to the theorem. Its tests meet each half and refute wrong code, with `../common/witness/` |
| `support/`, `pages/` | Sets of bits, sorting and wrapping arithmetic, and tables of zeros |
| `worker/` | The passes' tables: 7 GiB of addresses for each thread, of which a function touches little |
| `tests/` | Bounds on how much of some generated programs is compiled, on the code's size and on frames, runs against the interpreter, the code that each rule has to give, and the notes on functions that fall back |

## What is proved

`compile` ensures `IsCompiled`: if it gives code, that code does what the function's MIR does until that faults. It may abort wherever MIR asks for stack or for tables.

- **It may decline, run out of memory or not end.** Only `tests/` bounds how often it declines.
