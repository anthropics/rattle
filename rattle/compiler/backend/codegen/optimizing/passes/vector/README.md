# The loop vectorizer

It takes a loop of one block with a counter that steps by 1 or -1, and at most 128 instructions, or 512 to hold cells. A jump into the loop first makes tests at run time, and where they hold it goes through a wide loop, which runs several iterations as the lanes of vectors. The old loop stays, and takes what is left. The searches are checked where they end, and the code that writes the wide loop is proved.

A vector is a run of 64-bit registers of Mid. Later passes pair them (`simplify`'s `mates`, `x86/double`).

## Stages

| Module | What it finds or writes |
|---|---|
| `chain` | A loop of one block, for a path on which every test is of a counter, as in `zip` |
| `turn` | The block's instructions, and its counter |
| `roles` | What each instruction is: an induction, a value in lanes, or part of a reduction |
| `ranges` | What an iteration reads and writes, at most 12 ranges |
| `bounds`, `widths` | How large each value gets, and so the width of its lanes. Four guesses are tried |
| `body`, `rows`, `groups`, `sums`, `flags` | The instructions on lanes |
| `wide/guards`, `wide/apart` | The tests at run time: the guesses, and that ranges don't overlap |
| `wide/{laps,tail,restoring}` | The last iterations, and the registers that later code reads |

