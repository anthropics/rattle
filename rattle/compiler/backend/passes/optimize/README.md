# The MIR optimizer

It rewrites a crate's MIR to better MIR, which any backend can compile. A `Budget` says how much it may do.

## Steps

1. **Summarize.** `rattle bodies` writes each function with its size and its calls (`../../bodies`).
2. **Plan.** One serial step follows those calls from the crate's own functions, and picks the *instances* to make. An instance is a generic function at closed arguments.
3. **Rewrite.** Each function is optimized on its own, in parallel, after the callees that it may inline.

Shared generic code is left as it is, so specializing is never required. Polymorphic recursion, types that are too large, and whatever the budget doesn't reach all call the shared code. The first few instances of each function below a call from code that isn't generic don't count against the budget (`src/heuristics/allowance.rt`). A recursion is polymorphic if a function's arguments keep growing around earlier ones (`src/terms/embedding.rt`).

Each crate makes its own instances, under ids of its own. So the linker knows nothing of them.

In a build of the whole program (`../../build`), all the crates are optimized as one, and only what `main` and the statics reach is compiled. Each instance is then made once, but any edit repeats the whole step.

## Passes

| Pass | What it does |
|---|---|
| `specialize` | Substitutes generic arguments and resolves methods. A coroutine comes as the plain function that `../common/resume` writes |
| `resolve` | Gives the function that reads a trait's constant its value, or a load of its static, once the impl is known |
| `separate` | Gives each value of a reused temporary or parameter its own local, at the start and after loops are written out |
| `inline` | Copies in a callee that has already been optimized. One with a shuffle by a vector comes in only if its parameters may tell the indices. If they stay unknown, O3 declines the caller. Those that ask always to be inlined, and small ones that step a loop's variable, may add eight times the caller's size, on top of its fuel. A large one stays a call on a way that seldom runs |
| `propagate` | Forwards copies, constants and addresses, folds branches, writes out short loops, folds vectors of known integers, and names a shuffle's indices once they are known and below 128 |
| `sweep` | Drops unused assignments |
| `pick` | Turns a load at an index into a load for each index, where that lets `promote` take an iterator over an array. A function is optimized again without it if a long loop stays around such a load |
| `promote` | Moves a variable from the stack into locals: one for each field that is stored to, and one for a part that is only read inside. An array of more than four elements, or of one word, that a variable indexes stays in the storage. Without `pick`, two elements are enough. So does a variable whose whole moves would go through many more parts than it has accesses |
| `split` | Gives each field of a struct or an enum its own local, unless the value mostly moves whole, or nested enums would multiply the parts. It stops once it has added three locals for each other one |
| `control` | Removes blocks and threads jumps |

The last six repeat for a few rounds. At O3, `inline` and those rounds may run a second time, on the calls that the first time put off or brought in. What to specialize and inline is chosen in `src/heuristics/`. A call that seems to run too seldom for what it adds stays a call (`src/heuristics/odds.rt`), unless it is lent a loop's variable. A rewrite lists each function after its first caller (`src/waves/order.rt`), and the executable keeps that order.

The plan puts each function in a wave after the callees that it may inline. A function sees the results of all earlier waves and of no other, so the output shouldn't depend on the threads. That isn't proved. O3's passes have read what a worker's earlier function left in their tables, which gave different but correct code from one build to the next, and more such bugs may remain. `--threads 1` fixes the order. It waits only for those that it asks for (`src/waves/view.rt`). At O3, each function that still calls in a loop then gets one more run, unless it is a large part of a large program, or large for the calls that it would inline. That run is short unless the function is small and `promote` finds work. It starts from its own result, sees the first result of every other, and knows how many calls of each are left (`src/waves/left.rt`).

One walk over each new function (`src/waves/measure.rt`) gives its price, its frame and the functions that it names, which `src/checks/` checks. A limit on its frame is only a heuristic. A large function (`compiler/limits`) has a limit on how far its locals grow: those of over four words to twice the bytes of all, and all of them to eight times, or twice past 8 MiB. So its later tries don't `separate`. If O3 declines a function whose locals have multiplied, or keeps too many of them in its frame, the build optimizes again, and treats that function as large, with twice as its limit. One that still misses it stays as it was written. The rewrite lists each function that fails its last try with the reason (`Missed`), for the build's notes. If it is an instance, the rewrite starts over without it.

At O3, `devirtualize` makes a call direct once inlining shows its table, and the passes then run again.

