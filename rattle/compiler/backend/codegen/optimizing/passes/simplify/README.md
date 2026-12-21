# simplify

Optimizes Mid. A *step* (`src/steps`) builds a new function and keeps it if a check passes. A *stage* (`src/stages`) is a sequence of steps. Most steps are followed by tidying the graph, building SSA form and a walk.

## The order

| Stage | What it does | Where |
|---|---|---|
| First rounds | Parts switches and long divisions, and threads jumps | `stages.rt` |
| Shape | Gives an iterator's states their own loops, peels first turns, and nests loops | `stages/shaping.rt` |
| Rotate | Versions loops for their bases, rotates them, carries loads between turns, and hoists invariants | `stages/widening.rt` |
| Prepare | Versions loops, if-converts short ones, unswitches them, and copies them without their bounds tests | the same, and `stages/maps.rt` |
| Unroll early, fuse, widen, unroll again | Full unrolling, a loop of one block for a chain of counter tests (`vector::chain`), and `vector` | the same, and `stages/early.rt` |
| Hold, unroll partly | Keeps cells in registers, and unrolls what is left | `stages/holding.rt`, `unroll.rt` |
| Last | The last walk, hoisting, merging stores, sinking, packing, and tidying | `run_stages` in `stages.rt` |

The stages from Shape to the last unrolling are optional: one that stops the pass is undone (`stages/optional.rt`, and `stages/holding.rt` for Hold).

Threading jumps takes up to 5 rounds, or 11 for nested branches (`stages/threading.rt`). A round tidies, drops idle loops, walks, flattens diamonds, and then threads the edges that the walk proposed (`steps/round.rt`). The first round also computes what chains of tests pick, and the second turns ladders into switches (`stages/lookups.rt`).

## Passes with usual names

| Usually | Here |
|---|---|
| Global value numbering, with ranges | `walk` |
