# 4. One closed computation is too long or too big for one evaluation

*[The index](../slow-checks.md) has the looks and the words.*

**Symptom.**
One `refl` stops at the step limit or at the memory limit.
With the limit raised it ends, and steps and memory grow in proportion to the length of the run.
`E4Whole`, 2²⁰ steps of a machine: E 63, K 1,947,413, 244 MB.

**Why.**
The run is one task, and a task frees no value before it ends.

**First, four questions.**

1. Are both sides calls that should meet without a run?
   Then entry [5](5-order.md) or [6](6-attempts.md).
2. Does the cost grow faster than the run?
   Then entry [7](7-function.md): such a function is refused in the same words, and a cut buys nothing.
3. Need it be run at all?
   Where the function has a law, use it: with the law below applied level by level, `E4Doubling` proves the same fact in E 14,699, K 3,319 for the whole file.
4. Is it run more than once?
   That goes by where the `refl` stands.
   Give it a declaration of its own.

| `E4Place`, 2¹⁴ steps | E | K |
|---|---|---|
| the whole right-hand side | 80 | 32,867 |
| bound by a `let` | 65,635 | 32,867 |
| a `where` helper | 133 | 32,990 |
| in a clause that matches | 283 | 65,930 |

**Cure.**
Raise the limit, if the machine has the room.
