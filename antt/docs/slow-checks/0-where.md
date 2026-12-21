# 0. A `where` block shares its function's task

*[The index](../slow-checks.md) has the looks and the words.*

**Symptom.**
A declaration with long `where` helpers is near the step limit, and no look says which helper is costly.

**Why.**
The declaration and all its helpers are elaborated in one task, under one step limit, and the report has one figure for them all.
To lift them saves nothing by itself: 8 and 32 helpers of eight uses of `trans` take E 1,403 and 5,165 under `where`, and E 1,536 and 5,976 at the top level; K is 70 and 238 against 167 and 623 (`E0Where`, `E0Section`).

