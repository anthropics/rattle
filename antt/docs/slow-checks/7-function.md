# 7. The function does more work than it has to

*[The index](../slow-checks.md) has the looks and the words.*

**Symptom.**
An evaluation (a fact by `refl`, a checker that is run in a type) grows faster than the work that the function has to do on paper.
At a limit it reads like entry [4](4-long-run.md), or ends out of stack.

**Confirm it.**
State the same fact at sizes n, n + 4 and n + 8, take look 1, and hold the steps against the calls that the function must make.
A run of 2ⁿ machine steps that costs 2ⁿ is not this entry; a walk over a list of n that costs 2ⁿ is.

