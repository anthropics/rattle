# 6. Two calls of one definition are unfolded instead of compared

*[The index](../slow-checks.md) has the looks and the words.*

**Symptom.**
One definition stands at the head of both sides, the terms are small, and the check runs long.

**Why.**
Two calls of one definition are first compared by their arguments, within an allowance; if that fails, both are unfolded, and what lies beneath may be long to compute.

