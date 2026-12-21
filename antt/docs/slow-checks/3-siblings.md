# 3. Sibling facts by `refl` each repeat one long closed computation

*[The index](../slow-checks.md) has the looks and the words.*

**Symptom.**
Several facts `test_k (heavy p) ≡ true` are each proved by `refl`, each costly, at almost the same price.

**Why.**
Each fact is checked in a task of its own, and what AnTT remembers of the calls that it has answered ends with the task.

**Test.**
First ask entry [7](7-function.md)'s question of the shared function.
In look 1 the siblings' K agree to three digits or more; in look 2 their `body` lines share the long function.
Three such facts took K 106,266, 106,254 and 106,257.

**Cure.**
Name the value, let the kernel check that it is the call's value in one place, and prove each fact along that equation.

```
shared : ℕ   -- a name for the call:  antt nf --no-cache F.antt shared  prints its value
shared = heavy 16
