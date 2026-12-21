# 9. A tactic's call is costly, or breaks off

*[The index](../slow-checks.md) has the looks and the words.*

**Symptom.**
"`simp` broke off", then "the call's work took more than 10000000 steps" (`TacticRefused`), or `terms` holds nearly all of E and look 1 has a large row "call of".

**Why.**
The work of one call, less the terms written inside it, may take 10,000,000 steps, and no flag raises that; `steps n` at the call's end does (`primer-tactics.md`, its first lines).
A call that finds no proof goes on with other means before it refuses, and pays for each (`primer-tactics.md`, its last section).
A call is a task of its own: it does not spend its declaration's limit, and gains nothing from what the text beside it has computed.
In a clause it is made once, and in a catch-all clause once for each case.
`simp` walks all that the goal unfolds to, not the goal as written, in every round.
Where what it looks for has a variable, and no dimension is in scope, `rw` does so only in the parts that hold the first one, or may take it from a path's type.

**Test.**
The row says how near 10,000,000 the call stands, and the refusal what it was deciding.
Replace the large term of the goal by a variable: a fall by orders of magnitude is the sign.

**Cure.**

```
simp17 : … → f (g17 f x) (h y) ≡ f (g17 f x) y   -- g17, an abbrev, unfolds to 2¹⁷ calls
simp17 f h e x y = simp e

over_variable : … (big y : ℕ) → f big (h y) ≡ f big y   -- (a) make the call in a lemma that takes the large term as a variable
over_variable f h e big y = simp e
by_lemma17 f h e x y = over_variable f h e (g17 f x) y

shut17 f x = g17 f x   -- (b) keep the term from unfolding: no abbrev, and not on the unfolding line
