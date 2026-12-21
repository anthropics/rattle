# 5. Two different definitions meet, and AnTT opens the costly one

*[The index](../slow-checks.md) has the looks and the words.*

**Symptom.**
The two sides of a comparison begin with different definitions, and should meet at once, but the check runs long.
Or a declaration that you did not touch costs more, after a declaration moved or an import was added.

**Why.**
Both definitions unfold where the proof stands, and AnTT has to open one first.
Of two modules it takes the one that stands higher in the import graph, and at equal height it goes by a hash of their names.
Of one module it takes the one declared later.
That hurts if it opens a long computation, where one look into the other side would have made the two equal.

```
univ b = b.elems   -- module E5Box: it only projects from its parameter
prod x = loop (pow2 14) x   -- module E5Prod: long to open; neither module uses the other
inst x = record { elems = prod x }

long_line : (x : N) → Id N (univ (inst x)) (prod x)
unfolding univ inst prod loop pow2 ◌+◌
long_line x = refl   -- K 50,814
```

**Test.**
Look 2's `body` lines name `prod`, `loop` and `pow2`, far beneath the statement.
Keep the long one from unfolding, as in (a): a fall by orders of magnitude is the sign.
No fall?
Take entry [6](6-attempts.md)'s test.

**Cure.**
(a) Name on the `unfolding` line what has to be opened, and leave off what is long to open; if it is an `abbrev`, take the mark off.
(b) Where both must unfold, state the unfolding that you want as a lemma over variables, whose body is the identity, and apply it through a motive.
(c) In one module, declare the long one first.
That protects nothing from the next move.

