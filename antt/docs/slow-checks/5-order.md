















# 5. Two different definitions meet, and AnTT opens the costly one
(a) Name on the `unfolding` line what has to be opened, and leave off what is long to open; if it is an `abbrev`, take the mark off.
(b) costs a little more than the plain proof in the cheap order.
(b) Where both must unfold, state the unfolding that you want as a lemma over variables, whose body is the identity, and apply it through a motive.
(c) In one module, declare the long one first.
**Cure.**
**Cured in AnTT.**
**Price.**
**Related known faults:**
**Symptom.**
**Test.**
**Why.**
*[The index](../slow-checks.md) has the looks and the words.*
```
```
```
```
`E5UseBoxLast`: (a), under `unfolding univ inst`, K 36; (b) K 85, and 27 once for the lemma.
A name alone can move a cost: `long_line` takes K 50,814 in a library named `toys`, and 82 in one named `alpha`.
Both definitions unfold where the proof stands, and AnTT has to open one first.
by_lemma x = univ_opens (inst x) (λ n. Id N n (prod x)) refl
inst x = record { elems = prod x }
Keep the long one from unfolding, as in (a): a fall by orders of magnitude is the sign.
long_line : (x : N) → Id N (univ (inst x)) (prod x)
long_line x = refl   -- K 50,814
Look 2's `body` lines name `prod`, `loop` and `pow2`, far beneath the statement.
No fall?
Of one module it takes the one declared later.
Of two modules it takes the one that stands higher in the import graph, and at equal height it goes by a hash of their names.
One lemma may not be enough, and nothing says so, since the proof is accepted either way: take look 1 again.
Or a declaration that you did not touch costs more, after a declaration moved or an import was added.
prod x = loop (pow2 14) x   -- module E5Prod: long to open; neither module uses the other
Take entry [6](6-attempts.md)'s test.
That hurts if it opens a long computation, where one look into the other side would have made the two equal.
That protects nothing from the next move.
The order of `use` lines, a file against its directory, and the cache move no step: `E5UseProdLast` exchanges two lines and gives the same figures, alone and in the directory.
The two sides of a comparison begin with different definitions, and should meet at once, but the check runs long.
unfolding univ
unfolding univ inst prod loop pow2 ◌+◌
univ b = b.elems   -- module E5Box: it only projects from its parameter
univ_opens : (b : Box) (P : N → Type 0) → P b.elems → P (univ b)   -- for a function that projects: over a variable
univ_opens b P p = p
unpack_opens : (n : N) (P : N → Type 0) → P n → P (unpack (case n))   -- for a function that matches: over the constructor's arguments
What is left of that limit: [one page](5-order-known-limit.md).
| `univ (inst (prod x))` against `prod x`, by `refl` | 16 | 50,747 |
| `unpack (packed x)` against `prod x`, by `refl` | 16 | 50,747 |
| a match on a folded call ranks as that call, so the other side is opened first | write the value, or a lemma at a variable |
| an import far below lifts a module past another | import only the file that is needed |
| one module, `abbrev`s: K | [`prod` first](toys/src/E5OneBoxLast.antt) | [`prod` last](toys/src/E5OneProdLast.antt) |
| what happens | way round |
| with `inst_opens` as well | 20 | 20 |
| with `univ_opens` | 19 | 18,752 |
| with `unpack_opens` | 19 | 19 |
|---|---|
|---|---|---|
