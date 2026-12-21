*Part of the AnTT elaborator specification; [`README.md`](README.md) in this directory is the entry and indexes the chapters.*

## 5. Blanks and unification

A *blank* is a metavariable.
One law governs this chapter: **each step takes the most general solution or none**, so a blank is solved only when it is forced, and two orders of work that both solve everything give convertible solutions (Slattery–Sterling §1.2.5, Lemma 3.19).
Which orders solve everything is not indifferent: a blank that takes a stuck term whole is committed to it, so `b ≡ f a x`, `b ≡ zero`, `a ≡ b` is left open, and is solved with the first equation last.
The rules are Miller's patterns with pruning and η for records (Abel–Pientka, *Higher-order dynamic pattern unification for dependent types and records*), over contextual blanks (Nanevski–Pfenning–Pientka), with Norell's guarded terms (thesis, chapter 3).

Notation: `?m[σ] ā` is the blank `?m` at the environment `σ` under the frames `ā`.
A comparison *waits* when it is kept and run again later.
*As they stand* means by conversion alone: nothing is solved and nothing is kept.
Code: `antt-refiner` (`wait`, `unify/`, `levels`, `open`) over `antt-values` (`blank`, `conv`, `read`, `forced`).

### 5.1 Representation

- A1 A blank has the context in which it was made, a type there, an origin and a role.
  Its value is a stuck head with an environment; it is never closed by λ.
  At its own environment it computes to its solution, elsewhere to the solution's term evaluated there.
- A2 The environment holds the BOUND entries: terms, dimensions, cofibration variables.
  A `let` is its value, and so is a variable to which a match has given one: neither is a place of `σ`.
  What a match has left behind is out of the blank's reach.
- A3 A face is a substitution, put into the context and into all that is in hand.
  A dimension that a face had fixed when the blank was made is data.
  Under `φ ∨ ψ` each branch has its own blank, and their agreement is a comparison.
- A4 Blanks live for one task: a declaration, or a `mutual` block.
  A level blank is a level parameter past the declaration's own.

### 5.2 Where blanks come from

- A5 *Free* blanks: `_`, an omitted implicit argument or field, the parts of the type that a constructor states, the fields of a split, the parts of a refined product or function type, the type of a step that waits.
  None is made at `𝕀`, `𝔽` or `[φ]`.
- A6 A *hole* and a *stand-in* (G1) are never solved, pruned or split by a comparison, and neither is a blank that is older than the trial in progress (G8), or than a tactic's call, by what comes of that call's choice: a pair that turns on one holds as it stands, or waits.
  A pair with a bare or applied hole for a side waits even if the other side is a free blank, but for a blank of a tactic's entry against a hole outside it; a free blank may take any other term that holds a hole.
  An omitted `⦃x⦄` is solved whole and never split (s4 §4.11a).
- D1 **Split.**
  `?m[σ] ȳ .f` at a record type, `ȳ` plain arguments: `?m` becomes a record of new blanks, and the pair is compared again.
  Not behind a path application or a proof; against the same field of another value, call or blank, not before a horizon, since later text may solve it whole, unless the type has one element (a call is looked into step by step, whether or not it has been computed before; an argument in it may have been); where `σ` or `ȳ` is no pattern, at the last stage alone; against a hole only if it is a blank of a tactic's entry, and the hole stands outside.
- D2 `?m` against a record value is solved whole.
  If that shows `?m` in the value, or still waits at a horizon, it is compared field by field: `?r ≡ (zero, ?r.0)` is solved, `?r ≡ (zero, suc ?r.1)` is refused.
- D3 **One element.**
  A blank at a type with one element (a record all of whose fields have one, a function type into such over no proof) is that element: where a comparison meets it at such a type, before a tactic's call is made, and at a horizon.
  A pair that holds as it stands past such a blank, which has not got its element, waits to the last stage, so that the blank may take what stands against it.
- D4 **The way back.**
  Once its last field is solved, a solution `record { fᵢ = t.fᵢ }`, `t` a variable or a field of one at the same type, is written `t`.
  At the end of a signature, a body or a clause that would be refused for it, a split blank whose open fields all have one element at most is `t`, if its first field that is read computes to that field of a stuck term `t`, and type and record convert with `t`'s.
  Then a blank at such a type that is an argument of a call takes the argument of a call of the same definition which that call has met, if their types convert: `drop n _ ≡ drop n h` gives `h`, though `drop` does not read it. A type or argument that takes over 16,384 units to look at is passed over.
  That is no default (C12): any two elements are equal there, so it is forced up to conversion.
  Not if a call or a check has had its last word in that text or something older is open, nor beside a hole, in an entry, in a look-up's try or where a print is read back.
- D5 **Fields are read together.**
  The fields of a split blank meet projections of a closed call, which is read once.

### 5.3 Unification and the one solving rule

**Solve.**
`?m[σ] ā ≡ t` gives `?m ≔ λ x̄. t` under five conditions.

1. *Pattern* (C1).
   Each entry and argument computes to a variable, up to η for functions (`λ x. h x` is `h`; `(h.0, h.1)` is not): a term, a dimension, or a cofibration variable that is not assumed.
   A projection `p.0` counts as a variable if `p` is absent and no other such path lies above or below it (C2).
   An entry that is stuck on a blank waits for it.
2. *Repeated variables* (C3).
   The places of a repeated term variable go, if the types allow it and `t` does not name it.
   At the last stage of a horizon this holds for repeats among the arguments too, and a variable whose type rests on a place that goes, goes with it.
   A type rests on a variable if it does not convert with its copy at a new one.
   A repeated dimension or cofibration waits.
3. *Scope and occurrence* (C5) are decided on normal forms, and only where conversion READS.
   An offending occurrence (a variable outside the pattern, or `?m`) is gone if unfolding drops it.
   It is *flexible*, and the pair waits, under anything that is stuck on another blank or a stand-in.
   Else it goes by the types on its path from the root.
   If each is a universe, a data type, a stuck type that no solution moves, or a record, function, extension type or subtype over such, the pair is refused.
   If one has a single element, that element is written for the part, at the last stage of a horizon (C5a); if one may come to have, or has one at most (an empty type stands in it, and no element is given), the pair waits.
   Beneath two terms of such a type only those blanks are solved whose own type is such, or that an entry of a tactic's list has made. These go by how the terms are written, so of two pairs that convert the first tells them.
   Under forms that are not followed (`hcom`, `out`, `vproj`, `cap`, path constructors, bodies under faces) an occurrence of `?m` is refused (it waits beneath what takes `?m` apart, and as a line), and a variable iff `t` differs from its copy at new variables.
   *Pruning* (C6): `?n[τ]` at a place that is read, at distinct variables, loses the term variables that are out of scope, if its types allow it; at the last stage these are read with calls opened.
   Dimensions are not pruned, nor a variable that `σ` repeats, nor anything while a rigid offense stands beside it.
4. *Faces never solve* (C4).
   The blank's own dimensions must be distinct variables where it stands, and no symbol may have been assumed since it was made (§4.15).
   Faces on later dimensions are harmless: `g 0 ≡ ?x` under `i = 0` solves.
5. *The type of the solution* (C7).
   Two values at one type need no check, but for the types of a stuck value while a level is open.
   Of two types, or families of types, `?A ≡ B` with `?A : … → Type ℓ` asks that `B` lie in `ℓ`: a level equation, owed until the universe of `B` is known.
   A pretype, `𝕀`, `𝔽` or `[φ]` is no solution.
   A tactic holds what it proposes to its type before it asks for a comparison.

- C8 **A blank that is applied as a path.**
  `?p[σ] ī ≡ t` implies `u ≡ t` under `φ` for each face `φ ↦ u` of its type; these may solve the ends, and `?p` is solved once they hold.
- C9 **A dimension that the blank cannot see.**
  If `t` offends by dimensions `ī` alone, its reading at 0, else at 1, is the candidate if it names nothing open, and the pair is compared again.
  With one dimension, an end that differs from `t` refuses.
- C10 *One blank on both sides*: equal environments hold; at distinct variables that differ at term variables only, those places are pruned, at a type that is read and under no frame; else it waits.
- C11 *Two blanks*: the younger is solved by the older if it can be, else the other way; the pair is refused only if neither way waits.
  Before a horizon neither is solved by one that stands at repeated variables or at other terms.
- C12 **Never**: inversion against a constructor or a former (`dbl ?n ≡ 6`), `?m a ≡ f a` by `f`, a line of a `coe` from its ends, a function or record type made up for an applied or projected term, a default.
- C13 **Two loops end only at the step limit.**
  A field may split again and again if its type is computed from what an earlier field has solved (D1), and solutions may form a ring through the face of a blank's type that the check of condition 3 does not reach.
  With types that are computed by matching we have no measure for these, and the rules that we tried refuse right texts.

**Under an eliminator.**
(E1) A pair that would wait, `t·E·F ≡ R`, `t` a blank applied to a pattern of terms (or a native call stuck on one) under the eliminator `E` and frames `F`, forces `t` if (1) the data type has no index and no path constructor (in a `mutual` block with indices elsewhere: `F` holds no eliminator); (2) the pair is of types, or at a universe, a data type or a stuck type; (3) `R` is `s·E′·F′`, stuck for good on a variable or a name, which it applies, projects or eliminates, with frames of the same kinds; (4) for each constructor `c`, `c ā·E·F` at unknown `ā` differs from `R` whatever is solved, `c ā` standing for `t` where a case is stuck on it again.
Then `t ≡ s`, and the pair is compared again.
Nothing is chosen: a constructor is refuted by (4), and otherwise `E` stays stuck.
(E2) *Cases inside cases.*
A case that waits on an unknown, or on another blank at a pattern, is split in turn by (1) and (4).
This nests 16 deep; a case's head form may take 200,000 units of work (five make a step of the machine), and a question twice that; past these the pair waits.
Beside D4's, it is meant to be the one count on which a solution turns, up to conversion. (A share of steps, or a look of 16 steps, can still pick a spelling, which an `unfold … in` or a match may read as text: a known fault.)
At a horizon, once such questions have taken 1,600,000 units in vain in one comparison, E1 is asked, on 16,384 units in all, of the parts that are stuck on the same blank in the two types as they were first compared: through record and function types, past what names an earlier part, and never in terms; the part that tells it is compared at once.
A trial asks it at a horizon alone, and a look-up's try never.
So `length ?l ≡ length xs` and `?a && y ≡ x && y` are solved, `?a && ?b ≡ x && y` is not.

**A comparison stops where it must wait** (B6).
Nothing whose type may hang on a part that waits is compared or solved: `D 2 zero ≡ D (dbl ?k) ?H` leaves `?H` if the type of `D`'s second place names the first.
A later place of the same layer is run iff its own type, as written, names no place that waits or was passed over; a telescope that is computed from such a place waits whole.
Of a function type, a variable whose domains wait is passed if the right side's rest, as written, does not name it.
The layers are the arguments of a rigid head, a constructor or an eliminator (motive and cases), the fields of records and record types, the domains and codomain of a function type.
Beneath two calls that were unfolded for want of a blank, the first wait ends the walk, and the folded pair waits.
Two stuck terms have parts only at a type that is read (condition 3).
At the last stage of a horizon a place that was passed over, but for an eliminator's cases, is entered if both sides are stuck on one head, neither that nor the layer's head may come to compute, and the type of one side is read: `size {F ?c} (choose ?c) ≡ size {F 2} (choose 2)` solves `?c`. So a field may tell a blank that an earlier field hides, if its type is read; one with one element at most never does. A no there refuses; a yes counts when the place before has held.

**A term waits for its type** (G1).
Nothing is evaluated before its check has held.
A check whose term is evaluated (a type, a value that a later type names, a `let`'s value) owns the comparisons that it posts.
If one still waits at its end, a *stand-in* of the expected type takes the term's place, and is solved by the term when all have held; never after one has failed.
A part that nothing evaluates has no stand-in: its comparisons are the enclosing check's.
Level equations and universes guard no term.
- G2 **A rule fits a term in hand** before it uses it at another type: that comparison is guarded by itself.
  **A type's faces do not wait**: a type is in use as soon as it is written, so what still waits after its last face, with all means spent, refuses it.
- G3 **On a face where it has its type**, a body that is a bare stand-in is compared as its term, iff the comparisons for which it waits hold as they stand on that face.
- G4 From a horizon on, a stand-in ranges over what its term and type name (a solution or a `let` in them names its support, whatever its size), and over all dimensions and proofs.
  `?m ≡ … ?g …` waits if `?m` stands in the term behind `?g`, or `?g` waits for `?m`.

