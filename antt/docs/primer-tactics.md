# AnTT's primer, the fine print of §4.9 and §4.10: the tactics `rw`, `simp`, `search`, `grw`, `cc`, `omega`, `grind`, `grind_qf`, `hlevel`, `assumption`, `reify`, `first_of`

The short form is `primer.md`, beside this page, under the same section numbers.
Read that first.
A tactic is a name that `Prim` exports, and its call is a term.
There is no language of proof scripts. A tactic acts as a term that takes the right shape wherever it is used.
We read that so: a call goes by its goal, its context and its list alone; it takes no names from a type's binders; and no state passes between calls.
Where AnTT departs from that today is listed in `elaborator/s4-bidirectional-rules.md`, at the head of §4.13.
Linear arithmetic over the native numbers is `omega`; there is no tactic `linarith`, `ring` or `decide` (`primer.md` §6.3).
`rg -n '^#' docs/primer-tactics.md` lists what is here.
The work of one call of any tactic but `hlevel`, `assumption` and `first_of` may take 10,000,000 steps; to elaborate the terms that you write inside the call is not counted.
Past that the call is refused, with exit status 1: "`search` broke off".
`steps n` at the end of the call sets another number: `omega h steps 20000000`, `rw e t steps 50000`.
For `grind` and `grind_qf` it sets the steps of one search, 4,000,000 by default, and only raises the 10,000,000.
A number over 32,000,000 counts as that (for those two, 12,800,000); below the default the call ends sooner, and `search` and those two search less.
It then also leaves out its *last tries*, those that come after all else and seldom serve. As a rule a lone call's refusal says so; that of a `first_of` may not.
With more steps than its default, a call first has its usual counts and 10,000,000 steps.
If that finds nothing, it is made once more, with its bounds raised in proportion, by 3.2 times at most; not a depth of lemmas, nor a `fits` or `parts` that you have changed.
If it is refused for another reason, it still has the last tries that it has at its default.
`rw`, `rw⁻¹` and `cc` are made once, on all the steps.
No higher `--step-limit` gives a call more steps; a lower one stops it sooner, with `ResourceLimit`.
Memory grows with the steps: `cc` and `omega` can pass 4 GiB at the most.
A call runs apart from its declaration: its work does not spend the declaration's step limit, and gains nothing from what the text beside it has computed.
(The calls of one `first_of` share what they compute.)
But where an instance takes a variable that the call cannot name, such as a hidden one, the call is made again, and the declaration pays for the run that was broken off.
To a call, `let h : T = ? in` binds a hypothesis `h`.
No tactic chooses a `_` or a left-out argument from outside its call, as `{n}` of `f` in `f (λ p. rw p)`: write the one that the refusal names.
(But the last term of `rw e t`, checked at what the call left, may solve one.)
Give the call less to do: list the lemma that is meant, state the step in between, or write the term.
A tactic computes the terms that it sees: beside a hypothesis on `count 50000000`, of a recursive `abbrev`, a call is refused once what it computes nests too deep.
(At a plain proposition, such as an order, `grind` and `grind_qf` put such a hypothesis off, and are refused only if the goal needs it.)
Keep the hypothesis out by `only`; or take `abbrev` off the function that the refusal names, and prove what you need as lemmas.
After such a refusal a `first_of` goes on; a call that runs out of the run's stack ("deep recursion") ends it.
AnTT's tests (`crates/antt/tests/primer.rs`) check the snippets and the errors named.

## 4.9 `rw`: rewrite the goal, or a hypothesis, by an equation (for `rewrite`, `subst`)

`rw` is a tactic, a name that `Prim` exports, and a call `rw e t` is a term, checked against the goal `G` it stands at.
With `e : a ≡ b`, every occurrence of `a` in `G` is replaced by `b`, and `t` must prove the result.
`rw e ?` shows the rewritten goal.
Leave `t` out where the result holds by reflexivity: `rw e` is `rw e refl`, and needs no `refl` in scope.
As an argument write it in parentheses: `f (rw e)`, `f (rw e) x`.
Name a lemma without its arguments: `rw zero-add t` finds them in the first part of the goal that fits the lemma's left side, under a λ too.
A lemma about any record `R`, such as `app R a (R.op a b) ≡ b`, fits where `R` is an `abbrev` for a record value and `R.op` has computed, if the part shows `R` itself.
Write them when you want another part.
A recursive call that a fired clause left (`sub n k`, from `sub (suc n) (suc k)`) is printed as a call and is none: `rw` and `simp` fit a lemma to it if nothing else fits.
`search` and `cc` take it only where they would refuse, `omega` at once; `grw` takes the call as it is written first.
All but `omega` take a lemma on `f x ∷ map f l` the same way: `f x` does not say what `f` is, and `map f l` does.
A lemma on `take (suc n) m` can miss the `take 2 l` that a clause has left, and `rw` may take a later place (a known fault): write its arguments, `rw (e, lemma 1 l)`.
Several at once: `rw (e₁, ← e₂, g) t` applies `e₁`, then `e₂` right to left, each once.
`rw⁻¹ L t` takes every equation of `L` the other way.
An entry that is no equation, like `g`, fills an argument that the goal cannot show: a side condition, or a law record.
A listed equation with no arguments can fill one too, and is then not applied.
A side condition that you leave off, `0 < m` or `a ≢ 𝟘`, need not be listed if a hypothesis proves it: `rw` looks for it among the hypotheses, as `simp` does.
That holds for an argument past the end of what you wrote, on which nothing else in the equation depends.
If a lemma proves it and no hypothesis does, list the lemma by its name: `rw (l, zero-lt-suc)`.
A listed function is a rule for that search, and its own premises are looked for in turn.
Not one that ends in a path, which is the next equation: give it its arguments, or call `simp`.
A note names one that was not needed, unless it unfolds there, as an `abbrev` does.
A `_` that you write is not looked for: the goal or the list must settle it.
A level that the equation leaves open is read off the first place that fits; if only a premise is left off, write the level, or list a term that tells it.
With no argument left off that is a last try.
A field of a record proves no side condition until it is listed, `rw (l, r.lt)`.
A call inside an equation of `rw`'s list waits for the match: Lean's `rw [l (by omega)]` is `rw (l omega)`. The first instance of `l` tells it its goal.
Where it is refused as not determined, and in the lists of the other tactics, `cc` too, write `l`'s arguments, or `let h : a < n = omega in simp l`.
A λ as an entry has typed binders, and a pair is bound by a `let` first: `((a, b))` is the list of two.
Beneath a stuck `tcoe`, as in `subst W p (g a)` at an indexed `W`, where `g` isn't a constructor, `rw` and `simp` are mostly refused (`NotYetSupported`): write the family, with `subst` or `ap`.
Under `fcoe` they may find no argument of a lemma: write it.
To leave a premise for later write a hole, `rw (l n ?) ?`, or bind one first, `let h : 0 < n = ? in …`, which serves the other tactics too.
`rw L at h` is the term `h` with its type rewritten.
`h` is a hypothesis, or any other term whose type AnTT can infer, such as an application `(f n)`.
`rw L t` itself rewrites only the goal, never the context.
Both forms spare you a `subst` whose family you would copy from the goal by hand.
Where the GOAL holds what is to go, write `rw e t` for `subst (λ x. …) (sym e) t`.
Where the type of the TERM in hand holds it, write `rw e at t` for `subst (λ x. …) e t`.
(There `rw (← e) t` looks for `e`'s right side in the goal: a variable such as `n` is rewritten everywhere, and with the argument left out the call is refused.)
`rw e at t` asks nothing of the goal, so it also serves where the goal is not yet determined.
As terms, `rw e t` is `subst⁻¹ P e t`, which does not convert with `subst P (sym e) t`, and `rw e at t` and `rw (← e) t` are `subst P e t`.
Occurrences are found up to computation, all at once.
They are looked for in the goal as it computes.
So a term that the printed goal shows may have computed away.
An example is `z ∈ op a b`, where `◌∈◌` unfolds to projections of the pair that `op a b` computes to.
When a term in the printed goal has computed away, write the family yourself, as in `subst (λ x. …) (sym e) t`.
Or carry the proof the other way, `rw (← e) at t`, if the type of `t` shows the right side of `e`.
Definitions that unfold there (§4.11) are opened on the way; but a call of which no clause has fired stays a call and shows only its arguments.
What its clauses build of them is not shown: with `f a zero = a + 1`, `rw e` finds no `a + 1` in `f a m`.
So too at the recursive call that a clause leaves: `length (x ∷ l)` is read as `suc (length l)`, and `rw e` takes `a + suc m` to `b + suc m`.
One that has computed is opened; but one that is stuck again or still a function (`p ∙ q`) stays shut if the term, spelled as in the equation, is in its arguments alone.
That holds for a variable or a call that waits. A constructor or numeral may have been taken apart by a call that has computed: there use `ap`.
`subst P p u` is opened: after a rewrite in `p` or `u` the goal shows its `coe`, so write the family, as in `rw (h, subst_refl P)`.
With `g n m = elim (n + m) […]`, `rw e` finds `a + b` in `g a b`.
Name the definition in the list, `rw (e, g) t`, to open its calls at once, and to look into the clauses of one that waits; that opens nothing where `g` does not unfold.
A lemma's blanks are found at the outermost call as written.
With `go-eq : (r : List ℕ) (a : ℕ) → go r a ≡ a + sum r`, bare `go-eq` fits `go (x ∷ l) 0`.
For the `go l (0 + x)` that it computes to, write the argument: `rw (go-eq l)`.
`rw` looks inside a variable or a stuck call of a record type: by `e : p.x ≡ k` it takes `f p` to `f record {x = k; y = p.y}`. `simp` leaves `p` whole.
So at `Inv p p.x` it refuses `rw e t` with `t : Inv p k`: write `rw e (rw e at t)`, or `simp e t`.
If the record cannot be rebuilt so and nothing else is left to rewrite, `rw` opens every call that takes it whole and unfolds there; failing that it leaves records whole.
The type of another term may tie an occurrence to the old term, as `d : D n` ties the `n` of `Q n d`.
`rw` leaves such an occurrence, rewrites the rest, and says so in a note; it refuses if none is left to rewrite, or if finding them takes too long.
Before they refuse so, `rw` and `simp` keep each call as written, rewrite in its arguments, and say so in a note.
The refusals of `rw` (`RewriteNoOccurrence` and the like) say what was looked for and what to try.

```antt
t1 : (n : ℕ) → suc (zero + n) ≡ suc n
t1 n = rw zero-add refl

t2 : (n m : ℕ) → n ≡ m → suc m ≡ suc n
t2 n m p = rw (← p)

t3 : (P : ℕ → Type 0) (n : ℕ) → P (zero + n) → P n
t3 P n h = rw zero-add at h

-- for `subst (λ x. P x) (sym (zero-add n)) t`
in_the_goal : (P : ℕ → Type 0) (n : ℕ) → P n → P (zero + n)
in_the_goal P n t = rw zero-add t

-- for `subst (λ x. P x) (zero-add n) (f n)`
in_the_term : (P : ℕ → Type 0) (f : (m : ℕ) → P (zero + m)) (n : ℕ) → P n
in_the_term P f n = rw zero-add at (f n)
```

## 4.10 `simp`, `ruleset`, `search`, `grw`, `cc`, `omega`, `grind`, `grind_qf`, `hlevel`, `assumption`, `reify`, `first_of`

### `simp L t`: rewrite by all the equations of a list, until none fits

`simp L t` rewrites the goal by all the equations of the list `L`, wherever one fits, again and again until none fits; `t` must prove what is left.
A path between types is not applied where the goal is that type, or holds it under `→` or `×`: there write `rw`.
A call that is applied further, `f k` in `f k x`, is rewritten only if nothing else is, or if a bare `simp L` would fail; not where `f k x` computes, nor if such steps go on and on: there write `rw`.
Use it when you know which lemmas a step needs and do not want to work out their order, their arguments or how often each applies.
`rw` applies each equation once, in the order written, at one instance.
`simp` goes from the innermost place outward, and takes the first equation that fits: unmarked ones in the list's order, then those marked `←`, then `↔`.
After an inner step a marked one may come first.
An equation fits up to computing: at `P ([] ++ [])` one on `P (l ++ l')` fits, and so does one on `P []`.
Where two fit, list first the one that leaves the simpler goal.
A lemma that shows an argument only under a λ, `→` or `×` comes after the others that fit. To have it first, write that argument, `simp (l x, L) t`, or call it alone.
`simp L ?` shows what is left, with definitions opened on the way to what was rewritten; `x ≡ y` may be shown as `Path A x y`.
Where that is `x ≡ x`, leave `t` out: `simp L` closes what is left by reflexivity, and says what is left if it does not hold so.
As a last try it closes a goal in which nothing fits too, if `refl` does, and what is left as `Unit` or a record of such.
As a rule it does neither after a search was cut short or two instances fitted.
Nor does it take `refl` at a path that may be a loop: in a universe, or in a type such as the circle (not in a quotient or another truncation).
Nothing else is closed for you.
Beside an `↔` entry, a listed lemma that ends in no path rewrites each instance of its statement to `Unit`.
Not one whose statement applies a function argument under a binder, as `∥ ((x : A) × f x ≡ f a) ∥₁` does: write that argument, `simp (L, lemma f)`. If it is the goal, `search lemma` serves.
The list `L` is `rw`'s list.
The list can hold lemmas by their bare names.
The list can hold `← e`, if `e` ends in `≡` or `↔`.
The list can hold local equations.
The list can hold entries that fill an argument that the goal does not show.
A listed term of a declared record type, also from a set, ties a lemma to that term: beside `pos_one : Pos 1`, `g_eq : Pos n → g n ≡ n` rewrites `g 1` alone.
List `h : Pos n` too; if the goal binds `h`, or a listed lemma proves it, write `simp (g_eq pos_one, g_eq)`.
A lemma's `⦃x⦄` that the place does not show is a listed term of its type, or else is looked up.
It is not looked up to fit what an instance unfolds to at a proof of a negation, at `Unit`, a type with no index and no constructor in its whole block or a record of such.
There another place, or another value, may be taken.
(`refl` mostly closes such a goal.)
So in `search`, and in `rw` where the entry leaves its type open or stops at an explicit argument before it.
`cc`, `omega`, `grw`, `grind` and `grind_qf` look it up too. None takes a listed term over an instance that fits: write it in its place, `lemma a ⦃x = t⦄`.
`simp` does not look it up for a call that has no explicit argument yet and lacks one in `⦃ ⦄`.
If the goal reaches the instance by another road (`∣ a * b ∣` at `ℝ`, a sum's `+` under its λ), `simp` and `rw` find it in a last try.
If other entries rewrite and `simp` has a last term or `at h`, write an argument that tells the lemma's type, `abs-mul x _`: blanks alone tell none.
So too if the lemma's side shows the instance only under `¬`, `→` or `×`: `not-le {a = x}`.
Where what you wrote tells its type, as in `lemma a`, it is looked up as in any term, or the entry is refused; so too by `rw` and `cc` at the first arguments of a bare `lemma`.
To take it from the goal, write `⦃x = _⦄`; `rw`, `simp`, `search` and `grind` then take a listed term too. For `grind_qf` and `assumption` write the term.
So with `if_pos : {p : Type 0} ⦃h : Dec p⦄ → p → …` write `rw (if_pos ⦃h = _⦄ hp)`, unless the instance that fits is the goal's.
`simp`, `search` and `grind` still match one that comes after `a`, and `rw`, `grw` and `omega` one behind an explicit argument that you leave off.
`omega` and `grw` also match those of a declaration's bare name.
For `hlevel` and `assumption` write the term, `lemma a ⦃x = t⦄`: they do not look up a `⦃x⦄` that comes after what you wrote.
If no instance fits and nothing depends on `x`, `simp`, `search`, `grind`, `grind_qf`, `omega` and, behind an explicit argument that you leave off, `rw` also take an unlisted hypothesis of its type.
(At an `instance abbrev` whose fields have computed, `search`, `simp`, `rw`, `omega`, `grind` and `cc` go by the types of the terms in the goal.)
One such entry is a side condition's proof, such as `h`.
A side condition's proof can also be a function such as `hf : Injective f`; `rw` takes it unlisted, since in the list it would be an equation.
Another such entry is a law record.
Another such entry is a decision procedure `dec`; where the equation's other side names a declared one, write it as the argument, `simp (l dec) t`.
A lemma may be given its first arguments only, and a record's field may be listed, `simp (lemma x, L.law)`: the arguments after those, implicit or not, are found for each instance.
(So are one that comes before a written one and a level that the entry's type names.)
A level that a lemma names only in joins, as `κ` in `ℓ ⊔ κ` where `ℓ` is found, is tried at 0 if that fits, and else at the level of the whole join.
An argument that the lemma's side shows only under a λ (`b` in `λ x. … b x …`) is found too; at `b (suc x)`, `b x x` or `b a` write it, `simp (lemma s a b) t`.
Both match a function up to η: a lemma about `F op` fits at `F (λ a b. op a b)`; one about `F (λ x. g (f x))` does not fit at `F g` (with a `_` that you write under that λ it may).
So too a record: one about `g (x, y)` fits at `g p`.
`simp (fun_ext h)` does not fit a bare `f`: bind it first, `let e : f ≡ g = fun_ext h in simp e`, or call `rw`.
It rewrites under binders too (`λ n. n + zero`), which `rw` does not where the instance names the bound variable.
`rw` rewrites in the cases of a stuck `elim`, and `simp` only where its own rounds fail: with `add n (suc m) = suc (add n m)`, `rw p` finds `a` in `add a (suc m)`.
Once `simp L t` has rewritten something else it stops before such places, and before calls that are applied further.
`simp L (simp L t)` and `simp L at (simp L at h)` go on there, and so does `simp L`.
`simp` goes through all that an instance at a closed type (a dictionary at `ℝ`, a library's `volume`) unfolds to, so beside a large one a call on a small goal may run out of steps.
Such an instance is cheaper for all tactics if its laws are constants of their own, and its large data stands behind names.
Past 100,000 steps `simp L` with no last term at first looks nothing up inside an argument in `⦃ ⦄`; if that does not close the goal, it begins anew.
It does not do so under a `steps n` below nine tenths of the default.
A side condition is also proved by `refl` where it computes, by `simp` itself with the same list, and by a hypothesis of its type, listed or not.
One that is no equation, like `k ≤ suc k`, is searched for: list the lemmas that prove it (`le_step`, `le_refl`), or a set that holds them, and `simp` applies them backward.
That goes three deep at most, and 200 lemmas in all.
Commutativity is safe in the list: it is applied only where it makes the term smaller, so with associativity and left-commutativity both sides of an equation are sorted alike.
But a recursive call that a clause has left, once the goal has computed, ranks otherwise than the same call written out: there leave out the commuting lemmas, or state the clause's equation.
Three kinds of loop are refused after a few rounds, and the refusal names the equations.
The first kind of loop is an equation that puts back the very term that it rewrote, three rounds running (eight, where it fits last of all).
Examples of the first kind are `g x ≡ g (g x)` and `← (zero-add x)`.
The equation `← (zero-add x)` turns `x` into `0 + x`.
The second kind of loop is a set of equations that undo one another within eight rounds.
The third kind is an equation whose result always holds an instance of what it rewrites, `f x ≡ g (f (h x))`, applied to its own result eight rounds running.
The first and the third are rules of thumb, and may refuse a list that would have come to rest.
Take the named equation out of the list and, if the proof needs it, apply it by hand.
(`rw` rewrites every instance at once, which may not be what the proof wants.)
Any other that goes on being applied to its own result, such as one with a side condition or `f x ≡ pred (f (suc x))`, goes on until the call breaks off (the head of this page).
The refusal names the equations of the last round.
Take such an equation out, and apply it by hand.
`simp L at h` is the term `h` with its type rewritten; as for `rw`, `h` may be an application in parentheses, and the form asks nothing of the goal.
Where the goal and the proof inside state one thing in two ways, rewrite both: `simp L (simp L at h)`.

### `simp` and the native numbers: numerals, `toward_suc`, `toward_numerals`, `unary_clauses`

With the native numbers (`"native-extensions": ["nat"]`) a numeral is a single term.
`simp` does not read `5` as `suc 4`, so `add-suc : n + suc m ≡ suc (n + m)` is never applied at `x + 5`: round after round it would take the numeral apart.
The refusal, or the note on equations that were never applied, says which equation this kept out.
`rw add-suc` does read `5` so, once for each use.
So does a lemma that proves a side condition of `rw` or `simp`: `zero-lt-suc` proves `0 < 7`.
`native.Numerals` (in `lib/native`) has the laws for small numerals, `add-one : n + 1 ≡ suc n` up to `add_eight`, and `sub-one`, and three sets for `simp`.
`simp toward_suc t` takes `n + 1` to `suc n`, and so on up to `n + 8`: each numeral has a law of its own.
`simp toward_numerals t` takes `suc n` to `n + 1` and brackets sums to the right, so numerals at the right end add up: `suc (suc (n + 3))` becomes `n + 5`.
It can make a goal harder: a proof or lemma stated with `suc` no longer fits it, and a function that matches on `suc` does not compute at `n + 1`.
Those two undo one another: list one, never both (`simp` refuses the pair at `n + k` and at `suc n`).
The third, `unary_clauses`, holds `toward_suc` and the other clauses by which `+`, `-`, `*`, `^`, `min` and `max` compute over unary numbers (`add-suc`, `sub-zero`, `mul-suc`, `pow-suc`, …).
A native operation computes only at literals, so `a + suc n` is stuck.
Where a proof is refused for that, `simp unary_clauses t` rewrites the goal as it used to compute, and `simp unary_clauses at h` the type of `h`.
`a + 9` stays, since the laws end at 8, and so do `2 + a` and `a * 2`.
The set's laws of `+`, `-` and `*` go by the second argument. For the first, list `zero-add`, `one-add`, `suc-add`, `zero-sub`, `zero-mul`, `one-mul` or `suc-mul` beside it.
Like `toward_numerals`, `toward_suc` and `unary_clauses` can make a goal harder.
They rewrite every `a + 2` that they meet, so a proof stated with `a + 2` no longer fits the goal.
Then rewrite the proof too: `simp unary_clauses (simp unary_clauses at h)`.

### Which equations a `simp` used; `ruleset`, a named list

A note on the declaration names the equations that were never applied, so you can shorten the list.
A call may serve several cases: a note about only some of them says so. Keep an entry that any case uses.
A set counts there as one entry. It is named if it has equations and none was applied, no lemma of it proved a side condition or filled an argument, and none of its definitions unfolds here.
To see which members of a set a call used, ask `antt info FILE:LINE:COL` at the word `simp`.
The command `antt info FILE:LINE:COL` prints the entries that the call used, in the list's order, and the listed definitions that unfold there.
In the printed entries, a set's members stand in the set's place.
The command prints these entries as a list to write instead, such as `(zero-add, ← lemma, h)`.
(It is not run.
A member is shown by the name that your file has for it, else by its whole path, as it is where a variable hides the name.
If a `use` line applies a lemma's module, the path comes with those arguments, instances too, if they are short and can be written there: `c.M.lemma {ℓ}`.
Inside a `mod _` block that declares it a list reads such a path as a term, and opens no definition by it.
A call that serves several cases, as in a catch-all clause, may show a list for each, with `∣` between them: keep the entries of all.)
A list that you use often can be named, at the top level of a file or of a `mod` block: `ruleset nat_laws = (zero-add, add_assoc, ← lemma, other_laws)`.
Its entries are bare names of declared lemmas or constructors (perhaps marked `←`), of definitions to open, or of other sets.
A set is its list and nothing more.
A call with the name of a set in its list does what the same call does with the set's entries written there.
This holds in any tactic.
So `omega`, `grind` and `grind_qf`, which refuse an entry marked `←`, refuse a set that holds one.
Nothing is asked of a lemma where the set is declared.
So a lemma that `simp` cannot take is met only at the call.
There it is passed over, with a note only if the list writes it, or refused if it is marked `←`, has a level of its own, or the list holds no equation.
A `use` line brings the name in like any other, and it stands beside your own entries: `simp (nat_laws, h) t`.
A `pub` set lists only `pub` names.
In a named block it is refused where parameters stand, those of the file's own line too, and so is any set in a `mod _` there: declare it further out.

```antt
t4 : (f : ℕ → ℕ) (n : ℕ) → f (zero + (zero + n)) ≡ f n
t4 f n = simp zero-add

t5 : (P : (ℕ → ℕ) → Type 0) → P (λ n. n) → P λ n. zero + n
t5 P h = simp zero-add h
```

### `simp` with a lemma that states `A ↔ B`

A lemma that states `A ↔ B` goes into the list too; `rw` does not rewrite by one.
(`A ↔ B` is the pair of functions `(A → B) × (B → A)`, and any entry that ends in such a pair counts.)
The bare name of a `where` function `l` that takes arguments does not: give it one, `l _` or `l {k = _}` (a known fault).
`simp` puts `B` for an instance of `A`, and `← e` puts `A` for `B`.
It does so at the goal itself and wherever `→`, `(x : A) →`, `×`, `¬` and `↔` lead from there.
In an argument of anything else (`∥ A ∥₁`, `Dec A`, `F A`) it does so only if the list holds a congruence `(X ↔ Y) → (F X ↔ F Y)`.
`std.Logic.Iff` has those for `∥◌∥₁`, `Dec` and `∨₁`: `Iff.trunc`, `Iff.dec` and `Iff.or`.
It does not in a domain or a field that something after it mentions.
The rest is as for an equation: arguments are found, side conditions are proved, `simp L at h` rewrites the type of `h`.
A goal `A ↔ B` whose two sides come to one type is closed by `simp L Iff.rfl` (after `use std.Logic.Iff`).
Not if an entry that rewrites an implication, as `(A × B → C) ↔ (A → B → C)` does, fits one of the goal's halves, `A → B` and `B → A`.
Then list a lemma `(A ↔ A) ↔ Unit {0}` and call `simp L` with no last term; if that fails too, write `simp L search`.

```antt
t5_iff : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n)
    → ((n : ℕ) → Q n → Q (suc n))
    → (n : ℕ) → P n
    → P (suc n)
t5_iff P Q e h = simp e h
```

### `search L`: prove the goal by applying lemmas backward

`search L` proves the goal outright, by applying lemmas backward: the hypotheses, the lemmas of `L` and the members of the sets that it names, their premises proved in turn, at most five deep.
It has a second bound: a search stops after 1,000 lemmas have fitted (a way to a middle term counts ten). A refusal says which of the two it met.
A call sets either after its list, in any order: `search L depth 7`, `search L fits 2000 depth 7`, `search depth 7`.
A third bound, `parts n`, is for a goal that is a record or a pair and that nothing else proves: how many levels of its parts are then searched for by themselves. `parts 0` spares that search.
That search is made only if no field's type depends on an earlier field.
A fourth, `steps n`, sets what the call's own work may take (not the terms written in it), in place of 10,000,000.
Past it the call is refused; a lower `n` can change the proof.
It also shrinks the later searches of a `grind` that `search` calls, so a cap far above what the proof takes can lose it.
The count is AnTT's own and moves with its evaluator, so a number close to a proof's cost can fail after an upgrade.
`depth`, `fits`, `parts` and `steps` are words only there (`steps` also at the end of the other tactics' calls), with a numeral after them. A lemma may have such a name.
The word is refused if it is also a part of an operator in scope, or, after `at h`, a name: to mean that, put the call in parentheses; to mean the option, rename the other.
A deep search often wants both: 60 steps by a lemma of two premises, each found by a lemma, meet the 1,000 at `depth 61`.
They are found at `depth 61 fits 2000`, or `fits 4000` where the premise that recurs comes second.
`fits` below 1,000 also lowers in proportion, to a tenth at most, the steps of the later searches, the parts and `omega`, and what is yielded forward: `fits 500` has half of each.
For a fact about each row of a long written list call `hlevel (nil, cons, lemma)`, which has no depth: `search` can break off from some 2,500 rows.
A very large bound can spend the call's 10,000,000 steps before the later searches begin, and so lose a proof that the default finds.
At `depth 0` no lemma is applied, unless the list has `arith`.
A lemma that ends in a variable of its own, as `{P : Type 0} → … → P` does, is never applied: apply it by hand.
It enters a function type, but not `(i : 𝕀) → A`, and it closes a goal by a listed term, `refl` or a hypothesis, in that order.
A hypothesis counts whether or not it is listed, unless the call begins with `only` (under `omega`, below).
The hypotheses, here and for `simp`'s side conditions, are the variables that you could write where the call stands.
In a `do` block the result of a nested `(← a)` above is one too.
While its goal is not yet known, a call waits for it, to the end of the clause's right side at most: `(_, omega, refl)` is fine.
A call waits so in the last argument of `rw` and `simp` too.
In an entry of `rw`'s list it waits for what the match finds; in another tactic's list, `cc`'s too, it is refused: write the term there.
A `_` in an entry, `law a _ h`, is an argument that the tactic looks for; `grind_qf` and `assumption` do not look.
A premise is another matter: for `law a b _`, `cc`, `grw` and `assumption` want the proof written, and the others, `grind_qf` too, look for one.
`rw` takes it from its list alone; leave the premise off, `law a b`, and it looks among the hypotheses too.
A `_` under a λ of the entry is refused, unless `rw` or `cc` find it in the side that they seek; so is one in an entry that holds an `unfold … in` or a hole, but for `rw`: write the term.
So is one under a face that the entry itself writes, unless that face holds already.
At the argument on which a recursive call recurs, or before it where no other call changes the argument, only `rw` and `cc` look for a `_`, and not always: `cc` takes one instance.
Where it is refused, write the term.
While the type of a hypothesis is not yet known, `search`, `omega`, `cc` and `grind` wait, wherever they stand.
In `k (λ h. search) p`, where `p` decides the type of `h`, the call is made once `p` is read.
So do the other tactics: `k (λ h. rw (law, h)) p` is fine, and any hypothesis may prove a side condition of `rw` or `simp`.
They do not wait for the value of a `let y : P = _`, and cannot use `y` while it is open: write that value.
If the type is still open when the clause's right side ends, the call is refused, and names the blank to write.
Only `rw`, `simp`, `cc`, `omega` and `hlevel`, at a goal that is a statement, go by what is known.
A note names the hypotheses that were open (the first four).
At a path, after `at`, and where the goal may hold a value, `rw` and `simp` then take no side condition from the hypotheses: list it, or write the blank.
`simp` at a goal is refused if an entry holds a blank from outside its list, and so is `rw … at h` or `simp … at h` if `h` is a value.
Such a call comes after all other text that may still tell that type; if several such calls wait on one another, the first is refused: write the blank that it names.
Inside another call's list it is refused if what is open is a `_` of that list: write it.
So write the witness in `(w, grw L t)`, and the type of a binder that a call has to see.
With the type written out the call might find another proof: if the hypothesis is meant to serve, annotate its binder, `λ (h : T). …`.
In a signature, a `data` or `record` declaration, a `mod` or `open` line, and an `abbrev` or `unfoldable` body, a call waits until its goal and all variables around it are known.
If something is still open at the end, it is refused: write the blank that it names.
Not so in the `where` block of a plain definition, which goes by the rule above, or in a body that still has a hole: there the call is made, with a note.
The hypotheses are taken with the last bound first.
A variable bound as `_` is not one of the hypotheses.
An implicit argument that you have not bound is not one of the hypotheses, unless it stands in the part of the goal that the call enters (a known fault).
An instance argument, `⦃m : C⦄`, is one even so, here and for `assumption`, `omega`, `grind`, `grind_qf`, `cc`, `hlevel` and `simp`'s side conditions.
The variable that an enclosing `elim` matches is not one of the hypotheses, unless the motive of that `elim` is written with `as`.
A clause's induction hypothesis is not one of the hypotheses.
So `search` writes no recursive call: write `f n` yourself.
A `where`-bound function is no variable, and no hypothesis: write it by name too.
Where all that finds no proof, the fields of a hypothesis or of a listed term that is a record or a pair are tried too, after the hypotheses, and their fields: `c.before.inv`, `h.0`.
That goes as far as 64 deep and 128 records, and 128 more with labels and no name; `Unit`, `Lift` and their like are not counted. It skips a field that is private to another module.
Privacy binds what a text writes: by other roads a tactic's term can still hold such a field.
A field that its record opens, `open p use *`, counts as part of that record; if the bound is met, what is near gets as many again.
It enters no other field that is a declared record with a type or a family of types in it, such as a model with its laws: list the fact in it, `search (g.model.small)`.
A field `ℕ → ℝ` counts as a family, and one of type `ℝ` does not.
A field closes a goal of its own type. One that is a function is not applied as a lemma: for that, list it, `search (c.before.up)`.
It breaks off after 1,000,000 steps, and says so: to see what a field says may take much computing.
The count is read between fields: one field that computes very long runs on, and ends the call with "`search` broke off".
It cannot look behind a definition that does not unfold where the call stands: the refusal names that definition.
"Last bound" goes by the places in your text.
A goal may list its context in another order than the places in your text.
For example, take `f : (n : ℕ) → ℕ → Fin n → ℕ` with `f n q fz = q` and `f n q (fs {n = m} i) = ?`.
In this example, the goal lists `m`, `q`, `i`, then `n ≔ suc m`.
In this example, `search` tries `m` before `q`.
It rewrites only in a late search, which is described below.
A listed term of a record type fills a lemma's argument of that type, and as a rule the lemma is then taken at such terms alone.
To keep the lemma whole, leave the term out of the list, and bind it by `let` if it is no hypothesis.
A lemma on `suc n` fits a native numeral in a later attempt, which uses no hypothesis's fields and rewrites nothing: `Q 7` follows from `(n : ℕ) → Q (suc n)`.
In another such try `refl` settles an argument: `never : (x : A) → C s ≡ C x → ⊥` is taken at `s`, and `(x : A) × (f s ≡ x)` is proved.
An argument of a lemma that its conclusion does not show and on which a premise depends (transitivity's middle term) is taken from a hypothesis or a listed term that proves a premise which shows it.
A listed lemma counts as such a term if it takes no argument and has no level parameter of its own.
If what proves the first such premise leads nowhere, the later premises that show the argument are looked to in their turn, in a late search of its own.
Until it is known no lemma is tried at such a premise, and all this is done only when a search without it has found nothing.
A level that only a premise or the type of such an argument shows, by itself and under no binder, is taken in the same way; else write it, `lemma {1}`.
A lemma about a λ over its own `f`, `P (λ x. sin (f x))`, fits a goal `P sin` only in the last try, and not under `steps n` below the default.
At data, in a signature or an `abbrev`, for a variable or a field, and where the proof needs fields or `omega`, write `P (λ y. sin y)`.
An argument that a lemma's conclusion shows only under a binder, like `n` in `Good (λ w. p n (f w))`, is read when every search before it has found nothing.
So is a level that only the type of such an argument tells: `ℓ'` of `→_prop : {A : Type ℓ} {B : Type ℓ'} → IsProp B → IsProp (A → B)`.
That search breaks off after 1,000,000 steps, and says so.
If it ran out of `fits` or steps at the call's own goal, having fitted one lemma to a type like `IsProp T` both whole and inside, it is made once more, in a later attempt, without the second fit.
As a last try, such an argument is read behind a premise in `⦃ ⦄` too, if the look-up finds that.
After that it is read behind any premise, an instance is looked up there, and `g (f x)`, `(f x).0` and `f x i` fit `F (x + 1)`, `(F x).0` and `F x 0` where `F` does not unfold.
That is one search, not at data, but for families with indices and types that don't unfold, and as a rule none in a signature, a type or an `abbrev`; the refusal then says so.
A law does not fit so where one of its types is a proposition, `Unit` too: apply it by hand.
A refusal may name the depth or count at which that search stopped.
A field of a hypothesis or of a listed term that is a record settles a lemma's middle term too, in a search that is made after those.
Then a goal or a premise that is a record or a pair is proved by its fields, each in the same way, one lemma lower: `(a ≤ b) × (b ≤ c)` from `p` and `q`.
That is done only when every search before it has found nothing, so a hypothesis or a lemma that proves the record whole goes first.
It breaks off after 1,000,000 steps, and says so; and it is not made where the search with the fields has broken off.
A field on which a later field's type depends is taken as a lemma's middle term is: `(n : ℕ) × P n` is proved from `h : P k`, and nothing is guessed for `n`.
A record with a field that is private to another module is not proved so: you could not write its value either.
Where the goal itself is a record, a refusal names the fields of which no proof was found: `.hi`, `.1`.
`simp`'s side conditions are not proved so.
A listed lemma with one premise that shows all its other arguments, such as `and_l : (a b : Bool) → T (a && b) → T a`, is also run forward.
So is, as a last try, one whose other premises stand in `⦃ ⦄`, if they are listed or the look-up finds them.
It is applied to each hypothesis, listed term and field that its premise fits, and to what that yields: so `search (and_l, and_r)` proves `T a` from `T (a && b && c && d)`.
That is a late search of its own. The walk yields at most 64 facts, at most `depth` lemmas deep, and the search after it has its own `depth`.
A fact so made is as a rule left out, at every goal, once matching or comparing it takes over 50,000 steps, as a list of `2 ^ 63` elements would: to keep it, write the lemma applied in the list.
Only what is bound where the call stands is run forward: bind the hypothesis, `f t = search L`, rather than leave the `→` to `search`.
In the last search but one a path between two applications of one constructor is proved by its arguments' paths: `Cold (back s) ≡ Cold s` from `back_is : (n : ℕ) → back n ≡ n`.
Not where a later argument's type depends on an argument that differs. Each constructor counts as one lemma toward `depth`.
A numeral of the native `ℕ` counts as an application of `suc`: `suc a ≡ 5` follows from `a ≡ 4`.
After those, a goal or a premise that nothing else proves is rewritten by the equations of the list, and what is left is proved in the same way.
With `back_is : (s : St) → back s ≡ s`, `search back_is` proves `(back record {x = 7; k = k}).x ≡ 7`, and `search (back_is, le_refl)` proves `Le (back s).x s.x`.
The equations are the entries whose types end in a path `a ≡ b`: lemmas, a set's members, listed hypotheses.
Each is read from left to right, or from right to left if it is marked, `search (← e)`. As a lemma it is still applied as it is stated, whichever way it is marked.
They rewrite as `simp` does: wherever an instance stands, all together, until none applies, and under `simp`'s tests for what would never end.
But `search` takes no lemma whose instance the goal reaches by another road: write an argument that tells its type, `search (abs-mul x _)`.
An equation that fits its own result again, like `f x ≡ f (f x)`, is left out of the rewriting once it has looped.
An equation's premises are proved by the same search, with the same list: `i < length l` of a lemma about reading `l` at `i`.
The whole rewriting counts as one lemma toward `depth` and `fits`. What is left, and the equations' premises, are proved one lemma lower.
Each premise that is searched for takes one more from `fits`.
No entry is taken there as a definition to open: for that, `simp`.
Hypotheses are not rewritten: `P 7` is not proved from `h : P (back s).x`. A hypothesis that is a path rewrites only if it is listed.
A goal is rewritten as far as the equations go, which may be past a hypothesis that it would have met half way.
A function type is entered first, so its argument is a hypothesis for the equations' premises.
A goal that is not at rest after 64 rounds is left as it stood, and the search goes on; the refusal, or a note, says so.
That search breaks off once it has taken 1,000,000 steps, and says so. That is looked at between lemmas and between rounds, so one long round may pass it.
It reads under binders for an argument that a lemma shows only there when the call would be refused.
Where no proof is found, a note names each entry that ends in a path and by which nothing can be rewritten, with why. A marked one is named in any case.
The side that would be looked for is a bare variable; or the path lies over a line of types that varies.
Or that side does not show an argument on which something later depends, or shows it only under a binder.
Only entries written in the call itself are named, not the members of a named set.
An equation over a record of laws is listed applied to the record, `search (unit_l MM)`: in `search (unit_l, MM)` the constant `MM` is a lemma.
Where an equation fits a part of the goal and was not applied, a refusal names it and the premise of which no proof was found.
Not at a goal that is a function type, nor of a premise that mentions what the goal itself binds. It shows what the goal was rewritten to.
Put `arith` (`Prim.Native.Nat.Arith`) into the list, or into a set of it, and `search` tries `omega` after its two cheap searches and before the dear ones.
It does so at the call's own goal or a part of it, not at a lemma's premise.
So `search (my_lemmas, arith)` proves what `omega` proves there at its first try, in three million steps.
If that fails, `omega` is asked again, with those of `my_lemmas` that are rules or lemmas at an atom (below).
If all that finds nothing and the call's own goal is a path, congruence closure is tried next: from `p ≡ P y` and `p ≡ P w`, `search` proves `y ≡ w`; from `k ≡ A`, `0 ≡ code_of k`.
It goes by the hypotheses and the entries of the list that are paths as they stand, and by the fields of those that are records.
After all that, if the list holds `arith`, it asks `grind` with that list; a refusal then quotes `grind`'s too.
That has 2,000 steps for each of `fits` (4,000,000 at most), and instances no deeper than `depth` (5 at most).
It does not ask `grind` at a goal such as `ℕ` or a list.
At a record or a pair that holds no data, that comes as a rule before the search for its parts.
It asks sooner, right after the search with the fields, where the goal is plainly a proposition.
Those are orders, equations in ℕ or other data that is plainly a set, indexed (`Vec n`) or not, truncations, `⊥`, and records and functions of such.
It does not ask sooner in a signature or an `abbrev`. Text that computes with that proof, such as a later `refl`, goes by `grind`'s.
A hypothesis that computes very long then costs `grind`'s share of the steps, and a refusal says so.
At a goal whose proofs differ, such as a type variable or a sum, `grind` picks one: `f 0` for `A` from `f : ℕ → A`.
The closure is `cc` cut short: where a term computes long, a listed lemma leaves an argument open, or its last steps are wanted, `cc` may still prove what `search` does not (see `cc` below).
The closure is not tried at a lemma's premise, nor under a binder that `search` enters: bind the hypotheses, `f p y w m r = search`.
A term of the goal, of a hypothesis or of a field that computes very long can then end the call with "`search` broke off". That message gives the ways out, and what the searches had come to.
After the closure `search` looks for a proof of an empty type, from which any goal follows: `⊥` in reach or in a field, or `¬ Q` beside `Q`.
The rewriting, the closure and this look are left out once one of the later searches has broken off.
Neither this look nor the look into fields sees a hypothesis under a binder that `search` enters: for `(A : Type 0) → ⊥ → A` write `f A b = search`.
An empty type is a data type with no constructor and no parameter, index or level parameter; a listed lemma that ends in one is applied too.
A refusal says whether it met a bound, and which lemmas fit the goal.
If none fits and the goal is no path, it names the listed lemmas that end in the goal's relation and lack arguments: give the one that you meant its arguments.
"Not every way was tried" means that a walk over the facts, a rewriting or a tactic that it asked was cut short, that a listed record settled a lemma's argument, or that `parts 0` left a search out.
`search` with no list uses the hypotheses alone.
Among arguments the name takes nothing: `f search x` gives `f` two arguments. With a list or an option write `f (search L) x`, `rw p (search depth 7)`.
An operator after a call ends it: `rw p ∙ q` is `(rw p) ∙ q`. One that begins an argument does not: write `rw p (⌈ k ⌉)`.

```antt
t6 : (P : ℕ → Type 0) (step : (n : ℕ) → P n → P (suc n)) (base : P zero) → P (suc (suc zero))
t6 P step base = search

t7 : (a b : ℕ) → a ≡ b → some a ≡ some b
t7 a b p = search some_path
```

### `grw L t`: rewrite by a relation such as `≤` or `⊢`
