












































































































































































    a : A
    A : Type ℓ
    go (suc m) e = (m, e)
    go : (k : ℕ) → half n ≡ k → (m : ℕ) × (half n ≡ suc m)
    go zero e = absurd (h e)
    hu : IsUnit ◌⊓◌ u
    u : A
    → (s.cut ≡ false) × (s.dark ≡ true) × ((s.moved ≡ true) ⊎ (s.held ≡ true))
    → light s ≡ on
    ◌⊓◌ : A → A → A
    𝓜 : IsMeet A ◌⊓◌
   `rw e ?` shows a rewritten goal.
   A message may write out implicit arguments and levels beside such an argument, and says that what it shows does not paste back.
   Before you split cases by hand, try `grind_qf` (§6.9).
   Bind the implicit arguments too, each by its own name, the one in the signature.
   For a goal of record type write the skeleton with a hole per field, `record { mp = ?; mpr = ? }`.
   Need an intermediate fact?
   One that the clause does not bind is marked "(not in scope)" in the context: you cannot write that name at the hole.
   Probe candidates with `{! e !}`.
   State it as a small helper with a signature above its use.
   When a goal mentions a definition, read its clauses, split on what it splits on, and name it on your `unfolding` line if the proof has to compute with it (§4.11).
  "Accepted" means that this term is well typed. That the term is your text rests on AnTT's elaborator. To be certain of a statement, read this print of it and of the definitions that it names.
  "did you mean `le_trans`?" after it is a guess: the one name at hand that is nearest to yours, at most two edits away (`leTrans`, `le-trans`, `le_trnas`).
  (`hlevel`, `assumption` and `first_of` have no such count.)
  (`is_zero n = elim n [ … ]` is refused: `refl` is held to `n ≡ zero`.)
  (A clause over a path CONSTRUCTOR is another thing: `primer-cubes.md`.)
  (As a catch-all the exact spelling is mostly refused: §4.5.)
  (The examples of this one are in `crates/antt/tests/omega.rs`.)
  (The tuple pattern of a λ or a `let` holds names alone: there, bind another name and take it apart with `elim`.)
  `(x : A) × P x → Q` is `((x : A) × P x) → Q`, unlike Lean's `∃ x, P x → Q`.
  `?ℓ3` is read so where a level is written.
  `A →` wants a λ.
  `bound` goes under `+`, `*` and `pred`, and under nothing else: not under `-`.
  `data record deriving module where use mod pub package open as unfoldable abbrev axiom unfold unfolding`,
  `elim t as P Q [ … ]` has a motive for each type of the block, in declaration order, and cases for each constructor of each type, or a catch-all; a nested pattern names no hypothesis.
  `eq_of_all_below 256 f g refl` ends in `f i ≡ g i`, for functions into ℕ. For pairs, nest `all_below`.
  `from` is not reserved: it is a word only where it begins an import (§4.8).
  `grind_qf` makes the case splits on `Bool`, enums and `Option` that the goal's code needs (§6.9).
  `grind` reads such an `e : Id …`; for `omega`, `cc` and `grind_qf` list `id_to_path e` (`std.Identity`), or state a path `k ≡ …`.
  `grw (bound, le-pred_of_lt h) (le_by_compare _ _ tt)` proves `a + 1 < 256` from `h : a < 100`.
  `grw` puts the bounds in, and its last argument proves the order between numerals that is left (§6.4: it wants `unfolding IsLe`).
  `le-pred_of_lt h : x ≤ pred 10` loses nothing, so `x + y < 19` follows from `x < 10` and `y < 10`.
  `MissingCases` prints the clause to paste.
  `module` is an old spelling of `mod`: write `mod`.
  `Or.inl` and `Or.inr` are no constructors, so no pattern names them. To choose a value by `x ≤ y`, match on `dec_le x y` (§6.3).
  `RewriteUndetermined`: the goal, an entry of the list, or an argument of a listed lemma is not known yet. Write what the message names.
  `ruleset mutual infix infixl infixr elim let in do λ Type 𝕀 𝔽 coe fcoe tcoe hcom com`.
  `rw e` is `rw e refl`.
  `rw L t` itself rewrites only the goal, never the context.
  `search L depth 7` goes deeper.
  `simp L ?` shows what is left, `simp L` closes it by reflexivity, and `simp L at h` rewrites the type of `h`.
  `simp` fits `x / 2 ^ 4` as you wrote it, and not `x / 16`, `x * 16`, `x % 16` or the mask `0xf`.
  `t` proves what is left.
  `take 16 l` and `drop 16 l` unroll at the numeral, which can take a call past its limits: then prove the fact at a variable `n`, and apply it at `16`.
  `unfoldable` lets whoever can name `f` say it, so it goes with `pub`: `unfoldable pub f : A`, and `unfoldable pub from M use f` to pass it on.
  `yes` and `no` are `Prim`'s constructors, and so is `refl` until a `use` line brings in the path `refl`: `f no = …` is a match unless the file hides that name by a definition.
  `«in»` is an escaped name: the name `in`.
  `¬ A × B` is `(¬ A) × B` and `¬ A ≃ B` is `(¬ A) ≃ B`, in the cubical port too, unlike in Cubical Agda.
  `×` binds looser than `≡`: `A ≡ B × C` is `(A ≡ B) × C`, unlike in Cubical Agda, while `A ≃ B × C` is `A ≃ (B × C)`.
  `…` marks what is left out (`primer-goals.md`, 2.3).
  `≡` binds looser than those, and `→` loosest of all. So, unlike in Lean, `a && b ≡ c` is `(a && b) ≡ c`, and `A → B ↔ C` is `A → (B ↔ C)`.
  A `_` in a name marks nothing: `max_len` is a plain name, and so is `_+_`.
  A body that must see into an `unfold f g in e` of its own signature needs `unfolding f g` as well.
  A bound from below, for a variable on the right side, is marked: `grw (bound, ← h) (le_by_compare _ _ tt)` proves `100 < n + 50` from `h : 60 ≤ n`.
  A call is computed as far as its head: `2 ^ 64` is a numeral, and `len (x ∷ xs)` is `suc (len xs)` where `len`, a function of yours into the native `ℕ`, unfolds.
  A call that an opened name unfolds to may be shown by that name.
  A call that stands there is stuck, unless its clause gives a λ, or it stands under a λ that is an argument: then it may be left as written.
  A check refuses it until its whole name is in the list `"axioms"` of `antt-project.json`, or behind `--allow-axioms`; the verdict is then `accepted:with-axioms`.
  A declared record is proved by its fields, and a function's argument is one more hypothesis.
  A definition's name, `one` or `𝟘`, binds a variable too: `f one n = one` matches all. AnTT warns only if it is unused or has no letter.
  A dot for a dash or a `_`, and the other way round, is asked about too: `Perm.refl` for `Perm_refl`, `le_trans` for `le.trans`.
  A fact that is no hypothesis goes into the list: `omega (lemma x)`.
  A field `law = unfold g in e` whose type has one element at most, as a negation has, needs only an `unfoldable pub` `g` (`primer-language.md` §4.11).
  A field that a record lacks and a name that a `use` line lacks get a "did you mean" too.
  A lemma about a function of your own, `(n : ℕ) → f n ≤ 3`, is taken at each `f a` that it meets (`primer-tactics.md`).
  A lemma that states `A ↔ B` goes into the list too.
  A lemma the other way round, `lt→ltb`, lets it prove such a goal. Name a `ruleset` of them once.
  A line may have `(computed: …)` behind it or under it, as a goal does.
  A name of another module that no `use` line of yours brings is printed by its last word, with the `use` line to add under the print.
  A name of two or three characters is taken for misspelled only if it and the constructor begin with a capital; one of a single character, never.
  A part can't be bound, and as a name it stands in parentheses: beside `while◌do:◌` write `(while) {n = zero}`.
  A second line is an error beside the definition, and both lines count.
  A section fills outer places alone: of `◌¿◌∶◌` write `(b ¿◌∶ y)`, not `(◌¿ x ∶ y)`.
  A section's parameter, a `let`'s variable and an instance argument get no lines for their fields.
  A signature with no definition is refused.
  A tactic's refusal may have a line "these don't unfold here", with up to four names: that is a guess, which no trial has run.
  A λ over a dimension or a face is gone under.
  Add `refl` to the `use` line of `std.Path`.
  After that it tries congruence closure. With `arith` (`Prim.Native.Nat.Arith`) in `L` it asks `omega` and `grind` too.
  Among arguments a tactic's name takes nothing: `f hlevel x` gives `f` two arguments, and a call with a list is `f (hlevel L) x`.
  An `abbrev` that leaves a level to its body is so admitted only with holes: if the rest decides the level and calls no tactic.
  An `abbrev` with an `unfolding` line of its own unfolds only where all that the line names does: put a proof that needs the line into a lemma beside it, `pub` if the `abbrev` is.
  An entry marked `(not in scope)` is a binder that your text did not name: bind it on the left, `foo {a} ⦃m⦄ h = …`, or in a record's field by `λ {a} x. …`.
  An instance argument that AnTT finds again is mostly left out: `a · b` for `◌·◌ ⦃m = nat_mul⦄ a b`.
  An operator ends the call: `rw p ∙ q` is `(rw p) ∙ q`.
  An operator whose name neither begins nor ends with `◌` needs no fixity.
  Anywhere else as an explicit argument it is parenthesized: `map (λ x. x) xs`.
  assoc : (x y z : A) → x · y · z ≡ x · (y · z)
  At a `_`, and at the head of an application, it also says what AnTT filled in.
  At a field of the native `ℕ` only `Discrete` wants a lemma listed, `ℕ_discrete`; at `Char` both want one.
  At a hole it gives the goal.
  At a name it gives the type at this use, with the call's arguments put in (`ℕ → 0 + k ≡ k` at `zero-add k`), and `defined at: PATH:LINE:COL`.
  But what a record or a data type holds decides its `Type _`, and a non-recursive `abbrev`'s body mostly its levels.
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)
  cut : Bool
  dark : Bool
  Each part is a name too: no `,`, and no `[`, `=` or reserved word alone; for `◌[◌]` write `◌⟦◌⟧`.
  Each part of a `×` wants a part of a tuple, bracketed as shown.
  Fix that first.
  For a fact about all bytes, compute it: `of_all_below 256 p refl` has the type `(i : ℕ) → i < 256 → p i ≡ true`.
  For a sum under `%` by a variable list `add-mod` or `add-mod_right`. A numeral costs by its runs of set digits: let two meet first, `rw bit_and_assoc`.
  For anything else ask `antt info` at the name.
  For those list `test_bit-div-two-pow 4`, `test_bit-mul-two-pow 4`, `test_bit-mod-two-pow 4` or `test_bit-two-pow-sub-one 4`.
  From `h : i < n`, `simp sub-pos_iff_lt h` proves `0 < n - i`, and `simp sub-one (le-pred_of_lt h)` proves `i ≤ n - 1`.
  From `i < n` it proves `i + 1 ≤ n` and `n - (i + 1) < n - i`, and from `i ≤ 3` and `i ≢ 3` it proves `i + 1 ≤ 3`.
  fs : {n : ℕ} → Fin n → Fin (suc n)
  fz : {n : ℕ} → Fin (suc n)
  Give the binder another name.
  Give the call less to do: list the lemma that is meant, state the step in between, or write the term.
  Give the type by a typed `let` or a helper's signature.
  held : Bool
  If a mounted library has the name, and no name in scope is near, `antt check` gives up to three `use` lines before the guess.
  If all the type's constructors begin with a Latin capital, and one has no explicit field, AnTT warns of any such unused name of two characters or more.
  If it finds no proof from those, it reads the fields of a hypothesis that is a record or a pair, and their fields: `c.before.fits`, `h.0`.
  If nothing is said beyond the goal, `e` fits: delete the braces.
  If that finds nothing, it tries the fields of a hypothesis that is a record or a pair too: `c.before.inv`.
  If the check looks through `foo` and then through `bar`, name both, `bar` by its whole path or after a `use` line that brings it.
  If the operands of a `|` share no digit and it does not see that, say where they part: `bit_and-eq-zero k` is for `a % 2 ^ k ≡ 0` and `b < 2 ^ k`.
  If they should be, prove that by a lemma and rewrite with it: AnTT was about to compute both.
  If you define your own `≡`, `refl` or `cong`, mark them too.
  In `λ x y. body` a dot ends the binders.
  In a goal or an error a closed number is printed in digits, `2` for `suc (suc zero)`.
  In a later attempt `refl` may settle an argument: with `C` a constructor, `never : (x : A) → C s ≡ C x → ⊥` is taken at `s`.
  In a signature only the signature decides it: `e : ℕ → _` stays unsolved.
  In a tuple a comma ends a `λ`: `(λ x. x, n)` is a pair, and a function into pairs is `λ x. (x, n)`.
  In another language's file, such as Rattle's `.rt`, it adds nothing if the front end imports that module, or a `use` line names `Prim.Native.Nat`; else list the set.
  In such an `elim`, `(f → h)` names the hypothesis of a recursive field of any type of the block.
  infixl 70 ◌·◌
  Inside a case every other variable means what it means outside the `elim`, and no index equation solves it.
  It also merges and sorts `use` lines, drops needless brackets and joins binders.
  It also rewrites `a + k` at a numeral `k` up to 8: `a + 3` becomes `suc (suc (suc a))`. `a + 9` stays, and so do `2 + a` and `a * 2`.
  It and the kernel's refusals come only when the function's last hole is filled, perhaps about a clause that you wrote first.
  It asks AnTT to infer the term, and you hear of it only if it stays unsolved.
  It can also stand for a level (`Type _`) and where a type is written (`A → _`).
  It cannot stand in a pattern: for `f 0 = …` write `f zero = …`.
  It does not enter a field that is a declared record with a type or a family of types in it, unless its record opens it.
  It does not read the unary numbers of `std.Nat`, which `std`'s `length` returns: take `length` from `native.List` (§6.10).
  It enters no field that is a declared record with a type or a family of types in it, unless its record opens it.
  It has a law record over an operation, sections that take the operation and then the laws, and a concrete instance.
  It has no law for the left side of `+` and `*`: for `0 + n` and `suc m + n` list `zero-add` and `suc-add`.
  It is also said of an instance argument whose type, or a call of `omega`, `grind` or `grind_qf` whose goal, "is not yet determined": write the term that the message names.
  It is also the kind of a loop that `simp` names: take that equation out.
  It is decimal, or hexadecimal `0x1f`, octal `0o37`, binary `0b11111` or a byte `b'a'`, and one `_` may stand between two digits: `1_000`.
  It may be the name of another thing (`foldl` for `foldr`).
  It may begin with where the two differ.
  It may stand where a type is written, `(b : Bool) → elim b [ true ↦ ℕ | false ↦ Bool ] → ℕ`, if a case or later text decides its level.
  It multiplies products out; what is left is an **atom**, an unknown of which it knows only that it is at least 0: `x * y`, `len xs`, `a ^ n`.
  It proves `(a ≤ b) ⊎ (b ≤ a)`, and tells constructors apart: `red ≡ green → ⊥`.
  It proves `a < d` from `a ≤ b`, `b < c` and `c ≤ d`.
  It proves any other goal, `⊥` too, if those make two constructors equal.
  It reads `2 ^ suc k` as `2 * 2 ^ k`; if all else fails also `2 ^ (k + 1)`, and `a ^ 2` or `a ^ 3` as a product.
  It regroups no sum (`x + y < 20` from `x < 10` and `y < 10` is the first recipe's), and climbs a few numerals at most: `3 ≤ 5`, not `10 ≤ 50`.
  It rewrites under binders too.
  It takes a `⊎` among the hypotheses apart. It applies an implication among them whose premise it proves, once it has met a term that its conclusion names.
  It takes no explicit side condition from the list or the hypotheses: write it into the entry, `mono c _ _ h`.
  It unfolds shut definitions too: to read it back at a type that names one, paste it under an `unfolding` line, if that definition may be unfolded there (§4.11).
  It writes no recursive call.
  Its body is then read with `f` unfolded.
  Its sets are `lengths` and `elements`: `grind (lengths, elements)`. Take `List`, `◌++◌`, `map` and `Mem` from `std.List`.
  Its signature is not, ever.
  Joining can change a type that calls a tactic which another module has renamed (a known fault).
  Layout is by indentation.
  List a bound once for each place where its variable stands: `n + n` wants it twice.
  List it or `toward_suc`, never both: they undo one another.
  List one for each `|`; if the digits interleave, prove `bit_and a b ≡ 0` by the second recipe and list that.
  Look there for the fact that is missing.
  Make it explicit.
  Mark what a signature has to compute with, like a type-valued function (for a class's relation see §4.3), and little else.
  Mostly there is no answer while an error stops NAME's module before its end; one that comes may rest on a misread text, so run `antt check` first.
  moved : Bool
  mul : Mul A
  Name it on the proof's `unfolding` line, or mark it `abbrev` (`Toy.antt`, `D-lo` and `lo≢mid`).
  NAME may also be a name that FILE imports, or a whole path that it could write: `std.List.map`.
  Name the definition `g` in the list, `rw (e, g) t`; that opens nothing where `g` does not unfold.
  nil : Vec A zero
  No definition is admitted under an `unfolding` line that names something not in scope, or something that may not be unfolded there.
  Nor does it read `std.Int`'s `ℤ`.
  Not if it met a limit, holds a probe or stands in a `mutual` block.
  Not in a section's parameters, nor round the result of a recursive call (`NotYetSupported`).
  Nothing of its body computes until the holes are filled.
  Nothing was found wrong, and a limit was met (steps, memory, the stack) or AnTT has a bug.
  Of `/` and `%` by an unknown it proves little but the bounds: for `i % n ≡ i` from `i < n` call `grind`.
  Of a data type with no index and no path constructor `hlevel` proves `IsSet` from its fields, and `Discrete` too unless a recursive field is a function or a field's type names an earlier field.
  off dim on : Light
  On a type of a `mutual` block of types, one motive is that type's, and nothing is computed at the others.
  One check also tells most other names that a refused declaration misses, without a guess.
  One line serves several declarations if it stands first in a `mod _ where` block around them.
  One whose order or equation lies in a type variable `A`, as a class's law does, is listed as `lemma {A = ℕ}`; `grind` takes it bare.
  open mul use ◌·◌  -- a list, since under `use *` the outer `◌·◌` would be meant
  Or a projection from what is no record; a field that a record lacks is a `TypeMismatch` (§4.4).
  Over products and powers they may be no real counterexample.
  pub carrier : Type 0
  pub point : carrier
  Put a bound `h : x < 2 ^ w` into the goal first, `rw (← mod-eq_of_lt h) (…)`.
  Rename the variable, or write the constructor behind its type, `ℕ.zero`, which needs no import of the constructor.
  So `elim v [ … ]` at `v : Vec A n`, with `n` in scope, is refused (`IndexEquationNotSolved`): write clauses, or `elim v as (λ k w. …) [ … ]`.
  So `n+n` is one name: put spaces around every operator (`n + n`, `x ≡ y`, `¬ A`).
  So does a misspelled one, `zer0`. AnTT admits that, and warns (of a misspelled one, only if it is unused): `warning: this pattern binds a variable spelled like a constructor: …`.
  So is one whose body is refused or leaves a blank undetermined; it stays refused.
  So most such goals can be pasted back (`primer-goals.md` §2.2 says which cannot).
  Something in the text is wrong or unfinished, and it is yours to mend.
  Stuck calls `f i p` and `f i q` are two atoms, though `p` and `q` prove one bound: join them by `ap (f i) (le_prop p q)`, and let a statement take such a proof as an argument (§5).
  Such a definition is not admitted if its type is a pretype, as `(i : 𝕀) → A` with no bracket (`primer-cubes.md`); one with a hole is.
  That is the signature of every `pub` declaration, and the body of an `abbrev pub` or `unfoldable pub` definition, with what unfolds in it.
  The `Or.` names come with the line `use std.Logic.Or`.
  The legend after the dash says whose.
  The line `to decide it, write:` shows what to write, `f {x = ▢}`.
  The list is `rw`'s.
  The list needs `R`'s transitivity, and a congruence for each `f` that the walk goes under.
  The message says what to write: at an index that is a stuck call, a variable `k` for it and an equation, `Id _ k (…)` or a path, as a further argument.
  The normal form has them too, `λ n {m} p. …`, so that it reads back at that type.
  The refusal names the ways out: mark it `pub` or `abbrev`, or take the body's mark off. In a body it may go on the `unfolding` line.
  The tactics that match and rewrite still tell such elements apart by how they are written.
  the term in the hole does not fit: expected type `u ⊓ a ≡ ?7 A ◌⊓◌ 𝓜 u hu a`, but this has type `u ⊓ u ≡ u` — here `?7` is the implicit argument {c} of `◌∙◌` (introduced at 19:36)
  The type has the signature's braces, so it shows how the name is called: `(n : ℕ) → {m : ℕ} → n ≡ m → ℕ` is called `f n p`, or `f n {m = k} p`.
  Then a goal that nothing else proves it rewrites by the entries of `L` that end in a path, as `simp` does, and goes on with what is left.
  Then comes a second form of the same type, if that reads otherwise.
  Then it reads what a lemma's conclusion shows only under a binder: `n` in `Good (λ w. p n (f w))`.
  These are checked, never inferred (but an `elim e as P [ … ]`, with its scrutinee and motive written, states its type).
  These are no names: a numeral, `_`, what begins with `?` or `--`, and `→ × ↦ = | : [ ]` alone.
  They are introduced by `∣ a ∣₁`, `Or.inl`, `Or.inr`.
  To use an equation among the hypotheses write `grind digit_laws` for `grind_qf`, and leave `simp` out if the goal shows no operation.
  Try `grind` on a lemma before you write its proof by hand.
  Two lists are equal by `ext_get_or 0 _ _ (grind lengths) (λ i h. grind (lengths, elements))`.
  Under them stand the fields of a variable of a declared record or of an `abbrev` for a record type (`c.x : ℕ`), what a match solved (`m ≔ suc k`) and the `unfolding` line.
  What a few declarations assume is better a section's parameter (§4.7); excluded middle and choice are axioms of `Prim.Axiom` (§4.8).
  What a tactic or a look-up puts there counts too.
  What an `unfold … in` opens in such a body goes on that line too, `pub` or not; or move that proof into a `pub` lemma.
  where
  Where its type depends on an earlier field that varies, use `is_prop→PathP (λ j. P (p j)) (λ j. cP (p j)) r.f s.f i` (`std.HLevel`), for a field of type `P n` and `p : r.n ≡ s.n`.
  Where none was, a note says that the trial was refused too, or what may not be unfolded.
  Where others read the text, as in a signature or an `abbrev`, that refusal is a `RewriteUndetermined`.
  Where that word is taken, and by `antt type` and `antt nf`, it is printed whole, `toy.Toy.IsMeet`, and you can write it so, with no `use` line.
  Where the goal must change with `t`, write the function form, the motive, or clauses.
  Where they show a definition that your declaration names and that does not unfold there, it says so, and what to write (§4.11).
  Where you could not, it is printed through a module that passes it on, or as a mark (`primer-goals.md`).
  With a hole in its signature a declaration is never admitted, but its body is read and its other goals are shown.
  Without a `use` line for it, write its module before its first part only: `a X.* b`, `X.if b then x else y`.
  Without the flag it is not admitted, and everything that uses it is refused with `DependsOnUnadmitted`.
  Write the binders, `name x y = ?`, or name the hole, `name = ?h`.
  Write the body another way if you need it.
  Write the family as a helper with a signature.
  You get the goal and, if `e` does not fit, why.
  ⊢ u ⊓ a ≡ a
  ◌·◌ : A → A → A
# AnTT: a primer for an agent that writes proofs
## 1. What AnTT is, and what it lacks (`sorry`, `postulate`, `by`, `with`, `match`, `Prop`)
## 2. The loop: `antt check`, holes `?`, probes `{! e !}`, goals, errors, exit status
## 3. Finding a lemma, a name, a module: ripgrep, `antt info`, `antt type`, `antt nf`
## 4. The language
## 5. Paths, propositions, sets: `≡`, `refl`, `sym`, `∙`, `ap`, `subst`, `fun_ext`, `IsProp`, `IsSet`, `∥◌∥₁`
## 6. Pitfalls
## 7. How to work: small steps, named holes, let the checker tell you the type
## 8. The worked files: `docs/primer/`
## The five commands
## Where each topic is
### 2.1 What to run: a file, a project, a scratch file
### 2.2 Holes `?` and `?name`, probes `{! e !}`, and `_` (for `sorry`, `admit`)
### 2.3 How to read a goal: the context, `⊢`, `(computed: …)`, `(unfolded: …)`, `?14`
### 2.4 Errors by kind: `TypeMismatch`, `unsolved ?k`, `CannotInfer`, `Scope`, `Parse`, `ResourceLimit` …
### 2.5 Keeping the output short; the exit status 0, 1, 2, 3
### 4.1 Names, spaces, Unicode, `λ x. e`, reserved words, comments, numerals
### 4.10 `simp`, `ruleset`, `search`, `grw`, `cc`, `omega`, `grind`, `grind_qf`, `hlevel`, `assumption`, `reify`, `first_of`
### 4.11 "does not unfold here": `unfolding`, `unfold … in`, `abbrev`, `unfoldable` (opaque, abstract, sealed)
### 4.2 Declarations, signatures, universe levels `{ℓ}`, binders, no type ascription
### 4.3 Implicit arguments: `{x : A}`, `f {x = e}`, `_`, "unsolved", `ImplicitNotDetermined`
### 4.4 Tuples, pairs, Σ-types (sigma, n-ary, telescope): `×` is flat, `.0 .1 .2`; `↔`; records
### 4.5 `data`, clauses, pattern matching, `elim`, recursion, termination, `mutual`
### 4.6 `where` helpers, `let`, `do`
### 4.7 Sections: `mod _ (params) where`, assumptions, structures as parameters
### 4.8 Modules and imports: `use`, `from`, `mod`, `pub`, private names, the prelude `Prim`
### 4.9 `rw`: rewrite the goal, or a hypothesis, by an equation (for `rewrite`, `subst`)
### 6.1 A λ or a tuple needs its type: `ExpectedFunctionType`, `ExpectedRecord`
### 6.10 Bits, bytes and native indices: `bit_and`, shifts, masks, `take`, `drop`, facts over all bytes, a text's bytes
### 6.2 "stopped at the step limit": `ResourceLimit`, `--step-limit N`, slow checks
### 6.3 Arithmetic: `omega` for what is linear; no `linarith`, `ring`, `decide`; where the laws of ℕ are; three recipes for `≤` and `<`
### 6.4 Native numbers: what computes (`2 ^ 16`), what is stuck (`x + 1`), `simp unary_clauses`, `le_by_compare`
### 6.5 A goal does not compute: which argument a function splits on
### 6.6 Recursion on a value of an indexed type: match the value, leave its indices as variables
### 6.7 and 6.8 What is computed when: arguments, fields and `let`s wait
### 6.9 Case splits by hand: ladders of `cond`, enums, `Option`; `grind_qf` makes them
(But a `use` line among declarations that applies a module, outside named blocks, hides an imported one of its name.)
(But the last term of `rw e t`, checked at what the call left, may solve one.)
**Do not plan a whole file, or a whole proof, before checking, and check per group of edits, not per edit.**
**Let the checker tell you the type.**
**Try `grind_qf` before you split cases by hand.**
**Try `omega` first**, over the native numbers (`Prim.Native.Nat`).
- "`search` broke off" (`TacticRefused`) is another thing: the work of one call of a tactic may take ten million steps; `steps n` at its end changes that, no flag does.
- **A chain, or a law or two:** `search order`.
- **At numerals, and for bounds:** `grind bit_laws` turns masks, flags and packed fields into arithmetic.
- **Each variable has a numeral for a bound:** `grw` with `bound`.
- **Identities, and shifts by a variable:** compare digits, `eq_of_test_bit-eq _ _ (λ i. simp digit_laws grind_qf)`.
- **Other facts about `-`:** a lemma by name, under `simp`.
- 0: accepted.
- 1: refused.
- 2: antt was called incorrectly: a flag, a file that cannot be read or is no module.
- 3: AnTT could not tell.
- `#check`, `Check`: run `antt type` or `antt info` (§3).
- `#eval`, `#reduce`, `Compute`, `whnf`, normalize, evaluate: state the term as a declaration and run `antt nf FILE NAME` (§3); it leaves proofs as written, unless you add `--proofs`.
- `(computed: …)` is the type with each call computed as far as its clauses fire, and a long call replaced by what it unfolds to, if that is much shorter.
- `(e : T)`: there is no type ascription, so write `let x : T = e in t` (§4.2).
- `(unfolded: …)` stands in its place where nothing fires: the normal form, with what unfolds there opened (a `pattern abbrev` or your `≡` may stay), and each stuck call shown as the call.
- `(◌+ 1)` and `(1 +◌)` are operator sections; `◌` touches the operator.
- `->`, `forall`, `∀ x`: write `→`, and `(x : A) → B` (§4.1, §4.2).
- `?12`, as a goal shows what is not yet decided, names no hole: AnTT reads it as `_`, with its arguments and projections.
- `?7 A ◌⊓◌ …` is a metavariable, an implicit argument not yet determined.
- `@[reducible]`: `abbrev` (§4.11).
- `[ a, b ]` is `a ∷ b ∷ []`, in a term or a pattern, by the `◌∷◌` and `[]` in scope. The spaces are needed: `[a]` is one name, and `[ ]` is no list.
- `_+_`, Agda's name of an operator: write `◌+◌` (§4.1).
- `_` is not a hole.
- `a <- e` in a `do` block: it binds with `←`, `a ← e` (§4.6). The ASCII `<-` is an ordinary name, so `a <- e` is read as an application.
- `abbrev f : A` is the exception: such an `f` unfolds everywhere.
- `antt fmt FILE` formats in place, within 100 columns: break lines as you like.
- `antt info FILE:LINE:COL` (both from 1, a column counts characters) says what stands at a position.
- `antt print FILE NAME` prints the term that AnTT took your text for: the type and body that the kernel admitted, in the core text format, with nothing unfolded.
- `antt report [flags] FILE` is the check as one JSON document, with each declaration's cost.
- `antt type FILE NAME` prints the type of an admitted definition or axiom of FILE, and `antt nf FILE NAME` its normal form.
- `assumption L` proves each part of the goal by a listed term, a hypothesis or a field of one.
- `BoundaryMismatch`: a path's `λ i. …` does not compute to the ends that its type states.
- `by`, `by simp`, a proof script: there is none; `rw`, `simp`, `search`, `grw`, `cc`, `omega`, `grind`, `grind_qf`, `hlevel`, `assumption`, `reify`, `first_of` name calls, which are terms (§4.9).
- `bytes "AZ"` (`text.TextBytes`, in `lib/native-text`) computes to `65 ∷ 90 ∷ []`, the text's UTF-8.
- `CannotInfer`: a λ with an untyped binder, a tuple, an `elim`, a tactic's call (not `rw L at h`), a numeral or a hole where no type is expected.
- `cc L` proves a goal `a ≡ b` outright from equations that you give with their arguments written or `_`, `cc (zero-add a)`, and from the hypotheses that are paths.
- `ClauseNotConfirmed`: a clause does not hold by computation for what AnTT compiled from it: a defect in AnTT, to report (exit status 1).
- `codata`, `coinductive`, streams: there is no coinduction; take an M-type from `std.M` or `std.M.Indexed` (W-types: `std.W`).
- `ConstructorOfWrongType` on `refl` ("it is a constructor of `Prim.Id`"): no `use` line brings in the path `refl`.
- `DependsOnUnadmitted`: it uses something rejected or holed.
- `elim [ … ]` is a function: against `(x : T) → B` each case's goal is `B` with the case's pattern for `x`.
- `elim t [ … ]`, on a scrutinee, leaves the goal alone: it stands in every case as it stands outside, also where it names `t`.
- `elim t as (λ x. M x) [ … ]` states the motive: each case's goal is `M` at the case's pattern, and every constructor has a case, or a catch-all covers it.
- `elim x [ … ]` is the eliminator of `x`'s data type: a fold over `x`, and no case split.
- `exact?`, `Search`, search by name or by statement: there is none, so use ripgrep (§3); `search L` tries only the hypotheses and `L` (§4.10).
- `ExpectedFunctionType`, `ExpectedRecord`: a λ or tuple against a type of another form, or one that is still a metavariable (§6.1).
- `f {e}`: an implicit argument is given by name, `f {x = e}` (§4.3).
- `first_of (search L, grind L')` makes the calls in turn, until one finds a proof (`primer-tactics.md`).
- `fst`, `snd`, `proj₁`, `.1` for the first field: a tuple's fields are `.0 .1 .2`, and `×` is flat (§4.4).
- `fun x => e`, `λ x → e`: write `λ x. e` (§4.1).
- `grind L` joins arithmetic, equations, case splits and the lemmas of `L` in one search, and may answer with values that break the goal.
- `grind_qf L` does so from facts alone, with no search: lemmas want their arguments. The probe `{! grind L !}` mostly prints such a call.
- `grw L t` rewrites a goal `R a b` by lemmas that end in a relation which need be no path, such as `≤`.
- `hlevel L` proves `IsProp T`, `IsSet T` or `Discrete T` from the parts of `T` (§5).
- `if c then a else b`: `cond c a b` (`std.Bool`), `ite d a b` for `d : Dec P` (`std.Logic`) or `elim c [ true ↦ a | false ↦ b ]` (§6.8).
- `ImplicitNotDetermined`: an implicit that no use can give (§4.3).
- `ImplicitRequired`: an argument that you left out must be written, as an instance argument where no instance in scope fits or two do (§4.3): `f ⦃o = e⦄`.
- `import`, `open import`: write `from M use a, b` (§4.8).
- `IndexEquationNotSolved`: a match on a value of an indexed type, where AnTT can neither solve nor refute an equation.
- `Internal`: a bug in AnTT, not in your text.
- `linarith`, `ring`, `decide`: there are no such tactics. `omega` is there for the native numbers, and multiplies products out (§6.3); `grind` joins it to equations and cases.
- `maxHeartbeats`, `--max-steps`, a timeout: `--step-limit N` (§6.2).
- `native.Bool` has the tests `leb`, `ltb` and `eqb`, which `grind_qf` and `grind` read with no lemma listed.
- `NoProofFound`, `TacticRefused`, `RewriteNoOccurrence`, `RewriteUndetermined` and the other `Rewrite…`: a tactic's refusals (§4.9, §4.10).
- `NotStructural`, `NotExactSplit`, `MissingCases`, `UnreachableClause`, `OverlappingClauses`: recursion and clauses (§4.5).
- `NotYetSupported`: a form that AnTT does not take there yet.
- `omega` proves an order or an equation between native numbers outright, by linear arithmetic, from the hypotheses (§6.3).
- `only` before the list keeps out the hypotheses in scope, `omega only (h, e)`; `rw`, `simp`, `grw`, `reify` and `first_of` do not take it.
- `opaque`, `irreducible`, `abstract`, `Qed`: every definition is shut until you say `unfolding f` (§4.11).
- `postulate`: write `axiom f : A`, a name with a type and no definition. It is not proved.
- `private`, `public`, `export`: a name is private by default, and `pub` opens it (§4.8).
- `Prop`, `Set`: a universe is `Type 0` or `Type ℓ`, and a proposition is a type (§4.2, §5).
- `reify c` finds the expressions `e` of a record of paths `run env e ≡ t`, for proofs by reflection.
- `ResourceLimit`: stopped at the step limit (§6.2), or at the limit on memory or stack.
- `rfl`, `symm`, `trans`: write `refl`, `sym`, `p ∙ q`. `cong`, `congrArg`: `ap`. `J` at a path: `path_j` (§5); the prelude's `J` is for `Id`.
- `ruleset nat_laws = (zero-add, add_assoc, ← lemma, other_laws)` names a list that you use often: bare names of lemmas, constructors, definitions to open and other sets.
- `rw e ?` shows the rewritten goal.
- `rw L at h` is the term `h` with its type rewritten; an application stands in parentheses, `rw L at (f a)`.
- `rw` searches the goal as it computes: where an `abbrev` around `a` has computed and kept only its parts, write the `subst`.
- `Scope`: a name is not in scope: the message gives the `use` line to add, if a module that your `use` lines name has it.
- `search L` proves the goal outright, by applying lemmas backward: the hypotheses and the lemmas of `L`, at most five deep.
- `simp [f]`, `grind [f]`, `unfold f`, for a definition `f`: write the line `unfolding f` under the signature (§4.11); listing a shut `f` opens nothing.
- `simp L t` rewrites the goal by all the equations of the list `L`, again and again until none fits.
- `simp only [e]`: write `simp e`, which rewrites by its list alone (§4.10).
- `simp toward_numerals t` takes `suc n` to `n + 1`, and numerals at the right end add up: `suc (suc (n + 3))` becomes `n + 5`.
- `simp toward_suc t` takes `n + 1` to `suc n`, and so on up to `n + 8`.
- `simp unary_clauses t` rewrites the goal as it computes over unary numbers.
- `sorry`, `admit`: write a hole, `?`, and check with `--allow-holes` (§2.2).
- `src/Cubes.antt` holds the forms of `primer-cubes.md`.
- `src/Holes.antt` is unfinished on purpose: a bare hole, a named hole, a probe that does not fit, and a user of a holed declaration.
- `src/Lib.antt` is the root module: its header names the four files below with `mod` lines.
- `src/Snippets.antt` holds the snippets of §4, and some of §5 and §6.
- `src/Toy.antt` (28 declarations, all admitted) has the shape of a library module.
- `std` and `port/collections` have Lean's fixities for numbers, lists, sets and `Bool`: `a + b ∷ l` is `a + (b ∷ l)`, so write `(a + b) ∷ l`.
- `std`'s `length`, `take`, `drop`, `get_or`, `get_elem?`, `set` and `replicate` count in unary numbers. `native.List` has them over the native ones.
- `termination_by`, `decreasing_by`, `TERMINATING`: recursion is structural, and for any other use fuel or `WellFounded.fix` (§4.5).
- `TypeMismatch`: expected type `X`, but this has type `Y`.
- `unfold f g in e` opens them for the one expression `e`, in a signature too.
- `unfoldable` and `abbrev` stand on a `mutual` block, not on its members: `unfoldable mutual`.
- `unsolved ?k`: nothing forces an implicit or a level.
- `Unsupported`: a form that AnTT refuses by design.
- `variable`, `_ : A`, `example`: write the binders in each signature or on a `mod _` line (§4.7), and name every declaration.
- `with`, `match`, `case`: a function matches by its clauses, a term by `elim e [ p ↦ a | q ↦ b ]` (§4.5).
- `{ r with f := a }`, `S { f: a, ..r }`: write `record r { f = a }`, and for a field further in `record r { p.f = a }` (§4.4).
- `{! e !}` is a probe: a hole with a candidate in it.
- `~ i`, `i ∧ j`, `i ∨ j` on dimensions: there are none, so reverse a path by `sym p` (§5, `primer-cubes.md`).
- `∧`, `∨` on propositions: they join cofibrations; conjunction is `×`, disjunction is `◌∨₁◌` (§5). `omega` takes a `⊎` apart, and no `∨₁`; `grind` takes both.
- `≥`, `>`, `∘`, `id`: `std` has none, so write `b ≤ a`, `b < a` or a λ.
- `⊤`, `True`: the type with one element is `Unit {0}`, and its element is `tt`, both from `Prim` (§4.8).
- `◌` (U+25CC) in a name marks an operator's argument places (`◌≡◌`, `¬◌`).
- A `where` helper unfolds in the declaration that it hangs under (§4.6). No proof outside its `where` can name it: put a helper that a lemma must speak of at the top level.
- A `λ`, a `let` or a `do` block that is the LAST thing in an application needs no parentheses: `Π_prop λ a. …`.
- A bare `name = ?` gets no goal block.
- A call of which no clause has fired stays a call and shows only its arguments.
- A declaration that needs the clauses says `unfolding f` (or `unfolding f g`) on a line directly under its signature; in a `mutual` block, first inside the block.
- A function that is `f = elim [ … ]` makes no call of `f` in a case: name the hypothesis, `suc (n → ih)`, or write clauses.
- A goal that does not fit on a line is laid out by shape, the computed form first: a line for each thing that your proof supplies or is given.
- A hole directly under the `λ i.` of a path has one more line, `boundary i = 0 ↦ x | i = 1 ↦ y`: the two ends.
- A hole is `?`, or `?name` to label it (a name that is not all digits), anywhere a term is checked against a known type, and anywhere a type is written; not for a level or a dimension.
- A hypothesis `h : Q t` that must change with `t` is matched with `t` in clause form, or moved into the goal.
- A long list is written once, `pub unfolding K = (f, g)`, and each proof says `unfolding K`.
- A match on `refl` at a path: there is none, and `refl` in a pattern binds a variable, so use `subst`, `rw` or `path_j` (§5).
- A name is any run of characters other than spaces and `( ) { } ⦃ ⦄ . ; , @ " « »`.
- A numeral (a number literal) takes its meaning from the type expected where it stands, and is an error where none is known.
- A reserved word cannot be a name:
- A statement of your library's own, such as a Boolean test `T (ltb a b)`, is read through a lemma that you list: `omega ltb→lt`.
- A tactic that is written twice may find two proofs. Where a type holds such a proof, as a record's field, let the lemma take it as an argument.
- A truncation or a `∨₁` is eliminated only into a proposition: `∥∥₁_elim t cP f`, `∥∥₁_map t f`, `Or.elim cP d f g`.
- After `⊢` the goal stands mostly as the statement was written. A `let` may lend its name: after `let a = c.args`, `c.args.k` reads `a.k`.
- An `elim` without a motive needs its type, so it cannot be applied to an argument directly: bind it by a typed `let`, or write the motive, `(elim n as (λ x. A → B) [ … ]) a`.
- An operator is used infix once a fixity is in scope (`infixl 70 ◌⊓◌`), and prefix by its full name always: `◌⊓◌ a b`.
- As-patterns, `n@(suc m)`: there are none, so write `suc m` alone and name the matched value in the body, `let n = suc m in e` (§4.5).
- Catch-all and overlapping clauses, first match, `| _ => e`: a later clause may have a name or `_` where one above it has a constructor (§4.5).
- Comments are `-- …` and `{- … -}`.
- Constructors are told apart by `cc` or `grind`; by hand, by `subst` in a family that is `Unit` at one and `⊥` at the other.
- Copatterns: there are none, and a record is built by `record { f = a; g = b }` (§4.4).
- Decidable equality gives a set: `hedberg`.
- If it names a `?N`, write that blank first.
- If the rewritten goal computes and shows `a` again, list the equation twice, `rw (e, e) t`, or call `simp e`.
- If the two should not be equal, the mistake is often right there.
- In a chain of steps whose rule ends in a type such as `Stmt (λ Ψ. φ (Φ Ψ))`, name that composite by a definition in the rule's type (`slow-checks/1-lets.md`).
- In a long chain of `let`s with a call in each, name the hypothesis that the call needs, or split the lemma (the same page).
- In a number it reads `+`, `suc`, numerals, a number's multiple (`3 * x`, `x * 3`, `(1 + 1) * x`), `-`, `pred`, `min`, `max`, and `/` and `%`, by an unknown too.
- In a path between records, a proof field is `cP r.f s.f i` for `cP` the field's `IsProp` (`Snippets.antt`, `Both-prop`).
- In a pattern a bare name that is a constructor or a `pattern abbrev` in scope matches that, and binds no variable.
- It decides such goals, also where they turn on whole numbers, as far as its steps go.
- It finds no value for a field that is data. It proves a `⊎` of orders or equations, also where neither side always holds: `(a ≤ b) ⊎ (b ≤ a)`.
- It proves `a ≤ b`, `a < b`, `a ≡ b`, `a ≢ b`, `¬ (a ≤ b)`, `¬ (a < b)` and `⊥`. For another goal from hypotheses that clash, write `absurd omega`.
- It proves a record, a pair or a function whose every part is such a statement, part by part: `(a ≤ b) × Unit {0}`, `a ≤ b → a ≤ b + 1`.
- It reads those same statements among the hypotheses that you could name where the call stands. You list none of them.
- Look at the two types that it shows, and at where it says they differ: two large numbers are compared by counting.
- More: `slow-checks.md`.
- Most printed terms read as you write them, and some forms cannot be written back (`primer-goals.md`, "How terms are printed").
- Name a lemma without its arguments: `rw zero-add t` finds them in the first part of the goal that fits.
- Of a call that has matched one argument and waits on another: "`le (suc n) m` is stuck on `m`".
- Of a call that has not computed at all the goal says what it waits for: "`0 + a` computes no further: `◌+◌` matches on `a`".
- Older text writes `omega arith`. In an AnTT file that set (`Prim.Native.Nat.Arith`) adds nothing; in `search`'s list it asks for `omega` and `grind`.
- Operators that share their first part must share a fixity.
- Several at once: `rw (e₁, ← e₂, h) t` applies `e₁`, then `e₂` right to left, each once, and an entry `h` that is no equation fills a side condition.
- The context comes first, one binder a line, outermost first, but each behind those that its type names.
- The line often has to name a definition that the proof never writes.
- The other way round, a constructor that is hidden, or not imported under that name, leaves a variable, which matches everything.
- There is no matching on a path `p : x ≡ y`.
- To match on a computed value and keep the equation, hand the value and `refl` to a helper by clauses:
- To rewrite one occurrence only, use `ap (λ x. …) p` with the context written out: `rw` takes every occurrence of the first instance that it finds.
- To unfold a definition is to unfold whatever its own `unfolding` line names.
- Two elements of `⊥`, of `¬ A` or of a record of such are equal by `refl`; so two records that differ only in a field `¬ ¬ A` are too.
- Two elements of a subtype are equal when their first components are: `Σ_prop_path`.
- Type classes (typeclass), instance search: a record, an argument `⦃m : Monoid A⦄` and definitions marked `instance` (§4.3). Coercions: none.
- Under `--allow-holes` a declaration whose body has holes is admitted by its signature, so what uses it still checks.
- Unicode only: `→ λ × ≡ ↦ 𝕀` have no ASCII spelling.
- What other modules can see names nothing private that stays shut for them.
- When it fails it says why. "The goal does not follow from what it read" comes with values of the atoms at which the hypotheses hold and the goal fails.
- Where a trial run with more unfolded was admitted, the refusal begins with the line to write, or says first that `f` does not unfold here, and a note names the line.
- Where the declaration names `f`, a `TypeMismatch` that shows `f` usually says that `f` does not unfold there; one on a constructor's index need not.
- Where the steps went into compiling and confirming clauses, move a costly right-hand side into a top-level definition with only variables on its left (`slow-checks/2-clauses.md`).
- Who may say `unfolding f`: as a rule the module that declares `f` and the modules below it.
- Write `rw e t` for `subst (λ x. …) (sym e) t` (as a term it is `subst⁻¹ (λ x. …) e t`), and `rw e at t` for `subst (λ x. …) e t`.
1. Work bottom-up: a module's lemmas are used by the modules that `use` it.
2. For `foo = ?`, first write the clause form with the binders that you want in scope, `foo {a} {b} h = ?`, and check.
3. Build the term outside-in, leaving holes.
4. Need a lemma? ripgrep for it (§3) and add its name to a `use` line.
5. A finished proof of the same shape nearby is the best template: ripgrep for one.
6. Fill a group of related holes, then check once and read all the goals and errors together.
`"edition": "1"` names this version of the language; it is the only one, and may be left out.
`(x : A) × B x` is the Σ-type.
`--no-cache` checks everything from source: run it where a verdict must rest on nothing on disk, as at a hand-over.
`--step-limit N` raises it; the first run under another limit, or a lower `--memory-limit`, checks again all that is imported.
`-L` follows links, since some files of the libraries lie under `third_party/`. Name such a file by its place in `src`, and copy `lib` whole, with `cp -rL`.
```
```
```
```
```
```
```
```
```
```
```
```
```
```
```
```
```
```
```
```
```
```
```
```
```
```
```
```
```
```
```
```
```antt
```antt
```antt
```antt
```antt
```antt
```antt
```antt
```antt
```antt
```antt
```antt
```antt
```antt
```antt
```antt
```antt
```antt
```antt
```antt
```antt native
```antt native
`A × B ⊎ C × D` is `(A × B) ⊎ (C × D)`; `(x : A) × P x ⊎ Q` is refused, so put the Σ-type in parentheses.
`A × B` is `record { 0 : A; 1 : B }`, so a tuple fits only the labels `0`, `1`, ….
`A ↔ B` is the pair `(A → B) × (B → A)`.
`add.zero : zero + n ≡ n` and `add.suc` (after `use Prim.Native.Nat.add`) are the clauses of `◌+◌` as lemmas; `n + zero ≡ n` is `add-zero`.
`antt check` takes a FILE or a DIR: the whole project (DIR holds `antt-project.json`), or one library of it (DIR is its `src`).
`antt COMMAND --help` says what that command does and what each of its flags does, a line each.
`antt help` has every default, and the rules of the cache, the limits and the verdicts at length.
`antt report --declared DIR` lists the names that each module of a library declares.
`antt report --no-cache` says which parameters each definition uses, and what a signature carries (`block_parameters`).
`cd docs/primer && antt check --allow-holes src/Holes.antt` checks a file of it.
`dec_le`, `dec_lt` and `ℕ_discrete` (`native.Decide`) decide as functions into `Dec`.
`do` is sugar for whatever `◌>>=◌` and `◌>>◌` are in scope: `x ← e` then the rest is `◌>>=◌ e (λ x. rest)`.
`docs/primer/` is a small project over `std`.
`elim` is the one matching expression: as a function, or on a scrutinee.
`f x` is stuck, and two calls are equal when their arguments are.
`f {ℓ (h ≥ ℓ + 1)}` gives `h` a lower bound (`primer-language.md` §4.2).
`from M use a, b as c, N.d` brings in `a`, `c` and `d`.
`grind linear` takes a goal that is a `⊎` too, but often misses an equation `x ≡ y`: list `of_parts x y` with it.
`grind_qf` makes no induction. It takes a value only from an equation, as in `is_some o ≡ true → (a : A) × (o ≡ some a)`.
`grind` proves shorter ladders too; the depth of its case splits (60) can stop it, from some 15 tests that can each fail in two ways (`a && b`), if the goal compares two such ladders.
`hlevel le_prop` proves either from the parts of a type: list only the lemmas for what has no parts.
`IsProp A` unfolds to `(x y : A) → x ≡ y`, so `h : IsProp A` is used as `h x y` and proved as `λ x y. …`.
`IsProp IsSet ⊥ absurd ¬◌ Dec yes no Discrete ∥◌∥₁ ∣◌∣₁ squash₁ Unit tt Id J Path` and more.
`IsSet A` unfolds to `(x y : A) → IsProp (x ≡ y)`.
`lem P cP : Dec P`, for `cP : IsProp P`; `ac X sX Y sY h : ∥ ((x : X) → Y x) ∥₁`, for a set `X`, sets `Y x` and `h : (x : X) → ∥ Y x ∥₁`.
`let (a, s') = m s in …` takes a tuple apart.
`log2 n` is the place of the highest digit that is set (`log2_self-le`, `lt-log2_self`), and `log2 0` is 0.
`mod _ (params) where` generalizes every declaration inside over the parameters.
`mod A` there makes `src/A.antt` a module, and `mod B` in `A.antt` makes `src/A/B.antt` one.
`mod Bag (params) where` is a section with a name: below it, its `pub` names are written `Bag.card`. A type may be called `Bag` too.
`mod` lines must lead to the file from the library's root module, `src/Lib.antt` (§4.8).
`n < m` is an `abbrev` for `suc n ≤ m`, so a proof of one is a proof of the other.
`Nat.Find` is `port/collections/src/Nat/Find.antt`.
`native.Laws` holds the names of `native.Nat` once more, as the fields of a record, and is not what you import.
`native.Numerals` has the laws for small numerals, `add-one : n + 1 ≡ suc n` up to `add_eight`, and `sub-one`, and three sets for `simp`:
`native.OmegaExamples` has checked examples of most things below; `crates/antt/tests/omega.rs` has the rest.
`omega` reads `plus` only through a listed lemma, `plus m n ≡ m + n`.
`omega`, `grind` and `grind_qf` know `0 < 2 ^ k`; under `search` list `two-pow-pos k` (`native.Bits`), and for `0 < a ^ k` list `one-le-pow k a`.
`open p use x, y as z, k.{a}` lets those names alone through, below the line and in `c.x`: `c.z` is `c.p.y` and `c.a` is `c.p.k.a`; AnTT prints these long paths.
`open t use x, y as z, f.{a}` names fields of one record value `t`; `a` is a field of `t.f`.
`open t use x, y as z` names fields of one such value `t`; an opened operator takes its fixity from a line of the block.
`p ∙ refl` and `subst P refl u` are not `p` and `u`, and each has a lemma (`∙_refl`, `subst_refl`).
`pattern abbrev two+ : ℕ → ℕ` with `two+ n = suc (suc n)` names a pattern: a clause may match on `two+ n`, and `MissingCases` proposes it.
`pow-le-pow_right` compares exponents, and `pow-add` splits one.
`Prim.Native.Nat` also has `bit_and`, `bit_or` and `bit_xor`, which compute at numerals alone. Their laws are in `native.Bits`.
`primer-language.md` §4.7 has the rules for such blocks, and the form of a facade.
`pub` opens it to everybody who can name the module.
`pub` stands in front of a signature, `data`, `record`, `ruleset`, `instances`, `unfolding K = …`, a record's field or its `open`, `use`, `from` or `mod`.
`record r { f = a }` is `r` with `f` given anew, at the type of `r`; `r` is a name, or a term in parentheses.
`record r { p.f = a }` gives the field `f` of `r.p`: a label gives what `r.label` reads, also behind a field that the record opens.
`record {}` is the type with no field, and its one value.
`refl`, `sym p`, `p ∙ q`, `ap f p`, `ap₂`, `subst P p u`, `subst⁻¹`, `subst₂ P p q u` and `subst₃` (along two or three paths at once), `transport`, `fun_ext`,
`rg -n '^#' docs/primer.md` lists its sections, and each heading holds the words that you would look for.
`ring`, `field`, `linarith` and their kin are functions of `lib/solver`, for any commutative ring or ordered field: the last section of `lib/README.md` has the calls.
`rw add-suc` does, once for each use.
`rw e t` also finds the value in what a call of the goal computes to.
`rw e t` is a term, checked against the goal `G` that it stands at.
`rw` and `simp` find such corners only where the side that they seek shows them.
`rw` may take a bare law on paths at an outer part, or stop at a λ over a dimension: give the law its path, `rw (∙_refl p)`.
`shift_left n k` and `shift_right n k` compute without the power, the second at any `k`; `shift_left-mul` and `shift_right-div`, of `Prim.Native.Nat`, give the product and the quotient.
`simp` does not read `5` as `suc 4`.
`src/Lib.antt` is the library's root module.
`std.Nat`'s `◌+◌` recurses on its second argument: where it unfolds, `n + zero` computes and `zero + n` does not (`zero-add`).
`std`'s `take`, `drop` and `replicate` count in unary numbers: for native offsets take those of `native.List` (§6.10).
`steps 12800000`, the most that `grind` takes, raises that depth by 3.2 times.
`suc (n → ih)` names the induction hypothesis.
`test_bit n i` is `true` where digit `i` of `n` is set; digit 0 is the lowest.
`WellFounded.measure` is over the unary numbers; for the native `<` prove `m < n → Acc ◌<◌ m` by recursion on `n`.
`Σ_path`, `fst_path`, the chain `x ≡⟨ p ⟩ y ∎` (bring in `◌≡⟨◌⟩◌` and `◌∎`), `path_j`, `PathP`.
`◌≢◌`, `◌⊎◌` and `◌↔◌` are in `std.Logic`.
A `_` in `f _` is read off `f t` while `f` is shut; under `unfolding f`, for an `f` that matches on it, only where one term alone fits (`len _` at `len xs`): else write the term.
A `_`, an implicit or a level that only a hole's filling can decide is no such slip: it stands under the hole's goal, "waits for this hole: …".
A `let` line of a `do` block, `let x = e`, has no `in`.
A `let`-bound variable is seen through: after `let n : ℕ = 2 in …`, `n ≡ 2` holds by `refl`.
A `map` inside the block, or under a `mod … where` line, does so for its result: `zmap f (mk a) = toy.Toy.mk (f a)` at `toy.Toy.Zip {A = B}`.
A `mod` line alone brings no child into that check, so `antt check src/Lib.antt` can exit 0 above a child with errors.
A `Parse` or `Layout` error voids the whole file: nothing of it is admitted, and no other error or goal is printed.
A `pub` item can also be written by its module's whole path, library first, with no `use` line: `std.Nat.zero-add`.
A `use` line is an import of either form: `from M use …` for items, `use M` for a module.
A `use` line's path begins with a `mod` child or a named block of the module that you write in, with a name that another `use` line brings, with a library's name, or with `Prim`.
A `where` block follows a body, indented.
A branch on a `Dec` by `ite` (`std.Logic`) is proved by `grind_qf` or `rw (if_pos _ h)`; with no `rw` write the `Dec`, `if_pos d h _ _`.
A call of another function of the block is made, like a recursive call, on a part of the pattern at that one argument.
A catch-all is split only where a clause above it has a constructor: if all cases have one proof, keep one constructor's clause above it, as `both_zero_one` does.
A check of a DIR counts the holes, and shows their goals only under `--goals`.
A check of a FILE reads that file and the modules that it takes names from; of their notes and warnings it gives the number alone.
A check of the project's directory goes through every library that it mounts, the dependencies' hundreds of modules too, and prints a line for each.
A check of your library's `src` goes through your modules, and of the dependencies only what those reach.
A class's operator tells no type: for `2 · 3 ≡ 5` write `◌≡◌ {A = ℕ} (2 · 3) 5`.
A clause may have a name or `_` where a clause above it has a constructor: a catch-all.
A clause that covers no case is refused.
A constructor may be spelled like one of another type of the module, `[] : All P []`: in fields and indices the other's is meant.
A constructor of a type that the block declares is written by its whole path at other parameters too, but takes none as arguments: the expected type tells them.
A dash stands between two names after which a lemma is named (`length-drop`); a symbol counts as such a name (`to_ℕ-*`).
A declaration inside `mod _ (…) where` or a named block, or under a header line `mod M … where`, takes that line's levels and explicit parameters first when it is used from outside (§4.7).
A declaration is a signature line followed by clauses or `name = term`.
A declaration left with an `unsolved ?k` is not admitted, so its users get `DependsOnUnadmitted`; under `--allow-holes` they are checked, if `?k` is in its body.
A declaration takes all the parameters, used or not, and so does each mention of it.
A declaration that is accepted is passed over in silence: read the counts on the last line, and the exit status.
A declaration whose signature does not determine an implicit parameter `{A : …}` of the section wants `{A = …}` outside it: if it does not use `A`, declare it before the section too.
A declared record is nominal, is built by a literal that gives every field (by a tuple too, if its labels are `0`, `1`, …), and is used by `r.field`.
A definition may share its name with a child of its file: beside `mod min`, `min` is the definition and `min.zero` the child's.
A definition's clauses are shut to everything, the rest of its own file too.
A dependency's name is its key under `mounts` in `antt-project.json`.
A field is no instance for later fields: open it with a list (§4.3's example), or write `let instance s = p in …` in the later field's type.
A file is a module because its parent's header says so.
A FILE is checked only as a module of a library.
A file that stops at a layout or parse error has none of its declarations in those counts, wherever the error stands.
A file's header stands above every declaration, fixity lines included, and holds its `use` and `mod` lines.
A fixity line among the fields may name such a name.
A goal whose two sides must first be regrouped is `omega`'s.
A header line `mod M {ℓ} where` in `M.antt`, with no indented body, makes the whole file a section, and `from M {ℓ} A use f` applies such a module: `primer-language.md` §4.7.
A helper does not see the function that it hangs under: make the recursive call in the clause's body and pass it in, `go (f n) y`.
A helper has no `unfolding` line: it unfolds what its declaration unfolds, or says `unfold f in e`.
A hole in a lemma's place shows what is wanted there; `antt info` at its name shows its type at that use.
A hole there has a goal for each case; goals that read alike are shown once.
A label may be a number: later fields' types cite it as `«0»`, or by a name behind `as`, as in `0 as n : ℕ`.
A later case of an `elim` may be `_ ↦ e` or `x ↦ e`.
A later field whose type names `f` must be given too, unless its type stays the same.
A law about `2 ^ k` takes `k` first and serves at a numeral: `bit_and-two-pow-sub-one 8 x` proves `bit_and x 255 ≡ x % 256`.
A left side binds a name once, and there is no dot pattern.
A lemma that would be spelled like its function ends in `_lem`: `of_dual`, `of_dual_lem`. `primer-language.md` §4.1b has the rules together.
A line `unfolding f g` may stand between the signature and the clauses (§4.11).
A line that begins with `use` names a module: `use M.N`.
A long `note:` on a declaration goes on in indented lines too, a sentence to a line.
A longer one begins `in `decl`: ` and mostly goes on in indented lines: first what to write, if AnTT knows that it bears on the error, then where the two sides differ.
A misspelled constructor there is a name, and catches the rest; AnTT warns only where it is unused and near a constructor's name (§4.1 says which short names count).
A module is a file under its library's `src/` that a `mod` line names (§4.8), or a named block in such a file (§4.7).
A name behind a module, `Or.inl`, is the `inl` of a file `Or.antt`, or of a block `mod Or where`, which declares it or passes it on.
A name can be named in its own module and in the modules below that one: it is private.
A name that a `use` line brings and nothing uses may draw a warning, which moves no exit status.
A name there that is spelled exactly as a constructor of the type, which is hidden or not imported, is refused.
A native operation computes only at literals, so `x + 0`, `x + 1` and `a + suc n` are stuck.
A nearer instance hides no other, not under the same name either: a `let instance` beside a marked definition makes two fits.
A parameter is the same in every use of the type in its constructors: `lam : Tm (suc n) → Tm n` wants `n` as an index.
A parameter may be an instance argument, `mod _ {A : Type 0} ⦃o : Ord A⦄ where`.
A path `p : x ≡ y` is applied to an interval variable (`p i`) and built by `λ i. …` when the ends compute right; the ends solve no `_` under the λ.
A path between records is `λ i. record { f = p i; … }`.
A path goes on down to the modules below, by their `pub mod` lines, with no `use` line of their own: after `use std.Circle`, `Circle.Winding.winding-loop`.
A pipe through `tail` hides the exit status, unless the shell has `set -o pipefail`.
A plain `use` of a missing name, or of a module that its parent's `mod` lines lack, mostly does not: the line is refused, and only its users go unchecked.
A project that rests on one lists `"Prim.Axiom.lem"` under `"axioms"` in `antt-project.json`.
A projection binds tighter than application: `h t.0` is `h (t.0)`.
A proof is a term that you write.
A proposition is a type with at most one element up to a path (`IsProp`).
A record or tuple of facts that hold by `refl` needs no row for each: `search` or `grind_qf` proves the whole, and a new field then needs no edit.
A record type needs no name: `record { x : A; y : B x }` is a type, `record { x = a; y = b }` a value of it, and `p.x` a field.
A record's body opens its fields only, and none of its parameters; a parameter takes no fixity either, so apply it prefix, or declare the record in a `mod _` over it.
A relation that is an `abbrev` computes away, so a `_` for its argument often isn't read off the goal; under a declared record it is.
A reserved word is declared escaped: for `Or.elim` look for `«elim»`.
A set is a type whose paths are propositions (`IsSet`).
A sibling, or a module at the top of your own library, is written through the library: `from c.Top use T`.
A signature is `name : type`, or `name {ℓ} : type`, after its indentation and its marks (`instance`, `pattern`, `unfoldable`, `abbrev`, `axiom`, `pub`).
A type may not, but it may share its name with a named block (§4.7).
A type mismatch at an order, or at an equation with a variable and `+`, `-`, `*`, `/`, `%`, `min` or `max` at an end, names `omega`.
A value is `record { p = a; … }`, and a field may be named like one further down only if both are opened, the lower through it.
A value needs its type, as a tuple does.
A λ or a tuple needs its type from somewhere in the application around it.
abbrev both_zero : ℕ → ℕ → ℕ
abbrev ℕ• : Pointed
abbrev ◌·◌ : {A : Type 0} ⦃m : Mul A⦄ → A → A → A
After `use *` a module of that name comes first before a dot: write `(x).f`.
After `use *` that yields to something in scope of that name; a name in a list hides the outer name.
After `use std.Nat` that module's names are written through it: `Nat.zero-add`.
An `antt-project.json` in its folder or above must name a library whose `src` holds it; where none stands there, the nearest one in or above the working directory.
An `open` line may hide such a name, and above that line the name is then refused.
An argument, a constructor's field and what a `let` binds are computed when something first reads them, and then once.
An error begins `FILE:LINE:COL: Kind: `, and its message usually says what to write.
An implicit before the matched one that its type does not name is bound on the left, or `ih` is refused: `zip {B} = elim [ … ]` at `{A B : Type 0} → List A → List B → …`.
An impossible case is left out only when an index of the matched value itself rules it out, as `nil` is below.
An index equation solves `m` by a term over later arguments too, unless the term names one whose type depends on `m` (`IndexEquationNotSolved`).
An instance argument `⦃o : Ord A⦄ →` needs nothing to determine it, and goes in its own brackets everywhere: `f ⦃o = e⦄`, and `⦃o⦄` or `⦃o = x⦄` in a clause or a λ.
An instance's own `⦃ ⦄` are looked up in turn (`primer-language.md` has how far). Two fits that are not equal are refused, and so is a type with a blank: write the argument.
An item always stands in such a list: `from M use a`. The list has no brackets and does not nest; a long one goes on indented lines.
An occurrence that the type of another term ties to `a` is left, with a note; if none is left to rewrite, `rw` is refused.
An order between numerals is `le_by_compare 9 64 tt : 9 ≤ 64` (`native.Bridge`), and `le_by_compare 10 64 tt : 9 < 64`.
Another library names it `collections.Nat.Find`.
antt check --allow-holes FILE   # your working command: the goals and errors of one file
antt check src                  # the finishing line: exit 0 only when no hole and no error is left
antt check src 2>&1 | grep -v -e 'admitted (unchanged' -e ' 0 rejected, 0 with holes'
antt check … FILE 2>&1 | grep -v '^  '    # one line per hole and error, and the summary
antt check … FILE 2>&1 | sed 's/  (computed: .*//; s/  (unfolded: .*//; s/  (normal form not shown: .*//' | awk '/^ *\(unfolded:$/{s=1;next} s&&/^      /{next} {s=0;print}'    # no second forms on a line, nor an unfolded form in lines; a goal laid out over lines stays, with the line under it
antt info FILE:L:C-L:C          # the type of the term from the first position up to the second, or of the smallest around it
antt info FILE:LINE:COL         # what stands there: a hole's goal, a name's type, where it is defined
AnTT is a proof checker: a dependent type theory with Agda-like syntax and a Cartesian cubical core.
antt report FILE                # the check as JSON, with each declaration's steps
AnTT solves an implicit only when something forces it, and never guesses (a tactic's match may choose one).
antt type FILE NAME             # the type of a definition in FILE (antt nf FILE NAME: its normal form)
AnTT's tests check the snippets, output and names shown.
As an argument it usually has it.
assoc₄ : {A : Type 0} ⦃s : Semigroup A⦄ (w x y z : A) → w · x · y · z ≡ w · (x · (y · z))
assoc₄ ⦃s⦄ w x y z = simp s.assoc
At a use they are inferred, or written all or none, first, in braces, with commas.
At a use you may give one by name, at the place that its binder has in the signature:
at_levels : ℕ
at_levels = const' {0, 0} zero zero
Before you prove a relation `keeps` of a long program rule by rule, put a record `Keeps` of one field, `out : keeps r`, round it; state the rules again over `Keeps`, and take `.out` of the proof.
Behind the shared name the type's members come first.
Below are a class with an operator for all its instances and a class over it; the first two `abbrev` marks let the field `s.assoc` fit the goal.
Below it a `use` line has to apply a module, stand in a named block or begin at one (§4.7); `from M use x` may stand in `mod _` too.
Below, `Triple` is the definition `(n : ℕ) × (n ≡ n) × ℕ`.
Below, `{n : ℕ} {A B : Type 0}` is refused, and the refusal says which argument to declare before which.
Beside `mod Monoid`, `from Monoid use Monoid` is refused and stops the file: write `Monoid.Monoid`, or bring the type in `as` another name.
Beside it put an `antt-project.json` that holds `{"name": "scratch", "src": "."}`.
Binders: `(x : A) → B`, `(x y : A) → B`, `{x : A} → B`, `A → B`.
both_zero _ _ = 0
both_zero zero zero = 1
both_zero_one : (n : ℕ) → both_zero n 1 ≡ 0
both_zero_one _ = refl
both_zero_one zero = refl
But a name that a named block declares hides what the file has under it, inside the block; constructors go on sharing the name.
But a type and a module may share a name: after `use c.List` and `from c.List use List`, `List A` is the type, `List.nil` its constructor, `List.map` the module's function.
But where another argument's constructor sets that clause apart from those above, AnTT only warns.
By the recipes, `grw (bound, ← add-one-le h, ← add-one-le h) (le_of_eq (simp (add_assoc, add_left_comm 1 i 1)))` proves `i + i + 2 ≤ n + n` from `h : i < n`.
Closed arithmetic computes natively: `2 ^ 8 * 2 ^ 8 ≡ 2 ^ 16` and `1 + 1 ≡ 2` hold by `refl`.
const' a b = a
const' {ℓ κ} : {A : Type ℓ} {B : Type κ} → A → B → A
Constructors may share a line (`false true : Bool`), and a `ruleset` has no signature.
corner : ℕ
corner = far (record { x = zero; y = suc zero })
data Fin : ℕ → Type 0 where
data Light : Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
Declare a class's relation as a record of one field, `record ◌≤◌ {A : Type 0} ⦃o : Ord A⦄ (x y : A) : Type 0` with `out : o.le x y`: then a lemma's elements may be implicit.
Declare a monad transformer over `M` as a record with one field: under an `abbrev` its instance's `M` often can't be found, and over a shut definition the instance isn't found where that unfolds.
Do not cut lines with `cut -c`: a message's advice may stand past the cut.
Do not write levels or implicit arguments in advance.
Do so between `∥` and `∥₁` too, and for a function type as well: `∥ ((n : ℕ) × P n) ∥₁`, `∥ (A → B) ∥₁`.
Don't mark a definition whose arguments stand only under a native operation, as in `NonZero (a * b)`: it may fit `NonZero (suc k)` and `NonZero k`, so those look-ups are refused.
Each copy holds by `refl`; at a variable the call is stuck.
Each helper needs a signature, with no `_` that only its body or its uses would solve; it sees the clause's variables, and is in scope for the body and for later helpers.
Elsewhere a note under it says "If they should be equal, what stands between them may be `◌+◌` (`Prim.Native.Nat.◌+◌`)", and what to write.
Equality is the path type `x ≡ y`, a function out of the interval `𝕀` with fixed ends.
Every clause of a function has the same number of explicit patterns.
Every declaration's elaboration and kernel check run under a deterministic limit, fifty million steps by default.
Everything that a command prints stays in your context.
Excluded middle and choice are the axioms `lem` and `ac` of `Prim.Axiom` (`from Prim.Axiom use lem`); their types are `Lem` and `Ac`.
far : record { x : ℕ; y : ℕ } → ℕ
far p = p.y
Find a declaration with ripgrep over the `src` folder of each library that `antt-project.json` names or mounts (DIR below).
Finish with `antt check src`, the folder of your library's sources.
first_of_two : record { x : ℕ; y : ℕ } → ℕ
first_of_two p = let record { x = a; .. } = p in a
flagged : (b : ℕ) → b < 64 → bit_or 0x80 b ≡ 128 + b
flagged b h = grind bit_laws
For `(a % m + b) % m` write `rw mod-add-mod grind` (the mirror is `add-mod-mod`); with the bare lemma listed, `grind` may spend its steps before it finds the proof.
For `omega`, `grind` and `grind_qf` add `"native-extensions": ["nat"]`; they need no mount.
For a fact over all bytes, test all numbers below 256 by a Boolean function: `of_all_below 256 p refl` (§6.10).
For a monad or a functor take a section over `{M}` and `(m : Monad M)`, with `open m use ◌>>=◌`; beside `⦃m⦄` a look-up wants `M` written.
For a proof to be found, `{t : T d}`, write `⦃t : T d⦄`: it is looked up at what `T d` computes to.
For a scratch file, call it `Lib.antt`, so that it is a root itself.
For any other recursion, recurse on one more argument that bounds how deep the calls go (fuel).
For products there are `mod-mul-mod`, `mul-mod-mod` and `mul-mod`, the last for `rw`: `simp` loops on it.
For squares, dependent paths, higher inductive types and univalence read `primer-cubes.md` first.
For the laws of the native numbers mount `lib/native`, and for `≡` `lib`, as `lib/reals/antt-project.json` does.
For the native numbers they are in `native.Nat` (`lib/native/src/Nat.antt`), most under the same names.
For what is not linear try `grind` (`x ≤ m` gives `x * y ≤ m * y`), then lemmas, by hand or with `rw`, `simp`, `search`, `grw` and `cc`.
From `h : i < n` in reach, `omega` proves `i + i + 2 ≤ n + n`.
From `std.Path` (`lib/src/Path.antt`):
from native.Bits use bit_laws, digit_laws, eq_of_test_bit-eq
from native.List use drop, length, lengths, take
from native.Nat use mod-eq_of_lt
From outside it takes the block's explicit parameters first, in order.
from Prim.Native.Nat use bit_or, ℕ, ◌*◌, ◌+◌, ◌/◌, ◌<◌, ◌^◌, ◌≤◌
from std.Bool use Bool, cond, false, true, ◌&&◌, ◌||◌
from std.List use List
from std.Logic use ◌⊎◌
from std.Path use ◌≡◌
from std.Path use ◌≡◌
Give the head's implicit by name, as the message says, or move the literal into a `where` helper or a typed `let`.
half (suc (suc n)) = suc (half n)
half (suc zero) = zero
half : ℕ → ℕ
half zero = zero
half-pred : (n : ℕ) → ¬ (half n ≡ zero) → (m : ℕ) × (half n ≡ suc m)
half-pred n h = go (half n) refl
Hand over the one hard part: `search (lemma x)`, `grind_qf (lemma x)`. `cc` proves one path, no record.
head (cons a v) = a
head : {A : Type 0} {n : ℕ} → Vec A (suc n) → A
If it fits 200 bytes it is one line, which ends ` (in `decl`)`.
If ripgrep finds a name below a private module (`mod Defs`, with no `pub`), import it from the file above, which passes it on with `pub from … use`.
If the right-hand side needs a head or a tail, name the constructor's own implicit arguments: `flip (fcons {a = x} {l₁ = xs} h t) = …`.
If you have no `antt` yet: `cargo build --release -p antt`, in AnTT's folder, makes `target/release/antt`.
In a `mutual` block of functions each function matches one argument on which the calls between them recurse; it may match others too.
In a boundary or a pattern write the other behind its type, `List.[]`.
In a clause, and beneath a case's constructor, its parts may be constructors.
In a library of algebra or logic you will rarely need `hcom` or `coe`.
In a module one name means one thing, but for constructors of two types: anything else that is spelled like a name that a `use` line brings is refused.
In a record's body, `open p use *` may stand directly under a field `p : A`, of a declared record `A`.
In a recursion on a value of an indexed type, declare what the type's parameters name before its indices (`NotStructural` if not).
In a run that elaborates the module its count line reads `0 rejected, 0 with holes, 1 with undetermined implicits`, and §2.1's filter hides it: go by the exit status, 1.
In a set you never need those lemmas: two parallel paths are equal by the set's `IsSet`.
In a signature or a probe, or where a definition that is shut stands there too, the refusal itself may say "`◌+◌` (of `Prim.Native.Nat`) does not unfold here".
In a signature, `{x : A} →` is found at each use where `x` stands in pattern position in a later explicit argument's type or in the result, or where `A` has just one value.
In an AnTT file it wants no import, only the extension `nat`.
In an index, as in `Vec (m + n)`, write an `abbrev plus` by clauses: under the native `+` a `simp` moves the value, and the function's laws no longer hold by `refl`.
In index arithmetic prove the fact at variables, `i * w + j < h * w`, and apply it at `i + o`; if `grind` fails at a `%`, bind the bounds that it doesn't need as `_`.
In the declaration each field has a line of its own: `one two : A` and `one : A; two : A` are refused.
In the form with no scrutinee `ih` takes the `{ }` and `⦃ ⦄` arguments behind the matched one as explicit ones: at `(k : ℕ) {A : Type 0} → A → List A` write `ih _ a`.
infixl 70 ◌·◌
Inside another type there is no `{x : A}` or `⦃x : A⦄`: write `(x : A)`.
Inside the block a sibling is used as it is written: the block's parameters cannot be given to it there, not by name either.
instance abbrev nat_semigroup : Semigroup ℕ
instance abbrev semigroup_mul : {A : Type 0} ⦃s : Semigroup A⦄ → Mul A
is_zero : (n : ℕ) → Option (n ≡ zero)
is_zero = elim [ zero ↦ some refl | suc m ↦ none ]
It also has `bit_and`, `bit_or`, `bit_xor`, `shift_left`, `shift_right` and `log2`. No tactic reads them unasked; §6.10 has their laws.
It also joins a type to a name, as in `Unit-prop` and `IsPrefix-mem`, and stands nowhere else.
It always has its name: `⦃_ : Ord A⦄`, `⦃Ord A⦄ →` and `f ⦃e⦄` are refused.
It does not count under an axiom, nor under a definition that is shut, or stuck on it, on another argument of the signature or on a block's parameter.
It finds the `x ∷ r` of a list from `l ≢ []` or a test, and not from `0 < len l` (`grind` does). Write any other value, with a call for each later part: `(v, grind_qf, grind_qf)`.
It holds no glob, and where parameters stand, its own or those around it, no `pub ruleset` and no `pub instances`.
It is flat: `(a : A) × P a × Q a` is one type with three fields `.0 .1 .2`, and differs from `(a : A) × (P a × Q a)`.
It leaves a line `…[cut: the first 150 of …])`: that speaks of the unfolded form, not of the goal above it.
It may be opened again further down in its file: `mod Bag {ℓ} {A} ⦃o⦄ x where` lists the same names, each implicit one in braces of its own.
It may hold `pub from … use` lines, to gather names from several modules under one name, but none whose names were given terms or level parameters, nor `pub use` of a module.
It splits on the tests and matches that the goal and the hypotheses compute through, takes records, `×` and `⊎` apart, and closes each case.
It stands for one copy of itself in each case that no clause above it takes, and its body is checked in each.
It wants `from native.Bridge use le_by_compare, IsLe` and the line `unfolding IsLe`.
Its pattern is `record { x = a; y = b }`: it names every field, in any order, or ends in `..`, which binds nothing.
Its text is `crates/antt-elab/prelude/Prim.antt`.
Its type must be one that AnTT can infer: bind a literal, a tuple or a hole by a typed `let`.
Its whole path takes them: for a sibling at another type or instance write `toy.Toy.f {A = ℕ}`.
Join the words of a name by `_`, as `to_list`, `add_comm` and `≤_refl`.
Later fields may write `x` for `p.x`, an operator too.
le_down : {n m : ℕ} → suc n ≤ suc m → n ≤ m
le_down h = suc-le-suc_iff.0 h
Leave them out, and add one when AnTT asks for it by name (`to decide it, write:`), which costs one check.
Left out, it is the one fit in scope: a variable that `⦃ ⦄` binds, whether or not the clause names it, or a marked definition.
Level parameters stand in braces right after the name, in the signature only.
light : Lamp → Light
light s = cond s.cut off (cond (s.dark && (s.moved || s.held)) on dim)
log2_fuel (suc k) (suc n) = suc (log2_fuel k (half (suc n)))
log2_fuel (suc k) zero = zero
log2_fuel : ℕ → ℕ → ℕ
log2_fuel zero n = zero
Marks may stand in front of the signature, in the order `pattern unfoldable abbrev pub`, or `axiom pub`, with `instance` first, but not with `pattern` (§1, §4.8, §4.11).
NAME is read as a regular expression: write `\` before each `+ * ? ^ $ | [ ]` in it (`◌\+◌`).
Name the functions on the `unfolding` line; a function that is shut is an unknown to it.
nat_semigroup = record { mul = record { ◌·◌ = ◌+◌ }; assoc = add_assoc }
near : record { x : ℕ; y : ℕ } → ℕ
near = λ record { x = a; y = b }. a
Neither form takes the other's place: `from M use N` for a module is refused.
No tactic chooses a `_` or an omitted argument from outside its call: write the witness in `(w, rw e t)`, and `{n = k}` in `index (λ p. rw (lp, p))`, where only `lp` would tell `n`.
Nor does it where `m` is a function or a path, or where the later argument's type is a path type, is shut, or is bound outside the signature (a section's parameter, an outer clause's variable).
Nor where the later one stands only under a shut definition, a native operation (`n + 1`) or a variable bound outside the signature: declare it before `m`.
Older text writes `use M.{a, b}`, which is still read: write `from M use a, b`.
On a scrutinee bind them on the left, `f k {A} = elim k [ … ]`: there `ih` takes none of them.
On the left of a clause `{u}` binds the implicit named `u`, and `{a = x}` binds the implicit `a` as `x`.
on_needs : (s : Lamp)
on_needs s = grind_qf
One shape can still double, in the kernel too: `f (suc n) a = f n (f n a)` with a base case that calls another definition (`primer-pitfalls.md`).
One that supposes `use` lines has `(to paste this, add: …)` on a line of its own.
Only a name, `)` and the closer of a plug-in's syntax (`⟦…⟧.f`) take the dot: put any other term in parentheses first.
open ℕ• use point as base
Or use well-founded recursion (`WellFounded.fix`, the `fix` of `std.WellFounded`).
Outside `mutual` it may also write the pattern's constructor or tuple again, with a part of one field's pattern in that field.
Over a folder, the last line then says "N with errors" behind its count of modules.
Parameters stand left of the colon, indices right of it, constructors under `where`. A parameter or an index may be implicit.
Pattern matching is compiled to eliminators, and recursion is structural.
pred : ℕ → ℕ
pred = elim [ zero ↦ zero | suc n ↦ n ]
Prefer three quick checks to one long deliberation.
Prove by `fix-eq`. At closed arguments `fix` runs by `refl` under the `unfolding` line that the refusal names.
pub record Pointed : Type 1 where
Rattle has definitions and laws of its own for all this: through Rattle use those.
record Lamp : Type 0 where
record Mul (A : Type 0) : Type 0 where
record Semigroup (A : Type 0) : Type 0 where
Records have η.
Recursion is structural: a call is on a part of the clause's own pattern, at any depth.
Recursion on an argument of type `Acc (length xs)` is refused as not structural: take `n`, `Acc n` and a bound `length xs ≤ n`.
rg -L -n '^\s*((instance|pattern|unfoldable|abbrev|axiom|pub) )*\S*PIECE\S*( \{[^}]*\})? :' DIR     # the names that hold a piece
rg -L -n '^\s*((instance|pattern|unfoldable|abbrev|axiom|pub) )*NAME( \{[^}]*\})? :' DIR            # where NAME is declared
rg -L -n '^\s*(pub )?(data|record) NAME( |$)' DIR                            # a data type or a record
room (suc n) i = n
room : (n : ℕ) → Fin n → ℕ
room zero i = elim i [ ]
See that a function unfolds where you stand (§4.11), and which argument it splits on, before expecting a goal to compute.
semigroup_mul ⦃s⦄ = s.mul
Several functions may match on one type.
sliced : (xs : List ℕ) (at n : ℕ) → at + n ≤ length xs → length (take n (drop at xs)) ≡ n
sliced xs at n h = omega lengths
So `a / d ≤ k` holds at `d = 0` whatever `a` and `k` are: where a statement divides or subtracts, say `0 < d` or `b ≤ a` too.
So `ap f p` is `λ i. f (p i)`, and `fun_ext h` is `λ i x. h x i`.
So `cond`, or any if-then-else that is a function, stops a recursion.
So `mod Parser` drops the type `Parser` from `pub from Parser use *`, in silence: call the child `Defs`.
So `refl`, `sym`, `ap` and function extensionality are ordinary library definitions.
So `⊥` is in `Type 0`; at a level write `Empty {ℓ}` (`std.Logic`).
So a class has no output parameter: make such a parameter a field.
So a new file is a file and a line: a file that no `mod` line names is refused in a check of it or of its folder, and the refusal gives the line to add.
So a small helper that a lemma's statement names carries the whole section into that type, any proof among the parameters included: declare such a helper before the section, over just what it uses.
So a tuple's nesting must follow its type exactly: `(a, b, c)` for the first, `(a, (b, c))` for the second.
So a use may have to write `{n}` in `m + n` and `{B}` in `B (p i)`, if they stand nowhere else. A dimension, a face, and a `{_ : A}` that nothing determines are refused.
So a wrong guess about a lemma's exact form, an implicit, or which side of a path you need costs one check.
So Agda's `Fin`, with its own `zero` and `suc`, stands beside an imported `ℕ`. Where nothing tells the type, as in `suc a ≡ suc b`, write `ℕ.suc a`.
So can any item of your own file that is declared above, which helps where a variable hides its name.
So does a `mod` line with no file, and a `use` of a library or an operator that is not there, or of a module that is private or broken (`Scope`).
So does a `pub` or `unfoldable` `use` of what is missing, and `from M use N` for a module or `use M.a` for an item.
So keep in the block only functions that call each other: a helper that never calls back goes before it.
So use no `·` in place of a module: for `List·map`, declare `map` in the module `List`.
So write an index as `suc n`, not Lean's `n + 1`, in a constructor and in a type that a function matches at: `head` over `Vec A (n + 1)` is refused.
Some 15 such tests may use up `grind_qf`'s steps too.
some_path : (a b : ℕ) → a ≡ b → some a ≡ some b
some_path a b p = ap {B = Option ℕ} some p
src/Holes.antt:19:49: goal ? in `unit_right₃`
sum_of : record { x : ℕ; y : ℕ } → ℕ
sum_of p = let record { y = b; x = a } = p in a + b
swap_iff : {A B : Type 0} → A ↔ B → B ↔ A
swap_iff e = (e.1, e.0)
t1 : (n : ℕ) → suc (zero + n) ≡ suc n
t1 n = rw zero-add refl
t2 : (n m : ℕ) → n ≡ m → suc m ≡ suc n
t2 n m p = rw (← p)
t3 : (P : ℕ → Type 0) (n : ℕ) → P (zero + n) → P n
t3 P n h = rw zero-add at h
t4 : (f : ℕ → ℕ) (n : ℕ) → f (zero + (zero + n)) ≡ f n
t4 f n = simp zero-add
t7 : (a b : ℕ) → a ≡ b → some a ≡ some b
t7 a b p = search some_path
t9 : (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (a b c d : ℕ) → b ≡ a → c ≡ d → f (g a c) ≡ f (g b d)
t9 f g a b c d p q = cc
Take `F2 R : List A → List B → Type 0`, whose `fcons : R a b → F2 R l₁ l₂ → F2 R (a ∷ l₁) (b ∷ l₂)` has `a b l₁ l₂` implicit.
That holds in the record's module and below it; `pub open p use *`, under a `pub` field, makes it hold everywhere.
That is: bare, applied to variables that are bound inside that type (not by the signature), or with each of its fields projected; also under constructors, type formers or bound variables.
That module's text is `crates/antt-native/modules/Nat.antt`.
That ℤ takes no numeral: write `of_nat 5` and `neg_of_nat 5`. To compute with them, add `computes` of `native.Int` to the `unfolding` line.
The answer comes back in seconds with every hole's context and goal.
The call's other arguments may change, also one that stands before the matched one: `acc a (suc n) = acc (suc a) n`.
The file of `A` may be `src/A/Lib.antt` instead, and never both.
The fine print of this section is `primer-goals.md`.
The fine print of this section is `primer-goals.md`.
The fine print of this section, with the measurements, is `primer-pitfalls.md`.
The fine print of §4.1 to §4.8 and §4.11 is `primer-language.md`.
The fine print of §4.9 and §4.10 is `primer-tactics.md`.
The first also cuts what a stuck call waits for (§2.3), where a second form stands before it.
The first program of a bind that is an `abbrev` and matches on it is read off the goal only once the next step is known: for a `.0` in that step, write the program, or the type of the step's binder.
The full account is `surface-syntax.md`.
The goal says what a stuck call waits for (§2.3): split on that.
The laws of ℕ, those of `≤` among them (`le_refl`, `le_trans`), are in `std.Nat`.
The libraries pass structures this way: a law record over explicit operations, taken as a section parameter.
The line is `from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌*◌, ◌-◌, ◌/◌, ◌%◌, ◌^◌, ◌≤◌, ◌<◌`. Its `compare` returns that module's own `Ordering`.
The line may stand in a `where` block too, over a variable of the clause or any other term whose type can be inferred: `f c = x` with `where open c use x`.
The mark is `instance nat_ord : Ord ℕ` (also in `where`) or `let instance o = e in …`; from another module, name it, or a set (`pub instances s = (a, b)`), on a `use` line.
The native numbers are `Prim.Native.Nat`, under `"native-extensions": ["nat"]` in the project file.
The only glob is of a module below your own: `pub from Basic use *` in `c/Set.antt` passes on every `pub` name of its child `c.Set.Basic`.
The operations are total, as in Lean: `a - b` is 0 where `a < b`, `pred 0` is 0, `n / 0` is 0, `n % 0` is `n`, and `0 ^ 0` is 1.
The other fields may change: `t (suc a, b) = t (a, suc b)`. Beside a call on a field itself, such a call is often refused.
The pages `primer-*.md` beside it hold the fine print, under the same section numbers.
The pattern takes a declared record apart too, and `..` may leave its private fields out; at a field that takes implicit arguments write `_`.
The ports spell Lean's names in AnTT's style (§4.8): `le_refl` stays, Lean's `length_drop` is `length-drop`, and Lean's `toList` is `to_list`.
The prelude `Prim` is open in every file:
The refusal says which text was being elaborated, where the steps went, and often the two types being compared.
The rules' programs and states can then be implicit, but explicit and given as `_` if they stand under a `cond` alone.
The same holds where a `use` line brings the other.
The second also hides a probe's verdict, and all but the first line of a long error or note.
The type of an implicit that stands there whole counts too: a lemma over squares may take its sides and its corners implicit.
The type of an instance argument determines no implicit: beside `⦃m : Metric R X⦄`, `R` stands in pattern position elsewhere too, or is written.
The types of one `mutual` block have the same parameters, their constructors take distinct names, and no function's type there names another function of the block.
Their sets, `bound` and `order`, are in `native.Numerals`, where each line below stands as a checked example.
Then `c.x` means `c.p.x` where `c`'s own record has no field `x`, and so on down; AnTT prints the short path.
Then give the later tests a function of their own, prove a lemma about it, and list that at its arguments.
There are two recipes. Under either, where a function is applied to its own result, prove the inner value as a lemma first.
There is no search by name or by statement.
There is no type ascription: a typed `let x : T = e in body` or a helper with a signature serves.
third : Triple → ℕ
third t = t.2
This keeps what is not finished, notes and warnings, and the count lines:
Those arguments are all of one type, as for `even` and `odd` on `ℕ`, or of types of one `mutual` block.
Three older recipes do by lemmas some of what `omega` does, and they go where it does not: `grw` under any function that has a congruence.
Three slips break more than the declaration that you are editing, so fix them first.
To `use` a library, name its folder under `mounts`, as `docs/primer/antt-project.json` does: `"mounts": {"std": "../../lib"}`.
To bring in one more name, add a line `from M use name` below the others.
To use a lemma that states one, take a half: `.0` is `A → B`.
twice : ℕ → ℕ
twice n = n + n
twice-half : ℕ → ℕ
twice-half n = let h : ℕ = half n in h + h
twice-zero : twice zero ≡ zero
twice-zero = refl
Two filters keep it short:
Two roads to one class are one fit only if they compute to one value: mark each instance on the roads `abbrev`.
Two such types are equal if they have the same labels in the same order, at equal types.
Typed binders, which serve under `let` (§4.6), decide nothing in an argument: `(λ (n : ℕ). n + 0) ≡ (λ (n : ℕ). n)` is refused.
Types are in upper camel case.
unfolding light
unfolding Triple
unfolding twice
Universes are `Type 0`, `Type ℓ`, `Type (ℓ ⊔ κ)`, `Type (ℓ + 1)`, and there is no cumulativity.
unpacked : (k hi lo : ℕ) → lo < 2 ^ k → bit_or (hi * 2 ^ k) lo / 2 ^ k ≡ hi
unpacked k hi lo h = rw (← mod-eq_of_lt h) (eq_of_test_bit-eq _ _ λ i. simp digit_laws grind_qf)
Use a module where it gives a reader a place to look, and don't force a lemma about two functions into one.
vmap : {A B : Type 0} {n : ℕ} → (A → B) → Vec A n → Vec B n
vmap f (cons a v) = cons (f a) (vmap f v)
vmap f nil = nil
What a check of `docs/primer/src/Holes.antt` prints for its third hole, `sym (sym (𝓜.comm a u ∙ {! hu u !}))`:
What has not changed since the last check under the same `--step-limit` is taken from the cache, on the recorded verdict.
What you may look for, coming from Lean, Agda or Rocq, and what AnTT has:
Whatever your file names itself, by a declaration, a `use` line (not one that gives terms, §4.7) or a `mod` line, covers a glob's name of that spelling.
When you copy a neighbor's proof as a template, drop its `{x = …}`; a `{ℓ}` that a library still writes is mostly needed.
Where `ap` unfolds (§4.11), `ap f refl` is `refl` by computation.
Where `e` has a type of its own (a name, an application, a λ with typed binders over such a body), `let x = e in body` does without the type.
Where a match forces two values to be one, give each its own name, or `_`: AnTT knows that they are one.
Where a proof is long or near the step limit, make its helpers top-level, and name on its `unfolding` line each one that it computes with (`slow-checks/0-where.md`).
Where it stands only in a clause of `g` that has not fired, `rw (e, g) t` may reach it (§4.9), and then the refusal names `g`.
Where nothing in the application decides the type you get `ExpectedFunctionType` or `ExpectedRecord`, at the term that lacks it.
Where nothing is said of two sides, what is wrong may stand behind what to write, after a dash.
Where only another argument's type shows that a case is impossible, write its clause, with `elim i [ ]` for the whole body (`MissingCases` if not).
Where several values each go through one ladder, prove a lemma about one value, and leave the ladder shut.
Where something hides a library's name, write `package.` in front of it.
Where the proofs of proposition-hood come from:
Where the types name another instance than the one in scope, write `⦃o = _⦄`.
Wherever the type that you need is not obvious, write a hole at that point, or `{! candidate !}`, and read the goal block.
While it is a shut definition, they are read off too; as an `abbrev` it shows no `A`, so make one element explicit and write it at each use.
With `e : a ≡ b`, every occurrence of `a` in `G` is replaced by `b`, and `t` must prove the result.
With an indented body it is a private block `M.M` inside the file, which no other file can use.
With the indices written as patterns AnTT splits them first: the mixed cases want absurd clauses, and it takes three to five times the steps (`primer-pitfalls.md`).
Within `grind_qf`'s steps, a false claim over functions that are open comes back with the values that break it.
Without such a line it has the record's fixity, under a new name too: `◌·◌ as ◌+◌` still binds as `·`.
Write `flip (fcons h t) = fcons h (flip t)`.
Write `n << k` as `n * 2 ^ k`, `1 << k` as `2 ^ k`, `n >> k` as `n / 2 ^ k` and `!n` at `w` digits as `bit_not w n`.
Write `t.0` and `r.f` with no space, after a variable, a definition or a term in parentheses: `(g x).0`.
Write `◌≡◌ {A = ℕ → ℕ} (λ n. n + 0) (λ n. n)`.
Write each proof only as far as you can see it, and put a named hole `?h₁`, `?h₂` … at every sub-term that you are not sure of.
Write such an argument out: a `_` there may be solved and still be refused (`NotStructural`).
Write the test of a `cond`, or a count, where a tactic's goal names it.
x_less_one : record { x : ℕ; y : ℕ } → ℕ
x_less_one _ = zero
x_less_one record { x = suc a; .. } = a
You leave a hole, `?`, and AnTT tells you the hole's context and goal.
| "does not unfold here": `unfolding`, `abbrev`, `unfoldable` | §4.11 |
| `data`, clauses, `elim`, recursion | §4.5 |
| `IsProp A`; `IsSet A` | `IsProp-prop` (`std.HProp`); `Π_prop (λ a. Π_prop (λ b. IsProp-prop))` |
| `n ≤ m` | `le_prop` (`std.Nat`; for the native numbers `native.Bridge`) |
| `omega`: linear arithmetic over the native numbers | §6.3 |
| `rw`, `simp`, `search`, `grw`, `cc`, `omega`, `grind`, `grind_qf`, `hlevel`, `assumption`, `reify`, `first_of` | §4.9, §4.10, §6.3, `primer-tactics.md` |
| `where`, `let`, `do`; sections; `use`, `from`, `mod`, `pub` | §4.6, §4.7, §4.8 |
| `⊥`, `¬ A`, `Unit` | `⊥_prop`, `¬_prop`, `Unit-prop` |
| a lemma, a name, a module | §3, `primer-goals.md` |
| a truncation, a disjunction | `∥∥₁_prop`, `∨₁_prop` (`std.Logic`) |
| a Π, a product, a Σ | `Π_prop`, `×_prop` (`×₃_prop` for a flat triple), `Σ_prop` (`std.HLevel`) |
| an equation in a set | `s x y` for `s : IsSet A`; law records carry the field `is_set` |
| AnTT through Rattle | Rattle's own guide |
| bits, masks, bytes; `take`, `drop`, `length` at native numbers | §6.10 |
| case splits on `Bool`, enums, `Option`: `grind_qf` | §6.9 |
| holes, probes, how to read a goal, errors by kind, the exit status | §2, `primer-goals.md` |
| how to go about a proof | §7 |
| names, spaces, reserved words, numerals | §4.1 |
| paths, `IsProp`, `IsSet`, truncations | §5 |
| quoted text, `String`, `Char` | `primer-language.md` §4.1 |
| squares, `hcom`, `coe`, higher inductive types, `V` | `primer-cubes.md` |
| the fine print of §4 | `primer-language.md`; the whole language: `surface-syntax.md` |
| the step limit, arithmetic, numbers, slow checks | §6, `primer-pitfalls.md`, `slow-checks.md` |
| the type | its `IsProp` |
| tuples, `×`, `.0 .1`, `↔`, records | §4.4 |
| universe levels; implicit arguments, `{x = e}`; type classes, `⦃x = e⦄` | §4.2, §4.3 |
| what AnTT lacks: `sorry`, `postulate`, `by`, `with`, `match`, `Prop` | §1 |
| worked files: a small project | §8 |
| you look for | read |
|---|---|
|---|---|
§3's first pattern over that file finds one; add `-A3`, since a long type stands on the lines below.
ℕ• = record { carrier = ℕ; point = zero }
ℝ and analysis are in `lib/reals` (no axiom) and `lib/reals-classical`: read their section of `lib/README.md`, then the head of `Field/Solve.antt`.
ℤ and ℚ are in `native.Int` and `native.Rat`; `omega linear`, with the set of `native.Int`, reads that ℤ.
◌·◌ ⦃m⦄ = m.◌·◌
