# AnTT's primer, the fine print of §4: the language

The short form is `primer.md`, beside this page, under the same section numbers.
Read that first.
§4.9 and §4.10, the tactics, are in `primer-tactics.md`.
`rg -n '^#' docs/primer-language.md` lists what is here.
AnTT's tests (`crates/antt/tests/primer.rs`) check the snippets and the errors named.

## 4. The language

The full account is `docs/surface-syntax.md`.

### 4.1 Names, spaces, Unicode, `λ x. e`, reserved words, comments, numerals, quoted text

- Unicode only: `→ λ × ≡ ↦ 𝕀` have no ASCII spelling.
  `λ x y. body`: a dot ends the binders.
- A name is any run of characters other than spaces and `( ) { } ⦃ ⦄ . ; , @ " « »`.
  So `n+n` is one name: put spaces around every operator (`n + n`, `x ≡ y`, `¬ A`).
  These are no names: a numeral, `_`, what begins with `?` or `--`, and `→ × ↦ = | : [ ]` alone or as a part of an operator's name.
- `◌` (U+25CC) in a name marks an operator's argument places (`◌≡◌`, `¬◌`, `∥◌∥₁`).
  A word that holds a `◌` must be an operator's name: places and parts alternate, and each part is itself a name.
  A `_` in a name marks nothing: `max_len`, `x_2` and `_+_` are plain names.
- `«in»` is an escaped name.
  What stands between `«` and `»` is one atom, such as a reserved word or a number. It holds a name's characters only and no `◌`, and is no hole or `_`.
  Where the bare word is a name too, the two are the same name: `«x»` is `x`.
  Most of AnTT's messages write a name as an escaped name when the name would not read back bare.
  AnTT's messages advise an escaped name in most places where a reserved word is declared or bound.
  You rarely need to write one: choose another name, unless the name is not yours to choose (a rendering of another language's `as` or `in`).
- An operator is used infix once a fixity is in scope (`infixl 70 ◌⊓◌`; an operator of another module brings its own), and prefix by its full name always: `◌⊓◌ a b`.
  An operator whose name neither begins nor ends with `◌` needs no fixity.
  Without a `use` line for it, write its module before its first part only: `a X.* b`, `X.if b then x else y`.
  `(◌+ 1)` and `(1 +◌)` are sections.
- A `λ`, a `let` or a `do` block (§4.6) that is the LAST thing in an application needs no parentheses.
  A `λ`, a `let` or a `do` block (§4.6) that is the LAST thing after an operator needs no parentheses.
  Such a `λ`, `let` or `do` block reaches as far right as it can.
  Examples are `Π_prop λ a. …`, `m >>= λ a. f a` and `rw e λ x. …`.
  Anywhere else as an explicit argument it is parenthesized, also between the parts of an operator: `map (λ x. x) xs`, `if (λ n. n) then a else b`.
  Between two parts a `do` block needs none, if the next part, such as `else`, begins a line left of the block's statements. Inside another `do` block, indent that line past that block's statements.
- A constructor that lacks an explicit argument is a function of every field from there on, implicit ones too. To leave those out, write a λ.
- Comments are `-- …` and `{- … -}`.
  Layout is by indentation.
- A reserved word written bare cannot be a name.
  Escaped it can: `«in»`, `«package»`.
  So can a number, `«0»`.
  The reserved word `deriving` cannot be a name even when escaped.
  The reserved words are these:
  `data record deriving module where use mod pub package open as`,
  `unfoldable abbrev axiom unfold unfolding ruleset mutual infix infixl infixr elim let in do`,
  `λ Type 𝕀 𝔽 coe fcoe tcoe hcom com`.
  `from` is none of them: it is a word only first on a line, after marks, with a `use` outside all brackets before any `:` or `=`.
  (`rw`, `rw⁻¹`, `simp`, `search`, `grw`, `cc`, `omega`, `grind`, `grind_qf`, `hlevel`, `assumption`, `reify`, `first_of` and `cap` are `Prim`'s names, §4.9.
  A name of yours so spelled shadows them, and `Prim.rw` still reaches the tactic.
  So are `V`, `vin`, `vproj`, `in_s` and `out_s`.)
  The prelude's `∨` and `∧` join cofibrations; disjunction of propositions is `◌∨₁◌`, conjunction is `×`.
- In a pattern a bare name that is a constructor or a `pattern abbrev` in scope matches that, and binds no variable.
  (Only `{no}` in braces does: it binds the implicit argument `no` under its own name.)
  `yes` and `no` are `Prim`'s constructors, and so is `refl` until a `use` line brings in the path `refl`: `f no = …` is a match unless the file hides that name by a definition.
  Give the binder another name.
  A plain binder of a `λ`, a `let` or a signature may take such a name; a component of their tuple patterns may not, nor the `y` of `λ {x = y}.`.
- A numeral takes its meaning from the type expected where it stands (`three : ℕ`, `three = 3`) and is an error where none is known.
  It cannot stand in a pattern: for `f 0 = …` write `f zero = …`.
  It is written in decimal, or in hexadecimal, octal or binary as in Rust: `0x1f`, `0o37`, `0b11111`.
  A byte is written as in Rust too: `b'a'` is 97, `b'\n'` 10, `b'\xEF'` 239.
  One `_` may stand between two digits: `1_000`, `0x9e37_79b1`.
  A term does not keep how a numeral was written, so goals and type errors show every number in decimal; a syntax error quotes it as written.
- So does a quoted text, `"aλ\n"`: it is a `String` or, with one character, a `Char`, of `Prim.Native.String` and `Prim.Native.Char`, under `--allow-native-ext nat,char,string`.
  The escapes are Rust's, but a text ends on its line: no backslash carries it over.
  In a text nothing begins a comment.
  `String` has the constructors `[]` and `◌∷◌`, which a `use` line may bring beside `List`'s, or under other names (`[] as []ˢ`).
  Recurse on them for a literal's characters; `code c` is a character's number.
  A quoted text is no pattern: test in the body, as in `elim (compare (code c) b'+') [ Ordering.eq ↦ 1 | _ ↦ 0 ]`.
  `grind` and `grind_qf` don't treat a text or `String`'s `[]` as constructors, but `cc` proves `c ∷ s ≡ [] → ⊥`. No library declares `Discrete Char` yet.
  `to_list` of `text.TextBridge` (AnTT's `lib/native-text`) is shut (§4.11). The laws of `◌++◌`, `len` and their kin are their clauses:
  `append.cons` and `len.cons`, after `use Prim.Native.String.append` and `use Prim.Native.String.len`.

### 4.1b How names are spelled: snake case, and what a dash joins

One style holds in every library, the ports too. The checker does not enforce it.

- Types are `UpperCamel`, and so is a module, unless it stands beside a function of its name (`add.zero`).
  An acronym there is one word, as in Rust: `UraCat`, not `URACat`.
  A function into `Type` is a type: `OpDef`, `IsContr`.
  An instance is named as any definition is: `by_x`, `list_ord`.
  All else is snake case: functions, lemmas, fields, AnTT's constructors, keywords, as `to_list`.
  A capital, an acronym and a type's symbol are words: `count_p`, `inst_ra`, `to_ℕ`, `transp_S¹`.
- A dash joins two names: `length-drop`, `mul-eq-zero`, `to_ℕ-*`.
  It also joins a type to a name where the type has no module: `IsPrefix-mem`.
  An isomorphism or an equivalence is named as a lemma is: `PathP-Iso-Path`.
  A predicate is a type, and keeps its capital there: `All-append`, `card-StrictMono`.
  But a lemma whose name is one word is in snake case: `IsCompact.is_closed`.
  The words for operators stay in lower case: `le`, `lt`, `mem`, `subset`, `sublist`, `perm`.
  They count as names, as do `and`, `or`, `not`, `pos` and `neg`: `eq-or-lt_of_le`, `mul-pos`. `nonneg` and `nonpos` are plain words: `mul_nonneg`.
  A plain word hangs on by `_`: `add_comm`, `≤_refl`, `get_or-set_same`.
  But a type at the head of a name keeps its dash there too, as a module its dot: `Unit-prop`, `Bool-set`. A symbol doesn't: `ℕ_set`.
- Words are spelled the American way: `fiber`, `normalize`, `center`.
- There is one prime, `'`: `x'`, `ℓ'`, `filter-eq'`. The checker reads `′` as a letter too; write none.
- A lemma that would have its function's name ends in `_lem`: `of_dual`, `of_dual_lem`.
  The proof of a Rattle function `f` is `f_spec`.
- A name from Rattle source keeps its spelling.
  In a name that Rattle makes, a dash joins the parts: `loop-my_var-preserved`, `returns-in_ok`, `returns-2`, `the_row`.
  A module that Rattle makes follows the first rule: `TheVariants`.

### 4.2 Declarations, signatures, universe levels `{ℓ}`, binders, no type ascription

A declaration is a signature line followed by clauses or `name = term`.
Marks may stand in front of the signature, in the order `pattern unfoldable abbrev pub`, or `axiom pub`; `instance` goes first, and not with `pattern`.
The mark `pub` is described in §4.8, and the marks `unfoldable` and `abbrev` are described in §4.11.
A line `unfolding f g` may stand between the signature and the clauses.
Without the line `unfolding f g`, the clauses are read with `f` and `g` stuck (§4.11).
Level parameters stand in braces right after the name, in the signature only.
`f {ℓ (h ≥ ℓ + 1)}` gives `h` a lower bound: write it where you would write `(ℓ + 1) ⊔ h` throughout, and a use finds `h`.
At a use they are inferred, or written all or none, first, in braces, with commas.

```antt
const' {ℓ κ} : {A : Type ℓ} {B : Type κ} → A → B → A
const' a b = a

at_levels : ℕ
at_levels = const' {0, 0} zero zero
```

Universes are `Type 0`, `Type ℓ`, `Type (ℓ ⊔ κ)`, `Type (ℓ + 1)`, and there is no cumulativity.
Binders: `(x : A) → B`, `(x y : A) → B`, `{x : A} → B`, `A → B`.
`{x : A}` and `⦃x : A⦄` stand only among the outer binders of a signature, a constructor or a declared record's field, and among parameters and indices: elsewhere write `(x : A)`.
There is no type ascription; a typed `let x : T = e in body` or a helper with a signature serves.
Where `e` has a type of its own (a name, an application, a λ with typed binders over such a body), `let x = e in body` does without the type.

### 4.3 Implicit arguments: `{x : A}`, `f {x = e}`, `_`, "unsolved", `ImplicitNotDetermined`

AnTT solves an implicit only when something forces it, and never guesses (a tactic's match may choose one).
Still, do not write universe levels or implicit arguments in advance: leave them out, and add one when AnTT asks for it by name (`to decide it, write:`), which costs one check.
Of the ports' declarations with implicit arguments given by name, 89% check with all of them removed (measured once).
So the ports write far more of them than are needed: when you copy a neighbor's proof as a template, drop its `{x = …}`.
A level that a library still writes is mostly needed, or saves steps.
The explicit arguments that a lemma takes from its section are another matter: write them out.
With `_` for every law record or bundle, 1 declaration of 438 still checked.
Only that declaration still checked because a lemma's statement does not mention the record that proves its laws.
With `_` for the operations, units and carriers, a third of the 438 declarations still checked.
In a signature, `{x : A} →` is found at each use where `x` stands in pattern position in a later explicit argument's type or in the result.
It may also stand so in the type of an implicit that appears there whole, and not under an instance, as `a` and `b` in `{a b : A} {p : a ≡ b} → ((i : 𝕀) → B (p i)) → …`.
So is one of a type `A` with just one value, such as `Unit {0}` or a record with no field: there nothing has to determine `x`.
A variable `x` stands in pattern position when `x` appears bare, applied to variables that the type itself binds, or with each of its fields projected.
It may stand so under constructors, type formers or bound variables.
So `((n : ℕ) → P n) → ℕ` determines `P`, and `(n : ℕ) → P n → ℕ` does not, since there the signature binds `n`.
A variable `x` that appears only under an axiom, or under a definition that is shut, or stuck on it, does not stand in pattern position.
Nor does one that appears only behind a face `φ`: `A` in `[ φ ] → A`, `a` in `ℕ [ φ ↦ a ]`.
Elsewhere a use may have to give it. A dimension, a face, and a `{_ : A}` that nothing determines are refused.
At a use you may give one by name, at the place its binder has in the signature:

```antt
some_path : (a b : ℕ) → a ≡ b → some a ≡ some b
some_path a b p = ap {B = Option ℕ} some p
```

On the left of a clause `{u}` binds the implicit named `u`, and `{a = x}` binds the implicit `a` as `x`.
An instance argument `⦃o : Ord A⦄ →` needs nothing to determine it, and goes in its own brackets everywhere: `f ⦃o = e⦄`, and `⦃o⦄` or `⦃o = x⦄` in a clause or a λ.
Left out, it is the one fit in scope: a variable that `⦃ ⦄` binds, whether or not the clause names it, or a marked definition.
A clause that takes it apart, `⦃o = yes p⦄`, binds no such variable.
At a type with just one value, such as a record with no field, it is that value, also where no instance is in scope.
So a class with no field keeps no instance out: to mark some types and not others, declare the class by `data`.
An instance of `C [ φ ↦ c ]` also fits `C`. An instance of `C` fits `C [ φ ↦ c ]` if it equals `c` where `φ` holds.
The mark is `instance nat_ord : Ord ℕ` (also in `where`) or `let instance o = e in …`; from another module, name it on a `use` line.
A marked definition of a `mod _` block that has an explicit parameter is found only inside that block.
One name brings many: after `pub instances ring = (ring_monoid, ring_group, other_set)`, a `use` line that names `ring` brings them all.
Pass on members of a private module by `pub from … use` too, or goals print them as out of reach.
Only a signature or a `let` takes the mark: there is no `instance` block, and `instance c : T` under `data` declares two constructors, `instance` and `c`.
In a `pub` signature, or a body that other modules can unfold, a marked definition that fits must be `pub` or an `abbrev`.
An instance's own `⦃ ⦄` are looked up in turn, but not one that can lead back to itself without getting smaller, as `C (A × A)` under `C A`, or `C p.car` under `C (F p)`.
That one is refused if an instance on the way back may fit it: write the argument. The refusal names a way back. Two classes that give each other are such a cycle: mark one way alone.
An instance that leads back along a ladder of classes at one type former, `⦃n : NoZero (ZMod p)⦄ → Field (ZMod p)`, closes the cycle for all types: leave it unmarked.
So does one whose premise and result compute to the same size, also through the functions of a `mutual` block.
A premise's native number that is not yet computed, as in `⦃q : C (suc two) n⦄ → C 3 (a n)`, is not seen to equal the result's `3`: write the numeral.
An instance over a point, `⦃h : P A p.0⦄ ⦃k : P B p.1⦄ → P (A × B) p`, is refused at a variable `p` of a pair inside a pair: split `p` in the clause, or write the argument `h`.
Parameters in `⦃ ⦄` have no size beside others. One that the result type holds, as `m` in `⦃m : M A⦄ → C (Hom A ⦃m⦄)`, is read off the wanted type.
But if its type has at most one value it may be looked up, and so close a cycle: bind it in `{ }`.
A `⦃ ⦄` that is the wanted type itself, as from `C A` to `C (W A)` where `W A = A` unfolds, gets what the other instances give, and the two have to be equal: mark such an instance `abbrev`.
An instance's result type has to determine its other arguments.
It may not itself be an argument, or a field or call of one, as in `{A : Type 0} ⦃d : Default A⦄ → A` or `⦃p : Pointed⦄ → p.Carrier`.
Where a result type unfolds to an argument, that instance stops the look-ups at function types, `IsSet A` too.
An explicit one may stand under a shut definition, as in `NonZero (times a b)`, and is read off its call.
Where `times` unfolds, such an instance stops look-ups like `NonZero (suc k)`; so does one over a class's operator, at a type where that computes to a native operation.
An `unfolding T` line opens `T` to the instances of what it unfolds to: in the body, `*` at a type of matrices may then be the product of functions, entry by entry.
An instance out of a bundle, `⦃B : Bundle⦄ → Pt B.carrier`, serves the one bundle in scope, and stops the look-ups of `Pt` at other types there; beside two write `⦃p = M.str⦄`.
Or take bundles as explicit arguments, and write `let instance s = M.str in …`.
An instance whose premises speak of `p.0` and `p.1`, `{p : A × B} ⦃a : At A p.0⦄ ⦃b : At B p.1⦄ → At (A × B) p`,
serves a variable `p` one pair deep: write an instance at each level, or split `p` first.
Two fits that are not equal are refused, and so is a type with a blank: write the argument.
In the cases of `elim c` with no motive the instance `c` still counts, though it can't be taken: where it fits write the argument, also beside `let instance k = yes p`.
So too where it fits a premise of another instance: write that instance, `⦃m = …⦄`, or match by clauses.
Of equal fits the first is taken: variables, then other files' by their whole names, then your own. Its spelling, axioms and privacy come with it: to have another, write it.
A class that you bind serves a look-up only if it fits, or an instance in scope leads to it; else the type's own instance is taken, with no note. A binder in `{ }` or `( )` is no instance.
Where the types name another instance than the one in scope, write `⦃o = _⦄`.
`IsProp T` and `IsSet T` are looked up like any type. Two proofs are seldom equal: where two fit, or none, write `⦃s = hlevel⦄`.
An instance is abstract like any definition: mark it `abbrev` too if its fields are to compute.

```antt
record Default (A : Type 0) : Type 0 where
  value : A

instance abbrev nat_default : Default ℕ
nat_default = record { value = zero }

instance abbrev pair_default : {A B : Type 0} ⦃a : Default A⦄ ⦃b : Default B⦄ → Default (A × B)
pair_default ⦃a⦄ ⦃b⦄ = record { value = (a.value, b.value) }

abbrev default : (A : Type 0) ⦃d : Default A⦄ → A
default A ⦃d⦄ = d.value

looked_up : default (ℕ × ℕ) ≡ (zero, zero)
looked_up = refl

written_out : default ℕ ⦃d = record { value = suc zero }⦄ ≡ suc zero
written_out = refl
```

### 4.4 Tuples, pairs, Σ-types: `×` is flat, `.0 .1 .2`; `↔`; records, `open`

`(x : A) × B x` is the Σ-type.
It is flat: `(a : A) × P a × Q a` is one type with three fields `.0 .1 .2`, and differs from `(a : A) × (P a × Q a)`.
`A ↔ B` is the pair `(A → B) × (B → A)`.
`×` binds tighter than `⊎` and `∨₁` (`or_of_pairs`, below), those than `↔` and `≃`, and all of them than `→`: `A ↔ B → C` is `(A ↔ B) → C`.
Lean has `↔` looser than `→`. Here `A → B ↔ C` is `A → (B ↔ C)`, which says nothing where `A` fails; for Lean's reading write `(A → B) ↔ C`.
To use a lemma that states one, take a half: `.0` is `A → B`, as in `suc-le-suc_iff.0 h` (`le_down`, below).

```antt
Triple : Type 0
Triple = (n : ℕ) × (n ≡ n) × ℕ

triple : Triple
unfolding Triple
triple = (zero, refl, suc zero)

third : Triple → ℕ
unfolding Triple
third t = t.2

swap_iff : {A B : Type 0} → A ↔ B → B ↔ A
swap_iff e = (e.1, e.0)

le_down : {n m : ℕ} → suc n ≤ suc m → n ≤ m
le_down h = suc-le-suc_iff.0 h

or_of_pairs : {A B C D : Type 0} → A × B ⊎ C × D → (A × B) ⊎ (C × D)
or_of_pairs h = h
```

A declared record is nominal, is built by a literal that gives every field (by a tuple too, if its labels are `0`, `1`, …), and is used by `r.field`.
A later field's type mentions an earlier field by its label, and a numbered one in marks: under `0 : ℕ` write `ok : Vec ℕ «0»` (bare, `0` is the number; a part of the field is `«0».1`).
A name behind `as` binds the field in the label's place: `0 as n : ℕ`, then `ok : Vec ℕ n`.
A projection binds tighter than application: `h r.f` is `h (r.f)`.
After anything that is no name and no use of a plug-in's syntax (`⟦…⟧.f`), put the term in parentheses: `(g x).f`.
So too where a definition `r` shares its name with a module, and `r.f` is a path: `(r).f` is the field.
Records have η.
`record r { f = a }` is the literal whose other fields are those of `r`, at the type of `r`; `r` is a name, or a term in parentheses. Goals and refusals print it too.
A later field whose type names `f` must be given too, unless its type stays the same.
A label gives the field that `r.label` reads: `record r { p.f = a; p.g = b }` is `record r { p = record r.p { f = a; g = b } }`; `0.1` is written `«0».1`.
So is `record r { f = a; g = b }` if the declaration opens `p` (`open p use *`). `record { … }` names the record's own fields alone.
`open t use x, y as z, f.{a, b}` names fields of one record value `t`; `a` and `b` are fields of `t.f`.
`t` is any term whose type can be inferred, such as `M.to_semigroup` or `mk x`.
The line stands at the top level, in a `mod _` body, in a named block or in a `where` block.
The names in `t` mean what they mean where the `open` stands, also at a use under a binder of the same spelling.
Unless `t` is a variable or a definition with `.f` projections, AnTT makes a hidden definition of it, named after the first opened name (in a `where` block, `opened`).
If such a name takes a `⦃x⦄`, write it: `open pick ⦃x = e⦄ use f`, `open (pick ⦃x = e⦄).r use f`.
Goals and refusals print the opened names, `a ⊛ b`, where `t` is made only of variables, definitions, named types, calls and projections.
Else, and in any `where` block, they print the projections of `t`.
The part in which a text is cut, and a refusal that the kernel words itself, show the projections too: `(mk x).op a b`.

```antt
pub record Pointed : Type 1 where
  pub carrier : Type 0
  pub point : carrier

abbrev ℕ• : Pointed
ℕ• = record { carrier = ℕ; point = zero }

open ℕ• use point as base
```

A record type needs no name: `record { x : A; y : B x }` is a type, `record { x = a; y = b }` a value of it, and `p.x` a field.
Two such types are equal if they have the same labels in the same order, at equal types.
`A × B` is `record { 0 : A; 1 : B }`, so a tuple fits only the labels `0`, `1`, ….
`record {}` is the type with no field, and its one value.
A value needs its type, as a tuple does.
Its pattern is `record { x = a; y = b }`: it names every field, in any order, or ends in `..`, which binds nothing.
In a clause, and beneath a case's constructor, its parts may be constructors. It is no whole case of an `elim`.
Such a clause has no name for the whole value: to update it, match in a `where` function and name it outside.
If `f` matches first on a field `x` of a declared record, and neither a clause nor a type ties `y` to it, `f (record r { y = b }) ≡ f r` is `refl`.
A recursion, an indexed or higher type, a dimension argument or an earlier match on another argument can lose that: prove it by clauses.
A recursive call through the record writes every field, `f (record { x = a; y = b })`.
`open t use x, y as z` names fields of one such value `t`; an opened operator takes its fixity from a line of the block.
Without such a line it has the record's fixity, under a new name too: `◌·◌ as ◌+◌` still binds as `·`.
The pattern takes a declared record apart too, and `..` may leave its private fields out; at a field that takes implicit arguments write `_`.

```antt
far : record { x : ℕ; y : ℕ } → ℕ
far p = p.y

corner : ℕ
corner = far (record { x = zero; y = suc zero })

near : record { x : ℕ; y : ℕ } → ℕ
near = λ record { x = a; y = b }. a

sum_of : record { x : ℕ; y : ℕ } → ℕ
sum_of p = let record { y = b; x = a } = p in a + b

first_of_two : record { x : ℕ; y : ℕ } → ℕ
first_of_two p = let record { x = a; .. } = p in a

x_less_one : record { x : ℕ; y : ℕ } → ℕ
x_less_one record { x = suc a; .. } = a
x_less_one _ = zero
```

### 4.5 `data`, clauses, pattern matching, `elim`, recursion, termination, `mutual`

Parameters stand left of the colon, indices right of it, constructors under `where`.
An index may be implicit, best where a later index's type determines it: `data Le : {n : ℕ} → Fin n → Fin n → Type 0`, used as `Le i j`.
An impossible case is left out only when an index of the matched value itself rules it out: `nil` below, whose index `zero` is no `suc n`.

```antt
data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

head : {A : Type 0} {n : ℕ} → Vec A (suc n) → A
head (cons a v) = a
```

AnTT does not search a case's other arguments for one of an empty type.
Where only such an argument shows that a case is impossible, write the clause: name the argument, and let `elim i [ ]` be the clause's whole body.
Left out, the case is missing (`MissingCases`), and the refusal shows the clause to write.

```antt
data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)

room : (n : ℕ) → Fin n → ℕ
room zero i = elim i [ ]
room (suc n) i = n
```

Where clauses overlap the first match wins, and a catch-all is checked once for each case that it covers.
AnTT splits the leftmost argument at which every clause still in play has a constructor; if there is none, the first such clause's leftmost constructor.
So after `f zero zero = a` and `f _ _ = b`, `f zero (suc m)` and `f (suc n) m` compute to `b`, and `f n (suc m)` is stuck.
A costly body is paid for in each case: move it into a function of its own.
Nested, the copies multiply: over six kinds of token, five early exits `elim t [ some eof ↦ … | _ ↦ do … ]` are checked in every case of every case (a known fault).
A blank is solved in each copy, at its constructor: where it is found only at a variable, move the body into a function too.
Recursion is structural: a call is on a part of the clause's own pattern, at any depth; only one constructor deep if the type, or a type of its `mutual` block, has a path constructor.
Outside `mutual` it may also write the pattern's constructor or tuple again, with a part of one field's pattern in that field.
The other fields may change: `t (suc a, b) = t (a, suc b)`. Beside a call on a field itself, such a call is often refused.
A call may stop behind the argument that gets smaller, or be a section, `map (xs ⊕◌) l`; the bare name, `map f l`, is refused.
Whether a call repeats an argument or changes it is read off the call's text: to repeat one, write the clause's own variable or pattern again.
So is the argument on which a function recurses: under `f {m = suc m} (fs i)`, `f i` recurses on `i`, and `f {m = m} i` on `m`.
The two functions don't convert at a variable; where two must convert, spell their calls alike.

```antt
half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)
```

For any other recursion, such as `log2 (suc n) = suc (log2 (half (suc n)))`, recurse on one more argument that bounds how deep the calls go.
Another choice for such a recursion is well-founded recursion.
Well-founded recursion is `WellFounded.fix`, the `fix` of `std.WellFounded`.

```antt
log2_fuel : ℕ → ℕ → ℕ
log2_fuel zero n = zero
log2_fuel (suc k) zero = zero
log2_fuel (suc k) (suc n) = suc (log2_fuel k (half (suc n)))

log2 : ℕ → ℕ
log2 n = log2_fuel n n
```

A recursive call may leave out an argument that gets smaller or changes, if its other arguments or its expected type force it.
A recursive part of the pattern, as the tail `xs` of `x ∷ xs`, and `x ∷ acc` at an argument on which the clause does not match, may be left out whatever their types name.
Not where it shows only under a function that unification cannot invert: in `e (x ∷ xs) = ap (λ n. x + n) (e _)` at `sum xs ≡ sum xs` write `e xs`.
Of two parts that differ in their elements alone, as `leaf a` and `leaf b` in a section over their type, only the first may.
Else write it where its value hangs on a module's parameter, an enclosing clause's variable or a definition that does not unfold there (`NotStructural`).
Write it where its type is stuck on one of those, as the head `x` in a section over `A`.
Write it too where the call stands under a face that constrains such a parameter or variable, or where only the ends of a path say what it is (`f {n = suc n} = λ i. suc (f i)` at `n ≡ n`).
`rw` and `cc` can find a `_` before the argument of recursion, as in `f m (suc n) = rw (f _ n)`, but not one of the kinds above.
`search`, `simp` and `grind` want it written there.

For a match the order of a function's arguments seldom counts; for a recursion it can.
A match on a value of an indexed type solves a variable `m` by a term over later arguments too, unless the term names one whose type depends on `m`.
Nor does it where `m` is a function or a path, or where the later argument's type is a path type, is shut, or is bound outside the signature (a section's parameter, an outer clause's variable).
Nor where the later one stands only under a shut definition, a native operation (`n + 1`) or a variable bound outside the signature.
The refusal says what to move, or what helper to write (`IndexEquationNotSolved`).
A recursion on such a value binds again every argument from the first index variable on.
So what the type's parameters name is declared before the indices.
With `{n : ℕ} {A B : Type 0}` the function below is refused (`NotStructural`): `A` is to be declared before `n`.

```antt
vmap : {A B : Type 0} {n : ℕ} → (A → B) → Vec A n → Vec B n
vmap f nil = nil
vmap f (cons a v) = cons (f a) (vmap f v)
```

A type cannot hold itself inside another type, as `node : List T → T` (`NestedRecursion`): declare a copy of that type with it in a `mutual` block.
Or take the fixed point from the library: `std.Former` and `std.Mu`, or `std.Sorted` for types that hold one another.
Their first lines list what they have, `crates/antt/tests/formers/` has worked files, and a `pattern abbrev` names each case.
Prefer the copy: clauses over `Mu` cost 20 to 30 times as much to declare, and computing on a value moved by `subst`, `rw` or `coe` meets the step limit (a known fault).

In a `mutual` block of functions each function matches one argument of a data type on which the calls between them recurse; it may match others too, and call itself on a part of one.
Those types are one type, or types of one `mutual` block of types, at the same parameters; a type may go without a function.
A parameter may be a term over arguments that every call passes on, as in `Tree (A × B)`.
Several functions may match on one type.
A call of another function of the block is made, like a recursive call, on a part of the pattern at that one argument.
That part may lie several constructors deep, also through the types of a `mutual` block, if none of them has a path constructor.
So keep in the block only functions that call each other: a helper that never calls back goes before it.
The functions' types stand in one universe `Type κ`: the other arguments count with the result, but not the matched one or what its type's parameters name.

```antt
mutual
  even : ℕ → Bool
  even zero = true
  even (suc n) = odd n

  odd : ℕ → Bool
  odd zero = false
