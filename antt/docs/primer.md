# AnTT: a primer for an agent that writes proofs

AnTT is a proof checker: a dependent type theory with Agda-like syntax and a Cartesian cubical core.
A proof is a term that you write.
You leave a hole, `?`, and AnTT tells you the hole's context and goal.
If you have no `antt` yet: `cargo build --release -p antt`, in AnTT's folder, makes `target/release/antt`.
`rg -n '^#' docs/primer.md` lists its sections, and each heading holds the words that you would look for.
The pages `primer-*.md` beside it hold the fine print, under the same section numbers.
AnTT's tests check the snippets, output and names shown.

## The five commands

```
antt check --allow-holes FILE   # your working command: the goals and errors of one file
antt check src                  # the finishing line: exit 0 only when no hole and no error is left
antt info FILE:LINE:COL         # what stands there: a hole's goal, a name's type, where it is defined
antt info FILE:L:C-L:C          # the type of the term from the first position up to the second, or of the smallest around it
antt type FILE NAME             # the type of a definition in FILE (antt nf FILE NAME: its normal form)
antt report FILE                # the check as JSON, with each declaration's steps
```

`antt COMMAND --help` says what that command does and what each of its flags does, a line each.
`antt help` has every default, and the rules of the cache, the limits and the verdicts at length.

## Where each topic is

| you look for | read |
|---|---|
| what AnTT lacks: `sorry`, `postulate`, `by`, `with`, `match`, `Prop` | §1 |
| `omega`: linear arithmetic over the native numbers | §6.3 |
| case splits on `Bool`, enums, `Option`: `grind_qf` | §6.9 |
| bits, masks, bytes; `take`, `drop`, `length` at native numbers | §6.10 |
| holes, probes, how to read a goal, errors by kind, the exit status | §2, `primer-goals.md` |
| a lemma, a name, a module | §3, `primer-goals.md` |
| names, spaces, reserved words, numerals | §4.1 |
| universe levels; implicit arguments, `{x = e}`; type classes, `⦃x = e⦄` | §4.2, §4.3 |
| tuples, `×`, `.0 .1`, `↔`, records | §4.4 |
| `data`, clauses, `elim`, recursion | §4.5 |
| `where`, `let`, `do`; sections; `use`, `from`, `mod`, `pub` | §4.6, §4.7, §4.8 |
| `rw`, `simp`, `search`, `grw`, `cc`, `omega`, `grind`, `grind_qf`, `hlevel`, `assumption`, `reify`, `first_of` | §4.9, §4.10, §6.3, `primer-tactics.md` |
| "does not unfold here": `unfolding`, `abbrev`, `unfoldable` | §4.11 |
| the fine print of §4 | `primer-language.md`; the whole language: `surface-syntax.md` |
| paths, `IsProp`, `IsSet`, truncations | §5 |
| squares, `hcom`, `coe`, higher inductive types, `V` | `primer-cubes.md` |
| the step limit, arithmetic, numbers, slow checks | §6, `primer-pitfalls.md`, `slow-checks.md` |
| how to go about a proof | §7 |
| worked files: a small project | §8 |
| quoted text, `String`, `Char` | `primer-language.md` §4.1 |
| AnTT through Rattle | Rattle's own guide |

## 1. What AnTT is, and what it lacks (`sorry`, `postulate`, `by`, `with`, `match`, `Prop`)

Equality is the path type `x ≡ y`, a function out of the interval `𝕀` with fixed ends.
So `refl`, `sym`, `ap` and function extensionality are ordinary library definitions.
A proposition is a type with at most one element up to a path (`IsProp`).
A set is a type whose paths are propositions (`IsSet`).
Pattern matching is compiled to eliminators, and recursion is structural.

What you may look for, coming from Lean, Agda or Rocq, and what AnTT has:

- `sorry`, `admit`: write a hole, `?`, and check with `--allow-holes` (§2.2).
- `postulate`: write `axiom f : A`, a name with a type and no definition. It is not proved.
  A check refuses it until its whole name is in the list `"axioms"` of `antt-project.json`, or behind `--allow-axioms`; the verdict is then `accepted:with-axioms`.
  What a few declarations assume is better a section's parameter (§4.7); excluded middle and choice are axioms of `Prim.Axiom` (§4.8).
  A signature with no definition is refused.
- `by`, `by simp`, a proof script: there is none; `rw`, `simp`, `search`, `grw`, `cc`, `omega`, `grind`, `grind_qf`, `hlevel`, `assumption`, `reify`, `first_of` name calls, which are terms (§4.9).
- `linarith`, `ring`, `decide`: there are no such tactics. `omega` is there for the native numbers, and multiplies products out (§6.3); `grind` joins it to equations and cases.
- Type classes (typeclass), instance search: a record, an argument `⦃m : Monoid A⦄` and definitions marked `instance` (§4.3). Coercions: none.
- `Prop`, `Set`: a universe is `Type 0` or `Type ℓ`, and a proposition is a type (§4.2, §5).
- `∧`, `∨` on propositions: they join cofibrations; conjunction is `×`, disjunction is `◌∨₁◌` (§5). `omega` takes a `⊎` apart, and no `∨₁`; `grind` takes both.
- `⊤`, `True`: the type with one element is `Unit {0}`, and its element is `tt`, both from `Prim` (§4.8).
- `~ i`, `i ∧ j`, `i ∨ j` on dimensions: there are none, so reverse a path by `sym p` (§5, `primer-cubes.md`).
- `a <- e` in a `do` block: it binds with `←`, `a ← e` (§4.6). The ASCII `<-` is an ordinary name, so `a <- e` is read as an application.
- `with`, `match`, `case`: a function matches by its clauses, a term by `elim e [ p ↦ a | q ↦ b ]` (§4.5).
- Catch-all and overlapping clauses, first match, `| _ => e`: a later clause may have a name or `_` where one above it has a constructor (§4.5).
- As-patterns, `n@(suc m)`: there are none, so write `suc m` alone and name the matched value in the body, `let n = suc m in e` (§4.5).
- `fun x => e`, `λ x → e`: write `λ x. e` (§4.1).
- `rfl`, `symm`, `trans`: write `refl`, `sym`, `p ∙ q`. `cong`, `congrArg`: `ap`. `J` at a path: `path_j` (§5); the prelude's `J` is for `Id`.
- `if c then a else b`: `cond c a b` (`std.Bool`), `ite d a b` for `d : Dec P` (`std.Logic`) or `elim c [ true ↦ a | false ↦ b ]` (§6.8).
- `≥`, `>`, `∘`, `id`: `std` has none, so write `b ≤ a`, `b < a` or a λ.
- `variable`, `_ : A`, `example`: write the binders in each signature or on a `mod _` line (§4.7), and name every declaration.
- `_+_`, Agda's name of an operator: write `◌+◌` (§4.1).
- `->`, `forall`, `∀ x`: write `→`, and `(x : A) → B` (§4.1, §4.2).
- `(e : T)`: there is no type ascription, so write `let x : T = e in t` (§4.2).
- `f {e}`: an implicit argument is given by name, `f {x = e}` (§4.3).
- `fst`, `snd`, `proj₁`, `.1` for the first field: a tuple's fields are `.0 .1 .2`, and `×` is flat (§4.4).
- Copatterns: there are none, and a record is built by `record { f = a; g = b }` (§4.4).
- `{ r with f := a }`, `S { f: a, ..r }`: write `record r { f = a }`, and for a field further in `record r { p.f = a }` (§4.4).
- A match on `refl` at a path: there is none, and `refl` in a pattern binds a variable, so use `subst`, `rw` or `path_j` (§5).
- `opaque`, `irreducible`, `abstract`, `Qed`: every definition is shut until you say `unfolding f` (§4.11).
- `@[reducible]`: `abbrev` (§4.11).
- `simp [f]`, `grind [f]`, `unfold f`, for a definition `f`: write the line `unfolding f` under the signature (§4.11); listing a shut `f` opens nothing.
- `simp only [e]`: write `simp e`, which rewrites by its list alone (§4.10).
- `import`, `open import`: write `from M use a, b` (§4.8).
- `private`, `public`, `export`: a name is private by default, and `pub` opens it (§4.8).
- `#check`, `Check`: run `antt type` or `antt info` (§3).
- `#eval`, `#reduce`, `Compute`, `whnf`, normalize, evaluate: state the term as a declaration and run `antt nf FILE NAME` (§3); it leaves proofs as written, unless you add `--proofs`.
- `termination_by`, `decreasing_by`, `TERMINATING`: recursion is structural, and for any other use fuel or `WellFounded.fix` (§4.5).
- `codata`, `coinductive`, streams: there is no coinduction; take an M-type from `std.M` or `std.M.Indexed` (W-types: `std.W`).
- `maxHeartbeats`, `--max-steps`, a timeout: `--step-limit N` (§6.2).
- `exact?`, `Search`, search by name or by statement: there is none, so use ripgrep (§3); `search L` tries only the hypotheses and `L` (§4.10).

## 2. The loop: `antt check`, holes `?`, probes `{! e !}`, goals, errors, exit status

The fine print of this section is `primer-goals.md`.

### 2.1 What to run: a file, a project, a scratch file

`antt check` takes a FILE or a DIR: the whole project (DIR holds `antt-project.json`), or one library of it (DIR is its `src`).
A check of a DIR counts the holes, and shows their goals only under `--goals`.

A FILE is checked only as a module of a library.
An `antt-project.json` in its folder or above must name a library whose `src` holds it; where none stands there, the nearest one in or above the working directory.
`mod` lines must lead to the file from the library's root module, `src/Lib.antt` (§4.8).
A check of a FILE reads that file and the modules that it takes names from; of their notes and warnings it gives the number alone.
A `mod` line alone brings no child into that check, so `antt check src/Lib.antt` can exit 0 above a child with errors.
Finish with `antt check src`, the folder of your library's sources.
For a scratch file, call it `Lib.antt`, so that it is a root itself.
Beside it put an `antt-project.json` that holds `{"name": "scratch", "src": "."}`.
To `use` a library, name its folder under `mounts`, as `docs/primer/antt-project.json` does: `"mounts": {"std": "../../lib"}`.
For `omega`, `grind` and `grind_qf` add `"native-extensions": ["nat"]`; they need no mount.
For the laws of the native numbers mount `lib/native`, and for `≡` `lib`, as `lib/reals/antt-project.json` does.
`"edition": "1"` names this version of the language; it is the only one, and may be left out.
A check of the project's directory goes through every library that it mounts, the dependencies' hundreds of modules too, and prints a line for each.
A check of your library's `src` goes through your modules, and of the dependencies only what those reach.
This keeps what is not finished, notes and warnings, and the count lines:

```
antt check src 2>&1 | grep -v -e 'admitted (unchanged' -e ' 0 rejected, 0 with holes'
```

What has not changed since the last check under the same `--step-limit` is taken from the cache, on the recorded verdict.
`--no-cache` checks everything from source: run it where a verdict must rest on nothing on disk, as at a hand-over.

### 2.2 Holes `?` and `?name`, probes `{! e !}`, and `_` (for `sorry`, `admit`)

- A hole is `?`, or `?name` to label it (a name that is not all digits), anywhere a term is checked against a known type, and anywhere a type is written; not for a level or a dimension.
- Under `--allow-holes` a declaration whose body has holes is admitted by its signature, so what uses it still checks.
  So is one whose body is refused or leaves a blank undetermined; it stays refused.
  Not if it met a limit, holds a probe or stands in a `mutual` block.
  An `abbrev` that leaves a level to its body is so admitted only with holes: if the rest decides the level and calls no tactic.
  Such a definition is not admitted if its type is a pretype, as `(i : 𝕀) → A` with no bracket (`primer-cubes.md`); one with a hole is.
  No definition is admitted under an `unfolding` line that names something not in scope, or something that may not be unfolded there.
  A second line is an error beside the definition, and both lines count.
  With a hole in its signature a declaration is never admitted, but its body is read and its other goals are shown.
  Nothing of its body computes until the holes are filled.
  Without the flag it is not admitted, and everything that uses it is refused with `DependsOnUnadmitted`.
- A bare `name = ?` gets no goal block.
  Write the binders, `name x y = ?`, or name the hole, `name = ?h`.
- `{! e !}` is a probe: a hole with a candidate in it.
  You get the goal and, if `e` does not fit, why.
  If nothing is said beyond the goal, `e` fits: delete the braces.
- `_` is not a hole.
  It asks AnTT to infer the term, and you hear of it only if it stays unsolved.
  It can also stand for a level (`Type _`) and where a type is written (`A → _`).
  In a signature only the signature decides it: `e : ℕ → _` stays unsolved.
  But what a record or a data type holds decides its `Type _`, and a non-recursive `abbrev`'s body mostly its levels.
- `?12`, as a goal shows what is not yet decided, names no hole: AnTT reads it as `_`, with its arguments and projections.
  `?ℓ3` is read so where a level is written.
  So most such goals can be pasted back (`primer-goals.md` §2.2 says which cannot).

### 2.3 How to read a goal: the context, `⊢`, `(computed: …)`, `(unfolded: …)`, `?14`

What a check of `docs/primer/src/Holes.antt` prints for its third hole, `sym (sym (𝓜.comm a u ∙ {! hu u !}))`:

```
src/Holes.antt:19:49: goal ? in `unit_right₃`
    A : Type ℓ
    ◌⊓◌ : A → A → A
    𝓜 : IsMeet A ◌⊓◌
    u : A
    hu : IsUnit ◌⊓◌ u
    a : A
  ⊢ u ⊓ a ≡ a
  the term in the hole does not fit: expected type `u ⊓ a ≡ ?7 A ◌⊓◌ 𝓜 u hu a`, but this has type `u ⊓ u ≡ u` — here `?7` is the implicit argument {c} of `◌∙◌` (introduced at 19:36)
```

- The context comes first, one binder a line, outermost first, but each behind those that its type names.
  Under them stand the fields of a variable of a declared record or of an `abbrev` for a record type (`c.x : ℕ`), what a match solved (`m ≔ suc k`) and the `unfolding` line.
  A section's parameter, a `let`'s variable and an instance argument get no lines for their fields.
  An entry marked `(not in scope)` is a binder that your text did not name: bind it on the left, `foo {a} ⦃m⦄ h = …`, or in a record's field by `λ {a} x. …`.
  A line may have `(computed: …)` behind it or under it, as a goal does.
- After `⊢` the goal stands mostly as the statement was written. A `let` may lend its name: after `let a = c.args`, `c.args.k` reads `a.k`.
  Then comes a second form of the same type, if that reads otherwise.
- `(computed: …)` is the type with each call computed as far as its clauses fire, and a long call replaced by what it unfolds to, if that is much shorter.
  A call that stands there is stuck, unless its clause gives a λ, or it stands under a λ that is an argument: then it may be left as written.
  A call that an opened name unfolds to may be shown by that name.
  A λ over a dimension or a face is gone under.
- A goal that does not fit on a line is laid out by shape, the computed form first: a line for each thing that your proof supplies or is given.
  `A →` wants a λ.
  Each part of a `×` wants a part of a tuple, bracketed as shown.
  `…` marks what is left out (`primer-goals.md`, 2.3).
- `(unfolded: …)` stands in its place where nothing fires: the normal form, with what unfolds there opened (a `pattern abbrev` or your `≡` may stay), and each stuck call shown as the call.
- Of a call that has not computed at all the goal says what it waits for: "`0 + a` computes no further: `◌+◌` matches on `a`".
- Of a call that has matched one argument and waits on another: "`le (suc n) m` is stuck on `m`".
- `?7 A ◌⊓◌ …` is a metavariable, an implicit argument not yet determined.
  The legend after the dash says whose.
- A hole directly under the `λ i.` of a path has one more line, `boundary i = 0 ↦ x | i = 1 ↦ y`: the two ends.
- Most printed terms read as you write them, and some forms cannot be written back (`primer-goals.md`, "How terms are printed").
  An instance argument that AnTT finds again is mostly left out: `a · b` for `◌·◌ ⦃m = nat_mul⦄ a b`.
  A name of another module that no `use` line of yours brings is printed by its last word, with the `use` line to add under the print.
  Where that word is taken, and by `antt type` and `antt nf`, it is printed whole, `toy.Toy.IsMeet`, and you can write it so, with no `use` line.
  Where you could not, it is printed through a module that passes it on, or as a mark (`primer-goals.md`).
  In a goal or an error a closed number is printed in digits, `2` for `suc (suc zero)`.

### 2.4 Errors by kind: `TypeMismatch`, `unsolved ?k`, `CannotInfer`, `Scope`, `Parse`, `ResourceLimit` …

An error begins `FILE:LINE:COL: Kind: `, and its message usually says what to write.
If it fits 200 bytes it is one line, which ends ` (in `decl`)`.
One that supposes `use` lines has `(to paste this, add: …)` on a line of its own.
A longer one begins `in `decl`: ` and mostly goes on in indented lines: first what to write, if AnTT knows that it bears on the error, then where the two sides differ.
Where nothing is said of two sides, what is wrong may stand behind what to write, after a dash.
A long `note:` on a declaration goes on in indented lines too, a sentence to a line.

- `TypeMismatch`: expected type `X`, but this has type `Y`.
  It may begin with where the two differ.
  Where they show a definition that your declaration names and that does not unfold there, it says so, and what to write (§4.11).
- `unsolved ?k`: nothing forces an implicit or a level.
  The line `to decide it, write:` shows what to write, `f {x = ▢}`.
- `ImplicitNotDetermined`: an implicit that no use can give (§4.3).
  Make it explicit.
- `ImplicitRequired`: an argument that you left out must be written, as an instance argument where no instance in scope fits or two do (§4.3): `f ⦃o = e⦄`.
- `CannotInfer`: a λ with an untyped binder, a tuple, an `elim`, a tactic's call (not `rw L at h`), a numeral or a hole where no type is expected.
  These are checked, never inferred (but an `elim e as P [ … ]`, with its scrutinee and motive written, states its type).
  Give the type by a typed `let` or a helper's signature.
  It is also said of an instance argument whose type, or a call of `omega`, `grind` or `grind_qf` whose goal, "is not yet determined": write the term that the message names.
  Where others read the text, as in a signature or an `abbrev`, that refusal is a `RewriteUndetermined`.
- `ExpectedFunctionType`, `ExpectedRecord`: a λ or tuple against a type of another form, or one that is still a metavariable (§6.1).
  Or a projection from what is no record; a field that a record lacks is a `TypeMismatch` (§4.4).
- `BoundaryMismatch`: a path's `λ i. …` does not compute to the ends that its type states.
- `NotStructural`, `NotExactSplit`, `MissingCases`, `UnreachableClause`, `OverlappingClauses`: recursion and clauses (§4.5).
  `MissingCases` prints the clause to paste.
- `IndexEquationNotSolved`: a match on a value of an indexed type, where AnTT can neither solve nor refute an equation.
  The message says what to write: at an index that is a stuck call, a variable `k` for it and an equation, `Id _ k (…)` or a path, as a further argument.
  `grind` reads such an `e : Id …`; for `omega`, `cc` and `grind_qf` list `id_to_path e` (`std.Identity`), or state a path `k ≡ …`.
- `Scope`: a name is not in scope: the message gives the `use` line to add, if a module that your `use` lines name has it.
  "did you mean `le_trans`?" after it is a guess: the one name at hand that is nearest to yours, at most two edits away (`leTrans`, `le-trans`, `le_trnas`).
  It may be the name of another thing (`foldl` for `foldr`).
  If a mounted library has the name, and no name in scope is near, `antt check` gives up to three `use` lines before the guess.
  A dot for a dash or a `_`, and the other way round, is asked about too: `Perm.refl` for `Perm_refl`, `le_trans` for `le.trans`.
  One check also tells most other names that a refused declaration misses, without a guess.
  A field that a record lacks and a name that a `use` line lacks get a "did you mean" too.
- `ConstructorOfWrongType` on `refl` ("it is a constructor of `Prim.Id`"): no `use` line brings in the path `refl`.
  Add `refl` to the `use` line of `std.Path`.
- `NoProofFound`, `TacticRefused`, `RewriteNoOccurrence`, `RewriteUndetermined` and the other `Rewrite…`: a tactic's refusals (§4.9, §4.10).
  `RewriteUndetermined`: the goal, an entry of the list, or an argument of a listed lemma is not known yet. Write what the message names.
  It is also the kind of a loop that `simp` names: take that equation out.
- `Unsupported`: a form that AnTT refuses by design.
- `NotYetSupported`: a form that AnTT does not take there yet.
- `DependsOnUnadmitted`: it uses something rejected or holed.
  Fix that first.
- `ResourceLimit`: stopped at the step limit (§6.2), or at the limit on memory or stack.
- `ClauseNotConfirmed`: a clause does not hold by computation for what AnTT compiled from it: a defect in AnTT, to report (exit status 1).
  It and the kernel's refusals come only when the function's last hole is filled, perhaps about a clause that you wrote first.
- `Internal`: a bug in AnTT, not in your text.
  Write the body another way if you need it.

Three slips break more than the declaration that you are editing, so fix them first.
A `Parse` or `Layout` error voids the whole file: nothing of it is admitted, and no other error or goal is printed.
So does a `mod` line with no file, and a `use` of a library or an operator that is not there, or of a module that is private or broken (`Scope`).
So does a `pub` or `unfoldable` `use` of what is missing, and `from M use N` for a module or `use M.a` for an item.
A plain `use` of a missing name, or of a module that its parent's `mod` lines lack, mostly does not: the line is refused, and only its users go unchecked.
A declaration left with an `unsolved ?k` is not admitted, so its users get `DependsOnUnadmitted`; under `--allow-holes` they are checked, if `?k` is in its body.
In a run that elaborates the module its count line reads `0 rejected, 0 with holes, 1 with undetermined implicits`, and §2.1's filter hides it: go by the exit status, 1.
A `_`, an implicit or a level that only a hole's filling can decide is no such slip: it stands under the hole's goal, "waits for this hole: …".

### 2.5 Keeping the output short; the exit status 0, 1, 2, 3

Everything that a command prints stays in your context.
Two filters keep it short:

```
antt check … FILE 2>&1 | sed 's/  (computed: .*//; s/  (unfolded: .*//; s/  (normal form not shown: .*//' | awk '/^ *\(unfolded:$/{s=1;next} s&&/^      /{next} {s=0;print}'    # no second forms on a line, nor an unfolded form in lines; a goal laid out over lines stays, with the line under it
antt check … FILE 2>&1 | grep -v '^  '    # one line per hole and error, and the summary
```

The first also cuts what a stuck call waits for (§2.3), where a second form stands before it.
It leaves a line `…[cut: the first 150 of …])`: that speaks of the unfolded form, not of the goal above it.
The second also hides a probe's verdict, and all but the first line of a long error or note.
Do not cut lines with `cut -c`: a message's advice may stand past the cut.
A declaration that is accepted is passed over in silence: read the counts on the last line, and the exit status.
A name that a `use` line brings and nothing uses may draw a warning, which moves no exit status.
A file that stops at a layout or parse error has none of its declarations in those counts, wherever the error stands.
Over a folder, the last line then says "N with errors" behind its count of modules.
A pipe through `tail` hides the exit status, unless the shell has `set -o pipefail`.

- 0: accepted.
- 1: refused.
  Something in the text is wrong or unfinished, and it is yours to mend.
- 2: antt was called incorrectly: a flag, a file that cannot be read or is no module.
- 3: AnTT could not tell.
  Nothing was found wrong, and a limit was met (steps, memory, the stack) or AnTT has a bug.

## 3. Finding a lemma, a name, a module: ripgrep, `antt info`, `antt type`, `antt nf`

The fine print of this section is `primer-goals.md`.

There is no search by name or by statement.
Find a declaration with ripgrep over the `src` folder of each library that `antt-project.json` names or mounts (DIR below).
`-L` follows links, since some files of the libraries lie under `third_party/`. Name such a file by its place in `src`, and copy `lib` whole, with `cp -rL`.
A signature is `name : type`, or `name {ℓ} : type`, after its indentation and its marks (`instance`, `pattern`, `unfoldable`, `abbrev`, `axiom`, `pub`).

```
rg -L -n '^\s*((instance|pattern|unfoldable|abbrev|axiom|pub) )*NAME( \{[^}]*\})? :' DIR            # where NAME is declared
rg -L -n '^\s*((instance|pattern|unfoldable|abbrev|axiom|pub) )*\S*PIECE\S*( \{[^}]*\})? :' DIR     # the names that hold a piece
rg -L -n '^\s*(pub )?(data|record) NAME( |$)' DIR                            # a data type or a record
```

NAME is read as a regular expression: write `\` before each `+ * ? ^ $ | [ ]` in it (`◌\+◌`).
Constructors may share a line (`false true : Bool`), and a `ruleset` has no signature.
The ports spell Lean's names in AnTT's style (§4.8): `le_refl` stays, Lean's `length_drop` is `length-drop`, and Lean's `toList` is `to_list`.
A module is a file under its library's `src/` that a `mod` line names (§4.8), or a named block in such a file (§4.7).
`Nat.Find` is `port/collections/src/Nat/Find.antt`.
Another library names it `collections.Nat.Find`.
A name behind a module, `Or.inl`, is the `inl` of a file `Or.antt`, or of a block `mod Or where`, which declares it or passes it on.
A reserved word is declared escaped: for `Or.elim` look for `«elim»`.
If ripgrep finds a name below a private module (`mod Defs`, with no `pub`), import it from the file above, which passes it on with `pub from … use`.
A declaration inside `mod _ (…) where` or a named block, or under a header line `mod M … where`, takes that line's levels and explicit parameters first when it is used from outside (§4.7).

- `antt info FILE:LINE:COL` (both from 1, a column counts characters) says what stands at a position.
  At a hole it gives the goal.
  At a name it gives the type at this use, with the call's arguments put in (`ℕ → 0 + k ≡ k` at `zero-add k`), and `defined at: PATH:LINE:COL`.
  At a `_`, and at the head of an application, it also says what AnTT filled in.
- `antt type FILE NAME` prints the type of an admitted definition or axiom of FILE, and `antt nf FILE NAME` its normal form.
  NAME may also be a name that FILE imports, or a whole path that it could write: `std.List.map`.
  For anything else ask `antt info` at the name.
  Mostly there is no answer while an error stops NAME's module before its end; one that comes may rest on a misread text, so run `antt check` first.
  The type has the signature's braces, so it shows how the name is called: `(n : ℕ) → {m : ℕ} → n ≡ m → ℕ` is called `f n p`, or `f n {m = k} p`.
  The normal form has them too, `λ n {m} p. …`, so that it reads back at that type.
  It unfolds shut definitions too: to read it back at a type that names one, paste it under an `unfolding` line, if that definition may be unfolded there (§4.11).
- `antt print FILE NAME` prints the term that AnTT took your text for: the type and body that the kernel admitted, in the core text format, with nothing unfolded.
  "Accepted" means that this term is well typed. That the term is your text rests on AnTT's elaborator. To be certain of a statement, read this print of it and of the definitions that it names.
- `antt report [flags] FILE` is the check as one JSON document, with each declaration's cost.
- `antt fmt FILE` formats in place, within 100 columns: break lines as you like.
  It also merges and sorts `use` lines, drops needless brackets and joins binders.
  Joining can change a type that calls a tactic which another module has renamed (a known fault).

## 4. The language

The fine print of §4.1 to §4.8 and §4.11 is `primer-language.md`.
The full account is `surface-syntax.md`.

### 4.1 Names, spaces, Unicode, `λ x. e`, reserved words, comments, numerals

- Unicode only: `→ λ × ≡ ↦ 𝕀` have no ASCII spelling.
  In `λ x y. body` a dot ends the binders.
- A name is any run of characters other than spaces and `( ) { } ⦃ ⦄ . ; , @ " « »`.
  So `n+n` is one name: put spaces around every operator (`n + n`, `x ≡ y`, `¬ A`).
  These are no names: a numeral, `_`, what begins with `?` or `--`, and `→ × ↦ = | : [ ]` alone.
- `◌` (U+25CC) in a name marks an operator's argument places (`◌≡◌`, `¬◌`).
  A `_` in a name marks nothing: `max_len` is a plain name, and so is `_+_`.
  Each part is a name too: no `,`, and no `[`, `=` or reserved word alone; for `◌[◌]` write `◌⟦◌⟧`.
- An operator is used infix once a fixity is in scope (`infixl 70 ◌⊓◌`), and prefix by its full name always: `◌⊓◌ a b`.
  An operator whose name neither begins nor ends with `◌` needs no fixity.
  Without a `use` line for it, write its module before its first part only: `a X.* b`, `X.if b then x else y`.
- A `λ`, a `let` or a `do` block that is the LAST thing in an application needs no parentheses: `Π_prop λ a. …`.
  Anywhere else as an explicit argument it is parenthesized: `map (λ x. x) xs`.
  In a tuple a comma ends a `λ`: `(λ x. x, n)` is a pair, and a function into pairs is `λ x. (x, n)`.
- `[ a, b ]` is `a ∷ b ∷ []`, in a term or a pattern, by the `◌∷◌` and `[]` in scope. The spaces are needed: `[a]` is one name, and `[ ]` is no list.
- `std` and `port/collections` have Lean's fixities for numbers, lists, sets and `Bool`: `a + b ∷ l` is `a + (b ∷ l)`, so write `(a + b) ∷ l`.
  `≡` binds looser than those, and `→` loosest of all. So, unlike in Lean, `a && b ≡ c` is `(a && b) ≡ c`, and `A → B ↔ C` is `A → (B ↔ C)`.
  `×` binds looser than `≡`: `A ≡ B × C` is `(A ≡ B) × C`, unlike in Cubical Agda, while `A ≃ B × C` is `A ≃ (B × C)`.
  `¬ A × B` is `(¬ A) × B` and `¬ A ≃ B` is `(¬ A) ≃ B`, in the cubical port too, unlike in Cubical Agda.
  `(x : A) × P x → Q` is `((x : A) × P x) → Q`, unlike Lean's `∃ x, P x → Q`.
- Comments are `-- …` and `{- … -}`.
  Layout is by indentation.
- `(◌+ 1)` and `(1 +◌)` are operator sections; `◌` touches the operator.
  A section fills outer places alone: of `◌¿◌∶◌` write `(b ¿◌∶ y)`, not `(◌¿ x ∶ y)`.
- Operators that share their first part must share a fixity.
  A part can't be bound, and as a name it stands in parentheses: beside `while◌do:◌` write `(while) {n = zero}`.
- A reserved word cannot be a name:
  `data record deriving module where use mod pub package open as unfoldable abbrev axiom unfold unfolding`,
  `ruleset mutual infix infixl infixr elim let in do λ Type 𝕀 𝔽 coe fcoe tcoe hcom com`.
  `«in»` is an escaped name: the name `in`.
  `from` is not reserved: it is a word only where it begins an import (§4.8).
  `module` is an old spelling of `mod`: write `mod`.
- In a pattern a bare name that is a constructor or a `pattern abbrev` in scope matches that, and binds no variable.
  `yes` and `no` are `Prim`'s constructors, and so is `refl` until a `use` line brings in the path `refl`: `f no = …` is a match unless the file hides that name by a definition.
  Give the binder another name.
- The other way round, a constructor that is hidden, or not imported under that name, leaves a variable, which matches everything.
  So does a misspelled one, `zer0`. AnTT admits that, and warns (of a misspelled one, only if it is unused): `warning: this pattern binds a variable spelled like a constructor: …`.
  A name of two or three characters is taken for misspelled only if it and the constructor begin with a capital; one of a single character, never.
  If all the type's constructors begin with a Latin capital, and one has no explicit field, AnTT warns of any such unused name of two characters or more.
  (As a catch-all the exact spelling is mostly refused: §4.5.)
  Rename the variable, or write the constructor behind its type, `ℕ.zero`, which needs no import of the constructor.
  (The tuple pattern of a λ or a `let` holds names alone: there, bind another name and take it apart with `elim`.)
  A definition's name, `one` or `𝟘`, binds a variable too: `f one n = one` matches all. AnTT warns only if it is unused or has no letter.
- A numeral (a number literal) takes its meaning from the type expected where it stands, and is an error where none is known.
  It is decimal, or hexadecimal `0x1f`, octal `0o37`, binary `0b11111` or a byte `b'a'`, and one `_` may stand between two digits: `1_000`.
  It cannot stand in a pattern: for `f 0 = …` write `f zero = …`.

### 4.2 Declarations, signatures, universe levels `{ℓ}`, binders, no type ascription

A declaration is a signature line followed by clauses or `name = term`.
Marks may stand in front of the signature, in the order `pattern unfoldable abbrev pub`, or `axiom pub`, with `instance` first, but not with `pattern` (§1, §4.8, §4.11).
`pattern abbrev two+ : ℕ → ℕ` with `two+ n = suc (suc n)` names a pattern: a clause may match on `two+ n`, and `MissingCases` proposes it.
A line `unfolding f g` may stand between the signature and the clauses (§4.11).
Level parameters stand in braces right after the name, in the signature only.
`f {ℓ (h ≥ ℓ + 1)}` gives `h` a lower bound (`primer-language.md` §4.2).
At a use they are inferred, or written all or none, first, in braces, with commas.

```antt
const' {ℓ κ} : {A : Type ℓ} {B : Type κ} → A → B → A
const' a b = a

at_levels : ℕ
at_levels = const' {0, 0} zero zero
```

Universes are `Type 0`, `Type ℓ`, `Type (ℓ ⊔ κ)`, `Type (ℓ + 1)`, and there is no cumulativity.
So `⊥` is in `Type 0`; at a level write `Empty {ℓ}` (`std.Logic`).
Binders: `(x : A) → B`, `(x y : A) → B`, `{x : A} → B`, `A → B`.
Inside another type there is no `{x : A}` or `⦃x : A⦄`: write `(x : A)`.
There is no type ascription: a typed `let x : T = e in body` or a helper with a signature serves.

### 4.3 Implicit arguments: `{x : A}`, `f {x = e}`, `_`, "unsolved", `ImplicitNotDetermined`

AnTT solves an implicit only when something forces it, and never guesses (a tactic's match may choose one).
Do not write levels or implicit arguments in advance.
Leave them out, and add one when AnTT asks for it by name (`to decide it, write:`), which costs one check.
When you copy a neighbor's proof as a template, drop its `{x = …}`; a `{ℓ}` that a library still writes is mostly needed.
In a signature, `{x : A} →` is found at each use where `x` stands in pattern position in a later explicit argument's type or in the result, or where `A` has just one value.
That is: bare, applied to variables that are bound inside that type (not by the signature), or with each of its fields projected; also under constructors, type formers or bound variables.
It does not count under an axiom, nor under a definition that is shut, or stuck on it, on another argument of the signature or on a block's parameter.
So a use may have to write `{n}` in `m + n` and `{B}` in `B (p i)`, if they stand nowhere else. A dimension, a face, and a `{_ : A}` that nothing determines are refused.
The type of an implicit that stands there whole counts too: a lemma over squares may take its sides and its corners implicit.
`rw` and `simp` find such corners only where the side that they seek shows them.
For a monad or a functor take a section over `{M}` and `(m : Monad M)`, with `open m use ◌>>=◌`; beside `⦃m⦄` a look-up wants `M` written.
Declare a monad transformer over `M` as a record with one field: under an `abbrev` its instance's `M` often can't be found, and over a shut definition the instance isn't found where that unfolds.
A `_` in `f _` is read off `f t` while `f` is shut; under `unfolding f`, for an `f` that matches on it, only where one term alone fits (`len _` at `len xs`): else write the term.
A relation that is an `abbrev` computes away, so a `_` for its argument often isn't read off the goal; under a declared record it is.
Before you prove a relation `keeps` of a long program rule by rule, put a record `Keeps` of one field, `out : keeps r`, round it; state the rules again over `Keeps`, and take `.out` of the proof.
The rules' programs and states can then be implicit, but explicit and given as `_` if they stand under a `cond` alone.
Write the test of a `cond`, or a count, where a tactic's goal names it.
The first program of a bind that is an `abbrev` and matches on it is read off the goal only once the next step is known: for a `.0` in that step, write the program, or the type of the step's binder.
No tactic chooses a `_` or an omitted argument from outside its call: write the witness in `(w, rw e t)`, and `{n = k}` in `index (λ p. rw (lp, p))`, where only `lp` would tell `n`.
(But the last term of `rw e t`, checked at what the call left, may solve one.)
For a proof to be found, `{t : T d}`, write `⦃t : T d⦄`: it is looked up at what `T d` computes to.
At a use you may give one by name, at the place that its binder has in the signature:

```antt
some_path : (a b : ℕ) → a ≡ b → some a ≡ some b
some_path a b p = ap {B = Option ℕ} some p
```

On the left of a clause `{u}` binds the implicit named `u`, and `{a = x}` binds the implicit `a` as `x`.
An instance argument `⦃o : Ord A⦄ →` needs nothing to determine it, and goes in its own brackets everywhere: `f ⦃o = e⦄`, and `⦃o⦄` or `⦃o = x⦄` in a clause or a λ.
It always has its name: `⦃_ : Ord A⦄`, `⦃Ord A⦄ →` and `f ⦃e⦄` are refused.
Left out, it is the one fit in scope: a variable that `⦃ ⦄` binds, whether or not the clause names it, or a marked definition.
The mark is `instance nat_ord : Ord ℕ` (also in `where`) or `let instance o = e in …`; from another module, name it, or a set (`pub instances s = (a, b)`), on a `use` line.
An instance's own `⦃ ⦄` are looked up in turn (`primer-language.md` has how far). Two fits that are not equal are refused, and so is a type with a blank: write the argument.
So a class has no output parameter: make such a parameter a field.
The type of an instance argument determines no implicit: beside `⦃m : Metric R X⦄`, `R` stands in pattern position elsewhere too, or is written.
A nearer instance hides no other, not under the same name either: a `let instance` beside a marked definition makes two fits.
(But a `use` line among declarations that applies a module, outside named blocks, hides an imported one of its name.)
Two roads to one class are one fit only if they compute to one value: mark each instance on the roads `abbrev`.
Don't mark a definition whose arguments stand only under a native operation, as in `NonZero (a * b)`: it may fit `NonZero (suc k)` and `NonZero k`, so those look-ups are refused.
Where the types name another instance than the one in scope, write `⦃o = _⦄`.
Declare a class's relation as a record of one field, `record ◌≤◌ {A : Type 0} ⦃o : Ord A⦄ (x y : A) : Type 0` with `out : o.le x y`: then a lemma's elements may be implicit.
While it is a shut definition, they are read off too; as an `abbrev` it shows no `A`, so make one element explicit and write it at each use.
A class's operator tells no type: for `2 · 3 ≡ 5` write `◌≡◌ {A = ℕ} (2 · 3) 5`.
Below are a class with an operator for all its instances and a class over it; the first two `abbrev` marks let the field `s.assoc` fit the goal.

```antt
record Mul (A : Type 0) : Type 0 where
  infixl 70 ◌·◌
  ◌·◌ : A → A → A

infixl 70 ◌·◌
abbrev ◌·◌ : {A : Type 0} ⦃m : Mul A⦄ → A → A → A
◌·◌ ⦃m⦄ = m.◌·◌

record Semigroup (A : Type 0) : Type 0 where
  mul : Mul A
  open mul use ◌·◌  -- a list, since under `use *` the outer `◌·◌` would be meant
  assoc : (x y z : A) → x · y · z ≡ x · (y · z)

instance abbrev semigroup_mul : {A : Type 0} ⦃s : Semigroup A⦄ → Mul A
semigroup_mul ⦃s⦄ = s.mul

instance abbrev nat_semigroup : Semigroup ℕ
nat_semigroup = record { mul = record { ◌·◌ = ◌+◌ }; assoc = add_assoc }

assoc₄ : {A : Type 0} ⦃s : Semigroup A⦄ (w x y z : A) → w · x · y · z ≡ w · (x · (y · z))
assoc₄ ⦃s⦄ w x y z = simp s.assoc
```

### 4.4 Tuples, pairs, Σ-types (sigma, n-ary, telescope): `×` is flat, `.0 .1 .2`; `↔`; records

`(x : A) × B x` is the Σ-type.
It is flat: `(a : A) × P a × Q a` is one type with three fields `.0 .1 .2`, and differs from `(a : A) × (P a × Q a)`.
So a tuple's nesting must follow its type exactly: `(a, b, c)` for the first, `(a, (b, c))` for the second.
Write `t.0` and `r.f` with no space, after a variable, a definition or a term in parentheses: `(g x).0`.
A projection binds tighter than application: `h t.0` is `h (t.0)`.
Only a name, `)` and the closer of a plug-in's syntax (`⟦…⟧.f`) take the dot: put any other term in parentheses first.
Its type must be one that AnTT can infer: bind a literal, a tuple or a hole by a typed `let`.
`A ↔ B` is the pair `(A → B) × (B → A)`.
To use a lemma that states one, take a half: `.0` is `A → B`.
`A × B ⊎ C × D` is `(A × B) ⊎ (C × D)`; `(x : A) × P x ⊎ Q` is refused, so put the Σ-type in parentheses.
Do so between `∥` and `∥₁` too, and for a function type as well: `∥ ((n : ℕ) × P n) ∥₁`, `∥ (A → B) ∥₁`.
Below, `Triple` is the definition `(n : ℕ) × (n ≡ n) × ℕ`.

```antt
third : Triple → ℕ
unfolding Triple
third t = t.2

swap_iff : {A B : Type 0} → A ↔ B → B ↔ A
swap_iff e = (e.1, e.0)

le_down : {n m : ℕ} → suc n ≤ suc m → n ≤ m
le_down h = suc-le-suc_iff.0 h
```

A declared record is nominal, is built by a literal that gives every field (by a tuple too, if its labels are `0`, `1`, …), and is used by `r.field`.
A label may be a number: later fields' types cite it as `«0»`, or by a name behind `as`, as in `0 as n : ℕ`.
In the declaration each field has a line of its own: `one two : A` and `one : A; two : A` are refused.
Records have η.
`record r { f = a }` is `r` with `f` given anew, at the type of `r`; `r` is a name, or a term in parentheses.
A record or tuple of facts that hold by `refl` needs no row for each: `search` or `grind_qf` proves the whole, and a new field then needs no edit.
Hand over the one hard part: `search (lemma x)`, `grind_qf (lemma x)`. `cc` proves one path, no record.
A later field whose type names `f` must be given too, unless its type stays the same.
`record r { p.f = a }` gives the field `f` of `r.p`: a label gives what `r.label` reads, also behind a field that the record opens.
`open t use x, y as z, f.{a}` names fields of one record value `t`; `a` is a field of `t.f`.
The line may stand in a `where` block too, over a variable of the clause or any other term whose type can be inferred: `f c = x` with `where open c use x`.
In a record's body, `open p use *` may stand directly under a field `p : A`, of a declared record `A`.
Then `c.x` means `c.p.x` where `c`'s own record has no field `x`, and so on down; AnTT prints the short path.
That holds in the record's module and below it; `pub open p use *`, under a `pub` field, makes it hold everywhere.
A value is `record { p = a; … }`, and a field may be named like one further down only if both are opened, the lower through it.
Later fields may write `x` for `p.x`, an operator too.
After `use *` that yields to something in scope of that name; a name in a list hides the outer name.
A field is no instance for later fields: open it with a list (§4.3's example), or write `let instance s = p in …` in the later field's type.
After `use *` a module of that name comes first before a dot: write `(x).f`.
`open p use x, y as z, k.{a}` lets those names alone through, below the line and in `c.x`: `c.z` is `c.p.y` and `c.a` is `c.p.k.a`; AnTT prints these long paths.
A fixity line among the fields may name such a name.
A record's body opens its fields only, and none of its parameters; a parameter takes no fixity either, so apply it prefix, or declare the record in a `mod _` over it.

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
In a clause, and beneath a case's constructor, its parts may be constructors.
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

Parameters stand left of the colon, indices right of it, constructors under `where`. A parameter or an index may be implicit.
A parameter is the same in every use of the type in its constructors: `lam : Tm (suc n) → Tm n` wants `n` as an index.
The types of one `mutual` block have the same parameters, their constructors take distinct names, and no function's type there names another function of the block.
A constructor may be spelled like one of another type of the module, `[] : All P []`: in fields and indices the other's is meant.
In a boundary or a pattern write the other behind its type, `List.[]`.
The same holds where a `use` line brings the other.
Every clause of a function has the same number of explicit patterns.
An impossible case is left out only when an index of the matched value itself rules it out, as `nil` is below.
Where only another argument's type shows that a case is impossible, write its clause, with `elim i [ ]` for the whole body (`MissingCases` if not).

```antt
data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

head : {A : Type 0} {n : ℕ} → Vec A (suc n) → A
head (cons a v) = a
```

```antt
data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)

room : (n : ℕ) → Fin n → ℕ
room zero i = elim i [ ]
room (suc n) i = n
```

A left side binds a name once, and there is no dot pattern.
Where a match forces two values to be one, give each its own name, or `_`: AnTT knows that they are one.

A clause may have a name or `_` where a clause above it has a constructor: a catch-all.
It stands for one copy of itself in each case that no clause above it takes, and its body is checked in each.
Each copy holds by `refl`; at a variable the call is stuck.
A hole there has a goal for each case; goals that read alike are shown once.
A clause that covers no case is refused.
A catch-all is split only where a clause above it has a constructor: if all cases have one proof, keep one constructor's clause above it, as `both_zero_one` does.
A misspelled constructor there is a name, and catches the rest; AnTT warns only where it is unused and near a constructor's name (§4.1 says which short names count).
A name there that is spelled exactly as a constructor of the type, which is hidden or not imported, is refused.
But where another argument's constructor sets that clause apart from those above, AnTT only warns.
A later case of an `elim` may be `_ ↦ e` or `x ↦ e`.

```antt
abbrev both_zero : ℕ → ℕ → ℕ
both_zero zero zero = 1
both_zero _ _ = 0

both_zero_one : (n : ℕ) → both_zero n 1 ≡ 0
both_zero_one zero = refl
both_zero_one _ = refl
```

Recursion is structural: a call is on a part of the clause's own pattern, at any depth.
Outside `mutual` it may also write the pattern's constructor or tuple again, with a part of one field's pattern in that field.
The other fields may change: `t (suc a, b) = t (a, suc b)`. Beside a call on a field itself, such a call is often refused.
The call's other arguments may change, also one that stands before the matched one: `acc a (suc n) = acc (suc a) n`.
Write such an argument out: a `_` there may be solved and still be refused (`NotStructural`).
