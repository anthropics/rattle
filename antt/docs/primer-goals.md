# AnTT's primer, the fine print of §2 and §3: the loop, goals, printed terms, errors, finding things

The short form is `primer.md`, beside this page, under the same section numbers.
Read that first.
`rg -n '^#' docs/primer-goals.md` lists what is here.
AnTT's tests (`crates/antt/tests/primer.rs`) check the snippets, the quoted output and the errors named.

## 2. The loop: `antt check`, holes `?`, probes `{! e !}`, goals, errors, exit status

### 2.1 What to run: a file, a project, a scratch file

```
antt check --allow-holes FILE    # your working command: one file
antt check --allow-holes DIR     # the whole project (DIR holds antt-project.json), or one library of it (DIR is its `src`)
antt check DIR                   # the finishing line: exit 0 only when no hole and no error is left (for one FILE, or one library's `src`: in it and in all that it uses)
```

A source file is checked only as a module of a library; a core file (`.core.antt`, §3) is checked by itself.
An `antt-project.json` in the file's folder or above must name a library whose `src` holds the file; where none stands there, the nearest one in or above the working directory.
`mod` lines must lead to the file from the library's root module, `src/Lib.antt` (§4.8).
For a scratch file, call it `Lib.antt`, so that it is a root itself, and put an `antt-project.json` beside it that holds `{"name": "scratch", "src": "."}`.

A check of the project's directory goes through every module of the library and of all that it mounts, the dependencies' hundreds included, and prints a line for each.
A check of your library's `src` goes through your modules, and of the dependencies only what those reach.
Both count the holes, and show their goals only under `--goals`. Or check the file to see its goals.
Keep only what is not finished, your modules' notes and the count lines (over the project's directory the dependencies' notes stay too):

```
antt check src 2>&1 | grep -v -e 'admitted (unchanged' -e ' 0 rejected, 0 with holes'
```

### 2.2 `--allow-holes`, the cache, holes `?` and `?name`, probes `{! e !}`, and `_`

- `--allow-holes`: a definition whose signature is fine and whose body has holes is admitted by its signature, as an opaque constant, so what uses it still checks.
  So is one whose body is refused or leaves a blank undetermined; it stays refused.
  Not if it met a limit, holds a probe or stands in a `mutual` block.
  An `abbrev` that leaves a level to its body is so admitted only with holes: if the rest decides the level and calls no tactic.
  Such a definition is not admitted if its type is a pretype, as `(i : 𝕀) → A` with no bracket (`primer-cubes.md`); one with a hole is.
  No definition is admitted under an `unfolding` line that names something not in scope, or something that may not be unfolded there.
  A second `unfolding` line is an error outside the definition: the definition is admitted and both lines count, but the file stays refused.
  Nothing of its body computes until the holes are filled, whatever an `unfolding` line says, and a type mismatch between types that name it says so.
  Without the flag it is not admitted, and everything that uses it is refused with `DependsOnUnadmitted`.
  A `data` or `record` declaration with a hole is not admitted under the flag either.
  A bare `name = ?` gets no goal block: for the one you work on, write the binders, `name x y = ?`, or name the hole, `name = ?h`.
- The cache: what has not changed since AnTT last checked it is taken from the cache on the recorded verdict, neither elaborated nor checked again, and the summary line says how much.
  That holds under one `--step-limit`: the first run under another checks everything again.
  `--no-cache` reads nothing from the cache and writes nothing to the cache.
  `--no-cache` checks everything from source, including the modules that the file uses.
  Checking with `--no-cache` is slower.
  `--no-cache` is what to run where a verdict must rest on nothing on disk, as at a hand-over.
- A hole is `?`, or `?name` to label it (a name that is not all digits).
  It can stand anywhere a term is checked against a known type, and anywhere a type is written (`(x : ?) → …`, `let y : ? = …`; the goal reads `Type ?ℓ0`).
  It cannot stand for a level (a `Parse` error) or for a dimension (a `TypeMismatch`).
  Nor for a face `φ`, or for an end of a path constructor; and in the value that an `open` line opens, or among a `use` line's arguments, it is a `Parse` error.
  With a hole in its signature a declaration is never admitted, but its body is read and its other goals are shown (not in a `mutual` block, which stops at its signatures).
  While a member of a `mutual` block is a hole that matches on nothing, AnTT doesn't check that calls between members get smaller.
  If a pattern in the block names a `pattern abbrev` or a constructor of a type with a path constructor, the block is refused: split that hole's argument first.
  A match or a tactic's call that has to look into a hole, as in `(?, search)`, is refused until the hole is filled: fill that one first.
  So is a call whose goal only names the hole, as `c` in `record { e = mk f ?law; c = search L }`: write `e` as a record, or state the goal, `let it : Q f = search L in it`.
  `{! e !}` is a probe: a hole with a candidate in it.
  You get the goal and, if `e` does not fit, why.
  If nothing is said beyond the goal, or only a note of a tactic in `e`, `e` fits: delete the braces.
  The declaration itself is judged as if the probe were a bare `?`, and `e` fits if the declaration with `e` in the probe's place, your other probes still holes, is not rejected.
  So the reason given is the error that you would get with the braces deleted, and it can point outside `e`.
  Two probes that each fit may not fit together.
  A line saying that something waits "for a hole outside them" means that `e` is not refused so far: the rest is checked when that hole is filled.
  A line saying that something was not determined means that `e` is not refused, but that the declaration will not be admitted until that is written out.
  `e` has to parse: a parse error there stops the file, like any other.
  At the head of an application, `{! f !} x`, and where no type is expected, `let y = {! e !} in …`, `e` is part of the text, and its type is the goal.
  An error in `e` there is the declaration's error.
  A scope error that follows a use in `e` of syntax that a `use` line brought (`⟦ … ⟧`) is also the declaration's error.
  Each probe costs one more check of its declaration.
  A probe that AnTT does not judge has a note that begins `probe not judged:` and says why; these four are among the reasons.
  One reason is that the probe stands outside a function's signature and clauses.
  Another reason is that the probe stands inside another probe.
  Another reason is that the probe stands in text that a plug-in left out.
  Another reason is that the probe's declaration has an error even with a bare `?` there.
- `_` is not a hole.
  It asks AnTT to infer the term, and you hear of it only if it stays unsolved.
  It can also stand for a level (`Type _`, `f {_, ℓ}`) and where a type is written (`let h : Vec ℕ _ = …`, `A → _`).
  In a signature only the signature decides it: `e : ℕ → _` stays unsolved.
  But in a record's or a data type's sort it is the greatest level of what the type holds: `record R : Type _`, `Type (2 ⊔ _)`.
  And the body of a non-recursive `abbrev` with no `unfolding` line decides the levels that its signature leaves open.
- `?12` is how a goal shows a term that is not yet decided, and `?ℓ3` a level.
  A `?` and then digits alone names no hole: AnTT reads it as `_`, together with its arguments and projections.
  So `Vec ℕ (?0 k)`, `Vec ℕ (?0 (suc k))` and `Vec ℕ (?0 k).0` are read as `Vec ℕ _`.
  An argument is typed first, and refused if it has no type, unless it is a variable or a literal (a numeral, `0`, `1` or a quoted text).
  No argument decides the blank.
  Where a level is written, `?ℓ3` is read as `_` too.
  So most goals that show one can be pasted back as they stand, and a note says what `?0` was read as.
  It fails where a variable is shown under a primed name, `k'`.
  It fails where you paste it at another place and one of the variables is not in scope there.
  It also fails where nothing expects a type of the blank.
  A level's blank under `⊔` is read: `ℓ ⊔ ?ℓ3` stands for some level that is at least `ℓ`.
  `ℓ ⊔ (?ℓ3 + 1)`, where the blank has an offset and the parameter has none, can stay undecided, so a goal shows `_` for such a level.
  The number says nothing: `?0` written twice is two blanks.
  So a goal mostly binds a blank that stands in it twice, or that an `elim` eliminates, once: `let b : ℕ = ?0 k in Two b b`. Paste the `let` with the rest.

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

How to read it:

- The context comes first, one binder a line, outermost first, but each behind those that its type names.
  Under them may stand the fields of a variable of a declared record, or of an `abbrev` for a record type with labels, what a match solved, and the `unfolding` line.
  A block's parameter, a `let`'s variable and an instance argument get no lines for their fields.
  At most 96 fields and 24 opened names are listed. The declaration's next hole may say "(opened names and fields as in the goal above)".
  Behind a field's or an opened name's line, `(implicit: {x})` says that `x` is implicit, though the type shows it as explicit: do not paste that remark.
  Such a line leaves out its leading implicit binders at a record with no field, such as `Unit`, if the rest of the type doesn't name them.
  A field's line has one type, computed where that is much shorter. If it is too wide it is cut, with ` …`: `let h = r.x in ?` shows it whole.
  What a match solved, what a `let` or a λ's tuple pattern binds, and what an `open` line names, is shown with its value, behind `≔`.
  The names of an `open` in a `where` block have no line if it opens a call, as in `open mk k use e`.
  `h ≔ … : T` leaves out a `let`'s value that is longer than a line or would name a stuck `unfold … in`, since your text has it; so does the line of a tuple that a `let` takes apart.
  It is shown if it holds a hole or an open blank, if a type names `h` in a goal that is too large to write out, or if a line shows `x.@unfold-1`. `antt report` has it.
  An entry marked `(not in scope)` is a binder your text did not name, usually an implicit of the signature: bind it on the left, `foo {a} ⦃m⦄ h = …`.
  In a record's field bind it by `λ {a} x. …`.
  A binder that a later one of the same name hides is marked so too, and has a prime: rename one of the two.
  If it is shown with a prime that the signature does not have, `two'`, and is no field (below), then `two` means something else at the hole.
  Bind it as `foo {two = two'} h = …`, and what the goal shows can be pasted as it stands.
  In a case of an `elim`, or under a constructor's pattern, it is an implicit field of the constructor: name it in the pattern, `cons {n = m} a w`.
  Such a field has a prime, `n'`, if the signature calls another argument `n`.
  Under a record's pattern it is a field under `..` or `_`: name it there, `record { a = x; b = y }`.
  Under a catch-all it is a field of the case at hand (`n ≔ suc x`): give that case a clause of its own to name it.
  A hole there has a goal for each case, and such a goal may paste back only in a clause for that case alone.
  Cases in which the goal and the hypotheses' types read alike share one, whose lines may say "(in the first of several cases with this goal)".
  The tuple that a `let` or a λ takes apart can be marked `(not in scope)` too: use the names that the pattern binds, and `(a, b)` for the whole.
  A `let` that a later binder of the same name hides mostly has no line: its value is written where its name would stand.
- After `⊢` a short goal stands mostly as the statement was written, and then comes a second form of the same type, if that reads otherwise.
  A call or a type that is the definition of a `let` shows the name of the `let`, also where you wrote it out.
  Where the type holds a hole or a blank that is not decided, or takes over 200,000 steps to compute, "(normal form not shown: …)" may stand there instead.
  `(computed: …)` is the type with each call computed as far as its clauses fire, and a long call replaced by what it unfolds to, if that is much shorter.
  After a split it shows what the clauses have computed: `⊢ plus (suc n) m ≡ plus m (suc n)  (computed: suc (plus n m) ≡ plus m (suc n))`, and why `plus m (suc n)` waits.
  A call that stands there is stuck, and keeps its name, unless its clause gives a λ, or it stands under a λ that is an argument: then it may be left as written.
  A λ over a dimension or a face is gone under.
  A `let`'s name mostly stays if nothing computes in its value. After `let a = c.args`, the goal has `a.k` for `c.args.k`, also where you wrote `c.args.k`.
  The value takes the name's place if it is a variable.
  It may do so if it is a definition, closed data or a recursive call, or if the name reaches the goal only as an argument, as in `lemma a ?`.
  In the unfolded form every `let` is written out; so is a signature's, or one in a refusal, unless that takes over 65,536 steps.
  Then "(computed from:" may hold the stated type with `let`s of AnTT's own, `let s : ℕ = … in`, for what repeats. It pastes back.
  A definition that only stands for something (`a ≡ b`, `x < y`) stays as it is, unless opening it lets a clause or a projection fire, or makes a long call much shorter.
  One that stands for a call of another such definition gives way to that call if a clause then fires among the call's arguments.
  So with `Longer s t = len t < len (cons 0 s)`, `Longer s t` reads `len t < suc (len s)`.
  That holds of a definition that stands for a type: one that makes a term gives way only where that makes a long call much shorter.
  But in some places the type alone tells how a proof begins.
  These places are the type itself, the result of a `→`, and the parts of a `×`.
  In these places, a definition that stands for a function type, a tuple type or a record type is opened, if it unfolds there.
  So a goal `Computes body` reads as the nest of `→` and `×` that your λs and tuples have to follow.
  A definition that stands for one of its own arguments is opened there too: with `Same X = X`, `Same (a < b)` reads `a < b`.
- A goal whose two forms take over 160 bytes together, and whose computed form is a `→` or a `×`, is laid out BY SHAPE.
  The computed form comes first:

  ```
    ⊢ (s : L ℕ) →
          0 < len s
        × ( ( T (ltb 0 (len s)) →
                suc (len s) ≡ len s )
        × ( T (not (ltb 0 (len s))) →
                Unit {0}
              × suc (suc (len s)) ≡ len s ))
      (computed from: Computes (seq (load 0) (test 1 skip (load 0))))
  ```

  Each line is one thing that your proof supplies or is given.
  `A →` wants a λ. A run of hypotheses, `A → B → C → …`, stands in one column, and what follows the last arrow stands two columns further in.
  Each part of a `×` wants a part of a tuple.
  The brackets are those of your tuples: `A × ( B × C )` wants `(a, (b, c))`, and `A × B × C` wants `(a, b, c)`.
  A pair that is the last part of a pair goes on in the same column, behind `× ( `; such brackets close together at the end (a long chain's go on, on lines of their own).
  So a proof of the goal above begins `λ s. (_, (λ t. _, λ t. (tt, _)))`.
  "(computed from: …)" is the goal as the statement was written, cut short if it is long and the display leaves nothing out.
  With nothing left out, and no line under it that says otherwise, the display pastes back where a type is written.
  Set each pasted line further in than the declaration that you paste into.
  `…` stands for what is left out, and a line under the display then says that it does not paste back.
  Such a display is shown only where the computed form is itself incomplete, or does not fit 16,384 bytes.
  Otherwise that form stands in the display's place whole, filled: as many words on each line as fit. It pastes back unless a line under it says otherwise.
  (Rarely it cannot be filled, as where one word is wider than a line: then it stands on one line.)
  Under a display that leaves something out, "(computed from: …)" holds the stated type whole, if that fits 16,384 bytes.
  "(unfolded: …)" follows, if it is whole and fits what the stated type leaves of those bytes.
  A line names the forms that leave nothing out: paste one of those, unless a line under it says otherwise.
  A goal in which nothing computes, and whose type is wider than a line, is laid out in the same way; no "(computed from: …)" stands under it.
  Two forms that have no display and do not fit a line together have a line each: the computed form, and "(computed from: …)" under it, which there holds the stated type whole.
  So it does under a computed form that is no function type and no product and is broken over lines.
  A stated type that is too wide for that line follows "(computed from:" on lines of its own, two columns further in, filled. Those lines paste back.
  A hypothesis has its type computed, if that fits a line or is much shorter; a block's parameter only if its line would be too wide. So `let h = e in ?` often shows what the type of `e` comes to.
  But a definition that only stands for a `→` or a `×` is, as a rule, opened after `⊢` alone: a hypothesis keeps its name.
  The computed form stands behind the stated type, `h : m + 0 ≡ n + 0  (computed: m ≡ n)`, or under it. If the stated type is too wide for its line, the computed form stands alone.
  A stated type of over 184 bytes mostly gives way to a record type with labels, even a longer one.
  What is still too wide is filled likewise: the first line behind `name : `, the others two columns in.
  So is a normal form after "(unfolded:".
  A hypothesis with a value that is too wide for a line has its type under the value, behind `:`, and each of the two is filled if it is too wide.
  A boundary too wide for a line has a line for each face.
  Of a value or a normal form that 24 lines do not hold, only the first 150 bytes may be shown. `antt report` has the rest.
  More lines can stand under a display.
  "(`s` is not in scope at this hole…)": your text did not name that binder. Bind it on the left first, as for an entry marked `(not in scope)`: `foo {a} {b} h = …`.
  "(`‹private lib.M.f›` cannot be named from this module…)": if you need to name the item, mark it `pub` where it is declared.
  The mark `‹out of reach …›` is told of further down, with the names of other modules.
  A goal whose context shows an item in a mark, or whose type does while no line names it, has a line too:
  "(… mark an item that antt has no text for here, so a form that holds one does not paste back. Put `_` for the term that holds the mark: antt fills it in if it can infer it)".
  A goal shows `_` for what an `unfold … in` gives if its type plainly has one element at most (an equation of numbers, a negation), and a line says so.
  So has a goal that shows the constant of such a form, `x.@unfold-1`. Where what it names unfolds, a goal shows the term after `in`, if that is not too long.
  A line of a display that would pass 190 bytes, its margin among them, is broken over lines, each piece further in.
  Where a piece is still too wide, as in a long list written `cons a (cons b …)`, or the display's room (400 lines, 16,384 bytes) is passed, the wide lines are filled:
  as many words on each line as fit.
  Where that cannot be done either, it loses what stands in its innermost brackets: `get_or b (…) 0`.
  Past that room, every branch is shown equally far down, and beyond that a function type reads `A → …` and a tuple type ends in `× …`.
  If one part alone passes 65,536 bytes, the parts after it can be missing with no `× …`: count them in the stated type.
  To see more, put the hole further in.
  `antt report` has both forms on one line each, up to 65,536 bytes (`goal.glued`, `computed`), and the lines under `by_shape.lines` and `stated_lines`.
- **A long text is shown whole or short.** `antt check` shows each text of a goal (the type in each of its forms, a line of the context, a face) whole up to 16,384 bytes, which is some 10,000 tokens.
  (Not a field's line, which is cut at its width, nor a value or an unfolded form that 24 lines do not hold: see above.)
  Of a longer one it shows the first 4,096 bytes, and then ``…[cut: the first 4096 of N bytes are shown; `antt report` has all of it]``.
  Past 65,536 bytes it says ``of more than 65536 bytes are shown; `antt report` has the first 65536``.
  "(this goal is not shown: …)" has two causes. The goal's type takes over 65,536 steps to write out, as with the unary numeral `65536`.
  Or the hole stands under very many cases or faces, and the goals are long already: then its first goals are shown.
  What is cut does not paste back. `antt report FILE` holds up to 65,536 bytes of each text: `goal.glued`, `goal.normal` (the unfolded form), `computed`.
- On one line, the second form has these marks:
  `…[not reached]` stands for a part that the display's steps did not reach.
  A hypothesis whose type is too large to write out has it too: `kp : (its type begins … …[not reached]: writing it out takes more than 65536 steps)`.
  At a large unary numeral it may be `kp : …[not reached]` alone.
  Each line after it gets only 4,096 steps. After nine lines that are too large, a goal's further ones say only "its type is not shown: …".
  A refusal's side that is too large has it too, unless the message's cap comes first.
  Where nothing fires, `(unfolded: …)` stands in its place: the normal form, with what unfolds there opened (a `pattern abbrev` or your `≡` may stay), each stuck call shown as the call.
  It can be very long.
  An argument that such a function never uses is shown as any term of its type, which may not be the one that you wrote.
  (Beside a computed form that is shown whole the normal form is not printed: `antt report` has it.)
  Of a call that has not computed at all the goal says what it waits for: ``⊢ 0 + a ≡ a  (`0 + a` computes no further: `◌+◌` matches on `a`)``.
  Of a native operation it says nothing: there `0 + a ≡ a` stands alone.
  What it waits for may be a test, `p x`, or a call that does not unfold: `pre (suc k)` computes where `pre (k + 1)` waits.
  Of a call that has matched one argument and waits on another it says ``(`le (suc n) m` is stuck on `m`)``: split on `m`.
  Such a call stays as it is written, and an argument that it has matched is not opened.
#### How terms are printed: operators, parentheses, implicit arguments, qualified names, levels, projections, paths, numbers

- Printed terms are kernel terms.
  An operator stands in its places, `m + suc n ≡ suc (m + n)`.
  An operand that is more than an application stands in parentheses.
  The exception is an operand that is in operator form itself and that the fixities read back without parentheses, as you would write it.
  Examples of such operands without parentheses are `a * b + c`, `a + b + c` under `infixl`, `x ∷ y ∷ []` under `infixr`, and `if a then b + c else d`.
  The same exception holds before an arrow, as in `a ≤ b → c`.
  The built-in `×` counts as an operator, `infixr 2`.
  Examples of `×` as an operator are `a ≡ b × c ≡ d` and `A × B → C`.
  However, a product within a product keeps its parentheses, since `A × (B × C)` and `A × B × C` are different types.
  A product with a named component also keeps its parentheses, as in `((x : A) × B x) → C`.
  An operator is written in prefix form, as in `◌+◌ m n`, in several cases.
  An operator is prefix where its name is qualified, or where the file cannot use it in operator form everywhere.
  The file cannot do so when it needs a fixity and none is in scope.
  Nor can it when another name shares a name part, or when a part is a name in the file too.
  An operator is prefix where it is a variable that no `mod _` block around the place binds.
  It is prefix too where its block has no fixity line for it and it needs one.
  (`◌⊓◌` above is a block's parameter with the line `infixl 70 ◌⊓◌` in its block, so it reads `u ⊓ a`.)
  An operator is prefix where a brace is written after it.
  An operator is prefix where it has too few arguments or too many.
  An operator is prefix in the part in which a text is cut.
  (A long type is cut at the display's cap.
  In a goal its leaves, which are what stands under its `→`s and `×`s, read as usual where they are shown whole, and the one in which the cut falls is written in full.
  In a `TypeMismatch` all leaves of such a type are written in full.)
  An implicit argument is printed as you write it, `{A = ℕ}`.
  In the types of a goal and of its context AnTT leaves them all out, reads the print back, and writes those that it can't find.
  It does the same for a hover in which the rule below writes one.
  A rule decides everywhere else: in messages, values and opened names, at a hole with several goals, and in a print that is long, is cut or holds a hole.
  It also decides where its print is no longer, and in a call with implicit arguments of the function that you are defining.
  By that rule it is left out where a later explicit argument determines it: that argument's declared type fixes it whatever the use, and the text tells the argument's type.
  Not if an earlier argument's type mentions it and that argument holds an `elim` or a record update under a λ or another binder.
  Nor if it holds a recursive call, or a constructor of a type that an enclosing `mod _` block declares.
  In rare nests, in a tactic's list or in a recursive call's argument AnTT may still need it.
  Then a pasted print is refused, and the message mostly names the argument to write.
  An argument whose type the text tells can be a definition, a data or record type, or a variable printed by the very name that you write it by.
  In a goal, an argument whose type the text tells can also be any variable that the goal's context lists with its type.
  An argument whose type the text tells can be a binder that the text shows with its type.
  Each of the kinds just listed tells its type whether it is applied or not. So can a projection from such a variable.
  It can be a constructor whose fields determine its type's parameters in the same way: `suc n`, `true` and `x ∷ []`, but not `[]`.
  Not so if another data type has a constructor of that name, unless the declared type names the data type.
  An argument whose type the text tells can be a function of a dimension, `λ (i : 𝕀). b`, if `b` is such a term.
  An argument whose type the text tells is not any other λ or its variable, a tuple, any other constructor or a number.
  In a message, an argument whose type the text tells is not a variable that AnTT has renamed or that you cannot write there.
  An implicit argument is left out too where it is the call's whole type, the place fixes that type, and the arguments of that type are numbers: `P (idf 3)`, where `P` takes a `ℕ`.
  In such a place a λ's variable tells its type.
  An instance argument is left out where AnTT finds it again: `a · b` for `◌·◌ {R = ℕ} ⦃m = nat_mul⦄ a b`.
  A goal's types, and the two types of a mismatch, leave out an instance for which the look-up finds an equal one, such as `monoid→semigroup ⦃m⦄`, where AnTT can read the print back.
  So, as a rule, does the type that `antt info` or the editor's hover gives at a place.
  Other terms write it if another instance may fit there, as under a face that can change an instance's type, or if it takes arguments or levels; `antt type` always writes it.
  So nothing is left out that the rest of the printed term, or the instances in scope, do not fix.
  A name of the file's own module is printed bare, as you write it there, and so is a name that a `use` line of your header brings (`◌≡◌`, after `from std.Path use ◌≡◌`).
  One that the line brings under another name is printed by that name (`Nat`, after `from std.Nat use ℕ as Nat`).
  A name whose module your header brings under a qualifier is printed behind it, as you write it (`Toy.IsMeet` after `use toy.Toy`, `T.IsMeet` after `use toy.Toy as T`).
  Not where the qualifier is also a type's name and the type has a member of that spelling: beside the field `R.f`, `antt type` prints `c.R.f`, and a goal prints `f`, as below.
  Where a constructor of the file shares its spelling with an imported one, the imported one is printed behind its type, `ℕ.suc n`, and an operator in prefix form.
  If the type cannot be written, it is printed through a module that passes the constructor on.
  A name of the prelude is printed bare too, and an operator of the prelude as it is written, `¬ A`.
  If your file gives such a name, say `refl`, to something else, by a declaration, a `use` or an `open` line, it is printed `Prim.refl`, and you write it so, above an `open` line too.
  In a goal or a refusal any other name is printed by its last word too, if nothing in your file's text or scope is spelled so, and its module is not below your file's own.
  An `instance` is printed whole, `⦃m = c.A.nat_mul⦄`.
  A line under the print then names the `use` lines that it supposes: `(to paste this, add: from std.List use length)`.
  Such a line may apply the module, `from c.A {ℓ} use f`: the print then leaves those levels out, and at other levels the name is printed whole.
  Add those lines to your header before you paste, or write the whole path.
  Where no path leads to the name, the line may apply a module that passes it on, `from c.Face {ℓ} use T`, and then only the line serves.
  `antt check` says the lines of a file's goals once, after the last ("for each goal above: to paste this, add: …"), unless two goals mean two things by one word or part of an operator.
  If one goal alone needs them, they stand under it.
  Where the word is taken, and in most notes, hovers on terms, `antt type` and `antt nf`, the name is qualified by library and module.
  This holds also for a name that comes from another module of your own library.
  For example, `antt type` prints `toy.Toy.IsMeet` for a `toy.Holes` that does not bring it.
  You can write a qualified name as it is printed, with no `use` line, if it is `pub` where you stand and its library is your own or one that yours declares.
  Shorter: bring the name in by a `use` line, or write it down from a qualifier that you have, as in `Circle.Winding.winding-loop` after `use std.Circle`.
  An item of a library that yours does not declare, or behind a `mod` line that is private to others, cannot be written so.
  A qualifier for a module above that line does not help: after `use A`, `A.In.x` is refused if `mod In` is private to `A`, and is not printed.
  Such an item is printed through a module that passes it on, by that module's whole path: `face.S.x` for `home.A.x`.
  Or through one that passes on the item's module: `face.S.A.x`, where `face.S` has `pub use home.A`; and so on, row after row.
  You can write that as it is printed too.
  `‹out of reach home.A.x›` is a mark: AnTT found no module through which your file can write the item.
  It looks in the modules that your file reaches through its imports, and then in all modules of other libraries. It can miss a module of your own library, or one that a host makes.
