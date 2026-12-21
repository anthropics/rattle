*Part of the AnTT elaborator specification; [`README.md`](README.md) in this directory is the entry and indexes the chapters.*

## 4. The bidirectional rules

`e ⇐ A` checks, `e ⇒ A` synthesizes, `↝ t` is the kernel's term.
"`A` is `H`" speaks of the head form of `A`, definitions unfolded; "as it stands" unfolds none.
A type is *open* if its head form is stuck on an unsolved blank or hole (s5 §5.9, B3).
`A ≡ B` is a comparison of s5: it solves what is forced, and may wait.
✗ names the code of a refusal (`codes/` has each code's kind and fields, and those that a rule leaves unnamed); ✗w is one that waits first (R4.5.12).
A refusal stands at the rule's whole term unless @ says otherwise.
The rules have the shape of cooltt's refiner, the cubical form of Slattery–Sterling's judgments.
Code: `antt-refiner`, whose comments cite these sections.

### 4.1 Judgments, context, and the discipline

- R4.1.1 A context has terms `x : A`, definitions `x : A = v`, dimensions, cofibration variables and unnamed proofs.
  The judgments are **check**, **synth**, **type** (a type and its sort: Kan `ℓ`, a pretype, or the binder sorts `𝕀`, `𝔽`, `[φ]`), **dim** and **cof**.
- R4.1.2 **check**, in this order: an implicit place of the signature (R4.11.6); `unfold … in` (§4.15); `A` a subtype (R4.8.3) or `[φ] → B` (R4.4.5); the rule of `e`'s form; else the mode switch.
- R4.1.3 **The mode switch.**
  `e ⇒ A′`.
  If `A′` is a subtype or `[φ] → B`, the proofs and `out`s are put in first (not at a hole's type): check has entered these in `A`, and no blank is solved by one.
  Then `A′ ≡ A` ✗ `type-of-a-term`.
- R4.1.4 Whether a type is a binder sort, a subtype or a partial type is asked as it stands: these lie in no universe, so no call of a definition is one.
- R4.1.5 **type** of a term that is no former: `e ⇒ S`, unwrapped as in R4.1.3, `S` is `Type ℓ` ✗ `not-a-type`.
  If `S` is open, the term waits behind `Type ?ℓ` inside a check, and is refused outside one, or at a hole's type ✗w `whether-it-is-a-type`.
  But `S ≡ Type ?ℓ` at once, which is forced, if `S` is a step's blank, or each check around that is younger than it has already solved, posted or made something outside itself.
  With no check around that holds of a blank that the term has made, inside an `unfold … in`; and, outside forms, of any blank inside a `let` whose type is inferred.
  A system, `hcom`, `_`, `?` and an `elim` with no motive are checked against `Type ?ℓ`.
- R4.1.6 **synth** of a former goes by **type**: Kan `ℓ` ⇒ `Type ℓ`; else ✗ `pretype-as-a-term`, `binder-sort-as-a-term`, `cofibration-as-a-term`.
- R4.1.7 These do not synthesize ✗ `no-type-is-known-here`: a λ but for R4.4.1, tuple, record value, system, `hcom`, `vin`, `elim` with no motive, `unfold … in`, numeral, text.
  There is no ascription: a typed `let` serves.
- R4.1.8 **dim**: `0`, `1`, a variable at `𝕀`.
  **cof**: `=`, `∧`, `∨`, variables at `𝔽`; `∀ i. φ` is the clauses of `φ`'s written normal form that do not name `i`.
  Neither waits, and neither takes a blank or a hole.
- R4.1.9 **Text under `φ`** is read once in each branch of `φ`'s normal form (a clause that lies within another is none), with the branch put into the context.
  One branch ↝ its term; several ↝ `[ cl₁ ↦ t₁ | … ]`, whose parts are compared where they meet ✗ `text-differs-between-alternatives`, `parts-disagree`; none ↝ `[ ]`.
  Text that every visit passes over gets a note (but a bare `[ ]`), and its holes are unreachable goals.
- R4.1.10 **A type under several branches**: each reading is a text, closed at its end but for what is older than a check around that can wait ✗ `term-for-the-kernel-mentions-something-open`.
  A term that waits there for a blank of that reading waits no longer than its part of the type is read (a binder's type, a cube's family, a subtype's base, a `let`'s value in a check), if no check, `let` or form that began under the face stands around that part.
  The readings agree where they meet ✗ `type-differs-under-the-faces`, and that does not wait (R4.3.4).
  If they differ only in what one passed over, they are one term; else one of them serves, if in each branch it is a type and converts with that branch's own; else the split goes inside the function types with which all begin, so that a signature keeps its binders.
- R4.1.11 A boundary is compared by the rule that makes it (R4.4.6, R4.8.2, R4.8.3, R4.8.7), after the term is read.
  It is carried inward for holes and `unfold … in` alone.
- R4.1.12 **The last comparison.**
  In a body, a comparison that the kernel repeats on the finished term is left to it, as far as nothing in it is open and nothing evaluates the term (s5 §5.3, G1).
  So a long computation runs once.
  These are the comparisons at a change of mode from a term that stays and whose type the kernel infers (no recursive call), at a constructor's indices, at a boundary and where faces overlap; none is left in a declared type, in a try, or in the lists of a row's call (R4.13.8).
  Nothing is left in a group with a hole, but inside an `unfold … in` that holds none and no call, where nothing is open.
  Any other comparison with nothing open that is long to make is closed over its context and asked of the kernel on the spot.
  If the question is long to write, writing it and comparing take turns, so no verdict turns on it short of a limit; where the kernel is needed all the same, that takes up to twice the steps.
  Its yes is remembered in that task, for the pair and for up to 64 comparisons that follow from it.
- R4.1.13 **One run decides.**
  If it ends refused, unsolved or at the step limit (where a fault may have been left to the kernel), the group is run once more *for words*, with room to read the text again and 2,000,000 steps besides (after a stop, an eighth of the limit at most): what was left to the kernel is compared here, within 2²¹ units of work each, late failures are gathered, a `let` is read past a tactic's no in its value, and tactics' answers are taken from the first run, but for tasks that asked the elaborator something (a no after look-ups alone is taken too).
  That run never admits; if it runs out, the first refusal stands.
  (A run over a text with a written hole, a *sketch*, that met none is first made again as over a finished text.)
  A run that guesses may come before it (s5 §5.3, "What would fit"), and if it finds no words the first run is made again to tell its own.
  Inside a run text is read again for recursive calls (R4.10.13), the check of clauses (s6 R6.8.4), names that share a type (R4.3.1) and a `where` function in a tactic's list; the session's own further runs are R4.7.3, R4.14.6 and one up to an `open` line whose names hang on a type.

### 4.2 Names, universes, `let`

- R4.2.1 A variable ⇒ its entry's type.
  A definition, data type, record, projection function or derived name ⇒ its type at levels `ℓ̄`, applied to the parameters of shared blocks (R4.12.9).
  `f {ℓ̄}` stands right after the name and gives all its own levels ✗ `wrong-number-of-level-arguments`, `takes-no-level-arguments`; left out, each is found or a blank.
  A name that was not admitted ✗ `not-admitted` skips the declaration.
- R4.2.2 `Type ℓ ⇒ Type (ℓ + 1)`.
  A blank in a level is a level blank.
  Under `⊔`, with `k` the least offset of a blank and no parameter's offset below it, the whole level is ONE blank `?y + k`, held at the end to what is written with blanks at 0 ✗ `written-level-above-what-is-needed`.
  A level over 2²⁴ is `LevelTooLarge`.
- R4.2.3 `let x : A = e₁ in e₂`: `A` a type or pretype ✗ `let-binds-a-binder-sort`, `e₁ ⇐ A` (no `A`: `e₁ ⇒ A`), then `e₂` in the mode of the whole under `x : A = v₁`.
  Synthesized, the type is `e₂`'s, as a value.
- R4.2.4 `let p = e₁ in e₂`, `p` a pattern: an unnamed `let`, then R4.4.3 or R4.6.5.

### 4.3 Function types, extension types, partial types, subtypes

- R4.3.1 `(x̄ : A) → B` is Kan at `ℓA ⊔ ℓB` if both are, else a pretype; `B` is no binder sort.
  `A` is read once for the group if that leaves nothing of its own open (but a form, or a call whose text is names alone, that waits for what is older than the group, and leaves nothing of its own open when it is made), else again for each name, blind to the group's names: `(A x : _)` has two blanks.
  A text that *makes a term* (it holds a tactic's call or an `unfold … in`) is never read again: left open otherwise, it is refused ✗ `read-again-while-something-is-open`.
  Nor is one in which a section, or a block's constructor, leaves part of its type unsaid.
  So it is with constructors that share a type.
  In a type under several branches, and in `data`, `record` and block parameters, such a form or call waits no longer than its type is read, and neither does text that waits unread around one; in a type in the copies of a catch-all that holds of a call.
  Behind `[φ]` the rest is a type under `φ`; the proof has no name.
  `{x : A}` and `⦃x : A⦄` stand in declared telescopes alone ✗ `implicit-binder-inside-a-type`.
- R4.3.2 `(ī : 𝕀) → A [ φ̄ ↦ ū ]` is the extension type, Kan at `ℓA`.
  Each `φ` names only `ī`, `0`, `1` and can hold ✗ `face-mentions-an-outer-dimension`, `dead-face-of-an-extension-type`; `u ⇐ A` under `φ`; R4.8.2.
  Nothing coerces between it and the pretype `(ī : 𝕀) → A`.
- R4.3.3 `A [ φ̄ ↦ ū ]` elsewhere is the subtype, a pretype; `A` is a type or pretype; the faces need not cover.
- R4.3.4 The faces of a type agree by its last face ✗ `agreement-of-faces-waits` (s5 §5.3, G2).
- R4.3.5 A system as a type: if a face that can hold is a pretype by its written formers, each body is a type under its face, they agree and cover, and the whole is a pretype.
  Else R4.1.5.
- R4.3.6 `(a : A) × …` is the record type labeled `0`, `1`, …, `record { a : A ; … }` the one with its labels; each part is Kan, and the whole at their join.
  Later parts name a field by its label, or by the name behind `as`: `a as x : A`.
  `record {}` as a type is at level 0.
  A *product* has two fields or more, labeled `0`, `1`, … in order.

### 4.4 Abstraction

- R4.4.1 `λ (x̄ : Ā). e ⇒ (x̄ : Ā) → B` if every binder is a typed name, no `A` a binder sort, and `e ⇒ B`.
  Against a type `C` every λ is checked, binder by binder, and each binder can wait by itself.
- R4.4.2 `C` is `(x : A) → B`: the name is bound at `A`, and the λ's sort follows `A` (term, `𝕀`, `𝔽`).
  An annotation `A′` is a type, and `A′ ≡ A` ✗ `annotation-against-the-domain`.
  **A typed binder's annotation stays in a body**, as `λ x. let _ : A′ = x in t`, so the kernel types it in place; in a declared type it is dropped and asked apart (§4.16).
- R4.4.3 A tuple pattern binds the whole unseen, then each name or `_` as a `let` of its projection.
  Its type, unwrapped, is a product of that length; open ✗w `tuple-pattern-at-an-open-type` (R4.5.15).
- R4.4.4 A record's pattern (R4.6.5) binds in the same way, and either pattern may state its type, `λ ((x , y) : A′). e`, which is an annotation as in R4.4.2, outside the pattern's names.
- R4.4.5 (Cited as §4.4 (ii).)
  `C` is `[φ] → B`: no binder is used; ANY term is checked whole against `B` under `φ`, also between two binders.
  A system: R4.8.1.
- R4.4.6 `C` an extension type of `n` dimensions takes `n` plain names, from this λ and those directly inside it ✗ `lambda-binds-too-few-dimensions`.
  `e ⇐ A[ī]`, then `e ≡ u` on each face ✗ `differs-from-the-boundary-of-its-extension-type` @`e`.
- R4.4.7 Else ✗ `lambda-at-no-function-type`, ✗w `lambda-at-an-open-type` @the binder.
  A λ solves no blank that stands for its type.

### 4.5 Application, projections, constructors

- R4.5.1 The head is read first; its type's binders are *places*, to which the written arguments are given in order (R4.11.2).
  At `(x : A) → B`: `e ⇐ A`; over `𝕀` by **dim**, over `𝔽` a formula.
- R4.5.2 A place `[φ]` takes no argument; `φ` must hold here ✗ `partial-element-off-its-face`.
  At the end of the arguments it is filled only if an implicit place follows.
- R4.5.3 An extension type of `n` dimensions takes `n` arguments at once ✗ `cube-applied-to-too-few-dimensions`.
- R4.5.4 A subtype is left by `out`.
  Else ✗ `applied-at-no-function-type`, ✗w `applied-at-an-open-type`.
- R4.5.5 **Projection** `t.f`: `t ⇒ F`, unwrapped.
  The field's type is at `t`'s earlier projections, and a declared field's skeleton heads the spine.
  A name that is not the record's own is sought depth first through the fields that it opens (R4.9.15).
  `.k` is the label `k`.
  ✗ `record-has-no-field`, `private-field`; ✗w `projection-at-an-open-type`.
- R4.5.6 **A constructor** `c ā ⇐ C`: behind its binders of terms, then of dimensions, `C` is `X p̄ ī`, which picks `c` among those of that name ✗ `constructor-of-another-data-type`.
  The fields are places at `p̄`, and the target meets `X p̄ ī` ✗ `index-of-a-constructor`.
- R4.5.7 A point constructor that lacks an explicit argument is the function of its signature, and meets `C` as a name does: its parameters and the fields that are left out before the first missing one do not depend on `C`'s binders, which must be as many as the fields that remain ↝ `λ ȳ. c ā ȳ` ✗ `constructor-given-too-few-arguments`, `constructor-used-as-a-function`.
  Each parameter that `C` shows is met before what is written is read, but for one that no later parameter's type names and that is a bare blank over a binder or is stuck on a blank, and for one whose type names one that has not held.
  While the type that it builds holds a hole, it is read as its λ.
  A section is its λ: the fields from the first that lacks an argument take `C`'s binders in order, each met as a written variable is, and out of reach of what is written, as in R4.5.16.
- R4.5.8 A path constructor is a function of its parameters, fields and dimensions, applied to what is written and then to `C`'s binders and dimensions; each cube's boundary is held as in R4.4.6.
  One with a single dimension meets a cube with just its faces.
- R4.5.9 Synthesized, a constructor of ONE data type *states* its type: at blanks for levels and parameters, but for those that its name passes (R4.12.9).
  Short of arguments it is the function of all its fields, with its type written on it; a path constructor only if it has one dimension and is no operator's operand form ✗ `path-constructor-short-of-its-dimensions`.
  A shared name ✗ `constructor-needs-its-type`.
- R4.5.10 At an open type, a constructor of one data type says that type at once if it fits exactly, with the binders before it.
  Such a constructor of points that lacks an explicit argument states its type (R4.5.9), unless the binders that are known are all that it takes (R4.5.7).
  A section, or a short path constructor, states its type if it has just one: no parameter, level or implicit field (of paths: one dimension, and implicit fields may be left out but in a section).
  Any other section of a point constructor refines the open type to a function type over new blanks, each over the binders before it, which is forced, and is checked against that.
  Others ✗w `constructor-at-an-open-type`, `shared-constructor-at-an-open-type`.
- R4.5.11 **The order at a call.**
  Arguments are read from left to right.
  One whose domain is known is checked; one that states its own type and holds nothing that may choose (a constructor that leaves something out, a section, a tactic's call, a hole) is synthesized, and that type is *matched* against the text of its domain, so that what is forced (s5 §5.4) fills omitted places and levels before a blank is made; any other is checked, with blanks for what its domain lacks.
  The result meets the expected type `C` ONCE ✗ `type-of-a-term`: last, or **looking ahead**, before the first argument that *needs* its type, if `C` as it stands is not open and the rest of the telescope can be gone through without an explicit argument's value, a dimension or a face.
  These need it: a λ, tuple, record value, constructor, hole or literal whose type, or that of a written part, is open at its head; a pattern at an open domain; an `elim`, system, `hcom`, `vin`, tactic's call or `unfold … in` whose type holds a blank; a call that will itself look ahead, as its text and its head's declared type tell.
  An argument that holds a tactic's call asks too, and one whose domain is open and on which nothing depends is put off until a later argument has closed it, or to the end.
  A constructor does not look ahead, nor does an argument given by name ask.
  It is the same equation early or late, and all that it solves is forced; the order decides cost, spelling, where a refusal stands, and at times whether all is solved (s5's law).
- R4.5.12 **A check waits for its type.**
  A rule that needs the head of an open type asks before it has done anything, gives a stand-in of the expected type, and goes on when the head is known (Norell §3.7.2; EZ 06).
  A term that comes to name its own stand-in ✗ `type-depends-on-the-term-itself`.
- R4.5.13 What still waits at the end of its TEXT has its last word there (s5 §5.7, G6): the ✗w, at its own place.
  Nothing is defaulted.
  **The order of last words.**
  When nothing forced is left, they come in this order: patterns that say what a type must be, forms read as things stand, calls that match (last those with something open in an equation), calls that go by the hypotheses, calls that cannot work on their text as it is; within a kind as written; refusals last, and with them each call that can pass over nothing (R4.13.5).
  But none speaks while another may still tell something that it sees (that one's term, or what is open in its type; directly, or through terms that wait): that one speaks first.
  Where several wait so on one another, one that does not go by the hypotheses speaks; if all do, the first is refused, as is such a call at the end of an entry, clause or branch while it waits for something older and older text may still speak.
  A plain ✗ ends the declaration at once.
- R4.5.14 **A step waits.**
  Synthesized, `t.f`, `t ē`, `elim … as` and a pattern `let` at an open type wait behind a type blank of their own (a pattern only inside a call); `tcoe`, `vproj` and `cap` only for a blank that is older than the check in hand.
- R4.5.15 The last word of a tuple pattern at a type blank `?m[σ]`, `σ` a pattern, is forced: `?m` is a product of new types, each over the parts before it.
  A record's pattern, and one in a tactic's text, says nothing.
- R4.5.16 **An operator section.**
  Checked: `C` is entered as by a λ for the open places, whose variables are met as written ones.
  Synthesized: the operands are arguments, and each open place binds at the next binder of the operator's type.
  At an open `C` it is synthesized if the operator leaves nothing out or open, so that it has just one type (with an open dimension, once no term waits by choice, or at its last word); else, if its open places take terms, it refines `C` as in R4.5.10, and so it does with an open rest of `C`; else it waits.
  Where a hole binds the rest, it is synthesized.
  At a rest of `C` that is stuck it waits too, and at its last word states its one type, if no operand stands before that rest.
  A written operand is out of reach of the open places after it, unless its domain, as the head's type writes it, names a parameter, a place that is left out, or such an operand; open dimensions and cofibrations are in reach.
  The open places before it are in reach.
  Of a constructor: R4.5.7, open places first.
- R4.5.17 **Numerals** ⇐ `A`: a literal of the native extension whose type `A` is; or, `A` shaped like ℕ (one plain sort, a constructor with no field and one with just itself), so many successors, 700,000 at most.
  `0` and `1` are numerals at a term's place and ends at a dimension's; a closed term of such a type is shown as the numeral that reads as it.
  **Quoted texts**: extensions only.
  ✗w at an open type.

### 4.6 Tuples and record literals

- R4.6.1 `(e₀ , … , eₙ)` ⇐ a product of that length, or a declared record labeled just `0 … n`; each part at the earlier ones.
  A composite type: R4.8.10.
- R4.6.2 `record { f = e ; … }` ⇐ a record type: just its fields, read in the type's order; a declared field with implicit places as a body (R4.11.6).
  A record with a field that is private here cannot be built.
  Both forms wait at an open type.
- R4.6.3 In the run for words a wrong part does not end the value: later parts with closed types are read, and the first refusal carries the others.
- R4.6.4 `record r { f = e } ⇐ C`: `r ⇐ C`, bound by a `let` unless it is a variable or a field of one; each unwritten field is `r.g`, held to its new type if that names a changed field ✗ `kept-field-has-another-type`.
  A dotted label, or one behind opened fields, updates `r.f` in part.
  It synthesizes if `r` does.
- R4.6.5 A record's pattern binds by label, in the written order; it names each field, or ends in `..`.

### 4.7 Holes and placeholders

- R4.7.1 `? ⇐ A` records a goal (s7 §7.2: context, `A`, the carried faces that can hold) ↝ a blank that nothing solves.
  At a subtype it has the whole type, shown as base and faces; where a type is written, `Type ?ℓ`, a level that no one owes.
  Work goes on, so one run tells every goal; a comparison that turns on the hole waits, and the goal lists it.
- R4.7.2 `_ ⇐ A` is a free blank; none at a binder sort.
  Neither form synthesizes.
- R4.7.3 A **probe** `{! e !}` asks whether `e` fits, and is no part of the text: checked, it is a bare hole.
  The session runs the declaration once more for each probe that left a goal, with `e` in its place, through the kernel and withdrawn; the probe fits iff that text is not rejected.
  A probe that could not be judged (a limit, a skipped run, a refused declaration, a `data` or `record`, a probe inside a probe) gets a note.
  Synthesized, `e ⇒ A` is part of the text, and the hole is at `A`; it is judged too, and in a refused declaration told if it fits.
- R4.7.4 A blank as AnTT prints it, `?0 k v`, is the blank alone; an argument that is no variable or literal is synthesized and kept under `let _`.

### 4.8 Cubical terms

Cubical structure is written, never inferred.

- R4.8.1 `[ φ̄ ↦ ē ] ⇐ A`: face by face, `e ⇐ A` under `φ`; last, a face holds here ✗ `faces-do-not-cover-the-context`.
  At `[ψ] → A`: each under `ψ ∧ φ`, and in each branch of `ψ` a face holds ✗ `faces-do-not-cover-a-partial-type`.
- R4.8.2 Each face's term ≡ each earlier one where both hold ✗ `parts-disagree` @the later.
- R4.8.3 `e ⇐ A [φ ↦ u]`, ANY `e` but a hole or `unfold`: `e ⇐ A`, then `e ≡ u` under `φ` ✗ `differs-from-the-faces-of-its-subtype` ↝ `in`.
  `in` and `out` are never written.
- R4.8.4 `coe r s (i. A) e ⇒ A[s]`: `A` Kan, `e ⇐ A[r]`.
- R4.8.5 `fcoe`: the same, the line being a data type with an index whose parameters do not vary ✗ `fcoe-varies-the-parameters`.
- R4.8.6 `tcoe r s (i. X p̄) e`: first `e ⇒ X p̄₀ ē` with an index; the line is `X` at just its parameters; `X p̄₀ ē ≡ X p̄[r] ē` does not wait ✗ `tcoe-may-begin-elsewhere`, since the form's type reads `ē` at the line's types.
- R4.8.7 `hcom r s e [ φ̄ ↦ j. ū ] ⇐ A`, no pretype: `e ⇐ A`; `u ⇐ A` under `j` and `φ`; `u[r] ≡ e` ✗ `tube-does-not-start-at-the-cap`; R4.8.2.
- R4.8.8 `com r s (i. A) e [ … ] ⇒ A[s]`; checked, `A[s]` meets the type before the cap ✗ `com-lands-elsewhere`.
  The line is read once; the tubes are at `A[j]` ↝ `hcom r s A[s] [φ ↦ j. coe j s A u] (coe r s A e)`.
- R4.8.9 `V r A B e ⇒ Type ℓ`: `B` Kan `ℓ`; under `r = 0`, `A ⇐ Type ℓ` and `e ⇐ Equiv A B`.
  `vin r a b ⇐ V r A B e`: `b ⇐ B`; under `r = 0`, `a ⇐ A` and `e.0 a ≡ b`.
  `vproj r v e ⇒ B` for `v ⇒ V r A B e′`, with `e ≡ e′` under `r = 0`.
- R4.8.10 `(w , a) ⇐ hcom r s A [φₖ ↦ z. Bₖ]` ↝ `box`: `a ⇐ A`; each side ⇐ `Bₖ[s]` under `φₖ` (the faces of `w` if it is a system of just these, else `w` whole), `coe s r Bₖ side ≡ a`, and the sides agree.
  `cap u`, a name of `Prim`, takes `u ⇒` such a type.

### 4.9 Declarations: functions, `data`, `record`

Γ is the parameters of the blocks around (R4.12.8).

- R4.9.1 **A function**, in order: Γ; the guard of its `unfolding` line; the signature `S`, a type or pretype, with nothing unfolded; its end (s5 §5.7); determinedness of `Π Γ. S` (R4.11.7); the body under the guard; its end; dropped text; the items; the check of clauses (s6 §6.8).
  The *skeleton* has Γ's places, then one for each binder of `S`'s leading Πs as written.
- R4.9.2 Something open at the signature's end: the body is not read.
  A hole alone: it is read for its goals.
  Signatures and parameters with no hole are read as finished text, also in a sketch.
  The body of an `abbrev` with no line, outside `mutual`, that does not name itself, decides the levels that its own signature leaves open (not one that a constructor has from the blocks around, nor one that a type's or a function's whole path leaves out by itself), if nothing else is open and no hole stands there.
- R4.9.3 `f = e`, or ONE clause of names and `_`, is read directly, unless it calls a function that is being defined, or its body is `elim y [ ]` at one of its names.
  All else goes to the compiler of matches (`matches/`).
- R4.9.4 Directly, each pattern takes a binder of the goal: implicit places that are not written and each `[φ]` before a pattern are entered unseen; an extension type takes all its dimensions at once, as in R4.4.6.
- R4.9.5 Then the `where` block, then the body against what is left of goal and skeleton.
- R4.9.6 An `axiom` is its signature alone, in a universe.
- R4.9.7 Items go to the kernel as they are made, each after what it names, all or none: constants of `unfold … in`, `where` functions, shared parts (`f.@k`, `f.@call-k`), then the function (R4.14.5).
- R4.9.8 **`data` and `record`.**
  Parameters (Γ leads) are named and Kan.
  The type after the colon is read off the TEXT: Πs of Kan indices that end in `Type ℓ`.
  A blank in `ℓ` is the join of the levels of indices, external fields and recursive fields' arguments (of a record, its fields).
- R4.9.9 A constructor's type is read off the text too.
  A binder whose type mentions a sort of the group is *recursive*: `(ȳ : B̄) → X p̄ ē`, `ȳ` explicit, `B̄` Kan and free of sorts (else `NotStrictlyPositive`, `NestedRecursion`).
  Others are *external*: Kan, over parameters and earlier external fields.
- R4.9.10 A target `X p̄ ē` has its own sort at the head, no levels, each parameter as the very variable (an implicit one may be left out), and indices checked at the earlier ones; an omitted implicit index is a blank or is looked up.
- R4.9.11 An implicit field is refused only if it is recursive, or has no name and is not determined.
- R4.9.12 A path constructor has its fields, then `(ī : 𝕀) → X p̄ ē [ faces ]`, `ē` free of `ī`.
  A face's body is read under its formula if that has one branch.
  Shapes, agreement and types of faces are the kernel's premises.
- R4.9.13 A type that ends in `h ā` is a path constructor if `h`'s call at its own places computes to `(i : 𝕀) → F [ i = 0 ↦ a | i = 1 ↦ b ]` with `F`, `a`, `b` places, no other place, `F` declared at the sort's universe and `a`, `b` at `F`.
  Target and ends are the arguments there; `F` may be left out at a sort with no index.
- R4.9.14 **Face terms**: a recursive field at external terms; an EARLIER constructor (external arguments checked, recursive ones face terms, under λs at an infinitary field, then dimensions); `hcom` of face terms, one tube for each branch; `fcoe` of one along the sort's indices.
  Else `NotASignature`.
  While something is open, a term's indices meet those of its position; a check waits to its face's end.
- R4.9.15 A record's fields are a telescope, each Kan and a declared type with a skeleton of its own, named as in R4.3.6; `R` is out of scope.
  `open f use …` under a field of a declared record type lends its names; no two names that lines lead to are alike.
- R4.9.16 A term that waits in the type of a parameter, field or constructor has its last word at that type's end.
  Later text may solve earlier blanks, up to the declaration's end; then determinedness of the former and of each field.
- R4.9.17 `R.f : (p̄) → (r : R p̄) → A[fⱼ ≔ r.fⱼ]` is `λ p̄ r. r.f`, with skeleton `{p̄} (r)` and then the field's own.
- R4.9.18 `mutual` data are one signature: each member repeats the parameters (types by conversion alone; the text is dropped), their implicit names, the levels and the universe.

### 4.10 `elim`

The compiler's rules are `matches/` §12; these are the elaborator's part.

- R4.10.1 The form is read off the text: `elim [ … ]`, `elim e [ … ]`, `elim e as P̄ [ … ]`.
  Only the last synthesizes, `P ē e`.
- R4.10.2 `e ⇒ T`, unwrapped.
  **With `as P̄`**, `T` is `X p̄ ē`; the form waits while `T` is open or `p̄` holds a blank ✗w `term-for-the-kernel-mentions-something-open`.
- R4.10.3 **Motive.**
  `P` is read against the eliminator's motive at `p̄` and `κ`, the level of the goal's universe if that shows, else a blank.
  A name, application or projection is synthesized and compared ✗ `motive-has-another-type`; then `P ē e ≡` the goal ✗ `motive-gives-another-type`.
  **Several motives** are one for each sort, in order; under one, the other sorts get `Unit`.
- R4.10.4 `elim [ … ]` opens the signature's leading implicit places itself, and its cases go on with the rest of the skeleton; a `[φ]` or `⦃x⦄` before the first explicit place is bound outside, with the implicit places before it.
- R4.10.5 With no motive, a subject that is a local NAME is out of reach in the cases, where it would mean the unmatched value ✗ `scrutinee-used-in-a-case`.
  It may stand in a recursive call where it is only compared (R4.10.10), unless a case names its hypothesis; then a call at a name from outside the function is refused too.
- R4.10.6 **The form waits whole.**
  If something is open in its types, the compiler is first run with no body read, to learn whether a judgment waits; then the form waits for that blank ✗w `match-needs-what-is-still-open`.
  With no motive, and a call around, it also waits while its goal names an open blank; at its last word it is read as things stand.
  The compiler's judgments solve nothing; a type's universe is taken as computed, open or not.
- R4.10.7 **A hole in a written motive** is a goal; the cases' checks wait and are listed; a missing case is told beside it.
- R4.10.8 A refusal of the compiler stands at the pattern, clause or call that it names; a stuck index equation at the pattern of the case's own constructor; a face that is not met, at the body of the one clause that makes the case.
- R4.10.9 **A leaf.**
  A clause's right side is a text, and is closed at its end: no other clause decides what it leaves open.
  A blank of its own is then an obligation; an older one, or a level of its own with no such blank beside it ✗ `term-for-the-kernel-mentions-something-open`; an older level may stay.
  A case is not: what waits or is open in it goes on to the end of the text around, and a face check that waits is owed behind a stand-in; it solves no blank that is older than the form, unless a case was left open.
  But a copy of a catch-all case leaves no level of its own open, since a level that is left out is one level.
  All else in a copy waits as in any case, so later text may tell each copy another thing (a known fault).
  Inside a call, what a case leaves open from outside the form is first the call's to decide: the later cases wait for it, by choice.
  In a sketch (a group with a hole) clauses are left open too.
- R4.10.10 What a served call TAKES (the part on which it descends, the columns that it passes on, all beyond them) may not hang on a hidden subject that it names, nor come to hang on it through a blank or an omitted argument.
  Nor may a blank from outside the call come to hang on it through the call's text.
- R4.10.11 A function that is being compiled is a variable; a recursive call is read as an application of it, and served where it stands (`matches/` §11).
  One whose service waits is a stand-in with no last word.
- R4.10.12 In a sketch, a call with a hole where the pattern binds a name, and no part of the pattern passed, is not counted (`matches/` §16.6).
- R4.10.13 **The blanks of recursive calls.**
  If the recursion is refused and a call has a blank, the run goes on to read what the blanks are forced to be, and the function is compiled with these as text (`matches/` §11.2a), or so that a call may keep a place (§11.3).
  What the text alone refuses is asked of the tree without bodies.
  If that does not serve, the first refusal stands.
  A known fault: what a tactic's call has found in that run may be taken for text, so the eliminator may be another than with the blank written.

The rules on patterns that a definition heads are numbered RP.

- RP.1 **A pattern headed by a definition** marked `pattern` is written out as what its call at variables computes to, under the group's line: constructors and tuples over each explicit argument; a repeat is `_` ✗ `definition-is-no-pattern`.
- RP.2 Where the clause takes a case, what the pattern matched must BE the call: arguments read off the value, other places blanks (none for a dimension or a face), all solved.
  A recursive call waits for what it gives such a name beside the places of its pattern, and that text goes to the kernel.
- RP.3 The mark stands on an `abbrev` outside `mutual` that passes RP.1, and matching forces each repeat.
- RP.4 A body meets its goal with the calls of the group's such names put for the constructors that they spell, so that goals and solutions show them; the two goals convert.
  A name is put only where the match of RP.2 leaves nothing waiting, and if its result type names each parameter of its blocks.

### 4.11 Implicit arguments and level arguments

- R4.11.1 Implicitness belongs to NAMES; the kernel sees plain Πs.
  A skeleton goes with a definition, axiom, constructor, type former, `where` function, `r.f`, and an earlier field in a later field's type.
  A variable has none.
- R4.11.2 An implicit place takes a next `{x = e}` of its name and brackets; else it is omitted: found by the match (R4.5.11), or `record {}` at a record type with no field as it stands, or a blank; `⦃x⦄` is looked up.
  A label that fits none of the run of implicit places ✗ `no-implicit-argument-of-that-name`, `in-other-brackets`.
  None is omitted at a binder sort.
- R4.11.3 At the end of the arguments the implicit places up to the next explicit one are filled, in check and synth alike; not in a `tcoe`'s line, nor where a tactic keeps them (R4.13.2).
- R4.11.4 `{h ≥ L}`: inside, `h` means `L ⊔ h`; a use passes `L ⊔ a`.
- R4.11.5 A blank or level that nothing forces is an obligation at its place (status `unsolved`), no refusal.
- R4.11.6 **Implicit λ-insertion**, where a body meets its own signature or a value its field: at an implicit place `λ {x}` or `{x = y}` binds it, else a λ is inserted, out of the text's reach (an instance is still a candidate).
  A clause's `λ {x}` is for the first place of that name past its own left side, and is refused if another clause has that place on its left.
  The places ahead go on into a `let`'s body, `unfold`, cases with no motive, faces, cap and tubes, sections; not into arguments.
- R4.11.7 **Determinedness** walks the VALUE of each later explicit binder's type (*by arguments*) and of the result (*by result*), unfolding calls as far as the answer needs.
  An implicit counts where it stands bare, or under projections and applications to distinct variables that the type binds.
  The walk enters formers, constructors, λ, `in`, faces on the type's own dimensions, and the arguments of a head that the type binds, or that a use gives unless a match takes it apart (but a match on an empty type).
  It does not enter another implicit's arguments, an axiom or a name that does not unfold here, Kan and V forms, a given variable applied as a path, or an instance's type.
- R4.11.8 A record counts leaf by leaf, and a type with one element needs nothing. An argument of a stuck term counts also where that term's type has one element at most; a use may then have to write it.
  For what is left, an implicit that earlier explicit binders determine whole counts as a given head, and the type of each implicit met whole is walked too (not behind an instance).
  Behind `[φ]`: in every branch.
- R4.11.9 An undetermined implicit is accepted, and written where a use does not decide it.
  Refused (`ImplicitNotDetermined`): one at `𝕀`, `𝔽`, `[φ]`, a recursive field, one with no name.
  Levels are not examined.
  A determined one is found at a use whose argument at the telling place states a rigid type (by result: whose expected type is rigid).
- R4.11.10 The row also tells which of the next 64 places determine an implicit exactly, within a share of steps: prints leave such arguments out.
  No verdict rests on it.

### 4.11a The look-up of an instance argument

An omitted `⦃x⦄` is the one fit in scope: no priorities, no backtracking.

- K1 **Candidates**: variables bound in `⦃ ⦄` (named or not, hidden or not) and by `let instance`; definitions, axioms and members of `mutual` blocks that are marked `instance` and stand above, or that a `use` line brings by a bare name (which counts as a use of it), or through a set, `instances S = (x, y, T)`, which lists such names and sets (under parameters, none to which a line gives arguments) and stands in no tactic's list; those of `where` blocks around; one of a block with an explicit parameter only inside it.
  A block's parameters go by what stands above the block; a host may list more for a term that is read for it.
  A marked type's result determines each argument but premises and the blocks' explicit parameters (R4.11.7, where a name that does not unfold shows its arguments), and its end is not stuck on one of its own arguments, which would fit any type ✗ `instance-ends-in-an-argument`.
- K2 **When**: once the goal and each candidate variable (type, and a `let`'s value) hold nothing open, a candidate's holes apart; until then it waits.
  A comparison may solve it whole, but the look-up is made all the same, and must agree; `⦃x = _⦄` is a plain blank.
  Open at the text's end it is refused, unless it hangs on a hole.
- K3 **How**: a goal with one element gets it.
  Function types over terms, and subtypes, are entered; a goal or candidate that binds a dimension, cofibration or proof is undecided, and so is a function type beside a candidate whose end is stuck on one of its arguments.
  Each candidate is applied as far as its type is a function type, out of subtypes, and its end meets the goal in a trial; its places in `⦃ ⦄` are *premises* (a variable has none).
  A premise or another argument at a type with one element gets it.
- K4 A candidate is *apart* if goal and end show different heads of TYPES, at the root or at a parameter, field or family (not constructors or stuck terms, and nothing inside a function type or under a stuck head), or differ whatever the premises are, or a premise that the goal does not name has no fit, or it misses a face of an entered subtype.
  It *fits* if all arguments are found and nothing in its trial still waits.
