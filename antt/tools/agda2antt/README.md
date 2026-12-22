































        Cubical.Foundations.Prelude Cubical.Foundations.GroupoidLaws Cubical.HITs.S1.Base
    # (TREE: a folder with an antt-project.json and the hand-written modules; regen.sh makes WORK/tree)
    # a WRITABLE copy of the library's sources (the image's, /nix/store/…-cubical-0.9, is
    # read-only; regen.sh makes such a copy in its work directory):
    (`NotASignature`).
    `d : Dn lzero (suc n) → Dn ℓ n`; a level as an index or in a constructor's arguments; a marked
    `data A (_ : ℕ)`.
    `data PF (n : ℕ) {ℓ} (A : Set ℓ) : Set (lsuc ℓ)`, all of Agda's parameters stay parameters, and
    `data PS (n : ℕ) (A : Set) : Set`, and so that declaration is refused; so are perfect trees,
    `data T (A : Set) : Set` with `T (A × A) → T A`.
    `hyp (λ x → x)`, and AnTT admits it over the converter's text. A KNOWN GAP.
    `Ir` has a hole, so AnTT does not check `G`.
    `IsOne`: with `Ir : .ℕ → Set`, `e : Ir n → G n` is no bar to `G`.
    `overrides/Data.Empty/⊥.antt`, `⊥ : Type 0` and `⊥ = Empty`, bring `⊥` and what falls with it
    `v0 ≡ v1 n x` (`IndexEquationNotSolved`, `MissingCases`): AnTT derives no NoConfusion for an
    `w0 (λ { (tg k) → k })` (`CannotInfer`): AnTT takes a parameter from the expected type before it
    A mark on an ARGUMENT is not looked at, and the argument is printed unless it is a proof of
    A type parameter that stands after the one that varies goes with it,
    Agda 2.8.0 needs no flag for it, and reflection shows the binder as an ordinary one. It IS left
    Agda's lacks one.)
    agda2antt port --library $CUB --work /tmp/a2a --out TREE/src \
    agda2antt prune --root TREE --antt target/release/antt
    agda2antt residue --root TREE --antt target/release/antt --work /tmp/a2a
    AnTT refuses the type (`NotASignature`).
    argument is written, `(vs x) → cnt x` (`TypeMismatch`): the argument is written with the outer
    argument, `e2 : (ℓ : Level) → E2`; as a record's field.
    back. Both types are empty; a proof that needs two elements of `⊥` to be equal by definition no
    binder, also inside a parameter's or a field's type, `(f : .ℕ → ℕ)`; an erased constructor.
    chmod -R u+w /tmp/a2a/cubical-0.9
    constructor has for the new index is an ordinary one all the same.
    constructor is printed as an ordinary empty type.)
    cp -r /nix/store/…-cubical-0.9/Cubical /nix/store/…-cubical-0.9/cubical.agda-lib /tmp/a2a/cubical-0.9/
    CUB=/tmp/a2a/cubical-0.9/cubical.agda-lib
    defined from that record. So `⊥`, `¬_`, `Dec` and what stands on them are not checked until an
    has an argument too few (`ConstructorArity` in a pattern): under `--explicit-implicits`, where
    indexed family. `cong` and `subst` over the type are admitted.
    inside a type, in a definition's body. An erased constructor. An erased record, `record @0 R`.
    irrelevant in Agda and never written in AnTT.
    its own, which keeps the binder.
    longer checks. A function with a dotted argument, such as `⊥-elim-irr`, wants an override of
    mkdir -p /tmp/a2a/cubical-0.9
    Nothing was changed for it, and it has not been run again.
    one of the constructor's own fields has the parameter's name, and where the parameter has no name,
    ordinary one. (`data @0 D` has erased constructors, which the dump shows; one with no
    out without a word, and AnTT admits the rest: with `hyp : (..ℕ → ℕ) → ℕ` Agda refuses
    override stands for it. Two lines in
    parameters in their order, `d : D lzero → D ℓ`: AnTT's data types take no level argument there.
    parameters, `subst F p (fs x) ≡ fs (subst (F ∘ suc) p x)` (`BoundaryMismatch`). On closed terms
    reads a constructor's arguments, but solves a hidden field only after them.
    The one exception is a binder whose type is `IsOne φ`, whatever its mark: such a proof is
    the record's module. Those do count: such a definition is a hole with no mark in its source.
    The same level written otherwise, `ℓ ⊔ ℓ`, counts as another.
    THE STANDARD LIBRARY's `Data.Irrelevant.Irrelevant` has an irrelevant field, and its `⊥` is
    They also stay for a type that has one of the holes above: a level that varies too,
    Those are no marks of the source's, and they do not count.
    transport computes.
    type's universe (`InvalidSignature`).
    Under `--erase-record-parameters` it marks a record's parameters erased in every definition of
    Under `--erasure` Agda itself marks a constructor's parameters erased; the binder that each
    Under `--erasure` Agda itself marks a data type's parameters erased in its constructors' types.
    variable, which AnTT's `elim` has refined.
  (`(o : IsOne φ) →` is `[ φ ] →`), and a partial element Agda writes as a λ or pattern λ over
  (`all : (σ : S) → Fm (σ ∷ Γ) → Fm Γ` has `Fm` at `σ ∷ Γ`) is written as an INDEX,
  (`c2t (base , base)`, `c2t (loop i , base)`) moves onto a helper taking the two components as
  (`docs/elaborator/s5-metavariables.md` §5.7; `fixtures/surface/reject/holes/HoleAs*`), and nothing
  (`Emitter::uniform_pars`; `fixtures/slips`, `VariedParameter`).
  (`fixtures/left-out`, `fixtures/left-out-cubical`). The hole stands in the declaration, in place of
  (`fst isContr⊥→A ()`, `equiv (inl a) (inr b) .equiv-proof ()`) is one record whose every
  (`g .fst a b`); and, inside a right-hand side, the cubical forms and text the emitter has
  (`g x̄ .h y` by `g x̄ .h y = t` for the clause's own or a later field `h`; `g x' .inv` at other
  (`Iso.inv e ()` ↦ `self-inv x = elim x [ ]`), or bind its own arguments, exactly as a top-level
  (`M-x` for `x` of a small or nested named module `M`), and the names it invents for the helper
  (`truncIdempotentIso zero hA = … ; Iso.fun (truncIdempotentIso (suc n) hA) = …`). The
  (`~ i0` under a substituted corner of a `Cube` type) is the endpoint it simplifies to.
  (`⊥* = Lift ⊥`, also through definitions by constructor clauses such as `Bool→Type* false`,
  (f x)` whose other arguments are the clause's own variables is written `fᴰ x` (any other
  (HITs.Join.Base's S³→joinS¹S¹ follows redtt's, agreeing with Agda's on base only) a fact its
  (its constructors are not part of the key: when the generated constructors change, retire the
  (plain data types and records only — no indices, no path constructors), clauses that can no
  (taking the type's parameters implicitly at either level, as Agda's constructor did: a use of the
  (term.rs `fold_refl_composite`; it makes e.g. GroupoidLaws' `doubleCompPath-elim`'s Agda term
  (The converter brackets every projection's head, `(r).fst`. The examples on these pages leave such brackets out.)
  (the generated `◌∙∙◌∙∙◌` renders that tube for a variable line, `rev (λ k'. p k') k`, a stuck
  (u y) (v y)`, whose clauses are f's with the dimension moved last (so it lands on the right of
  (up to binder names and the space before a comma; where the generated signature has a translator hole `?`, the override
  *A helper that only names a call* (`ih = f n`) is gone too: the call is written wherever the name stood.
  *A plain `with` is matched in the clause.*
  *Any other helper's calls are made in the parent's clause and passed to it*:
  *Evaluation.* A call passed as it stands can be made whichever clause of the helper is taken.
  *The pass checks itself*: with each call put back for its argument, the helper's type and every clause's body must read as they did, or the group is holes.
  *Where it cannot*, the whole group is left as it was, the emitter prints it as holes ("part of a mutually recursive group: …") and `emit-summary.txt` has the reason:
  - `emit` overflows its stack on `Set (HasLev.lev r)`, a level that is a field of a record value.
  - A binder or a field that the dump shows as irrelevant (`.`) or erased (`@0`): in a signature,
  - A constructor one of whose arguments is a pattern-matching λ over a type that has the parameter,
  - A constructor, of a data type or of a record, for which the dumps have no entry. (No dump of
  - A data type that stands, inside its own declaration, at other levels than its own level
  - A higher inductive type one of whose faces names an earlier constructor (`ImplicitRequired`).
  - A level makes no index. So with a level after the parameter that varies,
  - A match on `refl` between two constructors of the type, for injectivity or for an absurd
  - A pattern-matching λ over the type one of whose cases gives a field to a function whose hidden
  - A set- or groupoid-truncated type: `hub` and `spoke` end in the type without its index
  - A universe level as a data type's index, `data OnlyZero : Level → Set`; as a constructor's
  - An equation that Agda has by `refl` because transport goes through a constructor of a type with
  - AnTT has no large indices: the type of a parameter that becomes an index has to fit the data
  - Cohesion, polarity and ticks: their flags are refused ("Commands").
  - SHAPE IRRELEVANCE, `..(x : A) → B`, `@shirr`, `@shape-irrelevant`, on a binder or a field.
  - That a DEFINITION is itself irrelevant or erased, `.x : ℕ`, `@0 er : ℕ`. It is printed as an
  - Where a constructor's binder for the index does not come out hidden, every use of the constructor
  [i = 0 ↦ hub f | i = 1 ↦ f s]` over the hand-written `Cubical/Core/HubSpoke.antt`'s circle, the
  `(i j : 𝕀) → D p̄ [ faces ]`, a face written through a path combinator whose clauses bind only
  `(push a i) j → …` — moves them into λs on its right-hand side; a copattern λ, `λ where .fst → … ; .snd x
  `(x y : D p̄) (p q : x ≡ y) → p ≡ q` (AnTT's schema has no recursive path arguments) is
  `.0/.1`; records → nominal records, constructor applications → literals (an application short of its fields — `lift` passed
  `[ φ ] → A`.
  `_∙∙_∙∙_ refl q r`, `doubleCompPath-filler refl q r`, which is what `q ∙ r` and
  `both x y = let r = spread … in plus (plus r.fst r.snd) (plus r.snd r.fst)`.
  `com`; Core's `hfill`/`fill` by name → `hcom 0 i`/`com 0 i`; `primTransp (λ j → T) φ a` by
  `compPath-filler q r` ARE by Prelude's definitions, and which Agda uses as such because its
  `data Fm (Δ Γ : Ctx) : Set` is `data Fm (Δ : Ctx) : (Γ : Ctx) → Type 0`, and each constructor binds
  `data Same : (n : ℕ) → …`, used `Same n s t`): this tool
  `Dir⋅Inner.pick`. AnTT's `use lib.Dir.Inner` would bring the last part alone, `Inner`, and a module has
  `emit-summary.txt` counts the calls it filled and those it left (record fields, which are printed as projections, are not counted).
  `emit-summary.txt` gives. A module that is called like its file is the file, and its names have no prefix.
  `emit-summary.txt` names each function taken apart, and each candidate left alone (its clause stays a hole), with the reason.
  `emit-summary.txt` names the functions written out and the holes.
  `emit-summary.txt` names the with-functions that were re-ordered, those that were only renamed, those that have some of their clause's variables as arguments of their own (with the variables), those whose calls on a copy of a recursive field were moved into the clause (`src/lift.rs`), those that `src/withs.rs` itself could only half convert (they stay holes), and each one that was left as Agda has it, with the reason.
  `emit-summary.txt` says why that pass left a call alone; `src/passed.rs` then meets it.
  `emit/cubical.rs` translate terms (the interval-expression fillers, cofibrations, systems read
  `f = λ x y → …` (the `let`s stand at the top of the right-hand side only, never under a
  `fixtures/cannot-tell` holds five functions with a where-helper that only names a call of them; they were holes while the converter had to tell which arguments AnTT's induction hypothesis fixes, and come out whole now that the call is written where the name stood; a unit test of `src/main.rs` emits its dump and reads the text.
  `fixtures/cycle-order` holds a reference cycle kept as holes in which one member's type names another, with dumps made by need, whose order is the walk's and not the source's; a unit test of `src/main.rs` emits them and reads the named member first.
  `fixtures/glue-impostor` holds a `Glue` whose `i1` face is another module's definition called `idEquiv`, which must be a hole and not `V`; a unit test of `src/main.rs` emits its dumps.
  `fixtures/own-ctor-field` holds a record whose field is spelled like an own constructor of a named submodule, which the converter writes by its whole path; a unit test of `src/main.rs` emits its dump.
  `fixtures/ownership` holds a module application whose using-list names a constructor and not its data type, so that Agda makes a copy that lists the original's constructors; a unit test of `src/main.rs` emits its dumps in both orders and reads the value Agda has.
  `fixtures/passed` holds helpers that call the function they belong to, with Agda's values in equations; it is emitted into the fixture library `agda2antt-passed`.
  `fixtures/uncurry-left-alone` holds functions that match `refl` inside a pair pattern: two private helpers that the pass must leave as holes, each with its reason (a helper handed over as a function; a dot pattern inside the pair), and five whose argument lists it must leave as they are (four sections' definitions that are used from elsewhere, for four of the five reasons `private_helper` gives for a function that is not private to one clause, and a helper in a named where module), of which a copy is taken apart; a unit test of `src/uncurry.rs` reads its dump.
  `fixtures/uncurry-with-k` (its README says how its dump is made) holds two clauses that Agda accepts only with K and that the uncurrying pass must leave as holes; a unit test of `src/uncurry.rs` reads its dump.
  `fixtures/with-named-type` holds a with-function that goes back under its clause however its leading arguments' types are written (its README says how the unit test edits its dump), one that goes back keeping a variable that its match determines as an argument of its own, and three that must stay holes, each with a text that says why: a with-clause of one matches on the recursive field of the parent's clause, and two have a `with` nested in a with-clause where the outer or the inner with-function keeps a variable as its own; a unit test of `src/main.rs` reads its dump both ways.
  `from L.X use …` from the names actually referenced), `emit/modules.rs` which named modules become modules, `antt_library.rs` the name `L` of the AnTT library, `tree.rs` the `mod` lines, `residue.rs` the worklist.
  `funExt` endpoints inline, 0.8 M folded); a λ used once, of unknown type, with only absurd
  `lem₁-T₀` — and a declaration whose statement Agda spelled with a literal `refl ∙∙ …` while its
  `let` at the top of that right-hand side, and each copy becomes the bound name with what
  `no-eta-equality`, `abstract` and `opaque` are not carried: AnTT has more equations there, none fewer.
  `open import M a`, `module X = M a` and `let open M a in …` make Agda copy every data type, record, constructor and field that `M` declares into the applying module, and reflection shows the copies (a copied data type as one whose constructors build the ORIGINAL, which AnTT refuses as a declaration).
  `Prop`: holes. `SSet`, and every other sort that reflection does not show, is `_`, which AnTT
  `pub mod` in its parent. Agda's own `private` is not in the dumps.
  `PushoutPasteDown.help`), a definition applied at an interval expression its type depends
  `rec→Gpd`'s `sym (δ a b p)`, Agda's `λ i → δ a b p (~ i)` on a two-dimensional `δ` — is a
  `refl (~ k)` tube reduces to the point — are printed folded, as `◌∙◌ q r` / `compPath-filler q r`
  `self'` beside a definition spelled `self-f`. Where the definition is itself called `self`
  `self-1 f i x = let p : ◌≡◌ {A = A} (self-0 x) (f x) = elim x [ ] in p i`, whose endpoint
  `size (lam h) = suc (size (h zero))`.
  `src/passed.rs`, a pass over the dump's terms before emission, takes a helper's calls of its parent out of it, in one of three ways.
  `T = ?` for `T = .ℕ → ℕ` is admitted by its signature, and does not compute.) The names that the
  `ua-gluePt : … (i : I) → A → ua e i` — takes the later arguments inside the line so that the
  `weigh (link c e) a = with-238 c a (λ x. weigh c x) … (even? a)` beside `with-238 c a rec e k refl true = plus (dbl k) (rec (suc a))`.
  `{Γ : Ctx}` first.
  `λ x. elim x [ ]`.
  `… e … = elim e [ ]` — or, when the absurd pattern's type is a record around an empty type
  `ℓ' : Level ; ℓ' = _` naming an inferred level in a where block, or `ℓ* = ℓ-maxList (…)`) is
  `𝕀`, `i0/i1` are `0/1`, and an interval expression Agda stored unreduced at constants
  A `with` nested in a with-clause makes a second function, lifted over the OUTER with-function's clause and called from that clause alone; `src/withs.rs` handles the outer function first (`callers_first`) and then arranges the inner one against the outer one's clause.
  A call in a helper's TYPE is taken out likewise, so that the type is stated of the argument (`typed : mid ≡ mid` with `mid = go f n` becomes `typed : … → (rec : ℕ) → rec ≡ rec`).
  a call mentions a variable that a λ around it binds, for which the dump has no type, and neither is the variable simply one of the call's arguments nor does the λ stand where its type can be read off (at the head of a clause's body, or as an argument of a definition or a variable whose type, as written, shows that argument; for an argument of a field or of a function that Agda treats like one, `lemma a .snd (λ x → …)`, whose record type's parameters Agda leaves out, they are read off the type of what the field is taken of, unless that is itself a call of the function);
  A call supplied inside ANOTHER helper is passed on in the same way, whole, so the helpers are done callee first and every call ends in a clause of the parent.
  A clause whose first left-out binder is explicit stays as Agda has it.
  A copied FUNCTION (or postulate, or type family) stays a definition of its own: Agda defines it by one clause over the applying module's parameters, as the original applied to the module's arguments and to nothing more (`twice N okS M = Defs.twice N`), so what the copy's type still takes is left out on both sides.
  A copy can still end as a hole for a reason of the emitter's (a declared record of variables inside the pair, say): `emit-summary.txt` then lists the copy as a hole, and the function, which only calls it, is left unchecked by AnTT.
  A copy of a data type with NO constructors shows nothing of what it copies and is emitted as a new empty type; where several such types of one last name are in the closure the report lists them, and a lone one gets no line.
  A copy the pass recognizes and cannot resolve stays as Agda shows it and is reported with its reason on stderr and in `emit-summary.txt`; the tool's exit status is not changed by a refusal, as it is not by a hole.
  A copy whose signature agrees with its original's stays as Agda has it, and so does one whose two sides leave out different NUMBERS of arguments (the module's argument is itself a function type: AnTT's refusal remains there) and one whose body is no bare application of a name.
  A definition of an anonymous `module _ (…) where` section looks the same in a dump; where the dumps at hand hold no use of it from elsewhere it is taken for a helper, and a file converted in another run that calls it gets a type error from AnTT, not another meaning.
  A dump made by an older agda2antt says nothing, so make such dumps again (`dump --own --closure` does that by itself for the dumps in its work directory).
  A FIELD (or a function Agda treats like one) copied out of an inner module that is itself still to be applied has a stored clause that leaves out the parameters between the applying module's own and the record argument: `Re.Inner.get n = λ b → Box.get b` under a type that has `Inner`'s `a` before `b`.
  A FIELD of the parent that the parent's own clause gives, `f ā .fst` with `f x̄ .fst = e`, is first replaced by what it is defined to be: a definition by copatterns names its earlier fields so in a later field's helper, whose type may hold only because the field computes.
  A function over such a type that calls itself through a function-valued field is printed by
  A function taken apart keeps its new argument list also where it ends as a hole for another reason (`emit-summary.txt` names it), so an override file written for its old signature goes stale, which `emit` reports.
  a function to take the same arguments). A copattern case ALL of whose
  A function whose record pattern stands two or more constructors deep in every clause that has it (`f (inl (inl (n , refl)))` with nothing directly under the outer `inl` or `inr`) is not reached at all: it stays a hole with the emitter's own text and no line of this pass.
  A generated `Agda2anttWork/Dump.agda` imports the target module and lists its exported names (found through `agda --interaction-json`'s `Cmd_show_module_contents_toplevel`, recursively into record and named submodules), and the macro `go` is run on them through the same protocol's `Cmd_compute_toplevel IgnoreAbstract` — under Agda's ignore-abstract mode, the only way reflection's `getDefinition` sees the bodies of `abstract` and `opaque` definitions (Homotopy.Hopf's `help`, Foundations.Structure's `a'`) instead of a postulate (AnTT has no abstract/opaque: they become ordinary transparent definitions — whatever the library proved about them without unfolding still checks; what the seal bought the library was checking cost, which AnTT pays or refuses at its step limit); the macro walks `getType`/`getDefinition` transitively through every name any definition mentions (where-helpers, lifted lambdas, with-functions, module-application copies, and the definition-level closure across imported modules) and prints one S-expression record per name with `debugPrint` (`-v agda2antt:10`).
  A group of which a member has a hand-written override is left as it is, since the override was written against the signatures as they are.
  a helper that would get an argument calls itself, or helpers call each other in a circle.
  A hidden one is written at every use of the TYPE, like any hidden index (above).
  a hole).
  a LABELED different filling of a cube of terms whose boundary the statement fixes; and, also
  A LEVEL that varies makes no index: AnTT writes levels in front of the binders, and no level
  A module application whose `using` list names some constructors of a data type and not the type (`open M a using (c)`) makes a copy that lists the other constructors under the ORIGINAL's own names: such a name, at the place where the original lists it, is no copy, and the copy is resolved from the copied constructors alone (`fixtures/ownership`).
  A pass before the second run of `src/params.rs` (`src/dropped.rs`) binds them: `Inner-get n a b = b.get` (`UseInnerOpen` in `fixtures/copies`).
  A pass over the decoded dump writes them back from the type of the argument that follows, where the dump has it: a bare variable's binder type or a closed definition's declared type.
  A record that mentions itself, `coinductive` or `inductive`, is refused: AnTT's records are not recursive.
  a term has only the placeholder `unknown` at each parameter's place and a pattern has nothing.
  A term or dimension binder made from an Agda variable's name never holds one inside: there it is
  A type is written so only if no level stands at or after the parameter that varies and it has none
  a type, and the reason stands above the declaration and in `residue`'s table. AnTT admits no
  A use of a constructor has nothing written at these places, in a term or in a pattern: in the dump
  a variable to abstract is a universe level, an interval variable or a cubical primitive's proof, or the dump lacks its type;
  a variable, the variable clause is specialized to each constructor of the column's data type
  A where-helper whose clause has a dot pattern at one of its clause's variables (the `refl` inside the pair causes such a dot) is not recognized as a helper and is treated the same way: the AnTT text it gets is right, but `emit-summary.txt` describes it as a function that other files may call.
  A with-clause may match on a variable of the parent's clause (`f zero y | w = …`), or its match on the matched value may determine one (`… | same refl`, where `refl : i ≡ n`).
  A with-function (`f x̄ with e`) is lifted over the clause's variables in an order of Agda's own: those the matched values need, then the matched values, then the rest.
  Agda allows that in a constructor's arguments; AnTT refuses it (`NotASignature`).
  Agda keeps such redexes in stored types, AnTT cannot project a bare tuple literal). An
  Agda may treat a function as projection-like and then drops the arguments before its record, data or postulated-type argument from every call; reflection shows `unknown`, which prints as `_`.
  Agda η-contracts a record with η where a value is rebuilt from all its projections: for `down : ∀ {l l'} → Lift (l ⊔ l') Bool → Lift l Bool`, `down b = lift (lower b)`, the clause that reflection shows has the bare variable `b` as its body, because Agda's constructors carry no parameters and internally that is the same term at another level.
  Agda's own term has the copies: where the source takes a call's result apart by a
  Agda's own terms, leaving two that now compute as Agda's: diagonal-unit, an override only for
  Agda's reduces, or reducing to a different normal form — provided it is propositionally equal
  alias: `use lib.Dir.Inner as Dir⋅Inner`, a line of its own above the module's first group, and then
  All of this is asked CASE BY CASE, not of the type as the function's type writes it. AnTT takes clauses only as an exact case tree (of the clauses that reach one case, every one has a constructor at the argument split there, or none has), and the emitter writes Agda's first-match clauses out as Agda's coverage checker splits them: at the leftmost argument where the first clause still in play has a constructor, each clause in play with a variable there is written out for every constructor of that argument's type. So AnTT meets the match inside the pair with the earlier arguments at the forms that case gave them, beside exactly the clauses in play there, and the pass walks the same tree (`matches_solvable`).
  All these names, and the names `self-f` that the where block of a copattern definition gives
  already packed (an `elim`, a written-out `let`).
  an empty elimination at `A` would be asked for the path's endpoints on the faces of `i` — an
  An equation that holds by a `REWRITE` rule is refused. An unsolved metavariable is a postulate, so a hole.
  An inline pattern λ applied to constructor-headed arguments on which one of its
  an outer `≡` — prints the same way, a dependent one as `PathP`.
  and does not depend on the dimension — a variable of known type or a definition applied at
  and emits AnTT text: `syntax.rs` decodes the records, `copies.rs` turns what module
  and has a field `λ₀`, whichever of the block and the helper is made second steps aside: the
  and in a file of their own where Agda has a folder and no module (`Cubical.antt`). Such a file goes with its last child.
  and otherwise, for an unindexed type, its parameters printed as `_` for AnTT to solve; a
  and so are the parameters after it, so that the type takes its arguments in Agda's order
  and through a later field over an earlier one such as `Fin zero = Σ ℕ (λ m → m <ᵗ zero)`,
  AnTT brings in a signature's hidden binders by itself, so printed `λ h k x y. …` the names `h` and `k` would bind the arguments after them (an `ExpectedFunctionType` further on). The pass binds the λs on the left, down to the last one that the signature does not write explicit: `rule p q {h = h} {k = k} = λ x y. …` (`HiddenLambda` in `fixtures/slips`); `emit-summary.txt` names the functions.
  AnTT checks an `elim` against a type and never infers it, so the whole `elim` stands under a `let` that states its type: `depth x acc = let r : ℕ → ℕ = elim x as (λ t. ℕ → ℕ) [ leaf ↦ λ acc. acc | node (f → fᴰ) ↦ λ acc. fᴰ zero (suc acc) ] in r acc` (`LaterArg` in `fixtures/slips`).
  AnTT checks the rewritten calls against its own copy of that name: where the copy is a hole, or an override that computes otherwise, a caller's projection is a type error ("ExpectedRecord").
  AnTT has no recursion through a helper: a function's recursive calls stand in its own clauses, and inside a `where` block the function is not in scope.
  AnTT is left to infer them.
  AnTT refuses such a call when it is left as written (NotStructural).
  Any other function with such a clause keeps its argument list, since other files may call it, and a COPY of it is taken apart instead: the copy (`g-split`, a declaration before `g`) gets the function's clauses and the record's fields as separate arguments, and the function is left one clause that calls the copy with the projections: `pick m x2 x3 = pick-split m x2.fst x2.snd x3` beside `pick-split m _ refl k = plus m k`.
  anything else of that spelling. The alias is the module's path under the library's name
  apart — is the name `self-f`. Any other projection of `g` that one of its own clauses defines
  application of the library's `Cubical.Foundations.Equiv.Base.idEquiv` (as it stands, or as
  applications copied back into the originals, `names.rs` assigns AnTT modules and
  applied to arguments that are not plain names binds those by an untyped `let` first when they
  are all variables stay as they are; a function RECURSIVE through such a pattern is not yet
  are applications of variables or definitions (AnTT does not infer a λ in head position;
  are padded to the longest and none is cut (`T-not true () ; T-not false _ ()` over a result
  are still imported by name — a constructor is qualified only for its own clash), and so is an
  argument is printed inside the declaration (`fixtures/cubical-slips`, `VariedLevel`).
  argument label's name are words too (`{y = e}` under a `λ y.` keeps the call where it is: that
  argument of Σ type that Agda matches by constructor patterns INSIDE the pair
  argument, taken up to its first projection, that prints at 60 characters or more, stands at
  arguments `x'`), because a where-bound field cannot refer to itself, to a field not yet bound,
  as a function — is η-expanded over them: `λ lower. record { lower = lower }`), copattern clause
  As designed the rewrite is β-expansion, which changes no value; whether a supplied call is structural is AnTT's to say.
  At an indexed family the ordinary clauses are printed instead, because that one-binder
  Before names are assigned, a pass over the decoded dump makes every use of a copy a use of the original at the arguments the module was applied to, checks that reading against Agda's own types of the copied names, and drops the copies.
  below).
  beyond its declaration: a `-- drops: a b` line omits the generated declarations `a`, `b` of
  binder); the fields of a copattern definition; a call whose head is a field of a variable
  binders Agda η-contracted away being bound afresh around it). Left implicit, AnTT solves `A`, but the solved
  block's word is primed, or the helper takes the next number. When the
  body reaches the double form through such a generic definition can go from admitted to rejected
  both levels: SetTruncation.Properties imports `∥_∥₂`'s `hub`/`spoke` and declares `rec→Gpd`'s
  by `rev`) inline; `unglue`/`prim^unglue` there → `vproj`, `prim^glue` → `vin`. The `r = 1`
  called `r` among them, keeps off such parts the same way (not a hidden argument's label,
  Calls that differ only at a place that the parent matches on are still passed as they stand.
  can never silently land on a different declaration after the roots change. A `data`
  case tree: where the first clause (for copatterns, any clause) has a constructor and another
  cases come from HubSpoke's discharge lemmas applied to the "family of sets" evidence read off
  clause has no body to check) — so such a field takes the elimination at the PATH type under
  clause the same way (`Bgpd`, `isOfHLevel→isOfHLevelDep 3 h`). The shape is read THROUGH the
  clause-defined maps compute on (Pushout.Base's Pushout→). Two things an override's text does
  clauses (`i0`/`i1` patterns at interval positions, conjunction over several); `primComp` →
  clauses are absurd after the projection
  clauses matches syntactically is ι-reduced (Agda's own reduction; AnTT does not infer a λ in
  clauses, as over any indexed type.
  clauses, in a data or record declaration, or under a face stays inline (`emit/fold.rs`, which
  close a cycle with Agda's dependencies or an earlier override's, in which case Agda's order
  codomain is read through to its underlying type), or a data constructor (its type taken from the emitter's "expected
  cofibration is true (`extend i1 λ { _ → u }` → `extend' 1 u`), also when the function applied
  cofibration: a hole.
  column has a constructor there) and one left-hand-side shape before a copattern definition's
  comment states and downstream repairs must live with — the rule: our types may have
  component (`elim p [ ]`). AnTT checks such a field's boundary like any clause's, so under a
  composite at a constant line: no regularity), and inside `_∙_` / `compPath-filler` themselves
  compound, stuck and repeated indices; `where` and `with` helpers; calls short of arguments; records
  constructor and λ arguments keep the applied-λ shape, which AnTT refuses); such a λ of the
  constructor field (`∥ A ∥ n`'s `hub : (S₊ n → ∥ A ∥ n) → ∥ A ∥ n`): the `elim` expression
  constructor of the shape `(x y : D p̄) (p q : x ≡ y) (r s : p ≡ q) → r ≡ s` gets the same two
  constructor with several dimensions applied at an interval expression short of its LAST —
  constructor's (AnTT cannot give a constructor's application a type without its data type's
  constructor's faces there as endpoints, `rev {A = PathP (λ i'. H _ _ _) (η a) (η b)} (λ k. δ a b p k) i`,
  constructors over HubSpoke's 2-sphere `Sp²`, named `hub₃`/`spoke₃` (so that a module can hold
  conversion, and where they meet beneath a shared head its same-head comparison fails and both
  count such a parameter as a parameter. No shape is known in which that costs anything. Tried: closed,
  cubical port's committed modules.
  data constructor so spelled is qualified too, in patterns as in terms); a projection
  data type. (An absurd clause may also be Agda's own: its coverage checker records '()' cases
  declaration and at every use (`data Same : ∀ {n} → Shape n → Shape n → Set` is
  declaration AnTT already admits, to choose among faithful translations the one downstream
  declaration can be overridden whole the same way, keyed by its `data D … where` head line
  declaration declares stay declared, so a module that imports them keeps its other declarations. A
  declaration still uses it); and every other declaration of the module
  declaration with a hole in a type, with or without `--allow-holes`
  declaration, becomes a private definition printed ahead of the declaration (`abbrev f-λ₀
  declarations (clauses, copattern groups as record literals, data types with path constructors
  declared type past that dimension, the path type of the later dimensions with the
  declares `λ₀`, and `g-split'` or `f-pointwise'` likewise; and the where block's word is
  definition in the dumps
  definition may (one clause binding only variables or pairs stays a λ); interval-valued
  definition that the converter writes, its own helpers too, is marked `abbrev` (`abbrev pub f : T`), which unfolds
  definitions that it makes have one (`f-λ₀`, `f-split`, `f-pointwise`, `self-f`).
  dependent filler acts at the whole application's type, `rev_p (λ k. ua e k) (λ k. ua-gluePt e k y) j`,
  depends (no later binder's own type may) — `ua-gluePt e (~ j) y` with
  destructuring `let`, Agda puts the whole call in place of every use, and AnTT then elaborates
  determinedness check will accept it, otherwise it becomes explicit), `emit/term.rs` and
  diagonal-unit was one until Prim's `Unit` became the record with η, which retired
  different judgmental behavior than the Agda types, but must have the same path
  different terms), and has in its text no word that is the name of a binder (a λ's, a Π's or a
  does not yet use AnTT's implicit indices; a `PathP`/`≡`-typed constructor is unfolded to
  downstream proofs from checking is retired for it (Foundations.GroupoidLaws' lUnit, rCancel,
  each case, where AnTT checks the case's boundary), and `f x̄ = λ i y. f-pointwise x̄ y i`;
  earlier field at the left-hand side's own arguments, compared as printed, level arguments
  elaboration steps without, 53 k with); inline pattern lambdas become λs with tuple binders or a one-position `elim` (`λ x̄. elim [ … ]`, AnTT's λ form, where the position is the last; a clause with
  elimination with no cases checks against any type, so AnTT still asks only that `x`'s type be
  emptiness check η-expands records, AnTT's wants the scrutinee itself at a constructor-less
  empty); Agda's unit pattern `tt` is written `_` — Prim's `Unit` is,
  endpoints and against which AnTT does not check the η-short `δ a b p k`; when that path type
  Equal calls share one argument.
  equivalence. What stays out: an override whose STATEMENT is not the generated one. One sub-case: a genuinely different inhabitant of a non-propositional type at Agda's exact
  Every mention of the helper is completed, also one in the type of another function (a lemma's with-function).
  every name in it means at each copy what it means where the `let` stands, and the copies are
  everywhere. It writes no `unfolding` line and no `unfoldable`. A hand-written override is spliced with the marks that it has.
  extension type is — never the data type, at which a composition would not hold those
  extra trailing variable patterns — a HIT's path case binding the dimension its type opens,
  face, when present, must be literally the base type with `idEquiv` (anything else would be a
  field is such an elimination, and a prefix case Agda's coverage left to an absurd clause of
  field's declared type under that type's parameters, so that `merid (inl a) (~ i)` at a clause's
  fixities), and since then its files are the source. So a regeneration writes a tree of its own beside it.
  followed the call there (a projection, further arguments) (`src/emit/share.rs`):
  For a family with several constructors (`y' ∈ (y ∷ ys)` matched by `here` and `there`) it asks two things. Each constructor that a clause matches must have declared indices that meet the actual ones as the same constructors down to such variables. Each constructor that no clause matches must be impossible for AnTT, which takes the index equations in order: its declared indices must come to a clash with the actual ones (another constructor, at the top or under the same constructors) before any equation that the pass does not follow (a variable, a term that computes, a field for the second time; but a variable that may be instantiated and occurs once over all the indices takes the declared term, as in AnTT). AnTT solves some of those; where it cannot, it asks for a clause and never finds a later clash. Beside an absurd pattern every constructor must be so refuted (`()` at `y ∈ []`).
  For an equality it can tell where one side is a variable bound before the record that occurs once and not in the equality's other parameters; on the equality's parameter side that variable must also be one of the function's own arguments, not a variable of the clause it is a helper of, and the other side must not mention it.
  for one right-hand side; the `let`'s name (`r`, `r'`, …) is no word of the right-hand side's
  form serves a recursive function over a type the LIBRARY defines with an infinitary
  Functions that call each other and are no helpers stay holes, or, where only one of them is mentioned from outside, are taken for a function and its helper, which AnTT may refuse: the converter emits no `mutual` function block.
  generated as `hub : (f : Sp → D p̄) → D p̄` and `spoke : (s : Sp) (f : Sp → D p̄) (i : 𝕀) → D p̄
  generated one), and the hand overrides' texts use it throughout; a `PathP` whose family is
  given to the run, whatever module declares it (an import of that spelling is written
  gives it), shared by textually identical λs and kept when used twice, a use inside another
  groupoid-truncated `H`), the definition `squash₃ = hub_spoke→IsGroupoid (D p̄) hub₃ spoke₃`
  groups → a record literal over a `where` block of per-field definitions (below); a
  h-level definitions — `isSet (D p̄)`, `isGroupoid (D p̄)` as the library writes module-local HITs,
  hand override generic in such a loop states its refl instance separately — Pushout.Properties'
  hand-written override can supply what stands for the hole ("The port tree").
  hand-written override's text must be written through the same alias by its author, with that `use` line.
  handled — the helper's clauses would name `f`, declared after it; `antt report` counts the
  head position), one applied at a RECORD pattern (`λ { (q , α) → t } x`) is reduced through
  head that does not unfold so ends the reading) — for the data type's own parameters only and an
  helper as a declaration of its own).
  helpers are inlined (AnTT has no 𝕀-valued functions); Agda's absurd clauses become
  helpers of folded λs are renumbered, the new names are asked for in the same way, and a
  hoisted to the prenex `{ℓ…}` group; an Agda implicit stays implicit only where AnTT's
  identifiers, `emit/sig.rs` turns a type's Π-spine into an AnTT signature (level parameters
  If nothing else in the file needs it, and it is no record's, it is `F.S` and uses `F`. Otherwise it is `F.Defs.S`, what it needs of the file moves to the
  import brings is not seen, and AnTT then refuses the binder loudly). Every other term binder
  imported definition spelled like a name part of an operator that the module declares or
  In a copy a dot pattern inside the record's pattern is allowed: once taken apart the component is the copy's own argument, where the dot is an ordinary blank that the match which determines it fills, and the pass goes on only where it can tell that AnTT will take that match (the reasons below). A with-function or a private helper with such a dot is still left alone, though the same would hold for it.
  In an older dump only two signs show that a clause may leave parameters out: a λ of another visibility than the binder it would bind, and a call with every argument left out.
  in the explicit extension form, records), `emit/mod.rs` modules (dependency order, lines
  in. `prune` reads such lines. AnTT allows one name for a module in a file, so a qualified name inside a
  into a path type takes its dimensions on the right of `=`.
  irrefutable wherever the emitter asks (a one-clause pattern λ over it is a plain λ); a syntactically constant line and `refl … r` reduce to the point before
  is `Type ℓ`; `lzero/lsuc/⊔` are `0`/`+ 1`/`⊔`; a Level-valued DEFINITION (the library's
  is a variable whose type is known; a system standing as an argument is parenthesized; `I` is
  is done: in every clause the function printer writes, those of a where-helper and of a
  it at a neutral prefix too.
  It cannot give back what is in no term of the dump: a function called on ANOTHER module's copy of its record keeps `_`, and AnTT reports "was not determined" where nothing else in the call fixes it.
  It does so only where the λs are, one for one and alike in hiding, the binders that follow the clause's patterns in the type, and where the dump says that Agda takes the function for no projection.
  It is built into the `agda2antt` binary, which writes it into the work directory beside the modules it generates.
  It keeps the names `S-x` in `F` if it is smaller, if its name is reserved or cannot be a file's, or for a reason that
  It makes these checks itself, and refuses what fails them, where Agda's were switched off:
  It runs before the copies pass and again after it.
  it, so a repair may cite a support lemma Agda's own definition did not, unless that order would
  its fields' values, are chosen by `Emitter::invent` and `invent_family` (`src/emit/mod.rs`), which ask one
  its later binders instead and applies it to the dimension,
  its patterns at its right-hand side, and, inside a constructor standing at a known type, each
  itself, so the form is no longer needed; it is kept because dropping it would change the
  KNOWN TO BREAK:
  LABELED, a term of Agda's exact statement that computes differently from Agda's — stuck where
  later declaration shadows the earlier's or the import's from its point on — the names are per
  least twice, holds no placeholder `_` and no hole `?` (two of those spelled alike may be two
  level, not per type), a dependent line — variable or partially applied constructor — reversed
  library states `isGroupoid`) with `isSet (… → x ≡ y)` past the 10 M step limit, 19.5 k
  library's `Path T x y` alike: the support module's `Path` and `◌≡◌` are separate definitions
  like a helper (a level variable keeps its hyphens; AnTT has levels in a namespace of their
  like Agda's `⊤`, a record with no fields and η, so the pattern binds and splits nothing and counts as
  line whose points are themselves lines, so its filler is typed by the constructor's own
  line → `coe x 1`/`coe 0 x`; φ = i1 → the argument itself, whatever the family; anything else
  longer match are dropped, and a copattern definition whose prefix cases then differ becomes
  loses sharing and nothing else). The one that saves most text is bound first, at most eight
  matches the generated one is reported as stale and not applied (and `emit` fails), so a repair
  matching) becomes a private pointwise helper, `f-pointwise : Γ → (y : D) → PathP (λ i. E y)
  means what the applied λ means there — and one with only absurd clauses becomes
  Measured on hand-written AnTT text (`antt report`'s steps for the equation): with `countZ acc (x ∷ xs) = with-68 acc x xs (countZ (suc acc) xs) (countZ acc xs) (isZero x)`, checking that `countZ zero xs` is its value took 1,452, 20,716 and 327,980 steps for lists of 8, 12 and 16; with one function `λ a. countZ a xs` passed, 213, 295 and 377; matched in the clause, 201, 279 and 357.
  mentions (`_r_`: AnTT lets no variable be spelled so; an operator that only a hand override's
  mentions (`PartName.then` beside `if_then_else_`: AnTT reads a bare `then` there as the part; a
  mentions the abstracted dimension the line is dependent and takes `rev_p` over the family, as a
  metavariable and its inlined solution meet in the clause compiler's confirmation as differently
  module if it has three declarations or more in the dumps, or a folder under `overrides/`. Its names are short inside it and `S.x` elsewhere; constructors stay bare.
  motive does not bind the indices, with the call as Agda has it:
  multi-argument lexicographic descent, `transp`/`hcomp` at compound interval expressions beyond
  name also by its longest part of two characters or more (so `◌∙◌` counts only
  name that the declaration's text already uses for something else is skipped too.
  Names carry their internal identity (`primQNameToWord64s`) because distinct definitions print alike (every pattern lambda of a module is `M..extendedlambda0`).
  names the field's induction hypothesis — `hub (f → fᴰ) ↦ …` — and a recursive call `rec₊ …
  never reduces where Agda would not). Then each field is rendered through the ordinary function
  Nor does a copy of a higher inductive type that has none but path constructors, which is emitted as Agda shows it.
  NOT SEEN, because reflection does not show it:
  of a pair or record literal the emitter builds itself is its component.
  Of any other field of a call the field is what is passed, not the whole record.
  of its tubes or its cap, `inS`'s type argument for its element, a clause's result type under
  of the holes above. Otherwise all of Agda's parameters stay parameters ("A level makes no index",
  of the same type — for a proposition immaterial, for a definition with computational content
  off face clauses, the `transp`/`hcomp`/`hfill`/`comp` idioms), `emit/decl.rs`
  on when a later binder is implicit, or has a domain that itself depends on that dimension, or
  one clause of variable or record patterns, such as `_×_` or `_→∙_`; nested pairs split again; tuple patterns whose leaves
  one field (`snd (injectSuc {zero} ())`, the other fields' live clauses binding `(x , p)`
  one of a helper's first arguments, those before the new ones, has the parent in its type;
  one of the module's own names, not a helper made for a declaration emitted so far, not a
  one record (or one ordinary clause, when the source gives that case whole) per case
  one term. The words are cut as AnTT's lexer cuts names, so a field's, a module's and an
  One that calls its parent back is first given the clause's order, the matched values last, and its clauses the parent clause's names for its variables (`src/withs.rs`), so that the clause's variables are among the arguments that the pass above leaves alone.
  One that matches a data constructor inside a declared record's pattern (`… | u , p , refl`) is then given that record's fields as separate arguments, and its calls the projections, so that its clause is an ordinary one (`src/uncurry.rs`).
  one thing under one name: two modules `….Base` would clash, and so would `Inner` and
  one type are different heads to AnTT's
  only it — → `V r T A (toEquiv e)` with `toEquiv` reshaping Agda's equivalence (an `isEquiv`
  only once the prefix is a constructor, where Agda, splitting on the projection first, computes
  or connected and then applied further (`rev_p`'s formal composite type cannot be applied:
  or past its last binder (unless `T` would print a placeholder or a hole; a partial or subtype
  or to the whole definition without it being recursion (`Emitter::reduce_own_redexes`, which
  original name as a term carries none), and the `elim`'s cases from `gpd_hub`/`gpd_spoke` with the "family of groupoids" evidence read off the
  original name becomes a definition (`squash₂ = hub_spoke→IsSet (D p̄) hub spoke`), and a function
  outright is that clause's right-hand side, as Agda reduces it inside the types it infers
  override by hand). A repair proves the generated STATEMENT; where Agda's term cannot be
  overrides land, each opening with a line "LABEL: different equivalence, same statement" that
  own).
  parameters; nor a name that the dumps do not know, printed between `‹ ›`), with an explicit
  part has the mark at its end, `Shelf⋅`): it is unique, and it does not depend on what else the file brings
  past the dimension are redirected to the helper.
  path abstraction (`snd isContr⊥→A f i ()`, the dimension a clause pattern beside the `()`)
  path — `self-f : T` with T the record's field type at this instance, then the field's own clauses with the common prefix and the projection left
  pattern's components as variables and splits only whole arguments (Σ's η makes the two the
  patterns, the others variables; the path type is the field's type opened at them; an
  Prelude's double composite and its filler at a syntactically constant FIRST line —
  Printed as stored, the λ would bind whichever of them the signature writes explicit.
  private module `F.Defs`, and `F` passes both on: of a module and its child only one can use the other.
  projection. `emit/cover.rs` rewrites the one into the other as the leaves of Agda's own
  projections; a projection applied to a constructor term is its field (`fst (a , b)` is `a` —
  propositional equality (PropositionalTruncation's elim→Gpd group; Data.Unit's
  qualified `M.x` make no edge.
  question (`Emitter::taken`). They take the first candidate that nothing else is spelled like: not
  rCancel', assoc, cong-∙); Agda's term respelled (fillers, typed lets, η, a
  reaching a filler, and a constant line at a plain dimension is its point (no `(λ i'. x) i`);
  read off the declaration's literal `PathP`/`≡` nesting exactly as the data declaration's
  realizes `Glue A i0 [] = A` on the nose, which Agda has only up to `unglue`. Every other
  record whose contraction runs center-to-point) into the kernel's `Equiv` Σ (point-to-center,
  record-constructor pattern binds one variable read through
  record; a helper that the converter makes up (`f-split`, `f-λ₀`, `f-pointwise`) is not. Every module but `Defs` (below) is
  records Agda would not take the step, but AnTT's records all have η, so the reduct still
  refuses where it was tried (`CannotInfer`, `ExpectedType`).
  rewritten truncation bind; level parameters are named apart). AnTT's `let` is
  right-hand side and the `inl a` inside it both have their types —
  right-hand side; a call that mentions what a λ, Π or Σ of the right-hand side binds, as in
  rule meets the boundary (decl.rs `absurd_field_at_path`: one dimension among the field's
  same function; the Σ type is read off the signature, through definitions that unfold to it by
  says how occurrences are matched); two imports spelled alike are referred to qualified (a qualified data type's constructors
  says which component differs from Agda's and why Agda's own term does not type here (the computes-differently overrides keep their prose labels). The different-argument proof overrides already in the tree (their Agda terms
  Seeing the change of parameter needs the type of the contracted subterm, which the converter does not compute, so it can neither translate such a term faithfully in general nor recognize it to leave a hole: it stays a refusal of AnTT's, seen so far for `Lift` and its level only.
  self-call is left as written, for AnTT to refuse). AnTT's clause form resolves such a call
  separate arguments — `abbrev f-split : Γ → (a : A) → (b : B a) → Δ[(a , b)] → R[(a , b)]`, not `pub`,
  several-clause (eliminator) kind whose type the emitter knows, inside a function
  Shapes that need the cubical library are pinned by `fixtures/cubical-slips` and `fixtures/surface/libraries/agda2antt-cubical-slips`; its README says how the test emits it on a machine that has neither Agda nor the cubical library.
  sides are normalized in full — `rec→Gpd`'s `Q→≡` compared `isSet (… → Path H x y)` (how the
  So `fin zero (() , k)` at `Fin n` is asked at `Fin zero`, where both constructors clash; `gapA (suc m) false (k , ())` at `R1 a b` with `q1 : R1 (dbl n) true` is asked at `R1 (suc m) false`, where `dbl n` against `suc m` is not followed, and stays a hole (taken apart, AnTT refuses it for a missing case); `tf true (n , tt) k` at `T b` is asked at `T true`, a data type; and two clauses that a LATER argument tells apart are not in play together (`laterA`).
  So a helper's subscript or prime can depend on which roots are converted together.
  so an ordinary function should compute as it does in Agda; a copattern one computes a field
  So is a lifted where-helper with such a clause (`entry ._ ._ (x , y , refl , refl) = …`) that nothing outside its own clause's where block uses: its type begins with the clause's variables, every clause of it binds them by plain variables, and every mention of it in the dumps at hand is a call on those variables from that clause, from itself or from another helper of that clause (a helper in a NAMED where module, which other files can name, a helper of a clause that binds no variable, where only the name would be left to go by, and any other function keep their argument lists, as the next sentence says).
  So where a helper's calls differ at an argument place, the passed call is made GENERAL there and the helper supplies the argument, if AnTT can take the place for general: no clause of the parent matches on it, and no later argument's type mentions it.
  space (propositionally). So, in order of preference: Agda's own term
  spelled spines and send conversion into full normalization (S1.Base's `intLoop-hom`: 5.8 M
  spelled whole), a token followed by `=` never (labels, definition sites) — is emitted before
  split an argument (`suspFunComp f g i north = …`, Agda's pointwise funExt by pattern
  split order follows Agda's coverage checker (the first clause's leftmost constructor column),
  Split-splitting / Split-twisted∙), which is not "the same up to a path". Such
  stands, the emitter says so, and the citation fails in scope. Constructor and field names and
  statement (another equivalence, another splitting — Homotopy.Loopspace's presplit /
  steps spelled alike. An override's signature line follows the same spelling (it must repeat the
  still rejected here, each for a recorded reason) stand until those terms check. An override may also replace a
  structural helper carrying some of Agda's own case-tree rows — Data.Int.Properties' min/max);
  Such a clause becomes a hole that says to dump the file again; a clause that leaves parameters out and shows neither sign is printed as stored, which can be accepted with the wrong value (`HiddenRecord` in `fixtures/copies`).
  Such a with-function has that variable, and every variable of the clause whose type mentions it, after the others and before the matched values (`src/withs.rs`, `stays_own`).
  such definition's signature counting, because AnTT would otherwise elaborate and kernel-check
  supplies that part and must match the rest); an override whose signature line no longer
  syntactically constant — how Agda stores an elaborated `≡`, e.g. the hidden type argument of
  taken apart.
  termination (`TERMINATING`), coverage (`NON_COVERING`), positivity (`NO_POSITIVITY_CHECK`),
  text, bound there or used, and no name part of an operator that the module declares or
  that Agda's projections of the definition itself inside later fields resolve: `R.f (g x̄)` — an
  That covers what is passed; the arguments filled in where a helper is mentioned, and a match written in the clause, are covered by the fixtures' equations alone (`fixtures/passed` is written so that exchanging two variables of one type changes a value; its README has the controls).
  that depends on one. (In a definition's BODY it is an ordinary hole: under `--allow-holes`,
  That is done only where every clause has the record's pattern at that argument, so that the copy is the whole function and the new clause matches nothing, and not where the function calls itself, directly or through a function it mentions (AnTT cannot define it and its copy through each other); otherwise the clause stays a hole with the reason.
  That is done only where the argument's type is a data type without indices (itself or under a one-clause name) whose constructors all build it, every clause has one of its constructors there (a clause with a variable there is not spread over the constructors, so such a function is left as it is), every constructor has a clause, all clauses bind the same number of arguments, no more than the type has binders, the type has no pattern-matching λ after the argument, and not where the function calls itself, directly or through a function it mentions. All or nothing over the function and its new functions: a refusal for one of them restores everything and the line in `emit-summary.txt` names the new function it came from.
  that is merely called `idEquiv` does not pass, and the type must print like the base;
  That is with the list written out in constructors. Where the data comes through top-level names, whose unfolding AnTT puts off (`cz zero (zs n4)` with `n4 = suc n3`, …), a function of the first form took 310, 466 and 569, and 1,522, 20,798 and 328,074 with the same numerals written out.
  that shape is where to look);
  that unfolds to a reversed line or to an `hcomp` with definitions in its tubes is still outside
  the Agda clause (`Bset` or the `h` of `isOfHLevel→isOfHLevelDep 2 h`). One h-level up, a
  the application continues past the signature, literals above 64, genuine mutual recursion over one data type (an override writes the `mutual` block, or a tuple by hand where one function's type mentions another),
  the argument's projections (`t[q := x.0, α := x.1]`), which is Agda's own record-pattern
  the call has one of the helper's own variables, as it stands, at a place that the parent matches on (a with-clause that matches on the recursive field and calls the parent on a part of it: at the place that the recursion goes down on, AnTT refuses a λ's variable). A place that the parent matches on only by absurd patterns does not count: such a pattern is printed as a variable, and AnTT takes the call (`fixtures/passed`, `AbsurdPlace`) unless the recursion goes down on that very place, so that the helper makes the match: there the call is written out and AnTT refuses it (`NotStructural`), as it does where the parent has only variables at the place. Under `--allow-holes`, what depends on such a function was checked against the hole's signature and then is not. `r1 false () ; r1 true v = go v where go (vs v') = … r1 true v'` has the shape; we know of no library that does. At other matched places AnTT may take one too (`docs/elaborator/matches/` §11); the converter still declines there, since it does not know which place the recursion goes down on;
  the call once for each copy. What is bound: an application whose head is a name and no
  the call stands inside a pattern-matching λ, or passes more arguments than the parent's type shows once one-clause names in it are unfolded;
  The call's text stays as Agda has it.
  the Cartesian idiom table (φ = i0 → `coe 0 1`; `T[i ∨ j]`, φ = i → `coe i 1`; `T[i ∧ j]`,
  The checked-in `port/cubical` is marked otherwise: it was rewritten as a library is (`unfolding` lines, `unfoldable` marks and
  the clauses with bodies print; where a function has ONLY absurd clauses, the shorter ones
  The commonest reasons are that a call hands the function over without the record, that another match determines a component of the record (a dot pattern inside its pattern), and that agda2antt cannot tell that AnTT will accept the match made there (by solving the matched constructor's index equations).
  The converter decides for each signature by itself which hidden arguments it must write explicit (`src/emit/sig.rs`: one that neither a later explicit argument's type nor the result type determines, or one that shares its name with another argument of that signature, as a hidden `okS` of the applied module beside the applying module's own `okS`), and AnTT refuses the clause when the FIRST argument it leaves out is hidden in one signature and explicit in the other (a `TypeMismatch` at the copy).
  The converter prints what it is given (`down b = b`), and AnTT, whose `Lift` carries its level, refuses it with a `TypeMismatch` between `Lift {0, l} Bool` and `Lift {0, l ⊔ l'} Bool`.
  the converter writes, its one binder `r` for a record pattern and a variable Agda itself
  The cure is in the Agda source, at the place where the parameter changes: a record of its own declared `no-eta-equality`, which Agda does not contract (the converter then prints `record { lower' = b.lower' }`, and AnTT admits it), or anything else that keeps the constructor's argument from being the projection itself, such as a private identity function (`lift (lift (idf (lower b)))`; not tested by us); moving the re-lift into a function of its own does not help, since that function's clause is contracted too.
  the declaration at hand. So the helper is `h-λ₁` where a submodule `h` of another module
  the double form is δ-unfolded instead, so their generated bodies are Agda's normal forms at refl
  The dump macro elaborates each function's bare name and reads the place off the result, and the function's entry in the dump ends in `(principal K)` (`agda/Agda2Antt.agda`, `rprincipal`).
  The emitter writes clauses out only at an argument whose type is a data type without indices (or a record, whose one constructor it puts in) and where no clause in play has a dot or a literal (`emit/cover.rs` has the exact rule: it looks through one-clause names where the walk looks through any name that computes, so at an argument whose type is plain only after such a computation the walk may count on a writing-out that does not happen, and AnTT then refuses the clauses as no exact split; no probe shows it), and it is all or nothing: where it cannot, every clause reaches AnTT as it is, and the walk goes on in AnTT's own order (the leftmost argument where EVERY clause in play has a constructor). Where the first clause in play then has constructors left and no argument can be split, AnTT would refuse the clauses as no exact split, and the function is left alone (`mixed true (n , tt)` beside `mixed b (n , x)` at `T b`, and `around`, in `fixtures/uncurry-left-alone`). More than 64 cases, or an argument whose constructors cannot be listed, is a refusal too.
  the fillers `rev`/`meet`/`join` get their type argument `{A = T}` when the line's type is known
  The fixture development `fixtures/copies` (its README says how its dumps are made) must emit exactly the library fixture `fixtures/surface/libraries/agda2antt-copies` at AnTT's top level, which AnTT's fixture gate requires to be admitted in full.
  The function's case distinction now STARTS at that argument, which need not be where Agda's starts (Agda splits on the arguments from left to right as the clauses' patterns ask): its values on closed arguments are the same, but a lemma that Agda proves by `refl` about it at an argument that is a variable may need a case split on that variable in AnTT, and AnTT then refuses the lemma with an error of its own (the other way round, AnTT may compute where Agda is stuck).
  the grammar); clauses on path constructors are ordinary clauses.
  the helper's universe level is read off E's syntax (decl.rs level_of), and f's own calls
  The helpers are told by their names (`M._.g`, `with-N`; `src/lifted.rs`) and by who mentions them: a where-helper is private to its clause, so a function of such a name that anything outside the group mentions is a public definition of an anonymous module, and is left alone.
  the idiom table.
  the library's root, `src/Lib.antt`. `emit`, `port` and each round of `prune` write those lines anew from the files that stand under
  the module (helpers a replacement no longer uses, or what it declares itself in a `mutual` block — each is kept anyway while another generated
  The motive then takes the later arguments too, each case binds them, and the call is the field's hypothesis applied to them.
  The new arguments stand after the arguments that every clause of the helper binds by plain variables and every mention of it supplies; the supplied call has the mention's own arguments in their places.
  The occurrence at the other level is a hole (above).
  the output folder, the hand-written ones too: after the last `use` line of a module that has children,
  The passes that foresee how AnTT will make a match (`src/emit/unlift.rs`, `src/uncurry.rs`) still
  the port's Unit-η overrides — isPropUnit, ΠUnitIso, fiberUnitIso, A0□≅Unit and the rest — for
  the proof (`λ { _ → u }`) is a system on the cofibration's faces, or the bare `u` when the
  The record may stand in the type under a one-clause name for it (`A × B = Σ A (λ _ → B)`), which is read through.
  The same holds for a record copied for its CONSTRUCTOR (`open M a using (mkR)`): the copy lists the fields under the original's own names, and is resolved from the copied constructor; a record copy that lists the original's constructor is left as Agda shows it.
  The same pass has a second case, which is about no copy: a definition WITHOUT a type signature, given as a λ with hidden binders (`rule = λ {h} {k} (x : Box h) (y : Box k) → …`), which Agda stores as written, the λ on the right of a clause that binds only the enclosing module's parameters.
  The same pass writes out a function that is a chain of field projections short of the last field's own hidden binder (`Str-pick {A = A} r {n = n} x = r.ops.pick n x`, `ProjChain` in `fixtures/slips`): a record's declaration writes every binder of a field's type explicit, so the first left-out binder differs where the function's signature keeps it hidden, and there AnTT introduces it itself and then finds the field still asking for it.
  the schema has) and four or more pairs (2-groupoids) are left as written. The same one-`elim`
  the second component of a literal pair), so that a definition with another qualified name
  the shape of its pattern λ, and RP0≃Unit, only for the absurd cases AnTT's `elim` wants
  The slips module `RecordReflWhere` has the helpers it takes apart, and `PairArg` ordinary functions that keep their argument lists through a copy.
  The slips module `WithNormalized` has, from source, a with-function in whose type Agda wrote a clause variable's type unfolded; `WithDetermines` has four recursive functions (`reach`, `span`, `weigh`, `tilt`) whose with-clauses determine or match on a variable of the parent's clause, each closed by equations at Agda's values; `WithOwnField` has three whose with-function has a recursive field of the clause as its own argument, its calls on it made in the clause; `WithNested` has six functions with a `with` nested in a with-clause (two and three levels, a variable bound by the outer with-clause, the function called back by the inner function only or by the innermost of three only, the inner matched value the recursive call).
  the source never writes, e.g. `snd (injectSuc {zero} ())`.) Absurd clauses are padded with
  The variables in it that the helper binds itself are abstracted, each with the type that the helper's clause declares for it; the helper gets one more argument, `rec` (`rec1`, `rec2`, … where there are several), with the call's type written out, and says `rec v̄` where the call stood.
  the whole lowered eliminator at every copy (`elimFin`: 2.3 M elaboration steps with its
  The with-function is gone, and the calls stand in the clause itself, each in its case.
  There an argument place that the type of the copy, or of another argument passed on, fixes (an index of the field's type) is read off that DECLARED type, not off what the with-clause writes there, which the match has refined: where `refl : e ≡ a` has made `e` and `a` one, Agda writes either.
  there) gives that field the elimination of what the live left-hand side binds at the empty
  They are emitted so: top-level definitions before the function they belong to (their PARENT), under their own local names, joined by hyphens through any named where-module.
  time and nothing else): a clause whose trailing patterns the converter moves to a λ on the
  to Agda's, the label saying what differs on which arguments and the one-line reason for the
  transcribed (a De Morgan cube Cartesian AnTT has no image of) it may be a different construction
  translation for records with η — nearly all of the library's, ⊤ included; for the few no-η
  transparent to conversion, and a recursive call under it is still a structural call. Where it
  truncations of the SAME level meeting in one module (both would declare `hub`/`spoke`, and the
  type `¬ T a` that is a function type print three patterns each: AnTT wants every clause of
  type" — the enclosing `hcomp`'s or `hfill`'s type argument when the constructor line is one
  under this rule: none in the 90 modules, residue diffed by name; a new residue row of
  unfolded and read as a level expression where used, and not emitted. `Setω` and
  unfolded by `unfold_once` with `isProp` and `Path` (one-clause definitions over variables; a
  unindexed type only; `isProp (D p̄)` (the propositional truncation, a recursive path constructor
  universes (`NO_UNIVERSE_CHECK`, `--type-in-type`, `--cumulativity`), a match that needs K.
  unprinted — so a field may split on constructors (`Iso.inv e (inl x) = …`), be absurd
  unqualified and would be read as the invented name), and not a name invented so far for
  variable's line does; and a DEFINITION applied at an interval expression on which its result type
  variables (`cong η p j`) δ-unfolded to the closed boundary grammar's term (`η (p j)`; a face
  variables, or cut (trailing variable and dot patterns only), to the number of arguments that
  well-typed here, but a generic `∙∙`-lemma instantiated at refl INSIDE AnTT is not folded, so a
  well-typed V meaning something else, so it is a hole): the face's Agda term must be an
  What AnTT still refuses of such a type:
  What else Agda knows of a declaration and no dump shows, AnTT decides for itself.
  Where `S`, or one of a module's own names, is hidden by something nearer, the whole path is written, `package.L.F.S.x`.
  Where one of those is a recursive FIELD of the clause's constructor, because a with-clause matches on, or its match determines, a variable that the field's type mentions, its call of the parent on that copy is moved by an older pass, which makes whole argument places general (`src/lift.rs`, run between the two): `with-96 … (rec1 : ℕ → ℕ) … (yes n refl) = plus n (rec1 (suc k))` beside `size … (via {e = e} H1 H2) k = with-96 … (λ x. size … H1 x) …`.
  Where the component's type is a name that computes (a one-clause name, or a function by clauses at arguments written as constructors) it looks through it, at each clause's own patterns (below): `()` at `T b` in the clause that has `false` at `b` is `()` at `T false`, which computes to an empty type (the absurd clause is printed `… = elim x [ ]` and AnTT checks it at the clause's leaf, where all of the clause's patterns have been distinguished), and `tt` at `T b` in the clause that has `true` there is `tt` at `⊤`.
  Where the record argument stands is Agda's own answer, not worked out from names or types, which cannot tell two parameters of one record type apart (`Neighbor` in `fixtures/copies`).
  Where the record's pattern stands directly UNDER a data constructor's pattern that is the function's own argument (`both m (inl (n , refl))`), the function keeps its argument list and is left one clause for each constructor of that data type, `both m (inl w1) = both-inl m w1.fst w1.snd`, and each constructor gets a new function with the function's clauses for it and the constructor's arguments in place of the argument (`both-inl m _ refl = m`); those that then have a record's pattern as an argument of their own are taken apart as a copy is, and one that has the pattern under a constructor's pattern again (a sum in a sum) is treated the same way in its turn.
  Where the two signatures write ANY left-out argument differently, a last pass over the dump (`src/eta.rs`) writes the clause out, each left-out argument bound and passed to the original as the ORIGINAL takes it: `Sem-twice N okS M okS' M' x = Defs.Sem-twice N {okS = okS'} M' x` (`FunCopy` in `fixtures/copies`); `emit-summary.txt` names the functions.
  Where the walk comes to the component, it reads the component's type with the case's forms in place of the earlier arguments (a variable of such a form may be instantiated once, like a variable of the type; a dot inside it, which AnTT sees as a blank, too, unless the clause matches at another indexed or computed type, which may have solved it; a record's own pattern there refines nothing), unfolds it, and asks what is said above about the patterns of the clauses in play. Once the walk has split an argument of an indexed or computed type, what that type's indices mention may have been solved by that match: the forms at those arguments are read as fixed from then on, and a variable of the type there may not be instantiated (for such an argument after the component, every earlier argument counts). A clause that comes first in a case with an absurd pattern at the component is asked there alone; if the function, taken apart, has no constructor's pattern at all, AnTT gets one clause with an `elim` expression, in which the function's own variables cannot be instantiated, and none is.
  Where the with-clauses only match the one value, by constructors over variables, at a type that does not mention it, and the with-function is called once, from the parent's clause or from a case of such a match, the call becomes the match: `countZ acc (x ∷ xs) = (let e = isZero x in (elim e [ true ↦ countZ (suc acc) xs | false ↦ countZ acc xs ]))`.
  wherever AnTT admits it — an earlier different-argument override that keeps Agda's own
  which cannot be renamed, nor the `f`, `s` and `i` that the two generated constructors of a
  whose clauses matched it is emitted as one `elim` with infinitary hypotheses whose hub/spoke
  whose name the override spells — a whole token outside lines beginning with `--` and `use` lines, a mixfix
  whose second field's type is ⊥ whatever the first is), `elim e.lower [ ]`: Agda's
  with `⋅` (U+22C5) for each dot, which is not AnTT's dot (a module of one
  with no `r = 1` face the translation
  with one body (and `PathP` a third, the same type at a constant family), so two spellings of
  with the clauses, and `f γ x δ = f-split γ x.0 x.1 δ` — since AnTT binds a tuple
  with-function included. Where it is not (the copies then stay as they are, which costs AnTT
  written `_` (`f_λ₀` for a variable `f-λ₀`), so no such binder can be spelled
  written); for a TYPE-valued definition the label must say why its path space is Agda's up to
  {ℓ} : (p : T) → … → E`, with no `pub`, over the levels and variables it mentions — the shape Agda itself
  η-law of maps out of ⊥ that neither system has as a rule and Agda never needs (an absurd
  Σ's; a pattern such as `(a , p)` binds every name in it) on the way to any of its copies: so
  φ = ~i → `coe 0 i`; `T[i ∧ ~j]`, φ = ~i → `coe i 0`; `T[i ∨ ~j]`, φ = i → `coe 1 i`; constant
  → …`, becomes the record or pair it builds), and one
# agda2antt — an Agda library, translated to AnTT
## Commands
## The name table and the value sampler
## The port tree
## Translation rules (as built)
### agda2antt sample
### emit-names.tsv
(any other expression gets that construction spelled out inline by the translator,
**What is committed, and what is not**: the committed tree holds only what AnTT admits. `regen.sh` generates every module in
*equational theory between different expressions* — `rev (λ _. x) i` is not `x`, `rev` is
- `agda/Agda2Antt.agda` runs **inside Agda** (no GHC, no Haskell backend: the `agda` binary is enough).
- `case-tree`: the clauses written are the leaves of Agda's case tree and not Agda's own first-match list (`cover.rs`): a catch-all clause is specialized to each constructor, and a copattern definition gets one prefix per case, which can change what a projection of it computes to at a neutral argument; sometimes the clauses are only regrouped by constructor and compute as before.
- `copattern-where`: a definition by copatterns written as a record of values named in a `where` block.
- `filler`: a De Morgan interval term (`~ i`, `i ∧ j`, `i ∨ j`) written through the support module's `rev`, meets, joins and squares.
- `folded-λ`: a pattern-matching λ written as a named helper (`f-λ₀`).
- `Glue A {φ} [(r = 0) ↦ (T , e) [, (r = 1) ↦ (A , idEquiv A)]]` — the univalence shape, and
- `glue`: a `Glue`, `unglue` or `glue` written as `V`, `vproj` or `vin`.
- `hole`: emitted with a hole somewhere in it.
- `inline`: written where it is used, so nothing was left out: one of Agda's pattern-matching λs (`….extendedlambdaN`; it may also be folded into a helper), a face function, an interval-valued helper or a Level-valued function (AnTT has no definitions of those kinds).
- `inS`/`outS` are dropped (AnTT inserts them); `Sub A φ u` → `A [ φ ↦ u ]`; `Partial φ A` →
- `override`, `hole`: as the state.
- `override`: a hand-written override stands in its place.
- `pointwise`: a path-valued function defined through a helper with the interval variable moved in front.
- `primHComp u a` → `hcom 0 1 a [ faces ]` with the faces read off the lifted system's face
- `pruned`: written by `prune --work WORK` afterward (the quick start's `prune` has no `--work` and marks nothing), for the names whose declaration block is no longer in the tree (`emit-units.tsv` beside the table names, line for line, the module that declares each name and the block that holds it).
- `record-pattern`: a clause matched on a (nominal) record's constructor, and the pattern is written as one variable whose fields the body projects.
- `short-clause`: the clauses were evened out upward: a trailing constructor pattern, or an absurd clause's absurd pattern, kept the longer clauses from moving their extra arguments to the right-hand side, so a clause with a body kept its trailing variable patterns, or, where it bound fewer arguments than the others, got a fresh variable for each argument it did not bind and its right-hand side is applied to those (`f p̄ = e` written `f p̄ x = e x`).
- `skipped`: anything else for which no declaration was made: an override's `-- drops:` line names it, or it is one of Agda's own generalization records, their constructors and fields.
- `split`: a function of a pair-typed argument defined through a helper that takes the components.
- `src/` (this crate, a member of AnTT's workspace so `./devloop.sh` covers it) drives Agda
- `truncation`: a truncation's data declaration written with a hub and a spoke, or a function that matches on such a type, or on a type with an infinitary constructor, written as one `elim`.
- `uncurried`, `with-reordered`, `calls-passed-in`: a with-function (or, for `uncurried` and `calls-passed-in`, a where-helper) whose record arguments were taken apart, whose arguments were re-ordered, or whose calls of the function it belongs to are passed to it as extra arguments. Its argument list differs from Agda's.
- `whole`: emitted in full.
- `written-out`: a call of the function itself that passed the matched argument but not every argument the function's clauses bind (as far as its declared type's binders go) was given the rest, `λ x. f ā x` for the stored `f ā`. Done only where AnTT may make the function's match by index equations (the converter is not sure that it does not), since there AnTT refuses a recursive call with arguments left off.
- `Σ A (λ x → B)` → `(x : A) × B` (nested binary, never flattened), `_,_` → tuples, `fst/snd` →
- A call that stands SEVERAL TIMES in one clause's right-hand side is printed once, bound by AnTT's
- A data type's PARAMETER that is not the same wherever the type occurs in its constructors' types
- A function into a path between functions whose clauses bind the path's dimension and then
- A variable of line type where a path is expected (or conversely) is η-expanded; a function
- Agda lifts a clause's `where` helpers, and the function it makes for a `with`, to top-level functions over the clause's variables.
- Agda reads clauses first-match; AnTT wants an exact case tree (every clause at a split
- Arguments Agda leaves out of calls (`src/params.rs`).
- Copattern definitions become a record literal over a `where` block, one `self-f` per field, so
- Data types keep their parameters/indices, but a HIDDEN index is written as an explicit one, in the
- Implicits are given by name at every use (`f {ℓ} {A = X} a`); `IsOne` arguments are dropped
- Levels: every `Level`-typed Π binder of a signature, wherever it stands there, becomes a level parameter; `Set ℓ`
- Module applications (`src/copies.rs`, whose module comment is the account of record).
- Named modules (`src/emit/modules.rs`; `fixtures/modules`). A named module `S` at the top of a file `F`, a record's too, is an AnTT
- Not yet: 2-groupoid truncations (`∥_∥₄`: hub and spoke over a 3-sphere), two rewritten
- One more self-call in that one-`elim` form is not left as written: a call through the field that gives an argument AFTER the matched one something other than the clause's own variable (an accumulator).
- Overrides are keyed by the generated local name and must repeat the generated signature line
- Qualified names. A name of another module that is written qualified goes through that module's
- Shapes the emitter once printed wrongly are pinned the same way by the fixture development `fixtures/slips` and the library fixture `fixtures/surface/libraries/agda2antt-slips`; a new slip gets a module there.
- The homogeneous path type has one spelling, `◌≡◌ {ℓ} {A = T} x y`, for Agda's `x ≡ y` and the
- The hyphen is the converter's own separator: it writes one for every other `.` of a name
- The tree of modules (`tree.rs`). AnTT takes a file for a module because its parent's header says `mod B`, up to
- Truncation-style HITs (`emit/trunc.rs`): a constructor of the shape
- What Agda's internal terms no longer say: a record value rebuilt at other parameters.
- WHAT HAS NO PLACE IN ANTT'S TEXT IS A HOLE: it is not left out
- What unfolds. In AnTT a definition is abstract unless it says otherwise; in Agda every definition is transparent. So every
- Who can name what. Every declaration that stands for one of Agda's is `pub`, and so is every field of a
`--agda-flags "FLAGS"` gives the flags those three modules are checked under, for a library that is not the cubical one.
`--erased-cubical` is refused too: when a module under it imports a `--cubical` module, Agda treats every name of that module as erased, and the dump would mark its constructors erased. Use `--cubical`; such a module imports both kinds.
`--header-note "TEXT"` is what each generated module says, under its first line and after the libraries' names, of how to regenerate it (default "Do not edit by hand: regenerate."); `port/cubical/regen.sh` passes the port's own sentence about regeneration, pruning and the residue tables.
`--library` names the .agda-lib file of the library being translated.
`--only MODULE` (repeatable) is read by `emit` and `port` alone and restricts which files' modules are WRITTEN: every dump is still read and merged, a written module still imports the ones that were not, and `emit-summary.txt`, `emit-names.tsv` and `emit-units.tsv` then hold the written modules' lines alone. The other commands refuse it.
`--qualified-labels` (`emit` and `port`) writes every record field's label with its record's module and name before it, parts joined by `-` (`Data-Pair-Pair-fst`): in the record's declaration, in record literals, at projections and copatterns, and in `emit-names.tsv`.
`--safe` is never possible, because `Agda2Antt.agda` uses TERMINATING pragmas.
`--support MODULE` (default `Cubical.Core.Everything`) names the hand-written AnTT module that generated modules import the path types and interval fillers from; a library that uses none of them never imports it.
`agda2antt sample --library L.agda-lib --work WORK --terms TERMS.json --out VALUES.json [--seconds N]` asks Agda for the normal form of each closed term of a list.
`dump --own M…` (also `port --own`) cuts each root's dump at its own file: only definitions declared in that file are rendered and followed (a file is told by the module part of Agda's name id, its second word, which every name declared in it shares, its private, where-bound and with-functions and its pattern-matching λs included, and the names that a module application copies into it); a name of another file is neither rendered nor followed, its definition being left to that file's own dump, so EVERY file of the closure must then be dumped, the built-in modules too, and all the dump files emitted together (`--closure`, below, does that by itself; with or without it the command ends by naming the names that no dump holds). A file can be missing from what is emitted in three ways: (1) `dump --own` over fewer files than the closure has; (2) `port --own` without `--closure`, likewise; (3) a separate `emit` over the dumps that a `--closure` run left when one file failed to dump (the run ends with a failing status and `port` itself then emits nothing, but the other files' dumps stay in the work directory). Where a file is missing, a name it declares comes out as a hole ("not in the dump", "constructor … of an undumped type"): in particular a constructor or field with no entry of its own is known to the emitter only through a type of its own file, not through a module application's copy in another file that lists it, whose number of parameters once gave a wrong value in clean text (`fixtures/ownership`).
`dump` never clears `WORK/dumps`, so `WORK/dumps/*.dump` also takes in the dumps of earlier runs there; the order of the dump files decides the order of declarations inside an emitted module, not what anything means; all dumps of one emission must come from the same sources and the same Agda; two `dump` commands at once on one `--work` overwrite each other's generated modules.
`emit` (write every module in the closure of the roots; always pass all roots in ONE
`emit` and `port` require `--out`, and `residue` and `prune` require `--root`.
`emit` and `port` write `emit-names.tsv` into the work directory, beside `emit-summary.txt`: one line for each Agda name of each emitted module, seven tab-separated columns and no header, in the same order on every run.
`emit` cannot tell under which flags a dump was made.
`emit` run apart from `dump` wants the same `--library` options as the `dump` had.
`emit`, and so `port`, says on stderr in one line how long reading the dumps and each pass before emission took.
`join_ns`/`join_nns`, the same `hcom` stopped at the stage, and `kmeet`/`kjoin` for
`L (i ∧ j)`, `join L i j` for `L (i ∨ j)` (each an `hcom` whose faces are exactly the
`meet_n`/`meet_nn`/`join_n`/`join_nn L i j`, one `hcom` along a fresh direction whose four tubes
`meet`/`join`, which need one layer more because `meet` stopped part-way has `conn L a j`
`port/cubical/` is its own library (`antt-project.json`, one library `cubical`): a second
`port/cubical/overrides/<Dotted.Module>/<name>.antt`, both as the port spells them: the complete replacement text of one
`port/cubical/regen.sh` makes such a copy of the image's library in its work directory (11 MB of sources; checking the 40 roots' closure there adds about a minute to the first run).
`port/cubical/SPELLINGS.tsv` has a row for each name, and each part of a module's name, that the port spells otherwise than
`port` = `dump` (run Agda; `--work`/dumps/M.dump, a few seconds per root module) then
`rev (λ _. L 0) i`, not `L 0`), and `rev_p`/`meet_p`/`join_p` (`meet_np` …) over a line of types for dependent lines (a `com`
`values.py` runs that check over every first-order function of a converted library in one command.
`◌≡◌`, `Σ`) and defines the strict-boundary interval fillers the translator writes where
A clean run says little beyond the functions sampled: on the cubical port they are 31 of about 2,500, and no value check reads a type.
A closure run can be TAKEN UP AGAIN: every dump says in its first line what it was made from, and a file whose dump is already in `WORK/dumps` is read, not dumped again, unless it lacks a name that is asked of it, it was made from some exported names where all are wanted (a root, `--whole-files`), it is cut short (its records must parse and their number match the walk's own count), its own source is newer, an agda2antt older than `(principal K)` made it, or it is a `--seed` root's made from other names; `--again` dumps the roots again all the same. A dump that is made again starts from what the old one says it was made from (also where the old one is not used), so it keeps what it held. So after a file has failed, say for memory, the same command with a larger heap for Agda (`GHCRTS`, or a wrapper given with `--agda`) dumps only what is missing and what only the failed files lead to. Only a file's own source is compared with its dump: nothing compares a dump with the files it imports, the Agda flags, the Agda version or this tool's version: after a change to any of those, empty `WORK/dumps` or give another `--work`.
A coinfective option (`--safe`, `--without-K`, `--level-universe`) must be set by every module that a module setting it imports, so the flags may include one only if all the library's modules set it.
A file reached so is dumped BY NEED: its walk starts from the exported names that are asked of it (the name itself if Agda lists it, as it does a constructor `D.c` and a field `R.f`; else the longest listed name it lies under), not from everything it exports, so the dumps together hold the root's closure by definitions, file by file, and more only where one of the fallbacks below is taken: a root that needs two small lemmas of a file does not render their heavy neighbor. When a later dump asks more of a file it is dumped again from all that its dump was made from and all that is asked. Two fallbacks bring all of a file's exported names: a name is asked that no exported name leads to by its spelling (a pattern-matching λ of the file that another file's term holds: on `Cubical.Homotopy.Hopf` two files of 51 were so, and brought 115 definitions more than the whole dump's 589); or the exported name that fits a name's spelling did not bring it. If the walk from all the exported names then fails (for memory, say), the file is not counted as failed: its dump from the names that fit stands or is made, and what that does not bring is given up and named in the closing line (each later run tries the wide walk once more). `--whole-files` does so for every file (the closure by files: every exported definition of every file reached). The roots given on the command line are dumped from all their exported names; with one root, `--seed NAME` (repeatable) starts its walk from the named exports only.
A file that cannot be dumped does not end the run: the others are dumped and the run ends with the list and a failing status. Each such file's message says how Agda ended (under the interaction protocol Agda exits with status 0 after an error it displays), Agda's own last words, how many records had arrived and the last one's name; the records that had arrived are kept in `WORK/dumps/M.partial` (removed by the next dump of `M` that goes through). Agda was then on what the walk takes next: usually the first name in the last record that is of the same file and has no record in the `.partial`; dumping the file from one exported name at a time (`dump --own --seed NAME M`) finds the heavy one for certain. A name whose file is under no `--library` is said to be in no dump. The run's last line counts the files, the runs of the walk and the definitions of the closure and, from the dump files themselves, names every name that a dump mentions and no dump holds.
A hand-written module that names a generated record's fields must spell them as the generated modules it is checked with do: with the record's module and name if those were emitted with the flag.
A hand-written override begins its `use` paths with that name too.
A library is not expected to use that name space; one that has a module of one of those names is refused with an error that says so.
A library's own `flags:` line is not the right value in general: the cubical library's has `--safe`.
a list `from L.M use …` only if some kept block spells it, a line `use L.M as A` only if one refers to `A.`
A module left out has its dropped declarations in the residue like any other, with their causes.
A name that the module declares itself is also left out of the `use` line.
A name that two data types of a root export (a shared constructor name) is ambiguous to `quote` and is no seed; the run says which. Any other seed that Agda will not take (a generalizable variable; once, a prefix operator `-_` beside an infix `_-_`, which Agda could not parse after `quote M.`) is dropped with Agda's message, at the cost of one more Agda run each, up to 24 for a root. A dropped seed's definition is dumped all the same if another definition of its file mentions it, and is otherwise in no dump of that file.
a negation inside — `L (~ i ∧ j)`, `L (~ i ∧ ~ j)`, `L (~ i ∨ j)`, `L (~ i ∨ ~ j)` —
A root that re-exports other files of its own name space (`Cubical.Data.Nat` re-exporting `Cubical.Data.Nat.Base`) keeps those files' definitions too, since their names print with the root's name in front; they are then also in those files' own dumps, and `emit` keeps one copy.
Agda applies a line to a De Morgan expression: `rev L i` for `L (~ i)`, `meet L i j` for
Agda checks a library module again when its interface file was written without the flag, and writes the new one beside the library's sources, so the library must lie where Agda can write.
Agda checks the flags of a module against those of the modules it imports.
Agda decides which arguments are forced where a data type is checked, so the flag must reach the library's own modules: hence the command line, not a pragma of the generated modules.
Agda runs on a COPY of the library's directory under the work directory, so the library that was given is never written to; the work directory must lie outside it.
Agda's larger named modules become AnTT modules ("Named modules", under the translation rules).
All Agda runs belong on a large machine (loading the cubical interfaces takes gigabytes).
All four are infective, so a library that sets one anywhere in a root's closure cannot be dumped without it.
All the terms' imports go into one module: a term that Agda refuses is an error of that term alone, but where one import cannot be found or checked that module does not load, and every term not yet evaluated (all of them, when it is the first load) is an error saying so.
all three in a tree of its own, then `antt fmt` over it. `--explicit-implicits` demotes every implicit (zero-risk mode).
along the universe-level filler's own filler). What the fillers cannot recover is De Morgan's
An argument's place, Agda's `_`, is written `◌` in a name. The converter writes those names itself (`◌≡◌`, `PathP`, `Path`, `Σ`, `rev`, `meet`, `join` and the rest), bare, with a line `from cubical.Cubical.Core.Everything use …` naming them.
An infective option (`--cubical`, `--guardedness`) must be set by every module that imports one that sets it, so the flags must include each infective option the library's modules use.
An override in `F.S` has a `use` line for what it takes from `F`, and one in `F` has `use L.F.S` if it writes `S.x`.
and writes the `mod` lines anew (`tree.rs`), so every
AnTT itself finds a label through the record's type, so it does not need the flag.
AnTT reads a bare name as something nearer where there is one: a declaration of the same spelling in the module itself, a field of that spelling inside its record's declaration, or a local that could not be renamed (a hidden argument's label).
AnTT's built-in `Unit` and `tt`, which the converter writes for Agda's unit type, become `Prim.Unit` and `Prim.tt` in the same places.
AnTT's first message or the translator's reason) and `<work>/residue/SUMMARY.md` (admitted /
boundaries, is where the library's proofs fail to check after translation (GroupoidLaws most
contract each face's own one-variable rendering to `L 0`, so that all four faces are strict too
declaration (signature and body, plus private helpers), spliced as written (its `use` lines
declaration block AnTT did not admit (each block opens with a `-- @generated <name>` marker
directory, and then `agda2antt prune` drops every
emit/cubical.rs `square`: in two variables with the same one-variable contractions; in three or
Every Agda run is given `--no-forcing` on its command line.
every module under the tree and writes `<work>/residue/<Module>.tsv` (declaration, status,
Everything else under `src/` was generated. `regen.sh` writes a new tree into its work directory and leaves `src/` alone.
expression's faces at the endpoints of its variables), for an expression in two variables with
For example:
Four flags are REFUSED in `--agda-flags`: `--cohesion`, `--flat-split`, `--polarity` and `--guarded`.
full, writes the residue tables (`agda2antt residue`: per module, each declaration AnTT did
generated declaration. The folder and the `use` lines name modules as other files write them, `F.S` and `F`, never `F.Defs`.
generated modules; a hand-written module that uses it makes prune stop with an error),
Given a read-only library the tool stops with Agda's "permission denied" on an interface file or on the library's `_build` directory, and says that a writable copy is wanted.
If an Agda name has a space, a tab or a line break in it, the modules are written and the two tables are not, with an error that names it; none should exist.
inner variables' faces as compositions of constant lines — `L (~ i ∧ j)` at `j = 0` would be
invocation — the output is the closure of what is given). `residue` runs `antt report` on
It is for tools that read the emitted text without types, and so need a label alone to say which record it belongs to (and with the record, the field's position).
It is given again for every other library that a root module, or anything it imports, belongs to, such as one the first depends on: Agda is handed a libraries file that names exactly these, in place of the user's own.
It was built for the cubical Agda library (cubical-0.9), whose translation is `port/cubical/src/`; for that library what is left to translate is the cubical core — De Morgan interval terms, `transp`, `hcomp`, `Glue`, higher inductive types — and the clause/record structure.
Keep a copy of a library for agda2antt if it is also checked with plain `agda`: each kind of run checks the whole library again after the other.
larger face by its own inline `hcom` stopped at the stage — so that adjacent tubes agree on
leaves out of the tree any module with no declaration left (together with every `use` of it in the other
lifted out, the blank line after them dropped) in place of the
line), rewrites each module's `use` lines to what its surviving blocks still mention (a name stays in
Measured: `Cubical.Homotopy.Hopf` by need: 51 files, 68 runs of the walk (17 of them for a file dumped again as more was asked), 1 min 57 s, peak 0.8 GB, every record of the whole dump present; the same command again: nothing to dump, a tenth of a second. A file of 57 lines whose own dump wants more than 12 GB (for one lemma's with-function: what reflection hands back for it; whether Agda's own stored term is as large was not measured): from two of its small lemmas, by need: 11 files, 4 s, 0.1 GB.
module under `port/cubical/src/` is admitted in full and declares something, or holds `mod`, `pub use` and `pub from` lines alone — which is what the
module under `src/` whose first line is not the generated header `-- <Module>: generated by
more with each face's rendering one variable down contracted along the fresh direction — for a
Names keep Agda's spelling, unless the port's `SPELLINGS.tsv` gives another ("The port tree").
Names of the support module (`Cubical.Core.Everything`, hand-written) have no row, and neither have the copies that a module application makes, which the copies pass replaces by their originals before names are given.
not admit with AnTT's reason and the generated signature, plus `SUMMARY.md`) into its work
not an involution, `f (meet L i j)` is not `meet (f ∘ L) i j` — and that, not the
of all). Those declarations are the **residue**, repaired by hand through overrides.
Only VISIBLE arguments are written: two values that differ in a hidden or an instance argument read alike.
port gate (`crates/antt/tests/port_gate.rs`) asserts, the same shape as `lib/`'s library gate.
qualified — an override spliced for a declaration AnTT then drops leaves no lines behind),
rejected / holes / blocked per module) — into the work directory, never the
Roots are dumped one after another, no Agda process serves two of them, and `emit` merges any number of dump files by name (a definition met in several dumps is kept once, the copy from the first file on the command line), so a closure too large for one Agda process can be dumped as several smaller roots and emitted together: the largest single root's closure is then the most that one process holds.
So `x` of a named module is `F.S/x.antt`, or `F/S-x.antt` if the module keeps its dashes; in the other place it is reported as stale.
TERMS.json is a list of objects of which it reads `id`, `agda_imports` (modules to import, nothing opened) and `agda` (the term, every name fully qualified).
The Agda name is not: where-bound names of different parents print alike in Agda (`M._.go`) and get different identifiers (`go`, `go₁`).
The AnTT module and identifier together are the key of every row but a record constructor's, whose identifier is `-`.
The columns: the Agda qualified name as the dump prints it; the AnTT module in which other files find it; the AnTT identifier; the kind; the state; the tags; and for a field how AnTT projects it (`.fun`, or `.Module-Record-fun` with `--qualified-labels`; else `-`).
the converter would: the converter's spelling (behind its module's name as the port spells it, if the row is for that module alone), a tab, the port's. `emit` reads the file that lies beside `overrides/`. Hand repairs go in
The default is `--cubical --guardedness -WnoUnsupportedIndexedMatch`; on a library whose modules do not set `--cubical-compatible` it fails with Agda's CoInfectiveImport error naming that flag, which `--cubical` implies.
The emitter then prints a pattern at the index, which AnTT refuses in some shapes (`docs/elaborator/matches/` §7 lists them), or prints `_` where the variable was bound and then uses the variable, which AnTT reports as not in scope.
The folder above `--out SRC`, which is `--root`'s TREE, must hold the `antt-project.json` that names SRC as its library's `src`: `emit`, `port` and `prune` take the AnTT library's name from it, because every path that they write in a header begins with that name (`from cubical.Cubical.Foundations.Prelude use …`).
The kind is `function`, `data`, `constructor`, `record`, `field`, `postulate`, `primitive`, or `record-constructor`: AnTT's records have no constructor, so that row's identifier is `-`.
The residue is the repair worklist; it is never in the repository.
The run then names the spelling and the fields on stderr and in `emit-summary.txt`.
The state says what became of the declaration that holds the name; a constructor's is its data type's, a field's its record's.
The tags name the rewritings that the declaration went through, joined by commas, or `-` (`Emitter::fired` in `src/emit`; a tag fired in a rendering that was abandoned does not count):
The three depend on the libraries by the names the `.agda-lib` files give, and Agda module names are resolved to source files under their `include:` directories.
The tool generates three Agda modules, `Agda2anttWork.Probe`, `Agda2anttWork.Dump` and `Agda2anttWork.Quote` (its copy of `agda/Agda2Antt.agda`).
The values come from reflection's `normalise`, through the macro `value` of `agda/Agda2Antt.agda` and `Cmd_compute_toplevel IgnoreAbstract` (the interaction command that `dump` uses, under which abstract definitions unfold), one term at a time; none of the converter's passes has a part in them, though the reader of Agda's records is the one that reads the dumps.
their shared edge; composing the one-variable fillers instead, `rev (λ l. meet L l j) i`, would leave the
There the converter writes the support module's name qualified (`Cubical⋅Core⋅Everything.meet`, through the module's alias: see "Qualified names" below).
They look for it first, so `port` tells of a missing file before it runs Agda.
tools/agda2antt …`; `prune` rewrites only files with that header — restates the path
Translates modules of an Agda library, as checked by Agda 2.8.0, into AnTT surface modules, starting from Agda's **elaborated** internal syntax rather than its source text: after Agda's type checker, implicit and instance arguments are resolved, `variable`s generalized, module parameters λ-lifted, `with`-functions and pattern-matching lambdas lifted to named definitions, macros run.
tree cannot import `lib/` today, so `src/Cubical/Core/Everything.antt` — hand-written, like any
TREE is prefix application with parentheses, a constructor by its module and name as Agda's source spells it (`Cubical.Data.Int.Base.negsuc 1`), a natural number as a decimal numeral.
tree. `prune` then keeps only the admitted declarations (below). `port/cubical/regen.sh` runs
Two fields can still get one spelling: the label does not mark where the file's module ends (a record `C` of a file `A/B.agda` and a record `C` of a module `B` in `A.agda` both give `A-B-C`), and a `-` inside an Agda name is written like a module's dot.
Two halves:
Two things serve a check that a converted library COMPUTES what Agda computes, by comparing Agda's value of a closed term with AnTT's value of its translation; neither changes what is emitted.
two-variable face by the module's stage versions of those fillers, `meet_ns`/`meet_nns`/
Under them Agda takes marks on binders that its reflection does not show (`@♭`, `@++`, `@tick`), so no dump would have them, and a translation would leave them out without a word.
VALUES.json is an object keyed by `id`: `{"status": "ok", "value": TREE, "term": the text as given}`, or status `error` (Agda refused the term, or its normal form is not a tree of constructors: the reason says what it holds) or `not evaluated` (no answer within N seconds, 60 unless given, or Agda ended) with the reason under `error`; and `_meta` (Agda's version; the first `--library`'s name, how many source files it has and a hash of them; a hash of the list; the mode; the seconds allowed).
vocabulary under Agda's names (`PathP`, `Path`,
What it is for: a closure too large for one Agda process is dumped file by file. Measured on `Cubical.Homotopy.Hopf`, one of the larger of the cubical port's forty roots: the whole closure, 589 definitions, peaks at 2.1 GB; the root's own 133 definitions at 0.8 GB; 43 of the 51 files of that closure, each dumped with `--own` from all its exported names (what `--whole-files` does) in turn in one command, peak at 0.9 GB and take 2 min 45 s in place of twenty seconds (the other eight, seven of Agda's built-in and primitive files and `Cubical.Core.Primitives`, took a second each in another run); every record of the whole dump is, byte for byte, in the bounded dump of the file it belongs to. On that root, and on a chain of 84 modules (a plain load of its last module: 0.3 GB; its whole-closure walk: over 17 GB), it is the walk that costs the memory, not the loading.
What the passes before emission do otherwise (the copies pass, the arguments `params.rs` writes back) leaves no trace in the table; `emit-summary.txt` has their lines.
where `meet L j a` is wanted, whose own faces are again the one-variable contractions; for a
With `--closure` the command follows the references itself: after each file's dump it reads which names of other files the dumped definitions mention and which of the root's exported names belong to other files (re-exports; a name's file is found as `emit` finds it, so every library must be given with `--library`), and dumps those files in turn, one process after another, until nothing more is asked.
With `--first-order DUMP…` in place of `--terms` the list is made first: every function in the dumps whose type goes from plain data (ℕ, Bool, the library's ℤ) to plain data, all arguments visible, and that Agda's source can name (not one of an anonymous module or a where block, not a with-function, not one whose name holds `-rewrite`, which is how Agda names the functions a rewrite makes), applied to every tuple of small values (ℕ 0 1 2 5; ℤ 0 1 3 -1 -3; both Booleans; at most the first 125 tuples of one function), written as TERMS.json beside VALUES.json with the Agda text and, from the table that `--names WORK/emit-names.tsv` gives, the AnTT text (`antt`, `antt_type`, and in `antt_imports` the modules whose names it writes, each under its path with `⋅` for the dots) and the function's tags (`paths`).
With Agda's forcing analysis on, a clause that matches a constructor whose type's indices determine some of its arguments is stored with those arguments as dot patterns and the match moved onto the index: for `tag : (a : A) → B → Tag a`, the clause `untag (tag a b) = b` is stored as `untag {a} (tag .a b) = b`.
Without `--own` a dump is the whole closure of its root: the root module's exported names and every definition reachable from them, in whatever module it lives.
Without the flag a label is the field's own name (`fst`).
