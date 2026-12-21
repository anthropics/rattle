// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt's textual core format — the file syntax fixtures and people use to talk to the kernel
//! until an elaborator exists (`docs/kernel/interface.md` gives its shape; this documentation
//! describes the grammar). This crate is *outside* the trusted base: it
//! turns text into kernel terms ([`antt_terms::syntax`]) and submits them through
//! [`antt_terms::Globals::add_definition`], which re-checks everything.
//!
//! # The format
//!
//! Core files are named `*.core.antt`, the kernel fixtures included; plain `.antt` is the surface
//! language's. The extension alone decides which front end `antt check` and the editor
//! (`crate::ide`) use; a fixture's `-- expect:` first line pins its verdict and nothing else.
//!
//! A file is a sequence of declarations in Agda's layout: a declaration starts on a line that
//! begins in column 0 and continues over following indented (or blank) lines. Before the first
//! declaration stand comments and blank lines only. Each definition
//! is a type signature followed by its defining equation:
//!
//! ```text
//! id {α} : (A : Type α) → A → A          -- {α β …}: prenex universe-level parameters
//! id = λ A x. x
//! ```
//! A declaration without level parameters is written without the braces: `id {} : …` is an error.
//!
//! Terms (see `docs/kernel/core.md`, "Raw syntax"; every definition is explicit, there are no
//! implicit arguments and no inference beyond bidirectional checking):
//!
//! ```text
//! Type ℓ                       universes; ℓ ::= n | α | α + n | (ℓ) | (ℓ) + n | ℓ ⊔ ℓ  (one + per atom)
//! (x : A) → B    A → B         Π; also (x y : A) → B (one A for both, as in Agda)
//! λ x y. t                     λ; white space after the dot is required (a space, the line's end, a
//!                              block comment), as after every dot that ends a binder's names
//! f x                          application
//! c {ℓ, ℓ}                     a definition applied to level arguments
//! let x : A = t in u           local definition
//! the A t                      ascription: the only way to give a λ or a record literal a type
//! {x : A; y : B}               record type with named fields (a dependent telescope, possibly
//!                              empty — `{}` is a unit type —, each in scope in the later types by its name)
//! (a : A) × (b : B) × C        the positional record type: fields 0, 1, 2, …, a component
//!   A × B                      written (a : A) when a later one mentions it; flat — one n-field
//!                              telescope, so A × (B × C) is a different, nested, type —;
//!                              binds tighter than →: A × B → C is a function from the pair
//!                              (printed back as (A × B) → C, for the reader's sake) and a
//!                              binder is in scope in the later components only, never past a
//!                              following →. So a product whose LAST component is named may not
//!                              stand before an arrow: (a : A) × (b : B) → C is a Parse error,
//!                              and brackets say which is meant, ((a : A) × (b : B)) → C or
//!                              (a : A) × ((b : B) → C). Looser than ∨ ∧ = and application. This is
//!                              the surface language's Σ notation and the form `antt print`
//!                              writes; {0 : A; 1 : B} spells the same type with braces (a
//!                              numeral inside a field's type is an interval endpoint: a later
//!                              field means a numbered one by its name in quotes, "0")
//! record {x = t; y = u}        record literal; record {0 = t; 1 = u} at a positional type
//! t.x                          projection (no space or line's end on either side of the dot; a
//!                              comment that touches the dot does not part it from t: t {- c -}.x);
//!                              a dot that is neither this nor a binder's is an error. (x).c is always
//!                              this, whatever the name x means: see X.c below
//! ?  ?3                        a hole: a metavariable, which the kernel refuses
//! elim X {ℓ̄, κ} ps P̄ m̄ ē x     a data type's eliminator: the declaration's level arguments then
//!                              the motive's universe κ; parameters, one motive per sort, one
//!                              method per constructor (declaration order), X's index terms ē,
//!                              the scrutinee
//! c t̄    c {ℓ̄} ps t̄ r̄        a point constructor applied to exactly its fields (no parameters), which are the
//!                              arguments of the application that its name heads. Parentheses end that:
//!                              (c t̄) u is c t̄ applied to u, and (c) t gives c no field;
//!                              a constructor with dimensions — a constant with the declaration's
//!                              level arguments — applied to the parameters, its fields, its dimensions
//! X.c t̄  X.c {ℓ̄} ps t̄ r̄      the same, the constructor written by its sort X (no space around
//!                              the dot): always allowed, and required where constructors of
//!                              several declarations in view bear the name c — the bare name is then an
//!                              `AmbiguousName` error (nothing here is resolved by type); the
//!                              printer writes X.c in exactly those places. Only a name that itself stands
//!                              before the dot is read so: (X).c is a projection from the type former X
//! \nat 5    \string "x"       a native literal: a backslash, the extension's name, one space, the literal as the extension prints it. As an
//!                              argument it stands in parentheses. A text can't enable an extension: the caller binds it, as `antt-core` does
//!                              and `antt check` does not (`docs/core-checker.md`)
//! -- …    {- … -}              comments; {- … -} nest, as in the surface language
//! ```
//!
//! The cubical forms (`docs/kernel/cubical.md`). This is the CORE format: every annotation the
//! kernel's terms carry is written, and a λ says what sort of variable it binds; the surface
//! language will have one λ, infer the path annotations, and none of this is its syntax.
//!
//! ```text
//! 𝕀   0   1                    the interval pretype and its endpoints
//! 𝔽   r = s  φ ∧ ψ  φ ∨ ψ  ⊤  ⊥  cofibrations (an equation only where a cofibration can stand,
//!                              never as a `let`'s or a definition's `=`)
//! Υ c                          the proposition symbol that `symbol c` declares: a cofibration. It
//!                              binds as an application does, Υ c ∧ Υ d, g (Υ c), and like Type ℓ it
//!                              ends the application that it begins: Υ c x is a Parse error
//! [ φ ]   *                    the proof pretype of φ and its inhabitant
//! (i : 𝕀) → A   (φ : 𝔽) → A   [φ] → A      lines, cofibration-generic types, partial elements
//! λ x (i j : 𝕀) (φ : 𝔽). t     λ binders: bare = term variable, annotated with a sort otherwise
//! λ [φ]. t                     λ over a proof of φ (the proof is `*` in t)
//! Ext (i j. A) [φ ↦ u | …]          the extension type: n-cubes in A with the given faces; i j bind in A AND the faces
//! PathP (i. A) a₀ a₁   Path A a₀ a₁     its path spelling: Ext (i. A) [i=0 ↦ a₀ | i=1 ↦ a₁]
//! ⟨i j⟩ t                      dimension abstraction (distinct from λ (i : 𝕀) in the core)
//! e @ r s                      extension application; binds looser than application. Every atom after @ is a
//!                              dimension, so what is applied further stands in parentheses: (e @ r s) x
//! Sub A [φ ↦ u]   in_s t   out_s t   the cubical subtype, its introduction, its elimination
//! [ φ₁ ↦ t₁ | φ₂ ↦ t₂ ]   []    a partial element by cases (checked where φ₁ ∨ φ₂ holds)
//! coe r s (i. A) t             coercion along the line i. A from r to s
//! fcoe r s (z. X ps ē) t       formal coercion between the indices of an indexed sort (a value)
//! tcoe r s (z. X ps) ⟨ē⟩ t     total-space coercion along a parameter line (stuck on neutrals);
//!                              several index terms are separated by commas, ⟨e₀, e₁⟩
//! hcom r s A [φ ↦ i. u | …] b   homogeneous composition: tubes i. u on faces φ, cap b
//! ```
//!
//! The universe (`docs/kernel/universe.md`). `Fiber`, `IsContr` and `Equiv` name the kernel's
//! built-in prelude (level-polymorphic: `Equiv {ℓ} A B`), present in every session as the
//! definitions `Prim.Fiber`, `Prim.IsContr`, `Prim.Equiv` of the built-in module `Prim`, which
//! every file sees open as its outermost scope: the bare names reach them unless the file (or an
//! earlier load) declares its own, which then shadows them from that point on; `Prim.Fiber`
//! reaches the builtin regardless (unless `Prim` itself is a local or a declaration — a definition,
//! sort, record or constructor — there, which hides the module as in the surface); the printer
//! writes their kernel names, `Prim.Equiv {ℓ} A B`.
//!
//! ```text
//! V r A B e                    the V type: A at r = 0, B at r = 1, glued along e : Equiv A B
//! vin r A B e u v              its element, carrying the type's data: u : A under r = 0, v : B with e.0 u ≡ v there
//! vproj r A B e t              its projection to B, carrying the type's data (e.0 t at r = 0, t at r = 1)
//! hcom r s (Type ℓ) [φ ↦ i. B | …] A    at a universe hcom is the formal composite TYPE
//! box r s A [φ ↦ (i. B) u | …] a   its element, carrying the type's data: cap a : A, side u : B[s] under φ in the tube i. B
//! cap r s A [φ ↦ i. B | …] t   its projection to the cap type, carrying the type's data
//! ```
//!
//! A proposition symbol (`docs/kernel/sealed.md`) is declared by the word `symbol`, its name and,
//! after the word `≤`, its bound, a cofibration read as any term is (it may run over indented
//! lines). With no `≤` the bound is `⊤`. `≤` is no reserved word: it is expected at that one place,
//! and is a name like any other everywhere else. A sealed constant is one declaration too, a type
//! signature after the word `sealed`, with no defining equation:
//!
//! ```text
//! symbol υf                                -- symbol υk ≤ Υ υf ∧ Υ υg with a bound
//! δf : ℕ → ℕ
//! δf = λ n. suc n
//! sealed f : Sub (ℕ → ℕ) [Υ υf ↦ δf]       -- sealed f {α β} : … with level parameters
//! ```
//!
//! An axiom is one declaration as well, a type signature after the word `axiom`, with no defining
//! equation (`docs/kernel/interface.md`, `add_assumed_definition`; `docs/kernel/theory.md`, Δ5):
//!
//! ```text
//! axiom choice : (n : ℕ) → P n             -- axiom pick {α β} : … with level parameters
//! ```
//!
//! The name is admitted by its type alone. That type may be what a definition's type may be: a type or a pretype in the empty
//! context, and no binder sort (`𝕀`, `𝔽` and `[φ]` are refused, also right of an arrow). Nothing unfolds the name. A reference to it, at its
//! level arguments, is equal to what a variable of that type would be equal to: itself at equal level arguments, with η at its type,
//! and at an extension type or a subtype its faces hold. (What a comparison costs can differ from a variable's.) A `name = …` line
//! after it is refused as any equation with no signature is.
//!
//! A reference to a sealed constant, `f`, has the type `ℕ → ℕ`, not the subtype: it is read as `out_s` of the
//! constant. So `out_s f` is ill typed, and
//! `in_s f` is the element of the subtype.
//!
//! Data declarations (`docs/kernel/signatures.md`; sorts with index telescopes and
//! higher constructors):
//!
//! ```text
//! data List {α} (A : Type α) : Type α where     -- level parameters, uniform parameters, the
//!   nil  : List A                               -- signature's universe; then one constructor
//!   cons : A → List A → List A                  -- per line at a common indentation, each
//!                                               -- ending in the sort at exactly its parameters
//! data Vec (A : Type 0) : (n : ℕ) → Type 0 where  -- an INDEXED family: the index telescope
//!   vnil  : Vec A zero                             -- after the colon, before the universe; a
//!   vcons : (m : ℕ) → A → Vec A m → Vec A (suc m)  -- target is the sort at its parameters
//!                                                  -- then one term per index
//! data S¹ : Type 0 where                        -- a PATH constructor: fields, then ONE
//!   base : S¹                                   -- dimension `(i : 𝕀)`, the target, then both
//!   loop : (i : 𝕀) → S¹ [i = 0 ↦ base | i = 1 ↦ base]   -- faces; it is a CONSTANT applied to the
//!                                               -- declaration's parameters, its fields and its
//!                                               -- dimension: `loop i`, `squash A x y i`, `eq {ℓ} A R a b r i`
//! data Even | Odd : Type 0 where                -- a mutual family: one block, several sorts
//!   ezero : Even                                -- (sharing parameters, universe and — in this
//!   esuc  : Odd → Even                          -- form — the declared type), the target saying
//!   osuc  : Even → Odd                          -- which sort a constructor builds (a choice for
//!                                               -- this core format; the surface language's is not this)
//! data Tree (A : Type 0) : Type 0               -- … or with a declared type PER SORT, so that
//!    | Forest : ℕ → Type 0 where                -- index telescopes may differ (one universe;
//!   node  : A → (n : ℕ) → Forest A n → Tree A   -- level parameters and parameters are written
//!   fnil  : Forest A zero                       -- once, on the first sort)
//!   fcons : (n : ℕ) → Tree A → Forest A n → Forest A (suc n)
//! ```
//! Inside the declaration a sort stands at the declaration's own level parameters: `List A`, or
//! `List {ℓ} A` with `ℓ` equal to `α` as a level (`α ⊔ 0` is); at any other level it is an error.
//! One of its own constructors with dimensions takes the level arguments there as anywhere
//! (`seg {α} A a j` in a later face): left out, it is an error.
//! Each constructor type is resolved as an ordinary term with the sorts in scope, then each
//! argument is classified: *recursive* when its type, after its own binders, is a sort applied
//! to exactly the parameters and then its index terms (those binders are its infinitary domains,
//! `(P s → W S P)`); *external* when no sort occurs in it; anything else — a sort to the left of
//! an arrow, under another type former or inside an index term, or a later argument type or
//! index term mentioning a recursive argument — is refused as `NotStrictlyPositive`, the shapes
//! `docs/kernel/signatures.md`'s language cannot express; a parameter that varies in a target is
//! a `Parse` error saying to declare it an index. A dimension in a target's index term is
//! `NotStrictlyPositive` as well. Two more refusals are `Parse` errors of this layer, where the
//! kernel's own kind would be `InvalidSignature`: the sorts of one block declared in two universes,
//! and a target with fewer index terms than its sort's telescope is long.
//!
//! Record declarations (`docs/kernel/signatures.md`; nominal and non-recursive):
//!
//! ```text
//! record Sigma {α β} (A : Type α) (B : A → Type β) : Type (α ⊔ β) where
//!   fst : A                                     -- level parameters, parameters, the declared
//!   snd : B fst                                 -- universe; then one named field per line, each
//!                                               -- in the scope of the parameters and earlier fields
//! ```
//! The record's own name is not in scope in its fields (a field mentioning it is an unbound
//! name: records are not recursive — use `data`). The declared type is used applied to level
//! arguments and parameters, `Sigma {0, 0} ℕ B`; its literals and projections are the ordinary
//! `record {fst = t; snd = u}` and `p.fst` above.
//!
//! White space is the space and the newline. A text, its comments included, holds those two and
//! characters a reader can count on seeing where they stand; any other is a lexical error that stops the
//! file ([`lexer::is_forbidden`], the surface language's rule too).
//! Identifiers are runs of characters other than white space, the double quote, the backslash and `( ) { } : ; , . = → λ × ⊔ ? | [ ]
//! @ ↦ ∧ ∨ ⊤ ⊥ ⟨ ⟩` (each token has one, Unicode, spelling), so `+_comm` and `is-equiv` are names; `+` alone is the level operator and `*` alone
//! the proof term. A word of ASCII digits alone is a number, written as one writes it: `0`, or digits that do not begin with `0`. One with a leading zero is a
//! `Parse` error where it stands, right after a dot too (`r.07`). So is one of 2³² or more, which is too large to read and is never cut down to a smaller
//! number (docs/listing.md, "A number has one spelling too"). Between double quotes, on one line, stands a name whatever it holds: `"Core.Path.refl"`,
//! `"let"`, `"7"`, and `""`, the empty name. A character that cannot stand for itself there (the double
//! quote, the backslash, the line end, and whatever no text may hold) is written `\u{H}`, its code in
//! lower-case hexadecimal, and no other character is: `"a\u{22}b"` ([`names`]; docs/listing.md, "Names"). Reserved: `let in the Type record 𝕀 𝔽 Υ Ext PathP Path Sub in_s out_s coe fcoe tcoe hcom V vin
//! vproj box cap data where elim sealed symbol axiom`, and — for later stages — `com`.
//!
//! Names resolve innermost-first: local binders and record fields in scope, then earlier
//! top-level definitions, sorts, records and constructors, then — outermost — the kernel's
//! built-in module `Prim` (`Fiber`, `IsContr`, `Equiv`; `Prim.X` names them wherever `Prim` is
