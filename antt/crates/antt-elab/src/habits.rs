// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What somebody who comes to antt from another proof assistant or programming language is apt to write, and antt's way of saying it.
//! (One spelling, `arith`, is antt's own: its hint is the line that brings it.)
//!
//! A refusal that stands at such a spelling goes on with the hint: a name that is not in scope (`scope/plain_names.rs`, `not_in_scope_at`), a syntax
//! error (`parse.rs`, `written_so_elsewhere`). A hint is a true sentence about antt whatever the author meant, and is only ever added
//! to a refusal, so it moves no verdict. A name in a term that the file binds or declares elsewhere is the file's own, and gets none (but for a `b` with a quoted text right behind it).

/// The spellings, each group with antt's way: a clause with no capital and no full stop, which shows what to write.
/// (`tests/habits.rs` has a text for each but four, which does as the hint says and is admitted.)
pub(crate) const WAYS: &[(&[&str], &str)] = &[
    (&["->"], "a function type is written with `→`, `A → B`"),
    (
        &["=>", "⇒"],
        "a function type is written `A → B`, a function `λ x. e`, and a case of a match `p ↦ e`",
    ),
    (&["fun"], "a function is written `λ x. e`"),
    (&["λx"], "a `λ` stands apart from its binders, `λ x. e`"),
    (
        &["\\"],
        "a backslash begins no form: a function is written `λ x. e`",
    ),
    (
        &["∀", "forall", "Π"],
        "a dependent function type is its binder and an arrow, `(x : A) → B`, and `∀` stands only in a cofibration",
    ),
    (
        &[
            "Set", "Set₀", "Set₁", "Set₂", "Prop", "Sort", "Type*", "Type₀", "Type₁", "Type₂",
        ],
        "a universe is written `Type 0`, `Type 1` or `Type ℓ`, and a proposition is a type",
    ),
    (
        &["Level", "universe", "Universe"],
        "a level is no term: a declaration names its levels in braces after its own name, `f {ℓ} : Type ℓ → Type ℓ`",
    ),
    (
        &["lsuc", "lzero", "ℓ-suc", "ℓ-zero", "ℓ-max"],
        "a level is a numeral, a level's name, `(ℓ + 1)` or `(ℓ ⊔ κ)`",
    ),
    (
        &[
            "by",
            "Proof",
            "Qed",
            "exact",
            "intro",
            "intros",
            "apply",
            "refine",
            "reflexivity",
        ],
        "there is no proof script: a proof is a term, and `rw`, `simp` and `search` are terms too",
    ),
    (
        &["begin", "calc", "≡⟨⟩"],
        "there is no proof script; a chain of equations has no opening word and needs a proof at each step, as a path library's `a ≡⟨ p ⟩ b ≡⟨ refl ⟩ c ∎`",
    ),
    (
        &["sorry", "admit", "Admitted", "undefined"],
        "what is not yet written is a hole, `?`",
    ),
    (
        &["match", "case", "cases", "induction", "destruct"],
        "a match inside a term is written `elim e [ p ↦ a | q ↦ b ]`, and a function matches by its clauses",
    ),
    (
        &["with", "..."],
        "there is no `with`: hand the value to a function of a `where` block and match there, or write `elim e [ p ↦ a | q ↦ b ]`; to change a field of `r`, write `record r { f = v }`",
    ),
    (
        &["rewrite"],
        "`rw e t` rewrites the goal by `e`, and `t` proves what is left",
    ),
    (
        &["arith"],
        "`from Prim.Native.Nat.Arith use arith` brings it; in an antt file only `search` needs it",
    ),
    (
        &[
            "decide",
            "linarith",
            "lia",
            "tauto",
            "congruence",
            "simp_all",
            "aesop",
        ],
        "`omega` proves linear arithmetic on ℕ, and `grind` adds equations, cases and listed lemmas",
    ),
    (
        &["only"],
        "the word goes right after a tactic's name, `cc only (p, q)`, and as a function's argument the call stands in parentheses; `rw`, `rw⁻¹`, `simp`, `grw`, `reify` and `first_of` do not take it: leave it out there",
    ),
    (
        &["[x]"],
        "the brackets of a list, a system or `elim`'s cases need spaces inside, `[ a, b ]`, and a tactic's list stands in parentheses, `rw (a, b) t`",
    ),
    (
        &["←x"],
        "`←` stands apart from what follows it: `rw (← e) t` in a tactic's list, `f (← t)` in a statement of a `do` block",
    ),
    (
        &["Σ", "Σ[", "∃", "∃[", "exists", "Sigma"],
        "a dependent pair type is written `(x : A) × B`",
    ),
    (
        &["∧", "/\\"],
        "`∧` joins cofibrations: the conjunction of two propositions is their pair type, `A × B`",
    ),
    (
        &["&&"],
        "a library's `a && b` joins two `Bool`s: for two propositions, write their pair type, `A × B`",
    ),
    (
        &["∨", "\\/"],
        "`∨` joins cofibrations: a sum of types is a data type, as a library's `A ⊎ B`",
    ),
    (
        &["||"],
        "a library's `a || b` joins two `Bool`s: to say that one of two propositions holds, write a library's `A ∨₁ B`",
    ),
    (
        &["⟨", "⟩"],
        "a tuple is written `(a , b)`, and a value of a declared record `record { f = a }`",
    ),
    (
        &[":="],
        "a definition is written `f x = e`, under its signature `f : A`, and a local one `let x = e in t`",
    ),
    (
        &["::"],
        "a signature has one colon, `f : A`, and a list's constructor is the library's to name, as `x ∷ xs`",
    ),
    (
        &["=="],
        "an equation as a type is a path type, `(i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]`, a library's `a ≡ b`",
    ),
    (
        &["·", "⋅", "•"],
        "a path library's `p ∙ q` joins two paths, and its dot is another character, U+2219; a left-out operand is written `◌`, as in `(◌+ 1)`",
    ),
    (
        &["!=", "≠"],
        "that two things differ is the negation of a path type, `¬ (a ≡ b)` with a library's `◌≡◌`",
    ),
    (
        &["<=", ">=", ">"],
        "a comparison comes from a library: write `a ≤ b` or `a < b`, the smaller side first, so `a > b` is `b < a`",
    ),
    (
        &[
            "def",
            "theorem",
            "lemma",
            "example",
            "Definition",
            "Theorem",
            "Lemma",
            "Example",
            "Fixpoint",
            "Corollary",
            "Proposition",
            "noncomputable",
            "protected",
            "partial",
        ],
        "a definition has no keyword: write its signature, `f : A`, and under it its clauses, `f x = e`",
    ),
    (
        &["inductive", "Inductive", "newtype"],
        "a data type is written `data T : Type 0 where`, with a line `c : A → T` for each constructor",
    ),
    (
        &["structure", "Structure", "Record", "class", "Class"],
        "a record type is written `record R : Type 0 where`, with a line `f : A` for each field",
    ),
    (
        &["Instance"],
        "an instance is a definition whose signature is marked, `instance m : Monoid A`; it fills an argument that is bound as `⦃m : Monoid A⦄ → B`",
    ),
    (
        &["postulate", "Axiom", "Parameter", "Hypothesis", "constant"],
        "what one declaration assumes is taken as an argument, `(h : A) → B`; a name with a type and no definition is written `axiom f : A`, and every check lists it",
    ),
    (
        &[
            "variable",
            "variables",
            "Variable",
            "Variables",
            "Context",
            "section",
            "Section",
        ],
        "what several declarations share is the parameter of a block, `mod _ (x : A) where`",
    ),
    (
        &["private", "abstract", "opaque"],
        "leave the word out and unindent its block: a declaration is private unless it is marked `pub`, and a definition is opaque unless it is marked `abbrev`",
    ),
    (
        &["end", "End"],
        "a block has no closing word: it ends where its indentation ends, as that of `mod _ (x : A) where`",
    ),
    (
        &["namespace"],
        "names are grouped by module: a block, `mod A where` with its declarations indented below it, or a file of its own, `A.antt`, which the line `mod A` of the module above it names",
    ),
    (
        &["import", "Require", "Import"],
        "another module's names are brought by a line of the file's header, `from M use a, b`",
    ),
    (
        &["notation"],
        "an operator is a name with a `◌` for each operand, `◌+◌`, used in its places once a line `infixl 6 ◌+◌` gives its fixity",
    ),
    (
        &["field"],
        "a record's fields stand right under its `where`, a line `f : A` each",
    ),
    (
        &["constructor"],
        "a record has no constructor of its own: its value is written `record { f = a }`",
    ),
    (
        &["/-", "-/", "//", "/*", "*/"],
        "a comment is written `-- …` to the end of the line, or `{- … -}`",
    ),
    (
        &["$", "|>", "<|"],
        "the language has no application operator: write parentheses, `f (g x)`",
    ),
    (
        &["5u32"],
        "a numeral has no suffix: write `5`, and the type expected where it stands gives its meaning",
    ),
    (
        &["-5"],
        "a numeral has no sign: at the `ℤ` of `native.Int` write `neg_of_nat 5`, at that of `std.Int` `neg_ℤ (pos 5)`",
    ),
    (
        &["'a'"],
        "single quotes make no character: write a byte as `b'a'`, with one ASCII character or an escape such as `\\xe9`; any other character as its number, or `\"a\"` where a `Char` is expected",
    ),
    (
        &["b\"a\""],
        "there is no byte string: write its bytes as a list, with the library's `List` `b'a' ∷ b'b' ∷ []`",
    ),
    (
        &["fst", "snd", "proj₁", "proj₂", "π₁", "π₂"],
        "a component of a tuple is written `p.0`, `p.1`, and a field of a record `r.f`",
    ),
    (
        &["<-"],
        "the arrow is written `←`: `a ← e` and `f (← t)` in a `do` block, `rw (← e) t` in a tactic's list",
    ),
    (
        &["←"],
        "`←` marks an entry inside a tactic's parentheses, `rw (← e) t`, and binds in a `do` block, `a ← e`",
    ),
    (
        &["have", "show", "suffices", "obtain", "assert", "pose"],
        "to name a step, write `let h : A = e in t`",
    ),
    (
        &["the"],
        "there is no type ascription: write `let x : A = e in t`",
    ),
    (
        &["()"],
        "the element of `Unit` is `tt`; there is no absurd pattern: name the argument and match on it with no case, `f zero i = elim i [ ]`; a function out of an empty type is `elim [ ]`",
    ),
    (
        &["⊤", "True"],
        "the type with one element is `Unit {0}`, and its element `tt`",
    ),
