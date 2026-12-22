












            "aesop",
            "apply",
            "by",
            "congruence",
            "Context",
            "Corollary",
            "decide",
            "def",
            "Definition",
            "exact",
            "Example",
            "example",
            "Fixpoint",
            "intro",
            "intros",
            "Lemma",
            "lemma",
            "lia",
            "linarith",
            "noncomputable",
            "partial",
            "Proof",
            "Proposition",
            "protected",
            "Qed",
            "refine",
            "reflexivity",
            "Section",
            "section",
            "Set", "Set₀", "Set₁", "Set₂", "Prop", "Sort", "Type*", "Type₀", "Type₁", "Type₂",
            "simp_all",
            "tauto",
            "Theorem",
            "theorem",
            "Variable",
            "variable",
            "Variables",
            "variables",
            "λx"
            "←x"
            .is_some_and(|rest| !rest.is_empty()) =>
            .is_some_and(|rest| rest.starts_with(char::is_alphabetic)) =>
            .strip_prefix('λ')
            .strip_prefix('←')
        "=",
        "\\/" => spelling,
        "`as` stands only in a record's type: a value or a pattern gives the field by its label, `record { x = e }`",
        "`from Prim.Native.Nat.Arith use arith` brings it; in an antt file only `search` needs it",
        "`instance` marks one definition, on its signature's line: `instance m : T`, and then `m = record { … }`; it opens no block and marks no field",
        "`omega` proves linear arithmetic on ℕ, and `grind` adds equations, cases and listed lemmas",
        "`rw e t` rewrites the goal by `e`, and `t` proves what is left",
        "`‹private a.R.f›` is how antt prints a field that only the module `a` and the modules below it can name, and it cannot be pasted back; to name the field here, mark it `pub` in the record's declaration",
        "`←` marks an entry inside a tactic's parentheses, `rw (← e) t`, and binds in a `do` block, `a ← e`",
        "`←` stands apart from what follows it: `rw (← e) t` in a tactic's list, `f (← t)` in a statement of a `do` block",
        "`∧` joins cofibrations: the conjunction of two propositions is their pair type, `A × B`",
        "`∨` joins cofibrations: a sum of types is a data type, as a library's `A ⊎ B`",
        "a `:` that touches a name is read as a part of that name: write `x : A`",
        "a `let` goes on with `in` and the term that uses it, `let x = a in t`; only a statement of a `do` block has no `in`",
        "a `let` has one binding, `let x : A = a in t`: for two, write `let x = a in let y = b in t`",
        "a backslash begins no form: a function is written `λ x. e`",
        "a block has no closing word: it ends where its indentation ends, as that of `mod _ (x : A) where`",
        "a call has no `()`: `f x` applies `f` to `x`, a name with no argument stands alone, and Rust's `s.len()` is `s.len` or `len s`",
        "a coercion along a line of types is written `coe r s (k. A) a`",
        "a comment is written `-- …` to the end of the line, or `{- … -}`",
        "a comparison comes from a library: write `a ≤ b` or `a < b`, the smaller side first, so `a > b` is `b < a`",
        "a component of a tuple is written `p.0`, `p.1`, and a field of a record `r.f`",
        "a composition is written `hcom r s a [ φ ↦ k. t ]`, over a line of types `com r s (k. A) a [ φ ↦ k. t ]`, and with a variable for `s` it is its own filler",
        "a data type is written `data T : Type 0 where`, with a line `c : A → T` for each constructor",
        "a data type is written `data T : Type 0 where`, with a line `c : A → T` for each constructor",
        "a definition has no keyword: write its signature, `f : A`, and under it its clauses, `f x = e`",
        "a definition is written `f x = e`, under its signature `f : A`, and a local one `let x = e in t`",
        "a definition stands on a line of its own under its signature, `f x = e`, and an equation as a type is a path type, a library's `a ≡ b`",
        "a dependent function type is its binder and an arrow, `(x : A) → B`, and `∀` stands only in a cofibration",
        "a dependent pair type is written `(x : A) × B`",
        "a dotted label stands only in an update, `record r { p.x = e }`: a record's value or pattern nests, `record { p = record { x = e } }`",
        "a field or a signature has one name before its colon: write `x : A` and `y : A` apart (only constructors may share a colon); a signature's binders stand after the colon, `f : (x : A) → B`",
        "a function type is written `A → B`, a function `λ x. e`, and a case of a match `p ↦ e`",
        "a function type that is an argument or an operand stands in parentheses, `f ((x : A) → B)`",
        "a level is a numeral, a level's name, `(ℓ + 1)` or `(ℓ ⊔ κ)`",
        "a level is no term: a declaration names its levels in braces after its own name, `f {ℓ} : Type ℓ → Type ℓ`",
        "a library's `a && b` joins two `Bool`s: for two propositions, write their pair type, `A × B`",
        "a library's `a || b` joins two `Bool`s: to say that one of two propositions holds, write a library's `A ∨₁ B`",
        "a match inside a term is written `elim e [ p ↦ a | q ↦ b ]`, and a function matches by its clauses",
        "a name cannot hold a `,`, and `]` is a reserved word: take other signs, such as `C⟦◌∣◌⟧`",
        "a number that is meant as a name is written in marks, `«0»`",
        "a numeral has no sign: at the `ℤ` of `native.Int` write `neg_of_nat 5`, at that of `std.Int` `neg_ℤ (pos 5)`",
        "a numeral has no suffix: write `5`, and the type expected where it stands gives its meaning",
        "a path library's `p ∙ q` joins two paths, and its dot is another character, U+2219; a left-out operand is written `◌`, as in `(◌+ 1)`",
        "a record has no constructor of its own: its value is written `record { f = a }`",
        "a record type is written `record R : Type 0 where`, with a line `f : A` for each field",
        "a record's fields stand right under its `where`, a line `f : A` each",
        "a record's value is written `record { f = a; g = b }`, and `r` with fields changed `record r { f = a; g = b }`; implicit arguments stand one to a brace, `f {x = a} {y = b}`",
        "a section has a `◌` where an operand is left out, `(a +◌)`, `(◌+ a)`",
        "a signature has one colon, `f : A`, and a list's constructor is the library's to name, as `x ∷ xs`",
        "a signature's binders stand after its colon, `f : (x : A) → B`, and its clauses name them, `f x = e`",
        "a statement `let x = a` of a `do` block holds for the rest of the block, and has no `in`: take that word out",
        "a tuple is written `(a , b)`, and a value of a declared record `record { f = a }`",
        "a universe is written `Type 0`, `Type 1` or `Type ℓ`, and a proposition is a type",
        "an equation as a type is a path type, `(i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]`, a library's `a ≡ b`",
        "an implicit argument goes by its name, also as a pattern, one to a brace, `f {A} {n = suc k} = e`, and level arguments are parted by commas, `{ℓ, κ}`",
        "an instance argument goes by its name: `⦃x : A⦄ → B` binds it, and `f ⦃x = e⦄` gives it",
        "an instance argument stands in `⦃ ⦄`, `⦃x : A⦄ → B`, `f ⦃x = e⦄`",
        "an instance is a definition whose signature is marked, `instance m : Monoid A`; it fills an argument that is bound as `⦃m : Monoid A⦄ → B`",
        "an operator is a name with a `◌` for each operand, `◌+◌`, used in its places once a line `infixl 6 ◌+◌` gives its fixity",
        "another module's names are brought by a line of the file's header, `from M use a, b`",
        "if this is an as-pattern: antt has none; write the pattern alone, `f (suc m) = e`, and name the matched value in the body, `let n = suc m in e`",
        "if this is an or-pattern: antt has none; write a case or a clause for each constructor, or let a last one take the rest, `elim e [ p ↦ a | _ ↦ b ]`",
        "implicit binders stand one to a brace, with no type, `λ {x} {y}. e`, and a function by cases is written `elim [ p ↦ a | q ↦ b ]`",
        "instance binders stand one to a pair of brackets, with no type, `λ ⦃x⦄ ⦃y⦄. e`",
        "leave the word out and unindent its block: a declaration is private unless it is marked `pub`, and a definition is opaque unless it is marked `abbrev`",
        "names are grouped by module: a block, `mod A where` with its declarations indented below it, or a file of its own, `A.antt`, which the line `mod A` of the module above it names",
        "no bar begins a clause or a constructor's line: a clause is written `f p = e`, a constructor's line `c : A → T`",
        "single quotes make no character: write a byte as `b'a'`, with one ASCII character or an escape such as `\\xe9`; any other character as its number, or `\"a\"` where a `Char` is expected",
        "that two things differ is the negation of a path type, `¬ (a ≡ b)` with a library's `◌≡◌`",
        "the arrow is written `←`: `a ← e` and `f (← t)` in a `do` block, `rw (← e) t` in a tactic's list",
        "the brackets of a list, a system or `elim`'s cases need spaces inside, `[ a, b ]`, and a tactic's list stands in parentheses, `rw (a, b) t`",
        "the cap of `hcom` or `com` is a name or stands in parentheses, `hcom 0 1 (f x) [ i = 0 ↦ j. a ]`",
        "the element of `Unit` is `tt`; there is no absurd pattern: name the argument and match on it with no case, `f zero i = elim i [ ]`; a function out of an empty type is `elim [ ]`",
        "the empty type is `⊥`, and `absurd : ⊥ → A` maps out of it",
        "the ends of the interval are written `0` and `1`",
        "the fields of a record's value are parted by `;`, `record { f = a; g = b }`, and so are those of a record type with no name, `record { f : A; g : B }`",
        "the interval has no reversal and no connections: a dimension is `0`, `1` or a variable, and a path is reversed by a library's `sym p`",
        "the language has no application operator: write parentheses, `f (g x)`",
        "the name that a `let` binds takes no arguments there: write `let f : A → B = λ x. e in t`",
        "the prelude writes `IsProp` and `IsSet`",
        "the type of a partial element is written `[ φ ] → A`, and the proof of `φ` is never written",
        "the type with one element is `Unit {0}`, and its element `tt`",
        "the word goes right after a tactic's name, `cc only (p, q)`, and as a function's argument the call stands in parentheses; `rw`, `rw⁻¹`, `simp`, `grw`, `reify` and `first_of` do not take it: leave it out there",
        "there are no copatterns and no dot patterns: a record's value is written whole, `p = record { f = a; g = b }`, and an argument that the types force is `_`",
        "there is no `with`: hand the value to a function of a `where` block and match there, or write `elim e [ p ↦ a | q ↦ b ]`; to change a field of `r`, write `record r { f = v }`",
        "there is no byte string: write its bytes as a list, with the library's `List` `b'a' ∷ b'b' ∷ []`",
        "there is no proof script: a proof is a term, and `rw`, `simp` and `search` are terms too",
        "there is no proof script; a chain of equations has no opening word and needs a proof at each step, as a path library's `a ≡⟨ p ⟩ b ≡⟨ refl ⟩ c ∎`",
        "there is no type ascription: write `let x : A = e in t`",
        "there is no type ascription: write `let x : A = e in t`",
        "to name a step, write `let h : A = e in t`",
        "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize",
        "univalence goes by `V r A B e`, with `vin r a b` and `vproj r v e`",
        "what `elim` takes apart is a name or stands in parentheses, `elim (f x) [ p ↦ a | q ↦ b ]`",
        "what is not yet written is a hole, `?`",
        "what one declaration assumes is taken as an argument, `(h : A) → B`; a name with a type and no definition is written `axiom f : A`, and every check lists it",
        "what several declarations share is the parameter of a block, `mod _ (x : A) where`",
        "write `elim c [ true ↦ a | false ↦ b ]`, `cond c a b` (`std.Bool`) or, on a decision, `ite d a b` (`std.Logic`), because `if` is no keyword",
        "write `refl` for `rfl`, `ap f p` for `cong`, `sym p` for `symm` and `p ∙ q` for `trans` (`std.Path`)",
        "write `λ x. x` or `λ x. f (g x)`, because `std` has no `id` or `∘`",
        &[
        &[
        &[
        &[
        &[
        &["!=", "≠"],
        &["$", "|>", "<|"],
        &["&&"],
        &["'a'"],
        &["()"],
        &["-5"],
        &["/-", "-/", "//", "/*", "*/"],
        &["5u32"],
        &["::"],
        &[":="],
        &["<-"],
        &["<=", ">=", ">"],
        &["=="],
        &["=>", "⇒"],
        &["[x]"],
        &["\\"],
        &["arith"],
        &["b\"a\""],
        &["begin", "calc", "≡⟨⟩"],
        &["constructor"],
        &["end", "End"],
        &["False", "Empty", "Void", "⊥-elim", "exfalso"],
        &["field"],
        &["fst", "snd", "proj₁", "proj₂", "π₁", "π₂"],
        &["Glue", "glue", "unglue"],
        &["have", "show", "suffices", "obtain", "assert", "pose"],
        &["hcomp", "hfill"],
        &["i0", "i1"],
        &["id", "∘"],
        &["if"],
        &["import", "Require", "Import"],
        &["inductive", "Inductive", "newtype"],
        &["Instance"],
        &["isProp", "isSet", "is_prop", "is_set"],
        &["Level", "universe", "Universe"],
        &["lsuc", "lzero", "ℓ-suc", "ℓ-zero", "ℓ-max"],
        &["match", "case", "cases", "induction", "destruct"],
        &["namespace"],
        &["notation"],
        &["only"],
        &["Partial", "PartialP", "IsOne"],
        &["postulate", "Axiom", "Parameter", "Hypothesis", "constant"],
        &["private", "abstract", "opaque"],
        &["rewrite"],
        &["rfl", "cong", "congrArg", "symm", "trans"],
        &["sorry", "admit", "Admitted", "undefined"],
        &["structure", "Structure", "Record", "class", "Class"],
        &["the"],
        &["transp"],
        &["with", "..."],
        &["||"],
        &["~"],
        &["·", "⋅", "•"],
        &["Σ", "Σ[", "∃", "∃[", "exists", "Sigma"],
        &["←"],
        &["←x"],
        &["∀", "forall", "Π"],
        &["∧", "/\\"],
        &["∨", "\\/"],
        &["⊤", "True"],
        &["⟨", "⟩"],
        .find(|(sign, _)| *sign == spelling)
        .find(|(spellings, _)| spellings.contains(&read(spelling)))
        .find(|(spellings, _)| spellings.contains(&spelling))
        .map(|(_, way)| *way)
        .map(|(_, way)| *way)
        .map(|(_, way)| *way)
        // (`b''` and `b'''` are `b` with primes)
        // (a brace ends the name in `b'\u{41}'`)
        ],
        ],
        ],
        ],
        ],
        _ => spelling,
        _ if (spelling.strip_prefix('-')).is_some_and(crate::token::Numeral::is) => "-5",
        _ if after_digits.len() < spelling.len() && integer_types.contains(&after_digits) => "5u32",
        _ if crate::token::Numeral::is(spelling) => spelling,
        _ if quoted.is_some_and(a_character) || spelling == "b'\\u" => "'a'",
        _ if spelling
        _ if spelling
        _ if spelling.starts_with('\\') => "\\",
        _ if spelling.strip_prefix('[').is_some_and(a_list) => "[x]",
        false => it != "'" && it.chars().count() == 1 || it.starts_with('\\'),
        rest.starts_with('←') || (rest.starts_with(char::is_alphabetic) && rest.ends_with(']'))
        Slip::Ascription,
        Slip::AsInARecordsValue,
        Slip::AsPattern,
        Slip::BareNumber,
        Slip::BindersBeforeTheColon,
        Slip::BracesAfterALambda,
        Slip::CallAfterElim,
        Slip::CallAsACap,
        Slip::ColonSetTight,
        Slip::CommaInAName,
        Slip::CommaInARecord,
        Slip::Copattern,
        Slip::DataWithNoType,
        Slip::DottedLabelInALiteral,
        Slip::EmptyParenthesesAfterAName,
        Slip::FunctionTypeInTheMiddle,
        Slip::InEndsAStatement,
        Slip::InstanceBracketsAfterALambda,
        Slip::InstanceOfAnotherForm,
        Slip::LeadingBar,
        Slip::LetOfAFunction,
        Slip::LetOfTwo,
        Slip::LetWithNoIn,
        Slip::OrPattern,
        Slip::PastedMark,
        Slip::Section,
        Slip::SeveralInABrace,
        Slip::SeveralNamesBeforeAColon,
        Slip::TwoBraces,
        Slip::UnnamedInBraces,
        Slip::UnnamedInInstanceBrackets,
        true => !it.trim_matches('\'').is_empty(),
        {
        {
        }
        }
    "=>", "lsuc", "ℓ-suc", "ℓ-max", "λx",
    "fun", "\\", "forall", "∀", "Π", "match", "case", "have", "exists", "∃", "∃[", "Σ[", ":=",
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (",", "a tuple stands in parentheses, `(a , b)`"),
    (&["->"], "a function type is written with `→`, `A → B`"),
    (&["fun"], "a function is written `λ x. e`"),
    (&["I"], "write `𝕀` for the interval"),
    (&["λx"], "a `λ` stands apart from its binders, `λ x. e`"),
    (&["≥"], "write `b ≤ a` for `a ≥ b`"),
    (NAMES.iter())
    (STRAYS.iter())
    (WAYS.iter())
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ];
    found.expect("every slip has its hint: a test walks them").1
    let a_character = |it: &str| match spelling.starts_with('b') {
    let a_list = |rest: &str| {
    let after_digits = spelling.trim_start_matches(|c: char| c.is_ascii_digit());
    let found = SLIPS.iter().find(|(s, _)| *s == slip);
    let integer_types = [
    let quoted = (spelling.strip_prefix('b').unwrap_or(spelling)).strip_prefix('\'');
    let quoted = quoted.and_then(|rest| rest.strip_suffix('\''));
    match spelling {
    way(spelling).filter(|_| OPENERS.contains(&read(spelling)))
    }
    };
    };
#[cold]
#[cold]
#[inline(never)]
// (declared among the data of the parser's findings, since a note holds one)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! (One spelling, `arith`, is antt's own: its hint is the line that brings it.)
//! A refusal that stands at such a spelling goes on with the hint: a name that is not in scope (`scope/plain_names.rs`, `not_in_scope_at`), a syntax
//! error (`parse.rs`, `written_so_elsewhere`). A hint is a true sentence about antt whatever the author meant, and is only ever added
//! to a refusal, so it moves no verdict. A name in a term that the file binds or declares elsewhere is the file's own, and gets none (but for a `b` with a quoted text right behind it).
//! What somebody who comes to antt from another proof assistant or programming language is apt to write, and antt's way of saying it.
/// (`tests/habits.rs` has a text for each but four, which does as the hint says and is admitted.)
/// [`way`], of one of the [`OPENERS`] alone.
/// A name that begins with a backslash is read as the backslash (but `\/` is a spelling of its own), one that begins with a `λ` and a
/// antt's way of saying what `spelling` says elsewhere, if the table has it. (Out of line: only refusals ask it, and some are made in
/// arguments, and may refuse only further on: so a syntax error is told of one that stands before it.
/// functions that go as deep as the text is nested, whose frames are to stay small.)
/// letter as `λx`, one that begins with a `←` as `←x`, and as `[x]` one that begins with `[←`, or with a `[` and a letter if it ends
/// placed may have meant, and antt's way.
/// read as `5u32`, a minus and digits as `-5`, and a character of Rust's, `'x'`, or a `b'…'` that is no byte, as `'a'`.
/// Spellings that a library may declare too, so that an import may be all that is missing: the hint is told as a guess, after "if no import is missing, ".
/// The hint of [`NAMES`] for `spelling`.
/// The hint of [`SLIPS`] for `slip`.
/// The hint of [`STRAYS`] for the sign `spelling`.
/// The slips, each with antt's way, worded as in [`WAYS`].
/// The spellings, each group with antt's way: a clause with no capital and no full stop, which shows what to write.
/// Those of the table's spellings that open a form of their own where they come from. antt reads one as a name and what follows as its
/// Two of antt's own signs, for the refusal that says only that the sign cannot continue a signature or a clause: what a sign so
/// with a `]`. (`[zero`, the first case of an `elim` set tight, has a note of its own.) Digits and then one of Rust's integer types are
];
];
];
];
];
fn read(spelling: &str) -> &str {
pub(crate) const NAMES: &[(&[&str], &str)] = &[
pub(crate) const OPENERS: &[&str] = &[
pub(crate) const SLIPS: &[(Slip, &str)] = &[
pub(crate) const STRAYS: &[(&str, &str)] = &[
pub(crate) const WAYS: &[(&[&str], &str)] = &[
pub(crate) fn of_a_slip(slip: Slip) -> &'static str {
pub(crate) fn way(spelling: &str) -> Option<&'static str> {
pub(crate) fn way_of_a_name(spelling: &str) -> Option<&'static str> {
pub(crate) fn way_of_a_stray(spelling: &str) -> Option<&'static str> {
pub(crate) fn way_of_an_opener(spelling: &str) -> Option<&'static str> {
pub(crate) use crate::matter::parse::Slip;
}
}
}
}
}
}
