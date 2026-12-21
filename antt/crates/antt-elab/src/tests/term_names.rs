// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a host asks of a term in its own text, with no session: the names that the term binds and mentions
//! ([`names_in_term`]), and its tokens ([`tokens_in_term`]). The plug-ins are the two guests of [`super::extent`].

use super::extent::{TEXTS, both};
use crate::plugin::{
    MentionKind, Refusal, TermNames, WithPlugins, names_in_term, syntax_of_the_header,
    term_as_read, tokens_in_term, use_tree_as_read, uses_in_term_with,
};
use crate::scope::{ResKind, Resolution};
use crate::session::entry::{BoundBy, Entry, GuestScope, ImportLine, PatternVariable};
use crate::session::{CheckOptions, MemoryModules, TEXT_MODULE, check_with};
use crate::span::Span;
use crate::token::{Guests, TokIx, TokKind, Trivium};
use antt_terms::StackBudget;
use std::collections::BTreeSet;

const HEADER: &str = "from Words.Nat use ℕ, zero, suc, ◌+◌\nfrom Words.Say use syntax ⟪◌⟫\n\n";

/// [`names_in_term`] of the stretch `at` of `src`, with the syntax of [`HEADER`] in force.
fn names_at(src: &str, at: Span) -> Result<TermNames, Refusal> {
    let (syntax, guests) = (syntax_of_the_header(HEADER).expect("lexes"), both());
    let guests = Guests::new(&guests, StackBudget::UNLIMITED);
    names_in_term(src, at, &syntax, guests)
}

/// `term` binds `bound`, each written `name|scope`, with a `?` in front if its `in_pattern` is set. It mentions `mentioned`, each
/// followed by `^` and the number of its binder among `bound`, if it has one, and by its kind, if that is not `Name`.
#[track_caller]
fn says(term: &str, bound: &[&str], mentioned: &str) {
    let found = names_at(term, Span::new(0, term.len()))
        .unwrap_or_else(|r| panic!("{term}: {}", r.message.finding()));
    let binds: Vec<String> = (found.bound.iter())
        .map(|b| {
            let mark = if b.in_pattern { "?" } else { "" };
            format!("{mark}{}|{}", b.name, b.scope.text(term))
        })
        .collect();
    let mentions: Vec<String> = (found.mentioned.iter())
        .map(|m| {
            let binder = m.binder.map_or(String::new(), |at| {
                let n = found.bound.iter().position(|b| b.at == at);
                format!("^{}", n.expect("a binder of the term"))
            });
            let kind = match m.kind {
                MentionKind::Name => "",
                MentionKind::Path { rooted: false } => ":path",
                MentionKind::Path { rooted: true } => ":rooted",
                MentionKind::Level => ":level",
            };
            format!("{}{binder}{kind}", m.name)
        })
        .collect();
    assert_eq!(
        (binds, mentions.join(" ")),
        (
            bound.iter().map(|b| b.to_string()).collect(),
            mentioned.to_string()
        ),
        "{term}"
    );
}

#[test]
fn the_leading_binders_are_those_of_the_arguments() {
    for (term, wanted) in [
        (
            "λ x _ {y} (u _ : A) (p, q). (λ ((r, s) : B) a_b. ((λ record { f = t } z. e)))",
            "x _ u _ _ _ a_b _ z",
        ),
        ("(λ x. e) a", ""),
        ("λ x. let y = x in λ z. e", "x"),
    ] {
        let found = names_at(term, Span::new(0, term.len())).expect(term);
        let text = |at: &Option<Span>| at.map_or("_", |at| at.text(term));
        let leading = Vec::from_iter(found.leading.iter().map(text));
        assert_eq!(leading.join(" "), wanted, "{term}");
        let is_bound = |at: &Span| found.bound.iter().any(|b| b.at == *at);
        assert!(found.leading.iter().flatten().all(is_bound), "{term}");
    }
}

#[test]
fn each_form_binds_as_far_as_it_reaches() {
    says(
        "λ x _ {y} {z = w} (u v : A x u) (p, (q, _)). e",
        &[
            "x| _ {y} {z = w} (u v : A x u) (p, (q, _)). e",
            "y| {z = w} (u v : A x u) (p, (q, _)). e",
            "w| (u v : A x u) (p, (q, _)). e",
            "u| (p, (q, _)). e",
            "v| (p, (q, _)). e",
            "p|. e",
            "q|. e",
        ],
        "A x^0 u e",
    );
    says(
        "(x : A) {y : B x} [ φ ] (_ : C) → D",
        &["x| {y : B x} [ φ ] (_ : C) → D", "y| [ φ ] (_ : C) → D"],
        "A B x^0 φ C D",
    );
    // a Σ binder's names reach to the end of its sequence, and no further
    says(
        "f ((x y : A) × B x) x",
        &["x| × B x", "y| × B x"],
        "f A B x^0 x",
    );
    says("(x : A) × B x → x", &["x| × B x"], "A B x^0 x");
    says("let x : T x = v x in b x", &["x| in b x"], "T x v x b x^0");
    says("let (a, b) = a in b", &["a| in b", "b| in b"], "a b^1");
    says(
        "(i : 𝕀) → A [ i = 0 ↦ a i ]",
        &["i| → A [ i = 0 ↦ a i ]"],
        "A i^0 a i^0",
    );
    says(
        "com r s (i. A i) i [ i = 0 ↦ j. u j | (∀ k. k = j) ∨ φ ∧ ψ ↦ _. j ]",
        &["i|. A i", "j|. u j", "k|. k = j"],
        "r s A i^0 i i u j^1 ∀ k^2 j ∨ φ ∧ ψ j",
    );
    says("coe r s (i. i) i", &["i|. i"], "r s i^0 i");
    says("hcom r s a [ φ ↦ j. j ]", &["j|. j"], "r s a φ j^0");
    // a formula by itself, a proof's type, a system that stands first
    says(
        "λ i. f (i = 0) [ ∀ j. j = i ] [ i = 1 ↦ i ]",
        &["i|. f (i = 0) [ ∀ j. j = i ] [ i = 1 ↦ i ]", "j|. j = i"],
        "f i^0 ∀ j^1 i^0 i^0 i^0",
    );
    says("[ φ ↦ a ]", &[], "φ a");
}

#[test]
fn a_list_mentions_its_two_names() {
    says("f [ a, b ]", &[], "f ◌∷◌ a b []");
    says(
        "λ []. elim x [ [ y ] ↦ [ y ] ]",
        &["[]|. elim x [ [ y ] ↦ [ y ] ]", "?y| ↦ [ y ]"],
        "x ◌∷◌ []^0 ◌∷◌ y^1 []^0",
    );
}

#[test]
fn a_do_block_binds_to_its_end_and_mentions_its_two_operators() {
    says(
        "do x ← f x ; g x ; let y = x ; (a, b) ← y ; h a",
        &[
            "x| ; g x ; let y = x ; (a, b) ← y ; h a",
            "y| ; (a, b) ← y ; h a",
            "a| ; h a",
            "b| ; h a",
        ],
        "◌>>=◌ f x ◌>>◌ g x^0 x^0 ◌>>=◌ y^1 h a^2",
    );
    says("k do\n  x ← m\n  x\n", &["x|\n  x"], "k ◌>>=◌ m x^0");
    says(
        "do (x : A x) ← x ; {y} ← y ; _ ← x ; let (a, b) : T a = a ; (do z ← b ; z) ; z",
        &[
            "x| ; {y} ← y ; _ ← x ; let (a, b) : T a = a ; (do z ← b ; z) ; z",
            "y| ; _ ← x ; let (a, b) : T a = a ; (do z ← b ; z) ; z",
            "a| ; (do z ← b ; z) ; z",
            "b| ; (do z ← b ; z) ; z",
            "z| ; z",
        ],
        "A x ◌>>=◌ x ◌>>=◌ y ◌>>=◌ x^0 T a a ◌>>◌ ◌>>=◌ b^3 z^4 z",
    );
    // the two mean what they mean where the block begins
    says(
        "λ ◌>>◌. do ◌>>=◌ ← m ; a ; x ← b ; c",
        &[
            "◌>>◌|. do ◌>>=◌ ← m ; a ; x ← b ; c",
            "◌>>=◌| ; a ; x ← b ; c",
            "x| ; c",
        ],
        "◌>>=◌ m ◌>>◌^0 a ◌>>=◌ b c",
    );
}

/// A nested action binds nothing that a text names. In a `do` block its `←` mentions `◌>>=◌`, which means what it means where the block begins. Outside one
/// `(← e)` is a tactic's list, and its `←` a word by itself, as before.
#[test]
fn a_nested_action_mentions_the_blocks_operator_and_binds_nothing() {
    says("do f (← a) (← g (← b))", &[], "f ◌>>=◌ a ◌>>=◌ g ◌>>=◌ b");
    says(
        "do x ← f (← x) ; g x (← x)",
        &["x| ; g x (← x)"],
        "◌>>=◌ f ◌>>=◌ x g x^0 ◌>>=◌ x^0",
    );
    says(
        "λ ◌>>=◌. do ◌>>=◌ ← m ; f (← a)",
        &["◌>>=◌|. do ◌>>=◌ ← m ; f (← a)", "◌>>=◌| ; f (← a)"],
        "◌>>=◌^0 m f ◌>>=◌^0 a",
    );
    says("rw (← e) t", &[], "rw ← e t");
}

#[test]
fn in_a_cases_left_side_a_name_binds_or_not_by_the_scope() {
    says(
        "elim n as P [ zero ↦ n | suc (m → h) ↦ h m | c {k} {j = suc i} (x, _) N.d ↦ k j i x ]",
        &[
            "?zero| ↦ n",
            "?suc| ↦ h m",
            "m| ↦ h m",
            "h| ↦ h m",
            "?c| ↦ k j i x",
            "k| ↦ k j i x",
            "?suc| ↦ k j i x",
            "?i| ↦ k j i x",
            "?x| ↦ k j i x",
        ],
        "n P n h^3 m^2 N.d:path k^5 j i^7 x^8",
    );
    says(
        "elim [ x ∷ xs ↦ xs ]",
        &["?x| ↦ xs", "?∷| ↦ xs", "?xs| ↦ xs"],
        "xs^2",
    );
}

#[test]
fn what_a_mention_is() {
    // each word of a sequence by itself, whatever operators and tactics there may be
    says(
        "λ ⟨◌⟩ a. ⟨ a ⟩ + ⟨◌⟩",
        &["⟨◌⟩| a. ⟨ a ⟩ + ⟨◌⟩", "a|. ⟨ a ⟩ + ⟨◌⟩"],
        "⟨ a^1 ⟩ + ⟨◌⟩^0",
    );
    says(
        "λ h. rw (← e, g) at h",
        &["h|. rw (← e, g) at h"],
        "rw ← e g at h^0",
    );
    says("λ at. rw e at h", &["at|. rw e at h"], "rw e at^0 h");
    // a dotted name whole, held to the binders by its first name
    says(
        "λ p A. p.fst A.b.c package.A.b q.0",
        &[
            "p| A. p.fst A.b.c package.A.b q.0",
            "A|. p.fst A.b.c package.A.b q.0",
        ],
        "p.fst^0:path A.b.c^1:path A.b:rooted q.0:path",
    );
    says("λ «in». «in» «λ».x", &["in|. «in» «λ».x"], "in^0 λ.x:path");
    says(
        "f {ℓ ⊔ (k + 1 + 1)} (Type ℓ) (Type _)",
        &[],
        "f ℓ:level k:level ℓ:level",
    );
    // after `unfold`, a definition
    says(
        "λ f. unfold f M.g in f",
        &["f|. unfold f M.g in f"],
        "f M.g:path f^0",
    );
    // the nearest binder; and of two in one telescope, which the scope checker refuses, the later
    says("λ x. (λ x. x) x", &["x|. (λ x. x) x", "x|. x"], "x^1 x^0");
    says("λ x x. x", &["x| x. x", "x|. x"], "x^1");
}

#[test]
fn what_is_left_out() {
    let term = "λ x. record { x = (r).x ; y = g {x = x} ?x _ {! x !} }";
    says(
        term,
        &[&format!("x|{}", &term["λ x".len()..])],
        "r g x^0 x^0",
    );
    // a string of this guest's may hold its closer, so the plug-in has been asked where the use ends
    let term = "λ x. f -- x\n  {- x -} \"x\" ⟪ x \"⟫ x\" ⟫ x";
    says(term, &[&format!("x|{}", &term["λ x".len()..])], "f x^0");
}

#[test]
fn a_long_telescope_costs_its_length() {
    let term = format!("{}→ A", "(x : A) (y : A) ".repeat(100_000));
    let watch = super::OnCpu::start();
    let found = names_at(&term, Span::new(0, term.len())).expect("parses");
    assert_eq!(
        (found.bound.len(), found.mentioned.len()),
        (200_000, 200_001)
    );
    // (with a walk over the binders in scope at each `A`, 20,000,000,000 comparisons)
    let took = watch.elapsed();
    assert!(
        took < std::time::Duration::from_secs(5),
        "[needs a calm machine] {took:?}"
    );
}

/// The definitions that the terms of [`the_walk_and_the_scope_checker_agree`] name.
const DEFINITIONS: &str = "\
f : ℕ → ℕ
f = λ n. n

B : ℕ → Type 0
B = λ n. ℕ

infixl 1 ◌>>=◌ ◌>>◌
◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ
m >>= k = k m

◌>>◌ : ℕ → ℕ → ℕ
m >> n = n

";

/// Terms that the scope checker accepts after [`HEADER`] and [`DEFINITIONS`], with a level parameter `ℓ`. (Few of them type-check: only their names matter.)
const TERMS: [&str; 33] = [
    "λ x. λ x. x",
    "λ x. f ((λ x. x) x) + x",
    "(x : ℕ) {y : B x} (z w : B (x + y)) → B (x + z)",
    "λ x. (x : B x) → B x",
    "λ x (y : B x) {z} {u = v} (a, (b, _)). x + y + z + v + a + b",
    "λ x. f ((x y : B x) × B (x + y)) + x",
    "(x : ℕ) × B x → ℕ",
    "λ x. let x : B x = f x in f x",
    "λ p. let (a, b) = p in a + b + p.fst + p.0",
    "λ n m. elim n as (λ n. B n) [ zero ↦ m | suc (suc (m → h)) ↦ h + m + n ]",
    "λ n. elim [ zero ↦ n | suc n ↦ elim n [ zero ↦ n | Words.Nat.suc {k} ↦ k + n ] ]",
    "λ x. do y ← f x ; f y ; let z = y ; (a, x) ← z ; a + x + y",
    "λ x. f do\n    x ← f x\n    f x\n    x",
    "λ x. do (x : B x) ← x ; {y} ← x ; _ ← y ; let (a, x) : B x = x ; (do x ← a ; x) ; x",
    "λ x. x + ⟪ x \"x ⟫\" ⟫ + x",
    "λ a i. hcom 0 i a [ i = 0 ↦ j. f j | (∀ k. k = i) ∨ (i = 1) ↦ i. f i ]",
    "λ a i. com i 1 (i. B i) a [ i = 0 ↦ _. i ] + coe 0 i (j. B j) i",
    "(i j : 𝕀) (φ : 𝔽) [ φ ] → ℕ [ i = 0 ↦ f i | φ ∧ (j = i) ↦ zero ]",
    "λ i. f (i = 0) [ ∀ j. j = i ] [ i = 1 ↦ i ]",
    "λ ⟨◌⟩ a. f ⟨◌⟩ + a",
    "λ h. rw (← h, f) (f h)",
    "λ h g. rw h at g",
    "λ x. Type (ℓ ⊔ (ℓ + 1)) → f {ℓ} x",
    "λ x. record { x = x.x ; f = f {x = x} ?x _ {! x !} }",
    "λ x y. f (record { y : B x ; x : B y ; 0 : B x ; z : B x }) + x + y",
    "λ x. λ record { x = y ; y = (x, z) }. let record { z = x ; 0 = _ } = x + y + z in x + y + z",
    "λ x. do record { x = y } ← f x ; let record { y = x } = y ; x + y",
    "λ x. λ (y, record { x = z ; y = record { z = x } }). x + y + z",
    "λ x y. λ ((x, z) : B x y) (record { y = w } : B x z). w + x + y + z",
    "λ x. do ((x, y) : B x) ← f x ; x + y",
    "λ «in». «in» + f «in»",
    "λ Words f. f (package.Words.Nat.suc Words) + Words.fst + f Words.Nat.zero",
    "λ x. V x x x x + vin x x x + vproj x x x + in_s x + out_s x",
];

/// Terms in which a name is read by a rule of its own, and not as the binders' scopes say.
const BY_RULES_OF_THEIR_OWN: [&str; 2] = [
    "λ f. unfold f in f zero",
    "λ ◌>>◌. do ◌>>=◌ ← zero ; zero ; x ← zero ; x",
];

/// The scope checker's table of what each name of `src` means.
fn resolutions(src: &str) -> Vec<Resolution> {
    let src = src.to_string();
    super::with_large_stack(move |stack| {
        let texts = TEXTS.map(|(name, text)| (name.to_string(), text.to_string()));
        let behind = super::plugin::behind(texts.into_iter().collect());
        let mut resolve = WithPlugins::new(behind, both()).expect("each root is a library");
        let opts = CheckOptions {
            record_info: true,
            ..CheckOptions::on(stack)
        };
        let checked = check_with(&src, TEXT_MODULE, &mut resolve, opts);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let refused: Vec<String> = (checked.decls.iter().flat_map(|d| &d.errors))
            .filter(|e| e.kind == crate::elab::error::ElabErrorKind::Scope)
            .map(|e| e.message.finding())
            .collect();
        assert_eq!(refused, [""; 0], "the scope checker refuses these");
        checked.resolutions
    })
}

/// The terms stand in one file, so [`names_in_term`] and the scope checker read the same places. For each term its binders, its
/// mentions' binders and its free names are held against the scope checker's table. For [`TERMS`] the binders' scopes alone must also
/// give each mention's binder.
#[test]
fn the_walk_and_the_scope_checker_agree() {
    let mut src = format!("{HEADER}{DEFINITIONS}");
    let terms = (TERMS.iter().map(|t| (*t, true))).chain(BY_RULES_OF_THEIR_OWN.map(|t| (t, false)));
    let terms: Vec<(Span, bool)> = terms
        .enumerate()
        .map(|(k, (term, by_scopes))| {
            src += &format!("t{k} {{ℓ}} : ℕ\nt{k} = ");
            let from = src.len();
            src += term;
            src += "\n\n";
            (Span::new(from, from + term.len()), by_scopes)
        })
        .collect();
    let rows = resolutions(&src);
    let is_local = |r: &Resolution| matches!(r.kind, ResKind::Local(_));
    let own = rows
        .iter()
        .find(|r| is_local(r))
        .expect("a binder")
        .site
        .file;
    for (at, by_scopes) in terms {
        let term = at.text(&src);
        let found =
            names_at(&src, at).unwrap_or_else(|r| panic!("{term}: {}", r.message.finding()));
        let (syntax, guests) = (syntax_of_the_header(HEADER).expect("lexes"), both());
        let guests = Guests::new(&guests, StackBudget::UNLIMITED);
        let uses = uses_in_term_with(&src, at, &syntax, guests).expect("lexes");
        let rows: Vec<&Resolution> = (rows.iter())
            .filter(|r| at.covers(r.occurrence) && r.kind != ResKind::Hole)
            .filter(|r| !uses.iter().any(|u| u.whole.covers(r.occurrence)))
            .collect();
        let binds = |at: Span| {
            (rows.iter()).any(|r| is_local(r) && r.occurrence == at && r.site.span == at)
        };
        let leads_to_a_binder = |r: &Resolution| {
            r.site.file == own && r.site.span != r.occurrence && binds(r.site.span)
        };

        let mut theirs: Vec<Span> =
            (rows.iter().map(|r| r.occurrence).filter(|o| binds(*o))).collect();
        theirs.dedup();
        let ours: Vec<Span> = (found.bound.iter().map(|b| b.at).filter(|b| binds(*b))).collect();
        assert_eq!(ours, theirs, "{term}: the binders");
        for b in found.bound.iter().filter(|b| !binds(b.at)) {
            let row = rows.iter().find(|r| r.occurrence == b.at);
            assert!(
                b.in_pattern && row.is_some(),
                "{term}: `{}` does not bind",
                b.name
            );
        }

        let mut theirs: Vec<(u32, Span)> = (rows.iter().filter(|r| leads_to_a_binder(r)))
            .map(|r| (r.occurrence.start, r.site.span))
            .collect();
        theirs.dedup();
        let binder = |m: &crate::plugin::Mentioned| m.binder.filter(|b| binds(*b));
        // (the scope checker keeps no row for the `◌>>◌` of a `do` block, which no token stands for)
        let ours: Vec<(u32, Span)> = (found.mentioned.iter())
            .filter(|m| m.name != "◌>>◌" || m.at.text(&src) == "◌>>◌")
            .filter_map(|m| Some((m.at.start, binder(m)?)))
            .collect();
        assert_eq!(ours, theirs, "{term}: what is bound in the term");

        for r in rows
            .iter()
            .filter(|r| !binds(r.occurrence) && !leads_to_a_binder(r))
        {
            let free = (found.mentioned.iter())
                .any(|m| m.at.start == r.occurrence.start && binder(m).is_none());
            let in_a_pattern = found.bound.iter().any(|b| b.at == r.occurrence);
            assert!(
                free || in_a_pattern,
                "{term}: `{}` is given neither as free nor in a pattern",
                r.occurrence.text(&src)
            );
        }

        // (every free mention has a row in the scope checker's table, but for `◌>>◌` and the `←` in a tactic's list)
        for m in found.mentioned.iter().filter(|m| binder(m).is_none()) {
            let row = rows.iter().any(|r| r.occurrence.start == m.at.start);
            let has_none = ["◌>>◌", "←"].contains(&&*m.name);
            assert!(
                row || has_none,
                "{term}: the scope checker has no row for `{}`",
                m.name
            );
        }

        for m in found.mentioned.iter().filter(|_| by_scopes) {
            let mut around = (found.bound.iter())
                .filter(|b| binds(b.at) && b.name == m.head() && b.scope.covers(m.at));
            let rooted = m.kind == MentionKind::Path { rooted: true };
            let innermost = around.next_back().map(|b| b.at).filter(|_| !rooted);
            assert_eq!(binder(m), innermost, "{term}: `{}` by the scopes", m.name);
        }
    }
}

#[test]
fn a_term_that_does_not_parse_is_refused_in_the_parsers_words() {
    let src = "fn f()\n  requires { λ x. (x\n    + }\n";
    let at = Span::new(src.find('λ').unwrap(), src.rfind('}').unwrap());
    let refused = names_at(src, at).expect_err("a bracket is open");
    let (syntax, guests) = (syntax_of_the_header(HEADER).expect("lexes"), both());
    let place = crate::fmt::Place {
        column: 0,
        indent: 0,
    };
    let formatter =
        crate::fmt::format_term(src, at, &syntax, &guests, place, StackBudget::UNLIMITED);
    assert_eq!(Err(&refused), formatter.as_ref());
    assert!(at.covers(refused.at), "{refused:?}");
    // (the lexer's, and the guest's through it)
    let open = "f ⟪ \"";
    let refused = names_at(open, Span::new(0, open.len())).expect_err("a string is open");
    assert_eq!(refused.message.finding(), "this string is not closed");
    let outside = names_at(src, Span::new(0, src.len() + 1)).expect_err("no range");
    assert!(
        outside
            .message
            .finding()
            .contains("not a range of the text")
    );
}

#[test]
fn a_term_nested_deeper_than_the_stack_is_refused() {
    let refused = super::with_large_stack(|stack| {
        let term = format!("{}x{}", "(".repeat(4_000_000), ")".repeat(4_000_000));
        let guests = both();
        names_in_term(
            &term,
            Span::new(0, term.len()),
            &[],
            Guests::new(&guests, stack),
        )
    })
    .expect_err("too deep");
    assert!(
        refused.message.finding().starts_with("deep nesting"),
        "{refused:?}"
    );
}

#[test]
fn a_host_is_given_the_tokens_of_a_term() {
    let src = "fn f()\n  requires { -- a\n    «in» + M.x ⟪ a \"⟫\" ⟫ {- b -}\n    -- c\n  }\n";
    let at = Span::new(src.find('{').unwrap() + 1, src.rfind('}').unwrap());
    let (syntax, guests) = (syntax_of_the_header(HEADER).expect("lexes"), both());
    let guests = || Guests::new(&guests, StackBudget::UNLIMITED);
    let toks = tokens_in_term(src, at, &syntax, guests()).expect("lexes");
    let seen: Vec<(TokKind, &str, &str)> = (0..toks.len() as u32)
        .map(|t| {
            (
                toks.kind(TokIx(t)),
                toks.written(src, TokIx(t)),
                toks.text(src, TokIx(t)),
            )
        })
        .collect();
    use TokKind::{Eof, Name, QName, SyntaxBody, SyntaxClose, SyntaxOpen};
    assert_eq!(
        seen,
        [
            (Name, "«in»", "in"),
            (Name, "+", "+"),
            (QName, "M.x", "M.x"),
            (SyntaxOpen, "⟪", "⟪"),
            (SyntaxBody, " a \"⟫\" ", " a \"⟫\" "),
            (SyntaxClose, "⟫", "⟫"),
            (Eof, "", ""),
        ]
    );
    let comments = |trivia: &[Trivium]| -> Vec<&str> {
        (trivia.iter())
            .filter_map(|t| match t {
                Trivium::Comment(at) => Some(at.text(src)),
                Trivium::Blank(_) => None,
            })
            .collect()
    };
