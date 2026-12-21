// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `crate::fillings`: what is printed for a blank, and most of the reasons for printing nothing.

use crate::elab::Blank;
use crate::fillings::{Answer, Declined, ROUNDS, Request, answer, edited};

const PRE: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data Eq {A : Type 0} (a : A) : A → Type 0 where
  rfl : Eq a a

abbrev same : {A : Type 0} → (a : A) → Eq a a
same a = rfl

abbrev same' : {a : ℕ} → Eq a a
same' = rfl

abbrev idf : {A : Type 0} → A → A
idf x = x

abbrev app : {A B : Type 0} → (A → B) → A → B
app f x = f x

infixl 20 ◌⊕◌
abbrev ◌⊕◌ : {A : Type 0} → A → A → A
a ⊕ b = a

";

/// The answer for `PRE` followed by `text`; `at`: the byte of `text` where this word first stands.
fn ask_with(text: &str, at: Option<&str>, rounds: u32) -> (String, Answer) {
    let src = format!("{PRE}{text}");
    let at = at.map(|w| (PRE.len() + text.find(w).expect("the word stands in the text")) as u32);
    let s = src.clone();
    let a = antt_terms::with_large_stack(move |stack| {
        crate::elab::WAYS_TO_THE_NAMES.set((0, 0, 0));
        let a = answer(&Request {
            path: super::scratch_path(),
            text: &s,
            at,
            limits: antt_terms::store::Limits::on(stack),
            natives: Default::default(),
            cache: None,
            rounds,
        });
        let differing = crate::elab::WAYS_TO_THE_NAMES.get().2;
        assert_eq!(
            differing, 0,
            "answers from the names noted that differ from writable_in's"
        );
        a
    });
    (src, a)
}

fn ask(text: &str, at: Option<&str>) -> (String, Answer) {
    ask_with(text, at, ROUNDS)
}

/// The part of the edited file after `PRE`.
fn after(src: &str, a: &Answer) -> String {
    assert_eq!(a.stopped, None);
    edited(src, &a.changes)[PRE.len()..].to_string()
}

/// The one filling's reason.
fn declined(a: &Answer) -> &Declined {
    assert_eq!(a.stopped, None);
    let [f] = &a.fillings[..] else {
        panic!("one filling was expected: {:?}", a.fillings)
    };
    assert!(a.changes.is_empty(), "{:?}", a.changes);
    f.outcome.as_ref().expect_err("a reason was expected")
}

#[test]
fn a_blank_that_meets_a_let_whose_value_holds_a_let_has_its_text() {
    let text = "pin : (a b : ℕ) → Id ℕ a b → ℕ\npin a b e = a\n\nabbrev d : ℕ → ℕ\nd a = let h : ℕ = let x : ℕ = a in zero in pin h _ refl\n";
    let (_, a) = ask(text, Some("_ refl"));
    assert_eq!(a.fillings[0].outcome, Ok("h".to_string()));
}

/// Its rows are read again under each side of the face, whether they are one term or not.
#[test]
fn a_tube_on_a_face_with_two_sides_has_its_text() {
    let one = ("a", "hcom 0 1");
    let by_side = ("idf {A = Eq (p i) (p i) → ℕ} (λ _. a) (same _)", one.1);
    for (tube, how) in [one, by_side, ("a", "com 0 1 (j. ℕ)")] {
        let text = format!(
            "t : (a : ℕ) (p : Path ℕ a (suc a)) (i : 𝕀) → ℕ\nt a p i = let y : ℕ = _ in let e : Eq y ({how} ({tube}) [ i = 0 ∨ i = 1 ↦ k. {tube} ]) = rfl in y\n"
        );
        let (_, a) = ask(&text, Some("_ in"));
        assert!(a.fillings[0].outcome.is_ok(), "{:?}", a.fillings);
    }
}

#[test]
fn the_type_of_a_short_constructor_has_its_text() {
    let text = "data Pr (A B : Type 0) : Type 0 where\n  pr : A → B → Pr A B\n\nt : Pr ℕ ℕ\nt = idf (pr zero) zero\n";
    let (_, a) = ask(text, Some("idf (pr"));
    assert_eq!(a.fillings[0].outcome, Ok("ℕ → Pr ℕ ℕ".to_string()));
}

#[test]
fn an_underscore_is_replaced_by_what_it_was_solved_to() {
    let (src, a) = ask(
        "abbrev t : Eq (suc zero) (suc zero)\nt = same' {a = _}\n",
        Some("_}"),
    );
    assert_eq!(
        after(&src, &a),
        "abbrev t : Eq (suc zero) (suc zero)\nt = same' {a = suc zero}\n"
    );
    assert_eq!(a.fillings[0].blank, Blank::Underscore);
    assert_eq!(a.fillings[0].outcome, Ok("suc zero".to_string()));
}

#[test]
fn an_omitted_instance_argument_is_written_in_its_brackets() {
    let both = "instance abbrev z : ℕ\nz = zero\n\nabbrev at : ⦃a : ℕ⦄ → Eq a a → ℕ\nat e = zero\n\nabbrev t : Eq zero zero → ℕ\n";
    let (src, a) = ask(&format!("{both}t e = at e\n"), Some("at e\n"));
    assert_eq!(after(&src, &a), format!("{both}t e = at ⦃a = z⦄ e\n"));
    assert_eq!(a.fillings.len(), 1);
    assert_eq!(a.fillings[0].binder.shown(), "⦃a⦄");
}

#[test]
fn a_label_that_would_hide_a_variable_gives_up_its_binder() {
    let (_, a) = ask(
        "R : (n : ℕ) → record { x : ℕ ; y : Eq n x } → ℕ\nR n r = n\n\n\
         t : ℕ → ℕ\nt x = app {A = _} (R x) (record { x = x ; y = rfl })\n",
        Some("_}"),
    );
    let written = a.fillings[0].outcome.clone();
    assert_eq!(
        written,
        Ok("record { x as x' : ℕ ; y : Eq x x' }".to_string())
    );
}

#[test]
fn a_binder_that_gets_a_prime_is_kept_from_a_declared_name() {
    let (_, a) = ask(
        "x' : ℕ\nx' = zero\n\nthree : ℕ → ℕ → ℕ → ℕ\nthree a b c = a\n\n\
         abbrev Fun : Type 0\nFun = (x : ℕ) → ℕ → ℕ\n\n\
         k : (F : Fun) → ((y : ℕ) → Path (ℕ → ℕ) (F y) (λ (x : ℕ). three x' x y)) → ℕ\nk F e = zero\n\n\
         t : ℕ\nt = k _ (λ x i z. three x' z x)\n",
        Some("_ (λ"),
    );
    let written = a.fillings[0].outcome.clone();
    assert_eq!(written, Ok("(λ x. λ x''. three x' x'' x)".to_string()));
}

#[test]
fn an_underscore_that_is_an_argument_gets_parentheses() {
    let (src, a) = ask(
        "abbrev t : Eq (suc zero) (suc zero)\nt = same {A = ℕ} _\n",
        Some("_\n"),
    );
    assert_eq!(
        after(&src, &a),
        "abbrev t : Eq (suc zero) (suc zero)\nt = same {A = ℕ} (suc zero)\n"
    );
}

#[test]
fn an_omitted_implicit_goes_in_braces_after_the_head() {
    let (src, a) = ask("abbrev t : ℕ\nt = idf zero\n", Some("idf"));
    assert_eq!(after(&src, &a), "abbrev t : ℕ\nt = idf {A = ℕ} zero\n");
    let f = &a.fillings[0];
    assert_eq!(
        (f.blank, f.of.as_str(), f.binder.name.as_str()),
        (Blank::Implicit, "idf", "A")
    );
}

#[test]
fn a_brace_is_kept_from_a_dash() {
    let idm = "abbrev idm : { -A : Type 0} → -A → -A\nidm x = x\n\n";
    let (src, a) = ask(
        &format!("{idm}abbrev t : ℕ\nt = idm zero\n"),
        Some("idm zero"),
    );
    assert_eq!(
        after(&src, &a),
        format!("{idm}abbrev t : ℕ\nt = idm {{ -A = ℕ}} zero\n")
    );
    let (src, a) = ask(
        "abbrev u : (x- : ℕ) → Eq x- x-\nu x- = same'\n",
        Some("same'"),
    );
    assert_eq!(
        after(&src, &a),
        "abbrev u : (x- : ℕ) → Eq x- x-\nu x- = same' {a = x- }\n"
    );
}

#[test]
fn several_at_one_head_go_in_the_signatures_order() {
    let (src, a) = ask("abbrev t : ℕ\nt = app suc zero\n", Some("app"));
    assert_eq!(
        after(&src, &a),
        "abbrev t : ℕ\nt = app {A = ℕ} {B = ℕ} suc zero\n"
    );
}

#[test]
fn one_that_is_written_is_left_alone() {
    let (src, a) = ask("abbrev t : ℕ\nt = app {B = ℕ} suc zero\n", Some("app"));
    assert_eq!(
        after(&src, &a),
        "abbrev t : ℕ\nt = app {A = ℕ} {B = ℕ} suc zero\n"
    );
    assert_eq!(a.fillings.len(), 1);
}

#[test]
fn a_head_that_is_an_argument_gets_parentheses() {
    let (src, a) = ask(
        "abbrev t : ℕ\nt = app {A = ℕ} {B = ℕ} idf zero\n",
        Some("idf"),
    );
    assert_eq!(
        after(&src, &a),
        "abbrev t : ℕ\nt = app {A = ℕ} {B = ℕ} (idf {A = ℕ}) zero\n"
    );
}

#[test]
fn an_argument_of_a_keyword_form_gets_parentheses() {
    for (written, filled) in [
        (
            "coe 0 1 (i. Eq one one) same'",
            "coe 0 1 (i. Eq one one) (same' {a = one})",
        ),
        (
            "hcom 0 1 same' [ i = 0 ↦ j. rfl ]",
            "hcom 0 1 (same' {a = one}) [ i = 0 ↦ j. rfl ]",
        ),
    ] {
        let text =
            format!("abbrev one : ℕ\none = suc zero\n\nt : 𝕀 → Eq one one\nt i = {written}\n");
        let (src, a) = ask(&text, Some("same'"));
        let all = edited(&src, &a.changes);
        assert_eq!(all.lines().last(), Some(&*format!("t i = {filled}")));
    }
}

/// Braces go before the dot of a projection, in parentheses with their head, and behind a tight projection that ends an argument.
#[test]
fn a_head_that_is_projected_from_gets_parentheses() {
    let pre = "record R (A : Type 0) : Type 0 where\n  x : A → A\n\nd : {A : Type 0} → R A\nd {A} = record { x = λ a. a }\n\n\
               g : {A : Type 0} → A → R A\ng {A} a = d {A = A}\n\ntwo : (ℕ → ℕ) → {B : Type 0} → B → B\ntwo f b = b\n\nt : ℕ\nt = ";
    for (written, filled) in [
        ("d.x zero", "(d {A = ℕ}).x zero"),
        ("scratch.T.d.x zero", "(scratch.T.d {A = ℕ}).x zero"),
        ("(d).x zero", "(d {A = ℕ}).x zero"),
        ("(g zero).x zero", "(g {A = ℕ} zero).x zero"),
        ("two d.x zero", "two (d {A = ℕ}).x {B = ℕ} zero"),
        ("two (g zero).x zero", "two (g {A = ℕ} zero).x {B = ℕ} zero"),
    ] {
        let (src, a) = ask(&format!("{pre}{written}\n"), None);
        let all = edited(&src, &a.changes);
        assert_eq!(all.lines().last(), Some(&*format!("t = {filled}")));
    }
}

#[test]
fn an_operator_in_operator_form_is_written_before_its_operands() {
    let (src, a) = ask("abbrev t : ℕ\nt = zero ⊕ suc zero\n", Some("⊕"));
    assert_eq!(
        after(&src, &a),
        "abbrev t : ℕ\nt = ◌⊕◌ {A = ℕ} (zero) (suc zero)\n"
    );
}

#[test]
fn each_operator_of_a_chain_is_asked_at_and_answered_for_alone() {
    let text = "abbrev t : ℕ\nt = zero ⊕ suc zero ⊕ zero\n";
    // (`infixl`: the second operator heads the whole, the first its left operand)
    let (src, a) = ask(text, Some("⊕ zero"));
    assert_eq!(a.fillings.len(), 1, "{:?}", a.fillings);
    assert_eq!(
        after(&src, &a),
        "abbrev t : ℕ\nt = ◌⊕◌ {A = ℕ} (zero ⊕ suc zero) (zero)\n"
    );
    let (src, a) = ask(text, Some("⊕ suc"));
    assert_eq!(a.fillings.len(), 1, "{:?}", a.fillings);
    assert_eq!(
        after(&src, &a),
        "abbrev t : ℕ\nt = (◌⊕◌ {A = ℕ} (zero) (suc zero)) ⊕ zero\n"
    );
    let (src, a) = ask(text, Some("t :"));
    assert_eq!(
        after(&src, &a),
        "abbrev t : ℕ\nt = ◌⊕◌ {A = ℕ} ((◌⊕◌ {A = ℕ} (zero) (suc zero))) (zero)\n"
    );
}

#[test]
fn two_applications_that_begin_at_one_byte_are_both_answered_for() {
    let (src, a) = ask("abbrev t : ℕ\nt = idf zero ⊕ idf zero\n", Some("t :"));
    assert_eq!(a.fillings.len(), 3, "{:?}", a.fillings);
    assert_eq!(
        after(&src, &a),
        "abbrev t : ℕ\nt = ◌⊕◌ {A = ℕ} (idf {A = ℕ} zero) (idf {A = ℕ} zero)\n"
    );
}

#[test]
fn a_comment_between_an_operators_operands_stays() {
    let (src, a) = ask(
        "abbrev t : ℕ\nt = zero -- left\n  ⊕ -- op\n  suc zero -- right\n",
        Some("⊕"),
    );
    assert_eq!(
        after(&src, &a),
        "abbrev t : ℕ\nt = ◌⊕◌ {A = ℕ} (zero) -- left\n  -- op\n  (suc zero) -- right\n"
    );
}

#[test]
fn an_edit_that_breaks_the_layout_costs_its_own_blank_only() {
    let text = "abbrev t : ℕ\nt = idf u where u : ℕ\n                u = zero\nabbrev v : ℕ\nv = idf zero\n";
    let (src, a) = ask(text, None);
    assert_eq!(a.stopped, None);
    assert!(
        edited(&src, &a.changes).ends_with("v = idf {A = ℕ} zero\n"),
        "{:?}",
        a.fillings
    );
    let mut broke = a
        .fillings
        .iter()
        .filter(|f| src[f.ask as usize..].starts_with("idf u"));
    let why = broke
        .next()
        .and_then(|f| f.outcome.as_ref().err())
        .map(Declined::kind);
    assert_eq!(why, Some("refused"), "{:?}", a.fillings);
}

#[test]
fn a_constructors_implicit_field_is_written() {
    let text = "data Vec : ℕ → Type 0 where\n  nil : Vec zero\n  \
                cons : {n : ℕ} → ℕ → Vec n → Vec (suc n)\n\nabbrev t : Vec (suc zero)\nt = cons zero nil\n";
    let (src, a) = ask(text, Some("cons zero"));
    assert!(
        after(&src, &a).ends_with("t = cons {n = zero} zero nil\n"),
        "{:?}",
        a.fillings
    );
    assert_eq!(a.fillings[0].blank, Blank::Field);
}

#[test]
fn an_operators_application_that_begins_with_the_operator_in_prefix_form_is_answered_for() {
    let (src, a) = ask("abbrev t : ℕ\nt = ◌⊕◌ zero zero ⊕ zero\n", Some("t :"));
    assert_eq!(a.fillings.len(), 2, "{:?}", a.fillings);
    assert_eq!(
        after(&src, &a),
        "abbrev t : ℕ\nt = ◌⊕◌ {A = ℕ} (◌⊕◌ {A = ℕ} zero zero) (zero)\n"
    );
}

#[test]
fn blanks_without_a_place_that_begin_at_one_byte_are_all_listed_and_asked_for_at_the_declaration() {
    let text = "infixl 20 ◌⊗◌\nabbrev ◌⊗◌ : ℕ → {A : Type 0} → A → ℕ\nn ⊗ a = n\n\nabbrev t : ℕ\nt = zero ⊗ zero ⊗ zero\n";
    let (src, a) = ask(text, None);
    let mine: Vec<_> = a.fillings.iter().filter(|f| f.of == "◌⊗◌").collect();
    assert_eq!(mine.len(), 2, "{:?}", a.fillings);
    assert!(
        mine.iter()
            .all(|f| src[f.ask as usize..].starts_with("t : ℕ")),
        "{mine:?}"
    );
}

#[test]
fn asked_at_a_blank_near_the_start_of_a_where_bound_clause_that_blank_is_answered_for() {
    let text = "abbrev averyverylongname : ℕ\naveryverylongname = go (idf zero)\n  where\n  go : ℕ → ℕ\n  go x = idf x\n";
    let (_, a) = ask(text, Some("idf x"));
    assert_eq!(a.fillings.len(), 1, "{:?}", a.fillings);
}

#[test]
fn a_written_blank_that_no_elaboration_reached_is_listed() {
    let (_, a) = ask("abbrev t : _\nt = _\n", None);
    let mine: Vec<_> = (a.fillings.iter())
        .filter(|f| f.at.start as usize >= PRE.len())
        .map(|f| f.outcome.as_ref().map_err(Declined::kind))
        .collect();
    assert_eq!(
        mine,
        [Err("unadmitted"), Err("unadmitted")],
        "{:?}",
        a.fillings
    );
}

#[test]
fn a_name_that_begins_an_operand_answers_for_itself_only() {
    let (_, a) = ask("abbrev t : ℕ\nt = idf zero ⊕ zero\n", Some("idf"));
    let heads: Vec<&str> = a.fillings.iter().map(|f| f.of.as_str()).collect();
    assert_eq!(heads, ["idf"]);
}

#[test]
fn the_place_to_ask_at_is_the_blank_the_head_or_the_operator() {
    let text = "abbrev t : ℕ\nt = idf zero ⊕ idf {A = _} zero\n";
    let (src, a) = ask(text, Some("t :"));
    let asked: Vec<&str> = (a.fillings.iter())
        .map(|f| {
            src[f.ask as usize..]
                .split_whitespace()
                .next()
                .unwrap_or_default()
        })
        .collect();
    assert_eq!(asked, ["idf", "⊕", "_}"]);
}

#[test]
fn a_name_of_the_same_module_block_is_written_without_the_blocks_parameters() {
    let text = "mod _ {X : Type 0} (x0 : X) where\n  abbrev cst : X\n  cst = x0\n\n  \
                abbrev u : Eq cst cst\n  u = same {A = X} _\n";
    let (src, a) = ask(text, Some("_\n"));
    assert!(
        after(&src, &a).ends_with("u = same {A = X} cst\n"),
        "{:?}",
        a.fillings
    );
}

/// A solution that mentions an abstract definition is written with the definition's name. It makes no difference whether
/// the blank stands under an `unfolding` line that unfolds the definition. (The driver elaborates the file again with each
/// text written in, and declines a text with which the file does not come out as before.)
#[test]
fn a_definition_that_unfolds_where_the_blank_stands_is_written_by_its_name() {
    let f = "f : ℕ → ℕ\nf x = suc x\n\n";
    let g: &str = &format!("{f}g : ℕ → ℕ\nunfolding f\ng x = f x\n\n");
    for (before, claim, line, text) in [
        (f, "Eq (f zero) (suc zero)", "unfolding f\n", "f zero"),
        (f, "Eq (f zero) (f zero)", "unfolding f\n", "f zero"),
        // (where nothing unfolds it)
        (f, "Eq (f zero) (f zero)", "", "f zero"),
        (g, "Eq (g zero) (suc zero)", "unfolding g\n", "g zero"),
        // (what `g`'s own line names unfolds with it)
        (g, "Eq (f zero) (g zero)", "unfolding g\n", "f zero"),
    ] {
        let p = |body: &str| format!("{before}p : {claim}\n{line}p = {body}\n");
        let (src, a) = ask(&p("same'"), Some("same'"));
        let written = format!("same' {{a = {text}}}");
        assert_eq!(after(&src, &a), p(&written), "{:?}", a.fillings);
    }
}

/// The same holds for a function of a `mutual` block, and for a definition of the `mod _` block that the blank stands
/// in, which is written without the block's parameters. (Under an `unfolding` line a proof stands before those parameters
/// in the blank's context.)
#[test]
fn so_is_a_function_of_a_mutual_block_and_a_definition_of_the_same_module_block() {
    let block = "mutual\n  data E : Type 0 where\n    e0 : E\n    e1 : O → E\n  data O : Type 0 where\n    o1 : E → O\n\n\
                 mutual\n  ev : E → ℕ\n  ev e0 = zero\n  ev (e1 o) = suc (od o)\n  od : O → ℕ\n  od (o1 e) = suc (ev e)\n\n";
    let p =
        |body: &str| format!("{block}p : Eq (od (o1 e0)) (suc zero)\nunfolding ev\np = {body}\n");
    let (src, a) = ask(&p("same'"), Some("same'"));
    let written = p("same' {a = od (o1 e0)}");
    assert_eq!(after(&src, &a), written, "{:?}", a.fillings);
    let q = |body: &str| {
        format!(
            "mod _ (k : ℕ) where\n  h : ℕ → ℕ\n  h x = k\n\n  q : Eq (h zero) k\n  unfolding h\n  q = {body}\n"
        )
