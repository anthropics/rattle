






















            "axiom f{j} : ℕ → ℕ\naxiom other{j} : (a b c : ℕ) → Lt a b → Even (f{j} c)\naxiom near{j} : (a b : ℕ) → Lt a b → Le (f{j} a) (f{j} b)\n"
            "{chain}\nit : {c} (suc (suc zero))\nit = search {ALL}"
         axiom Odd : ℕ → Type 0\naxiom dear : (n : ℕ) → Far ({many}) → Odd n\n\n"
         {}\nit : (a b : ℕ) → Le a b\nit a b = search (left, right, both{})\n",
        "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\nabbrev Far : ℕ → Type 0\nFar zero = ℕ\nFar (suc n) = Far n\n\n\
        "it : (a b : ℕ) → Le a b → Le a b\nit a b p",
        "it : (a b : ℕ) → Lt a b → AtMost a b\nit a b p",
        "it : (a b : ℕ) → Lt a b → Le a b\nit a b p",
        "it : Even (suc (suc zero))\nit",
        "{PRE}
        "{PRE}\naxiom le-refl : (a : ℕ) → Le a a\n\nit : (x : ℕ) → {goal}\nit x = search le-refl parts 0\n"
        "{PRE}\naxiom left : (a b : ℕ) → Le (suc a) b → Le a b\naxiom right : (a b : ℕ) → Le a (suc b) → Le a b\naxiom both : (a b : ℕ) → Le (suc a) (suc b) → Le a b\n\
        "{two} steps with the two lemmas that serve, {all} with three more"
        (d.status, d.steps.elaboration)
        )
        ))
        .map(|i| (format!("Q {} zero → ", long(i)), format!(" h{i}")))
        .unzip();
        // (a hypothesis closes the goal outright; the goals met are `Even …`; `Le`; a goal under a definition that unfolds to what a lemma ends in)
        // measured: 177,900. Made anew at each trial: 1,210,805.
        // measured: 190,797. Tried again each time: 590,677.
        // measured: 86,264. With every lemma opened anew at every goal: 248,862.
        all < 2 * two,
        asked(&format!(
        assert!(d.steps.elaboration < 120_000, "{:?}", d.steps);
        assert!(d.steps.elaboration < 300_000, "{:?}", d.steps);
        assert!(d.steps.elaboration < 390_000, "{:?}", d.steps);
        assert!(steps < 20_000, "{it}: {steps} steps");
        assert_eq!(d.errors[0].kind, ElabErrorKind::NoProofFound);
        assert_eq!(d.errors[0].kind, ElabErrorKind::NoProofFound);
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        assert_eq!(d.status, Status::Rejected);
        assert_eq!(status, Status::Admitted);
        assert_eq!(status, Status::Admitted, "{it}");
        declared.collect::<String>(),
        format!(
        format!("Le ({long}) ({long}) × ({rest})")
        let (status, steps) = asked(&format!("it : Even ({n})\nit = search {list} depth 30"));
        let (status, steps) = asked(&format!("{dear}{it} = search {all}"));
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let c = check_file(src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "grows")).expect("a report");
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        let n = format!("{}zero{}", "suc (".repeat(40), ")".repeat(40));
        listed.collect::<String>()
        long(30)
        number(300),
        steps
    );
    );
    );
    );
    );
    ] {
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |_| {
    assert!(
    assert_eq!([at("C7").0, at("C8").0], [Status::Admitted; 2]);
    assert_eq!(asked(&text).0, Status::Rejected);
    for it in [
    let (hypotheses, names): (String, String) = (0..20)
    let (two, all) = (steps("(even-suc-suc, even-zero)"), steps(ALL));
    let all = ALL.replace(')', ", dear)");
    let at = |c: &str| {
    let chain = "abbrev C1 : ℕ → Type 0\nC1 n = Even n\n\nabbrev C2 : ℕ → Type 0\nC2 n = C1 n\n\nabbrev C3 : ℕ → Type 0\nC3 n = C2 n\n\nabbrev C4 : ℕ → Type 0\nC4 n = C3 n\n\nabbrev C5 : ℕ → Type 0\nC5 n = C4 n\n\nabbrev C6 : ℕ → Type 0\nC6 n = C5 n\n\nabbrev C7 : ℕ → Type 0\nC7 n = C6 n\n\nabbrev C8 : ℕ → Type 0\nC8 n = C7 n\n";
    let dear = format!(
    let declared = (0..40).map(|j| {
    let goal = (0..4).fold(format!("Even ({long})"), |rest, _| {
    let listed = (0..40).map(|j| format!(", other{j}, near{j}"));
    let long = (0..300).fold("x".to_string(), |t, _| format!("suc ({t})"));
    let long = |n: usize| format!("(long far ({}))", number(n));
    let many = format!("{}suc zero{}", "dbl (".repeat(20), ")".repeat(20));
    let number = |n: usize| (0..n).fold("zero".to_string(), |t, _| format!("suc ({t})"));
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!("{PRE}\n{text}\n");
    let src = r#"infix 4 ◌≡◌
    let steps = |list: &str| {
    let text = format!("it : (a b : ℕ) → Le a b → Lt a b\nit a b p = search {ALL}");
    }
    })
    });
    });
    });
    });
    });
    });
    };
    };
  end : ℕ → L
  more : L → L
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  zero : ℕ
  zero : ℕ
"#;
"#;
",
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
-- the fact's type has one argument here, and two under i = 0: the side condition's goal is a function type, so every lemma is tried
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a call of `search L` pays for its list (spec §4.13, "What a set costs"), end to end.
/// A lemma that no goal may fit is opened and no more: `dear`'s last argument has a type that takes a million steps to compute.
/// axiom's application, is a call too: so `C7` stands behind 8, and `C8` behind 9.)
/// For `simp` and `rw` the question is asked at once, in the form's context. A side condition is asked where a place stands, which may be under a face, and there a listed fact's
/// No lemma of the list turns `Le` into `Lt`.
/// search meets some hundreds of goals.
/// The heads are taken call by call. A goal that comes to what it is at last through more than 8 calls, one the unfolding of the other, is held against every lemma. (`Even n`, an
/// The status of `it`, which `text` declares, and the steps of its elaboration.
/// type may take more arguments than it did: `w : (n : ℕ) → p n i` takes one, and two under `i = 0`. (Asked late, the two counts differed.)
/// With a long list, a lemma that does not fit costs a goal little: forty end in another statement, and forty in the goal's at other arguments. Three always fit, so the
/// With a short list, a lemma that fits none of a long search's goals does not have each of them pay.
abbrev AtMost : ℕ → ℕ → Type 0
abbrev far : ℕ
abbrev long : ℕ → ℕ → L
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
AtMost a b = Le a b
axiom again : (l : L) → G l → G l
axiom by : (l : L) (m : ℕ) → Q l m → G l
axiom Cond : ℕ → Type 0
axiom eq2 : (n : ℕ) → (ℕ → Cond n) → f n ≡ g n
axiom Even : ℕ → Type 0
axiom even-suc-suc : (n : ℕ) → Even n → Even (suc (suc n))
axiom even-zero : Even zero
axiom f : ℕ → ℕ
axiom G : L → Type 0
axiom g : ℕ → ℕ
axiom Le : ℕ → ℕ → Type 0
axiom le-of-lt : (a b : ℕ) → Lt a b → Le a b
axiom le-trans : (a b c : ℕ) → Le a b → Le b c → Le a c
axiom Lt : ℕ → ℕ → Type 0
axiom lt-trans : (a b c : ℕ) → Lt a b → Lt b c → Lt a c
axiom Q : L → ℕ → Type 0
axiom Q : ℕ → Type 0
axiom R : ℕ → Type 0
const ALL: &str = "(le-trans, le-of-lt, lt-trans, even-suc-suc, even-zero)";
const PRE: &str = r#"data ℕ : Type 0 where
data L : Type 0 where
data ℕ : Type 0 where
far = {}
fn a_call_that_no_search_proves_is_refused() {
fn a_fact_of_simp_is_asked_in_the_forms_context() {
fn a_goal_behind_many_calls_is_held_against_every_lemma() {
fn a_lemma_that_does_not_fit_costs_a_failing_search_little() {
fn a_lemma_that_fits_no_goal_of_a_long_search_costs_it_little() {
fn a_record_goal_with_long_fields_stays_cheap() {
fn asked(text: &str) -> (Status, u64) {
fn hypotheses_that_nearly_close_a_premise_stay_cheap() {
fn premises_are_asked_only_of_the_lemmas_that_a_goal_may_fit() {
grows : (i : 𝕀) (p : (n : ℕ) → (ℕ → Cond n) ≡ Q n) (w : (n : ℕ) → p n i) (P : ([ i = 0 ] → ℕ) → Type 0) → P ([ i = 0 ↦ g zero ]) → P ([ i = 0 ↦ f zero ])
grows i p w P h = simp (eq2, w) h
it : {hypotheses}G {}
it{names} = search (by, again)
long (suc n) x = more (long n x)
long zero x = end x
use crate::elab::error::ElabErrorKind;
use crate::session::{Status, check_file};
}
}
}
}
}
}
}
}
}
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
