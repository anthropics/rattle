













             abbrev clause : (ℕ → ℕ → Type 0) → ℕ → L → ℕ → ℕ → Type 0\nclause Q a r k m = Q a k × Q a m\n\n\
             abbrev spec : L → (ℕ → ℕ → Type 0) → ℕ → ℕ → Type 0\nspec r Q v = {spec}\n\n\
             t : (Q : ℕ → ℕ → Type 0) (κ : L) (v : ℕ) (H : {arrows}L → Type 0 → (ℕ → Type 0) → Type 0)\n  \
             → H {vs}(none 10) (K (app κ ten)) (spec (app κ ten) Q v)\nt Q κ v H h = h\n"
             → H {vs}ten (K (none 3)) (spec (app nil ten) Q v)\n  \
            "t : (κ κ' : L) → P (wrap (ref κ big)).lives → P (wrap (ref {to} big)).lives\nt = λ κ κ' x. x\n"
            "t : {binders} → {from} → {to}\nt = λ {names} x. {body}\n"
            "{BOTH}abbrev ten : L\nten = none 10\n\nabbrev K : L → Type 0\nK _ = ℕ\n\n\
            .collect();
            .map(|b| b.split(' ').next().expect("a name"))
         abbrev clause : (ℕ → ℕ → Type 0) → ℕ → ℕ → ℕ → ℕ → ℕ → Type 0\nclause Q a _ r k m = Q r k × Q a m\n\n\
         abbrev late : H → L\nlate x = elim big.lives as (λ _. H → L) [ nil ↦ λ _. nil | cons _ _ ↦ λ _. nil ] x\n\n\
         abbrev slow : ℕ → H\nslow zero = h\nslow (suc n) = slow n\n\n\
         abbrev spec : ℕ → (ℕ → ℕ → Type 0) → ℕ → ℕ → Type 0\nspec r Q v = {spec}\n\n\
         t : (Q : ℕ → ℕ → Type 0) (κ v : ℕ) (H : {arrows}(ℕ → Type 0) → Type 0)\n  \
         t : (κ : L) → P (late (elim κ as (λ _. H) [ nil ↦ h | cons _ _ ↦ h ])) → P (late (slow 30))\nt κ x = x\n",
         → H {vs}(spec κ Q v) → H {vs}(spec zero Q v)\nt Q κ v H h = let y : H {vs}(spec zero Q v) = h in y\n"
        "(r : Row)",
        "P (dear (app (via r.lives) nil))",
        "record One : Type 0 where\n\nabbrev H : Type 0\nH = hcom 0 1 One [ ]\n\naxiom h : H\n\n\
        "{BOTH}abbrev forty : L\nforty = none 40\n\nabbrev first : ℕ → L → ℕ\nfirst a _ = a\n\nabbrev K : L → ℕ\nK x = first zero x\n\n\
        &stuck.replace('κ', "r.lives"),
        ));
        ));
        ));
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(steps < SHORT, "{from}, {body}: {:?}", t.steps);
        assert!(t.steps.kernel < 2 * SHORT, "{idle}: {:?}", t.steps);
        assert_eq!(t.status, Status::Admitted, "{from}: {:?}", t.errors);
        assert_eq!(t.status, Status::Admitted, "{idle}: {:?}", t.errors);
        assert_eq!(t.status, Status::Rejected, "{to}");
        c.decls.into_iter().find(|d| d.name == "t").expect("t")
        format!("(both ({}) {rest})", clause(k))
        let (names, body) = (names.join(" "), body.replace("TO", to));
        let (vs, arrows) = ("v ".repeat(idle), "ℕ → ".repeat(idle));
        let at = |list| format!("(wrap (ref {list} {row})).D");
        let c = check_file(&text, stack);
        let names: Vec<&str> = (binders.split('(').skip(1))
        let steps = t.steps.elaboration + t.steps.kernel;
        let t = report(&format!(
        let t = report(&format!(
        let t = report(&format!(
        short("(κ : L)", &at("nil"), &at("κ"));
        short("(κ : L)", &at("κ"), &at("nil"));
    (0..n).rev().fold("(Q v)".to_string(), |rest, k| {
    ));
    );
    );
    abbrev add : ℕ → ℕ → ℕ\nadd zero n = n\nadd (suc m) n = suc (add m n)\n\n\
    abbrev app : L → L → L\napp nil ys = ys\napp (cons x xs) ys = cons x (app xs ys)\n\n\
    abbrev big : Row\nbig = record { D = ℕ; lives = none (mul 50 50) }\n\n\
    abbrev dear : L → L\ndear xs = app big.lives xs\n\n\
    abbrev ends : L → L\nends xs = app xs nil\n\nabbrev via : L → L\nvia xs = ends xs\n\n\
    abbrev mul : ℕ → ℕ → ℕ\nmul zero n = zero\nmul (suc m) n = add n (mul m n)\n\n\
    abbrev none : ℕ → L\nnone zero = nil\nnone (suc n) = app (none n) nil\n\n\
    abbrev over : Row → Row\nover r = record { D = r.D; lives = app big.lives r.lives }\n\n\
    abbrev ref : L → Row → Row\nref κ r = record { D = r.D → r.D; lives = app κ r.lives }\n\n\
    abbrev wrap : Row → Row\nwrap r = record { D = r.D; lives = r.lives }\n\n\
    antt_terms::with_large_stack(move |stack| {
    assert!(t.steps.elaboration < 2 * SHORT, "{:?}", t.steps);
    assert!(t.steps.kernel < SHORT, "{:?}", t.steps);
    assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
    assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
    axiom P : L → Type 0\n\n";
    for body in ["x", "let y : TO = x in y"] {
    for idle in 0..8 {
    for row in ["big", "(over big)"] {
    for to in ["nil", "κ'"] {
    let (vs, arrows) = ("v ".repeat(13), "ℕ → ".repeat(13));
    let spec = clauses(13, |k| format!("clause Q v v (K ({stuck})) {k}"));
    let spec = clauses(22, |k| format!("clause Q v r {k}"));
    let stuck = "elim r as (λ _. L) [ zero ↦ forty | suc _ ↦ nil ]";
    let stuck = "P (dear (app (app κ nil) nil))";
    let t = report(
    let t = report(&format!(
    let text = format!("{PRE}{t}");
    record Row : Type 1 where\n  D : Type 0\n  lives : L\n\n\
    short(
    short("(κ : L)", stuck, "P (dear (app (via κ) nil))");
    }
    }
    }
    }
    })
    })
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Inside an attempt on two calls, a closed call that stands against a term stuck on a variable is not computed to its end; a call that names the variable is.
/// `big.lives` takes far more than `SHORT` steps to come to `nil`, and `dear` computes it before it looks at its argument.
/// `both` names its rest twice, so the cost doubles with each clause if a failure is remembered, or not, at the wrong place.
/// `n` clauses, each made by `clause` of its number.
/// `t`, admitted in few steps, by the kernel and (under a `let`, which keeps the comparison) by the elaborator.
/// At a formal composite of a type with one element the closed call equals the stuck term, so the attempt on `late` holds.
/// One call meets a new stuck term in each clause, and is paid for once.
/// The attempt on `dear` holds, so `dear` is not unfolded.
/// The first refusal is remembered, also where the call was unfolded before, against its own body. The idle arguments move where the in-place allowance ends.
const BOTH: &str = "abbrev both : (ℕ → Type 0) → (ℕ → Type 0) → ℕ → Type 0\nboth A R m = (x : ℕ) → A x → R x → R (suc m)\n\n";
const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata L : Type 0 where\n  nil : L\n  cons : ℕ → L → L\n\n\
const SHORT: u64 = 2_000;
fn a_call_that_names_the_variable_is_computed() {
fn a_field_that_the_projection_drops_is_not_computed() {
fn a_later_refusal_costs_nothing() {
fn a_type_with_an_eta_rule_to_come_is_left_alone() {
fn clauses(n: usize, clause: impl Fn(usize) -> String) -> String {
fn report(t: &str) -> DeclReport {
fn short(binders: &str, from: &str, to: &str) {
fn the_first_refusal_is_remembered() {
fn what_differs_is_refused() {
use antt_elab::session::{DeclReport, Status, check_file};
}
}
}
}
}
}
}
}
}
