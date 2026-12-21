


















            "let",
            "where",
            format!("t : {goal}\nt = let q : ℕ = zero in {nest}\n"),
            format!("t : {goal}\nt = {nest}\n  where\n    q : ℕ\n    q = zero\n"),
        "\
        (
        (
        ("λ", format!("t : ℕ → {goal}\nt = λ q. {nest}\n")),
        ),
        ),
        [8, 12, 16, 20].map(|links| elaboration(&checked(asks(links)), "t"));
        args = vec!["A"; links].join(" → "),
        assert!(under < 2 * bare, "{what}: {under} against {bare}");
        body = format!("ask h{i} (λ x{i}. {body})");
        fs = each(&|i| format!("(f{i} : I → A) (h{i} : Ans f{i})")),
        let under = elaboration(&checked(format!("{pre}{text}")), "t");
        nest = format!("ask (λ x{i}. twice ({nest}))");
    (c.decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no declaration {name}"))
    )
    ] {
    assert!(sixteen < 5 * eight, "{eight} {sixteen}");
    assert!(twenty < 4 * twelve, "{twelve} {twenty}");
    assert_eq!(d.status, Status::Admitted, "{name}: {:?}", d.errors);
    d.steps.elaboration
    for (what, text) in [
    for i in (0..depth).rev() {
    for i in (0..links).rev() {
    format!(
    let [eight, twelve, sixteen, twenty] =
    let bare = elaboration(&checked(format!("{pre}t : {goal}\nt = {nest}\n")), "t");
    let d = decl(c, name);
    let depth = 20;
    let each = |f: &dyn Fn(usize) -> String| (0..links).map(f).collect::<Vec<_>>().join(" ");
    let goal = format!("G ({}zero{})", "suc (".repeat(depth), ")".repeat(depth));
    let mut body = format!("done (Q {})", each(&|i| format!("x{i}")));
    let mut nest = "zero".to_string();
    let pre = "\
    mk : Says Post
    super::with_large_stack(move |_| check_file(&src, antt_terms::StackBudget::UNLIMITED))
    }
    }
    }
  ask : {{f : I → A}} {{Post : A → I → Res → Type 0}} → Ans f → ((x : A) → Says (Post x)) → Says (λ a. Post (f a) a)
  ask h k = mk
  both : A → B → And A B
  data Says (Post : I → Res → Type 0) : Type 1 where
  done : (P : Res → Type 0) → Says (λ a r. P r)
  done P = mk
  mk : ((x : ℕ) → P x) → Ask P
  suc : ℕ → ℕ
  t : N
  t = test ({body})
  test : {{Post : I → Res → Type 0}} → Says Post → N
  test w = z
  z : N
  zero : ℕ
",
";
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A metavariable is applied to the whole context that it was made in. Where its solution drops an argument, and the call comes to stand
//! A solved metavariable's solution is recorded over its support (spec §5.9).
//! an inferred argument they doubled with each level.
//! in another solution that is applied, the dead argument is a term, which can hold such calls itself. In a nest of calls each with
/// `Post` to be inferred, and states its type by `Post (f a) a`. `t` is a nest of `links` of them.
/// A nest against a goal that computes, under a binder that the term itself opens and nothing uses: a `let`, a `λ`, a `where` function beside
/// it. Bare it took 11,710 steps at depth 20. Under any of the three it took 120,000 at 12 and 1.8 M at 16: twice as much for each level.
/// The elaboration steps of `name`, which is admitted.
/// The nest does not double with each link: it grows about with the square of the links, as the text does (each link adds two parameters to the module).
/// The shape of a contract's reading in a program logic: each `ask` leaves `f` and
abbrev G : ℕ → Type 0
ask : {P : ℕ → Type 0} → ((x : ℕ) → P x) → Ask P
ask f = mk f
data And (A B : Type 0) : Type 0 where
data Ask (P : ℕ → Type 0) : Type 0 where
data N : Type 0 where
data ℕ : Type 0 where
fn a_binder_that_nothing_uses_does_not_make_a_nest_dear() {
fn a_nest_of_calls_with_inferred_arguments_does_not_double() {
fn asks(links: usize) -> String {
fn checked(src: String) -> Checked {
fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
fn elaboration(c: &Checked, name: &str) -> u64 {
G (suc k) = Ask (λ x. And (G k) (G k))
G zero = ℕ
mod _ (I Res A : Type 0) (Ans : (I → A) → Type 0) {fs} (Q : {args} → Res → Type 0) where
twice : {T : Type 0} → T → And T T
twice a = both a a
use crate::session::{Checked, DeclReport, Status, check_file};
}
}
}
}
}
}
