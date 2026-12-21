







            "[needs a calm machine] {what}: {took:?}"
            "a chain of projections, a path applied and an argument, which wants the types: the prefix is read again at every frame"
            "abbrev {n} : (n : ℕ) (A : Type 0) → T n A → A\n{n} zero A x = x.f\n{n} (suc n) A x = {n} n A ({n} n (T n A) x)\n\n"
            "abbrev {n} : ℕ → Bits → ℕ → Tree\n{n} zero w v = leaf w v\n{n} (suc n) w v = node ({n} n (o w) v) ({n} n (i w) v)\n\n"
            "p13",
            "p5",
            "six projections, each of the last of 63 fields: two short loops, one inside the other"
            .unwrap_or_else(|| panic!("`test` is not in the report: {:?}", checked.stopped));
            concat!($family, ": ", $what),
            include_str!(concat!("steps_bound_time/", $family, "-large.antt")),
            include_str!(concat!("steps_bound_time/", $family, "-small.antt")),
            took.as_secs() < 30,
        "abbrev Goal : ℕ → ℕ → ℕ → Type 0\n",
        "abbrev T : ℕ → Type 0 → Type 0\nT zero A = Box A\nT (suc n) A = T n (T n A)\n\n",
        "data Bits : Type 0 where\n  e : Bits\n  o : Bits → Bits\n  i : Bits → Bits\n\n",
        "data Tree : Type 0 where\n  leaf : Bits → ℕ → Tree\n  node : Tree → Tree → Tree\n\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nrecord Box (A : Type 0) : Type 0 where\n  f : A\n\n",
        "test x = (refl, refl, refl)\n",
        &format!("abbrev test : (x : ℕ → T {d} ℕ) → Goal (go {d} ℕ (x zero)) (go' {d} ℕ (x zero)) (go'' {d} ℕ (x zero))\n"),
        &format!("Goal a b c = Id ℕ a b × Id ℕ c b × Id Tree (tree {k} e a) (tree' {k} e c)\n\n"),
        &go("go"), &go("go'"), &go("go''"), &tree("tree"), &tree("tree'"),
        (
        )
        )
        )
        ),
        ),
        );
        admitted_soon(what, large.into());
        admitted_soon(what, small.into());
        assert!(
        assert_eq!(d.status, Status::Admitted, "{what}: {:?}", d.errors);
        format!(
        format!(
        let began = std::time::Instant::now();
        let checked = check_file_with(&src, CheckOptions::under(limits));
        let d = (checked.decls.iter().find(|d| d.name == "test"))
        let limits = Limits::on(stack).with_max_steps(1_000_000);
        let took = began.elapsed();
        pair!(
        pair!(
        pair!("l1", "a reference at 400 levels"),
        pair!("l3", "24 levels, each the maximum of 24"),
        pair!("l4", "one level, the maximum of 300"),
        pair!("l6", "a universe at the maximum of 100 levels"),
        pair!("p15", "projections out of a record of 500 parameters"),
        pair!("p18", "applications of extension types of 63 dimensions"),
        pair!("p7", "a chain of path applications"),
    ($family:literal, $what:literal) => {
    .concat()
    [
    ]
    ] {
    admitted_soon("projections", projections(13, 13));
    admitted_soon("projections", projections(8, 8));
    antt_terms::with_large_stack(move |stack| {
    for (what, small, large) in [
    format!("({}zero{})", "suc (".repeat(k), ")".repeat(k))
    let (d, k) = (numeral(d), numeral(k));
    let go = |n: &str| {
    let tree = |n: &str| {
    }
    })
    };
    };
    };
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! 1,000,000. Which loop each is for is said at its name below. p5, p13 and p15 were changed by hand so that
//! invites a checker to go over something long, again and again, for no step. Elaboration and the kernel admit each, and soon.
//! p5's large text is one level deeper since no spine is copied.
//! The limits bound a task's TIME, for SURFACE texts. Each text here stays inside its step limit and
//! The texts under `steps_bound_time/` are made by a generator for a step limit of
//! their loops still run: a last argument wants the types, and `K` names every earlier field.
/// A chain of 2^d projections on a call of a variable (on the variable itself it is one node), made by three copies of one recursion, and compared at
/// the 2^k leaves of a tree whose leaves each carry their own path, so that no two are one judgment.
/// Under a limit of 1,000,000 steps elaboration and the kernel admit `test`, and soon.
fn a_long_chain_of_projections_compared_again_and_again_is_admitted_soon() {
fn admitted_soon(what: &'static str, src: String) {
fn numeral(k: usize) -> String {
fn projections(d: usize, k: usize) -> String {
fn the_red_teams_texts_are_admitted_soon() {
macro_rules! pair {
use antt_elab::session::{CheckOptions, Status, check_file_with};
use antt_terms::store::Limits;
}
}
}
}
}
}
