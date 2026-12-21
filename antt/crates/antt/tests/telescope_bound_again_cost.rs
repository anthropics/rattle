







            "56 more `elim` expressions after 2,048 `let`s hold {} bytes of the task's value store more (bound 16 MB; 12.3 MB when set; 20.5 MB with a part of the environment copied at each leaf)",
            "a nest of tuple patterns 50 deep peaked at {peak} bytes of its task's value store (bound 30 MB; 9.1 MB when set, 116 MB with an environment made anew for each entry bound again)"
            "lists matched 40 deep beneath a circle peaked at {peak} bytes of the task's value store (bound 150 MB; 70 MB when set, 340 MB with an environment made anew for each parameter)"
            &lists_beneath_a_circle(40),
            antt_terms::StackBudget::UNLIMITED,
            assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
            d.memory.elaboration_peak_bytes
            let c = check_file_with(&elims_after_lets(elims, lets), CheckOptions::on(stack));
            let d = c.decls.iter().find(|d| d.name == "f").expect("f");
            many.saturating_sub(few)
            many.saturating_sub(few) < 16_000_000,
            peak < 150_000_000,
            peak < 30_000_000,
            src += &format!("u {circle} {} = zero\n", list(k, "nil"));
        "  {}true{}\n",
        "(u , ".repeat(depth),
        ")".repeat(depth)
        ")".repeat(depth),
        ")".repeat(elims)
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Bool : Type 0 where\n  true false : Bool\n\nand : Bool → Bool → Bool\nand true b = b\nand false b = false\n\nidN : ℕ → ℕ\nidN a = a\n\nf : ℕ → Bool\nf x0 =\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Bool : Type 0 where\n  true false : Bool\n\ndata U : Type 0 where\n  u : U\n\nabbrev deep : {}U{} → Bool → ℕ\ndeep {}u{} true = zero\ndeep p false = zero\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata L : Type 0 where\n  nil : L\n  cons : ℕ → L → L\n\ndata S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\nabbrev u : S¹ → L → ℕ\n",
        "U × (".repeat(depth),
        );
        );
        );
        );
        // (12.3 MB in the test profile, nearly all of it `env_with`'s copies; 20.5 MB with the entries in common copied
        // 4,873 MB)
        // 70 MB in the test profile, 340 MB with an environment for each parameter (the whole process in a release build, at 80 deep: 787 MB
        // 9.1 MB in the test profile, 116 MB with an environment for each entry (in a release build 5.7 MB and 70.1 MB; at 150 deep 104 MB and
        // and 4,945 MB)
        // at each leaf too. Whoever cures `env_with` lowers the bound, or it guards nothing.)
        assert!(
        assert!(
        assert!(
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        eprintln!("after 2,048 lets: 64 elims: {many} bytes; 8 elims: {few}");
        for k in 0..depth {
        format!("and {one} (").repeat(elims),
        format!("{heads}{end}{}", ")".repeat(k))
        let (many, few) = (peak(64, 2_048), peak(8, 2_048));
        let c = check_file(
        let c = check_file(&nest(50), antt_terms::StackBudget::UNLIMITED);
        let d = c.decls.iter().find(|d| d.name == "deep").expect("deep");
        let d = c.decls.iter().find(|d| d.name == "u").expect("u");
        let heads: String = (0..k).map(|i| format!("(cons a{i} ")).collect();
        let peak = d.memory.elaboration_peak_bytes;
        let peak = d.memory.elaboration_peak_bytes;
        let peak = |elims, lets| {
        src += &format!("  let x{k} = idN x{} in\n", k - 1);
        src += &format!("u {circle} {} = zero\n", list(depth, "xs"));
        }
        };
    )
    );
    );
    );
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|stack| {
    for circle in ["base", "(loop i)"] {
    for k in 1..=lets {
    format!(
    let list = |k: usize, end: &str| {
    let mut src = String::from(
    let mut src = String::from(
    let one = "(elim x0 [ zero ↦ true | suc zero ↦ false | suc (suc j) ↦ true ])";
    src
    src
    src += &format!(
    }
    }
    });
    });
    });
    };
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `Moving`). Made anew for each entry, those environments would take entries × the context's length in values, which no step counts. In a
//! Cost guard: where the clause compiler binds a telescope again, entry by entry (a match's motive, an untupling, a lift, a hypothesis
//! nest of tuple patterns with a constructor at every level both grow with the depth at every match.
//! presented at a point), it reads each entry's type in the context's environment with the entries bound so far replaced (`clauses::lower`,
/// 4.7), so it still grows with the `let`s.
/// `elims` `elim` expressions that aren't flat (a case matches two constructors deep), after `lets` `let`s that none of them mentions.
/// `u : S¹ → L → ℕ` by clauses: `base` and `loop i`, each against lists matched `cons a0 (cons a1 …)` up to `depth` deep. Beneath `loop i` the
/// A leaf of an `elim` expression that isn't flat copies no part of the environment to find what its case is applied to.
/// A nest `depth` deep of a type with one constructor, matched at every level in one clause; a second clause names the pair whole.
/// induction hypothesis of each match on the list is a path in `i`, which the compiler states again as a function of its parameters:
/// still copies the environment where it evaluates a term with a few entries replaced (`clauses::lower::env_with`; known fault
/// up to `depth` of them, few with a type that mentions another.
/// What 56 such expressions hold after 2,048 `let`s is bounded here. The clause compiler
fn a_hypothesis_is_presented_at_a_point_over_one_environment() {
fn a_leaf_of_a_match_copies_no_part_of_the_environment() {
fn a_telescope_is_bound_again_over_one_environment() {
fn elims_after_lets(elims: usize, lets: usize) -> String {
fn lists_beneath_a_circle(depth: usize) -> String {
fn nest(depth: usize) -> String {
use antt_elab::session::{CheckOptions, Status, check_file, check_file_with};
}
}
}
}
}
}
