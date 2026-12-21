// Modified by Anthropic, 2026-12-13

//! A scaling guard for metavariable solutions (smalltt's nested-pairs asymptotics
//! are linear: a guard against accidental exponential
//! meta solutions), stated in kernel STEPS, not seconds: the
//! step counts a declaration's elaboration task and its kernel check take
//! (`DeclReport::steps`, the same number on every machine and every run), so the guard is exact
//! where a wall-clock bound would have to be loose enough for a loaded test host. What steps
//! see is the kernel-visible part of elaboration — every evaluation, conversion (unification
//! runs through the kernel's conversion with a flex handler) and read-back the elaborator asks
//! for; the unifier's own passes over its arena (zonking, scope and occurs checks, the
//! metavariable context's bookkeeping) charge no steps and are covered only in that they follow
//! counted read-backs of proportional size. A blow-up confined to those passes would not show
//! here; the loose wall-clock backstop at the end exists for that and only that.
//!
//! The program is András Kovács's `pairTest` from smalltt's `bench/asymptotics` in antt's
//! surface language (`bench/cross/gen_elab.py` writes the same text for the cross-system runs): `x₀ = tt`,
//! `xₖ₊₁ = dup xₖ` with `dup : {A : Type ℓ} → A → Pair A A`, so `dup`'s implicit at depth k is solved to
//! `Pair` of the previous solution twice — written out, a term of size 2ᵏ. It is linear because
//! solved metavariables are glued heads like definitions and chained solutions
//! are admitted once each as auxiliary definitions (s5 §5.7): measured at depths
//! 64/128/256/512, elaboration 2453/4885/9749/19477 steps and kernel 6428/10844/19676/37340 —
//! exact arithmetic progressions (38 and 69 a level over constants of 21 and 2012). The guard
//! reads the depths 64, 128, 256 and checks SECOND DIFFERENCES, which the constants drop out
//! of: for an affine cost s(256) − s(128) = 2·(s(128) − s(64)) exactly, and the test allows that
//! ratio 10 % slack, separately for elaboration and for the kernel check — a quadratic term of a
//! twentieth of a step per level² already breaks it, an exponential astronomically — and
//! bounds depth 256 absolutely so that a linear algorithm with a tenfold constant fails too.
//!
//! Kovács's `idTest` (`id id … id`, each `id`'s implicit the type of the rest) has the same
//! guard: its elaboration is exponential if the sort obligation of each solution
//! takes the full zonk of the chain (depth 20: 9.4 M steps); level solutions are visible
//! to the in-task kernel and the obligation is asked of folded terms;
//! measured at this file's depths 250/500/1000: elaboration 10,356/19,606/38,106 and kernel
//! 10,533/18,033/33,033 — 37 and 30 a level over small constants (the decision records' ≈71 a level was measured on a variant that applies the chain to no
//! argument, at type `{A : Type 0} → A → A`, over a `data ℕ` prelude). Its WALL time is cubic in the unifier's
//! bookkeeping if each implicit's universe obligation, woken once per later
//! link, re-scans the whole chain (16 s at depth 900); a wake advances the obligation's
//! frontier instead (0.4 s at 900); the guard's depths reach
//! 1000 and its wall-clock bound is 10 s so that it catches that shape (measured below).

use std::time::Instant;

use antt_elab::session::{DeclSteps, Status, check_file};

const PRELUDE: &str = "\
abbrev Pair {ℓ} : Type ℓ → Type ℓ → Type (ℓ + 1)
Pair A B = (P : Type ℓ) → (A → B → P) → P

abbrev dup {ℓ} : {A : Type ℓ} → A → Pair A A
dup a = λ P p. p a a

data Pt : Type 0 where
  pt : Pt
";

fn pair_test(depth: usize) -> String {
    let mut s = format!("{PRELUDE}\npairTest : Pt\npairTest =\n  let x0 = dup pt in\n");
    for k in 1..=depth {
        s.push_str(&format!("  let x{k} = dup x{} in\n", k - 1));
    }
    s.push_str("  pt\n");
    s
}

/// The steps of `pairTest` at `depth`, which must be admitted.
fn steps(depth: usize) -> DeclSteps {
    let src = pair_test(depth);
    let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
    assert!(c.stopped.is_none(), "depth {depth}: {:?}", c.stopped);
    let d = c
        .decls
        .iter()
        .find(|d| d.name == "pairTest")
        .expect("pairTest");
    assert_eq!(
        d.status,
        Status::Admitted,
        "pairTest at depth {depth} is not admitted: {:?} {:?}",
        d.errors,
        d.obligations
    );
    d.steps
}

#[test]
fn nested_pairs_elaborate_in_linear_steps() {
    antt_terms::with_large_stack(|_| {
        let depths = [64usize, 128, 256];
        let started = Instant::now();
        let counts: Vec<DeclSteps> = depths.iter().map(|&d| steps(d)).collect();
        let elapsed = started.elapsed();
        let report = depths
            .iter()
            .zip(&counts)
            .map(|(d, s)| {
                format!(
                    "depth {d}: {} elaboration + {} kernel steps",
                    s.elaboration, s.kernel
                )
            })
            .collect::<Vec<_>>()
            .join(", ");
        println!("pairTest: {report}; {elapsed:?} for all three");
        for (part, get) in [
            (
                "elaboration",
                (|s: &DeclSteps| s.elaboration) as fn(&DeclSteps) -> u64,
            ),
            ("kernel", |s: &DeclSteps| s.kernel),
        ] {
