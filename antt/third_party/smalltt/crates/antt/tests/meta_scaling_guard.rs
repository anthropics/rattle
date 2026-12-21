













                    "depth {d}: {} elaboration + {} kernel steps",
                    "depth {d}: {} elaboration + {} kernel steps",
                    s.elaboration, s.kernel
                    s.elaboration, s.kernel
                "elaboration",
                "elaboration",
                "idTest's {part} steps grow faster than linearly in the chain's length: the increment from 500 to 1000 is more than 2.2× the increment from 250 to 500 ({report})"
                "pairTest's {part} steps grow faster than linearly in the nesting depth: the increment from 128 to 256 is more than 2.2× the increment from 64 to 128 ({report})"
                "{part} steps do not grow with depth ({report})"
                "{part} steps do not grow with depth ({report})"
                (c - b) * 10 <= (b - a) * 22,
                (c - b) * 10 <= (b - a) * 22,
                (|s: &DeclSteps| s.elaboration) as fn(&DeclSteps) -> u64,
                (|s: &DeclSteps| s.elaboration) as fn(&DeclSteps) -> u64,
                )
                )
                b > a && c > b,
                b > a && c > b,
                format!(
                format!(
            "[needs a calm machine] idTest at depths 250/500/1000 took {elapsed:?} of wall time — the step counts are linear, so the elaborator's uncounted passes are not ({report})"
            "[needs a calm machine] pairTest at depths 64/128/256 took {elapsed:?} of wall time — the step counts are linear, so the elaborator's uncounted passes are not ({report})"
            "idTest at depth 1000 takes {total} steps ({report})"
            "pairTest at depth 256 takes {total} steps ({report})"
            (
            (
            ("kernel", |s: &DeclSteps| s.kernel),
            ("kernel", |s: &DeclSteps| s.kernel),
            ),
            ),
            );
            );
            );
            );
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .iter()
            .iter()
            .join(", ");
            .join(", ");
            .map(|(d, s)| {
            .map(|(d, s)| {
            .zip(&counts)
            .zip(&counts)
            // second differences: affine ⇒ (c − b) = 2·(b − a); allow 2.2×
            assert!(
            assert!(
            assert!(
            assert!(
            elapsed.as_secs() < 10,
            elapsed.as_secs() < 20,
            let (a, b, c) = (get(&counts[0]), get(&counts[1]), get(&counts[2]));
            let (a, b, c) = (get(&counts[0]), get(&counts[1]), get(&counts[2]));
            total < 100_000,
            total < 60_000,
            })
            })
        "id ".repeat(depth)
        "idTest at depth {depth} is not admitted: {:?} {:?}",
        "pairTest at depth {depth} is not admitted: {:?} {:?}",
        "{ID_PRELUDE}\nabbrev idTest : Pt\nidTest = {}pt\n",
        );
        );
        );
        );
        .decls
        .expect("pairTest");
        .find(|d| d.name == "pairTest")
        .iter()
        // a cubic residue in the unifier's bookkeeping (each universe obligation re-scanning the
        // chain at every wake): measured
        // for these three depths (debug, under load), 0.8 s with the fix and 27.5 s without
        // linear AND small: 1000 ids in under a hundred thousand steps (measured: 71,139)
        // linear AND small: 256 levels in well under sixty thousand steps (measured: 29,425)
        // measured ≈45 ms for all three depths; an exponential regression in
        // the backstop for what steps cannot see, tighter than pairTest's because this one HAD
        // the loose backstop for work the step counts cannot see (the header says which):
        // the uncounted passes would be minutes. Nothing polynomial is meant to be caught here.
        ] {
        ] {
        assert!(
        assert!(
        assert!(
        assert!(
        d.errors,
        d.errors,
        d.obligations
        d.obligations
        d.status,
        d.status,
        for (part, get) in [
        for (part, get) in [
        let counts: Vec<DeclSteps> = depths.iter().map(|&d| id_steps(d)).collect();
        let counts: Vec<DeclSteps> = depths.iter().map(|&d| steps(d)).collect();
        let depths = [250usize, 500, 1000];
        let depths = [64usize, 128, 256];
        let elapsed = started.elapsed();
        let elapsed = started.elapsed();
        let report = depths
        let report = depths
        let started = Instant::now();
        let started = Instant::now();
        let total = counts[2].elaboration + counts[2].kernel;
        let total = counts[2].elaboration + counts[2].kernel;
        println!("idTest: {report}; {elapsed:?} for all three");
        println!("pairTest: {report}; {elapsed:?} for all three");
        s.push_str(&format!("  let x{k} = dup x{} in\n", k - 1));
        Status::Admitted,
        Status::Admitted,
        }
        }
    )
    );
    );
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|_| {
    assert!(c.stopped.is_none(), "depth {depth}: {:?}", c.stopped);
    assert!(c.stopped.is_none(), "depth {depth}: {:?}", c.stopped);
    assert_eq!(
    assert_eq!(
    d.steps
    d.steps
    for k in 1..=depth {
    format!(
    let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
    let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
    let d = c
    let d = c.decls.iter().find(|d| d.name == "idTest").expect("idTest");
    let mut s = format!("{PRELUDE}\npairTest : Pt\npairTest =\n  let x0 = dup pt in\n");
    let src = id_test(depth);
    let src = pair_test(depth);
    s
    s.push_str("  pt\n");
    }
    });
    });
  pt : Pt
  pt : Pt
";
";
#[test]
#[test]
// Modified by Anthropic, 2026-12-13
//!
//!
//! (`DeclReport::steps`, the same number on every machine and every run), so the guard is exact
//! 10,533/18,033/33,033 — 37 and 30 a level over small constants (the decision records' ≈71 a level was measured on a variant that applies the chain to no
//! 1000 and its wall-clock bound is 10 s so that it catches that shape (measured below).
//! 64/128/256/512, elaboration 2453/4885/9749/19477 steps and kernel 6428/10844/19676/37340 —
//! `Pair` of the previous solution twice — written out, a term of size 2ᵏ. It is linear because
//! `xₖ₊₁ = dup xₖ` with `dup : {A : Type ℓ} → A → Pair A A`, so `dup`'s implicit at depth k is solved to
//! A scaling guard for metavariable solutions (smalltt's nested-pairs asymptotics
//! are admitted once each as auxiliary definitions (s5 §5.7): measured at depths
//! are linear: a guard against accidental exponential
//! argument, at type `{A : Type 0} → A → A`, over a `data ℕ` prelude). Its WALL time is cubic in the unifier's
//! bookkeeping if each implicit's universe obligation, woken once per later
//! bounds depth 256 absolutely so that a linear algorithm with a tenfold constant fails too.
//! counted read-backs of proportional size. A blow-up confined to those passes would not show
//! exact arithmetic progressions (38 and 69 a level over constants of 21 and 2012). The guard
//! for; the unifier's own passes over its arena (zonking, scope and occurs checks, the
//! frontier instead (0.4 s at 900); the guard's depths reach
//! guard: its elaboration is exponential if the sort obligation of each solution
//! here; the loose wall-clock backstop at the end exists for that and only that.
//! Kovács's `idTest` (`id id … id`, each `id`'s implicit the type of the rest) has the same
//! link, re-scans the whole chain (16 s at depth 900); a wake advances the obligation's
//! measured at this file's depths 250/500/1000: elaboration 10,356/19,606/38,106 and kernel
//! meta solutions), stated in kernel STEPS, not seconds: the
//! metavariable context's bookkeeping) charge no steps and are covered only in that they follow
//! of: for an affine cost s(256) − s(128) = 2·(s(128) − s(64)) exactly, and the test allows that
//! ratio 10 % slack, separately for elaboration and for the kernel check — a quadratic term of a
//! reads the depths 64, 128, 256 and checks SECOND DIFFERENCES, which the constants drop out
//! runs through the kernel's conversion with a flex handler) and read-back the elaborator asks
//! see is the kernel-visible part of elaboration — every evaluation, conversion (unification
//! solved metavariables are glued heads like definitions and chained solutions
//! step counts a declaration's elaboration task and its kernel check take
//! surface language (`bench/cross/gen_elab.py` writes the same text for the cross-system runs): `x₀ = tt`,
//! takes the full zonk of the chain (depth 20: 9.4 M steps); level solutions are visible
//! The program is András Kovács's `pairTest` from smalltt's `bench/asymptotics` in antt's
//! to the in-task kernel and the obligation is asked of folded terms;
//! twentieth of a step per level² already breaks it, an exponential astronomically — and
//! where a wall-clock bound would have to be loose enough for a loaded test host. What steps
/// The steps of `idTest` at `depth`, which must be admitted.
/// The steps of `pairTest` at `depth`, which must be admitted.
abbrev dup {ℓ} : {A : Type ℓ} → A → Pair A A
abbrev id {ℓ} : {A : Type ℓ} → A → A
abbrev Pair {ℓ} : Type ℓ → Type ℓ → Type (ℓ + 1)
const ID_PRELUDE: &str = "\
const PRELUDE: &str = "\
data Pt : Type 0 where
data Pt : Type 0 where
dup a = λ P p. p a a
fn id_chains_elaborate_in_linear_steps() {
fn id_steps(depth: usize) -> DeclSteps {
fn id_test(depth: usize) -> String {
fn nested_pairs_elaborate_in_linear_steps() {
fn pair_test(depth: usize) -> String {
fn steps(depth: usize) -> DeclSteps {
id a = a
Pair A B = (P : Type ℓ) → (A → B → P) → P
use antt_elab::session::{DeclSteps, Status, check_file};
use std::time::Instant;
}
}
}
}
}
}
