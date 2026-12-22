



























                ..CheckOptions::on(stack)
                natives,
            "{order:?}"
            "{order:?}"
            &src,
            .expect("nat is offered");
            .select("nat")
            CheckOptions {
            Status::Admitted,
            Status::Rejected,
            three_solved_by_one_comparison(order, [1, 2, 4]),
            three_solved_by_one_comparison(order, [1, 2, 5]),
            },
        "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌*◌, ◌/◌, ◌%◌, max
        "from Prim.Native.Nat use ℕ, ◌+◌
        "{LISTS}
        "{LISTS}
        (t.steps.elaboration, t.counters.elab_micros)
        );
        );
        );
        .collect();
        .map(|k| format!("  let p{k} : P {k} (map (rep 60000 x)) = h {k} in\n"))
        ["k", "n", "p"],
        ["k", "p", "n"],
        ["n", "k", "p"],
        ["n", "p", "k"],
        ["p", "k", "n"],
        ["p", "n", "k"],
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert_eq!(
        assert_eq!(
        assert_eq!(t.errors[0].kind, ElabErrorKind::TypeMismatch);
        assert_eq!(t.status, Status::Rejected);
        let checked = check_file_with(
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
        read((checked.decls.iter()).find(|d| d.name == "t").expect("t"))
    );
    );
    );
    );
    ] {
    antt_terms::with_large_stack(move |stack| {
    assert!(large.0 < 5 * small.0, "{small:?} {large:?}");
    assert!(large.1 < 10 * small.1 + 200_000, "{small:?} {large:?}");
    assert!(steps < 2_000_000, "{steps}");
    assert_eq!(said, (Status::Rejected, ElabErrorKind::TypeMismatch));
    assert_eq!(status, Status::Admitted);
    assert_eq!(t_of(src.to_string(), |t| t.status), Status::Admitted);
    assert_eq!(t_of(src.to_string(), |t| t.status), Status::Admitted);
    for order in [
    let (small, large) = (cost_of_a_wrong_refl(256), cost_of_a_wrong_refl(1_024));
    let (status, steps) = t_of(src, |t| (t.status, t.steps.elaboration));
    let [a, b, c] = order;
    let [x, y, z] = given;
    let lets: String = (0..200)
    let said = t_of(src, |t| (t.status, t.errors[0].kind.clone()));
    let src = "from Prim.Native.Nat use ℕ, ◌+◌
    let src = "from Prim.Native.Nat use ℕ, ◌+◌
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    t_of(src, |t| t.status)
    t_of(src, |t| {
    }
    })
    })
  cons : ℕ → L → L
  let a : P (second (map (rep 60001 x)) (map (rep 60000 x))) = q in
  let b : P (map (rep 60001 x)) = h in 0
  nil : L
  tag : (n : ℕ) → Tag n
  tags : (a b c : ℕ) → Tags a b c
  tags : (a b c : ℕ) → Tags a b c
"
"
"
"
";
";
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! Guards for the answers that the unifier keeps about stuck calls of native operations. Outside an optimistic attempt conversion consults the unifier at each level of a
//! nest of such calls, and at each the unifier asks what the two calls wait for, which takes a walk over all that is beneath. The first
//! test holds the cost of those walks to a line in the nest's depth. The others hold each kept answer to what a fresh walk would say.
//! The last two are of the kernel's yes to a long comparison, which is kept as well.
//! The texts are built here and are no fixtures: other tests normalize every definition of a fixture.
/// `(k + n) + p ≡ 7` waits for `k`, `n` and `p` in turn, and ONE comparison, of `Tags` at three numerals with `Tags` at the three in
/// `k + n` waits for `k`. The comparison of the two `Tags` solves `d`, then `n` by the variable `x`, and only then `k`. Once `n` is
/// `order`, solves all three. After each solution the equation is run again by the same unifier, which has answers from before that
/// `q j` is 1 and the call waits for the blank. With the answer from off the face the text is refused.
/// `x` the call waits for nothing, and `k + x ≡ 3 + x` is compared argument by argument. With the old answer, "it waits for `k`", the
/// A walk anew at each consultation costs something for each PAIR of levels.
/// innermost argument alone: `m` against `m + 0`.
/// One comparison asks what `_ + q j` waits for off the face `j = 0`, where `q j` is no numeral under any solution, and on it, where
/// solution. One of those names the metavariable that was just solved.
/// text is refused.
/// The first yes rests on the second arguments alone, so it shows nothing of the first, which differ.
/// The steps and the microseconds of elaborating a wrong `refl`. Each side computes to `levels` stuck calls, one inside the other, and the two differ at the
/// The type of a `let` is compared at once. That of two long lists is put to the kernel, and its yes holds for the lists under any head.
/// What the check of `src` says of its declaration `t`.
abbrev digits : ℕ → ℕ → ℕ → ℕ
abbrev map : L → L
abbrev Pt : Type 0
abbrev rep : ℕ → ℕ → L
abbrev same! : (q : Pt) (j : 𝕀) (m v : ℕ) → (Tag v → ℕ [ j = 0 ↦ v ] → Tag m → ℕ) → Tag m → Unit {0}
abbrev same! : (x : ℕ) {d k n : ℕ} → Id ℕ (d + (k + n)) (d + (3 + n)) → Tags d n k → Unit {0}
abbrev same! : {{k n p : ℕ}} → Id ℕ ((k + n) + p) 7 → Tags {a} {b} {c} → Unit {{0}}
abbrev second : L → L → L
const LISTS: &str = "from Prim.Native.Nat use ℕ, zero, suc
data L : Type 0 where
data Tag : ℕ → Type 0 where
data Tags : ℕ → ℕ → ℕ → Type 0 where
data Tags : ℕ → ℕ → ℕ → Type 0 where
digits (suc n) a b = digits n (a / 2) (b / 2) * 2 + max (a % 2) (b % 2)
digits zero a b = b
fn a_comparison_that_fails_over_a_nest_of_stuck_calls_meters_each_level_once() {
fn a_long_comparison_is_made_once() {
fn a_long_yes_shows_nothing_of_an_argument_that_is_dropped() {
fn an_answer_given_under_one_theory_is_not_used_under_another() {
fn an_answer_that_names_a_metavariable_is_dropped_when_another_is_solved() {
fn cost_of_a_wrong_refl(levels: u64) -> (u64, u64) {
fn no_answer_names_a_metavariable_that_is_solved() {
fn t_of<R: Send + 'static>(src: String, read: fn(&DeclReport) -> R) -> R {
fn three_solved_by_one_comparison(order: [&str; 3], given: [u64; 3]) -> Status {
map (cons a l) = cons a (map l)
map nil = nil
Pt = (l : 𝕀) → ℕ [ l = 0 ↦ 1 ]
rep (suc n) x = cons x (rep n x)
rep zero x = nil
same! e s = tt
same! q j m v h s = tt
same! x e s = tt
second a b = elim b [ nil ↦ nil | cons c (_ → r) ↦ cons c r ]
t : (m : ℕ) → Id ℕ (digits {levels} {levels} m) (digits {levels} {levels} (m + 0))
t : (P : L → Type 0) (x : ℕ) → P (second (rep 60000 x) (rep 60000 x)) → P (rep 60000 x) → ℕ
t : (P : ℕ → L → Type 0) (x : ℕ) → ((k : ℕ) → P k (rep 60000 x)) → ℕ
t : (q : Pt) (j : 𝕀) (h : (p : ℕ) → Tag (p + q j) → ℕ [ j = 0 ↦ 3 ] → Tag p → ℕ) → Unit {0}
t : (x : ℕ) → Unit {0}
t : Unit {{0}}
t = same! refl (tags {x} {y} {z})
t m = refl
t P x h =
t P x q h =
t q j h = same! q j _ (_ + q j) (h _) (tag 2)
t x = same! x refl (tags 0 x 3)
use antt_elab::elab::error::ElabErrorKind;
use antt_elab::session::{CheckOptions, DeclReport, Status, check_file_with};
{lets}  0
}
}
}
}
}
}
}
}
}
