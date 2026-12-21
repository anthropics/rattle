












                        "abbrev w{k} : {of}\nw{k} c d u v p = w{} c d u v p\n\n",
                        k - 1
                    " = zero\nlow (suc w) one",
                    " i j = zero\nlow (suc w) one i j",
                    "(even p) = elim (low w p)",
                    "(even p) i j = elim (low w p i j)",
                    "(odd p) = elim (low w p)",
                    "(odd p) i j = elim (low w p j i)",
                    "abbrev w{k} : ℕ → ℕ → Pos → ℕ\nw{k} c d p = w{} c d p\n\n",
                    )
                    format!(
                    k - 1
                 \x20 let e : Q (w{top} a zero u v p) → Q (w{top} b zero u v p) = λ h. h in\n  zero\n",
                 \x20 let fu : Id ℕ (u 0) zero = refl in\n  let fv : Id ℕ (v 1) zero = refl in\n\
                 \x20 let u : Path ℕ zero zero = λ i. zero in\n  let v : Path ℕ zero zero = λ i. zero in\n\
                 abbrev low : ℕ → Pos → Path ℕ zero zero → Path ℕ zero zero → ℕ\nlow zero p u v = zero\nlow (suc w) one u v = suc zero\n\
                 abbrev w0 : {of}\nw0 c d u v p = elim (both (low {width} p u v) (low {width} p v u)) [ zero ↦ d | suc q ↦ q ]\n\n{wrappers}\
                 low (suc w) (even p) u v = elim (both (low w p u v) (low w p v u)) [ zero ↦ zero | suc q ↦ suc (suc q) ]\n\
                 low (suc w) (odd p) u v = elim (both (low w p u v) (low w p v u)) [ zero ↦ suc zero | suc q ↦ suc q ]\n\n\
                 t : (a b : ℕ) (p : Pos) (Q : ℕ → Type 0) → ℕ\nt a b p Q =\n\
                "{data}abbrev both : ℕ → ℕ → ℕ\nboth x y = elim x [ zero ↦ y | suc q ↦ q ]\n\n\
                )
                )
                )
                )
                .collect();
                .map(|k| {
                .replace(
                .replace(
                .replace(
                .replace("(low width p)", "(low width p 0 1)"),
                format!(
                width = format!("({}zero{})", "suc (".repeat(width), ")".repeat(width))
                })
            "{narrow:?} at width 4, {wide:?} at 12"
            "{}{wrappers}t : (a b : ℕ) (p : Pos) → Id ℕ (w{top} a zero p) (w{top} b {d} p)\nt a b p = refl\n",
            );
            .collect();
            .map(|k| {
            assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
            false => text,
            HEAD.replace("WIDTH", &number)
            let (data, _) = HEAD.split_once("abbrev low").expect("low");
            let checked = check_file(&text, stack);
            let of = "ℕ → ℕ → Path ℕ zero zero → Path ℕ zero zero → Pos → ℕ";
            let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
            let text = format!(
            let top = WRAPPERS;
            let wrappers: String = (1..=top)
            t.steps.kernel
            true => (text.replace("low : ℕ → Pos", "low : ℕ → Pos → 𝕀 → 𝕀"))
            wide.1 < 2 * narrow.1 && wide.2 < 2 * narrow.2,
            })
        (t.status, t.steps.elaboration, t.steps.kernel)
        );
        );
        antt_terms::with_large_stack(move |stack| {
        assert!(
        assert!(t.errors.iter().all(|e| e.limit.is_none()), "{:?}", t.errors);
        assert_eq!((narrow.0, wide.0), (Status::Admitted, Status::Admitted));
        let [narrow, wide] = [4, 12].map(|width| checked(width, "zero", in_the_cube));
        let checked = check_file(&text, stack);
        let number = format!("{}zero{}", "suc (".repeat(width), ")".repeat(width));
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        let text = format!(
        let text = match in_the_cube {
        let top = WRAPPERS;
        let wrappers: String = (1..=top)
        })
        };
    antt_terms::with_large_stack(move |stack| {
    assert!(wide < 2 * narrow, "{narrow} at width 4, {wide} at 12");
    assert_eq!(checked(4, "(suc zero)", false).0, Status::Rejected);
    for in_the_cube in [false, true] {
    let (narrow, wide) = (steps(4), steps(12));
    let steps = |width: usize| {
    }
    })
    };
  even odd : Pos → Pos
  one : Pos
  suc : ℕ → ℕ
  zero : ℕ
";
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! each attempt fails, and none is left at the bottom. There both sides match on `low w p`, at a closed `w` and a variable `p`. Each case of `low` calls it again.
//! The shape of a proof. More wrappers than a path has attempts pass on an argument that differs between the two sides and is never read, so
//! With the attempts spent, two eliminations of one stuck call compute it once: the call is one node.
/// `in_the_cube`: `low` takes two dimensions too, and one case swaps them.
/// `low w p u v` and `low w p v u` differ only in the order of two paths: each is one node, and neither takes the other's place.
/// How many wrappers stand round the call.
/// The verdict on `w a zero p = w b d p` at the outermost wrapper `w`, and its steps.
/// With a copy on each side, each unit of the width doubles the cost.
abbrev low : ℕ → Pos → ℕ
abbrev w0 : ℕ → ℕ → Pos → ℕ
abbrev width : ℕ
const HEAD: &str = "\
const WRAPPERS: usize = 68;
data Pos : Type 0 where
data ℕ : Type 0 where
fn calls_that_differ_in_a_path_are_kept_apart() {
fn cases_that_differ_are_told_apart() {
fn checked(width: usize, d: &'static str, in_the_cube: bool) -> (Status, u64, u64) {
fn the_cost_does_not_grow_with_the_width() {
low (suc w) (even p) = elim (low w p) [ zero ↦ zero | suc q ↦ suc (suc q) ]
low (suc w) (odd p) = elim (low w p) [ zero ↦ suc zero | suc q ↦ suc q ]
low (suc w) one = suc zero
low zero p = zero
use antt_elab::session::{Status, check_file};
w0 c d p = elim (low width p) [ zero ↦ d | suc q ↦ q ]
width = WIDTH
}
}
}
}
