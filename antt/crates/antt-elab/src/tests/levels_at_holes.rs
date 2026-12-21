





















                ..CheckOptions::on(stack)
                allow_holes,
            "t : ℕ\nt = let y : ℕ = ph zero in ?\n",
            "t : ℕ\nt = let y : ℕ = ph zero in let w : y ≡ ph {0, 3} zero = refl in zero\n",
            "{filled}"
            "{sketch}"
            "{WRAPPED}t : (i : 𝕀) → ℕ\nt i = let r = {body} in zero\n"
            &src,
            (1, 0),
            (waiting, owed),
            CheckOptions {
            decl(&c, "t").status == Status::Admitted,
            levels_of(decl(&check(sketch), "t")),
            owed == 0,
            },
        "t : ℕ → ℕ\nt n = let a : ℕ = ? in ph n\n",
        "t : ℕ → ℕ\nt n = ph n\n",
        "two : ℕ → ℕ → ℕ\ntwo a b = a\n\nt : ℕ → ℕ\nt n = two ? (ph n)\n",
        "{OF}h : ℕ → ℕ\nh n = of ?\n\nuses : ℕ\nuses = h zero\n"
        "{WRAPPED}t : (i : 𝕀) (a : ℕ) → ℕ\nt i a = let m : ℕ = _ in let r = id' (g i (sel m a) wc ?) in a\n"
        "{WRAPPED}t : (i : 𝕀) (a : ℕ) → ℕ\nt i a = let m : ℕ = zero in let r = id' (g i (sel m a) wc refl) in a\n"
        "{WRAPPED}t : (i : 𝕀) → ℕ\nt i = let z = id' (h3 i (gt (suc zero))) in zero\n"
        "{WRAPPED}t : (i : 𝕀) → ℕ\nt i = let z = id' (h3 i (gt ?)) in zero\n\nuses : ℕ\nuses = t 0\n"
        "{WRAPPED}t : (i : 𝕀) → ℕ\nt i = let z = id' (h3 i (gt {{0}} (suc zero))) in zero\n"
        (
        ("t : ℕ\nt = k ? tt\n", (0, 0), "t : ℕ\nt = k U tt\n"),
        ("t : ℕ\nt = ph ?\n", (1, 1), "t : ℕ\nt = ph zero\n"),
        )
        ))
        ),
        );
        );
        .collect();
        .count();
        .filter(level)
        .flat_map(|g| &g.decides)
        .goals
        .iter()
        .map(|o| o.id.as_str())
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
        // (`{A}` hangs on the hole, and `{ℓ}` stands in its type; `{κ}` stands nowhere, and is owed before the filling and after it)
        // (beside a hole that has nothing to do with it)
        // (in another argument of the call that the hole stands in)
        // (no hole)
        assert!(!t.goals.iter().flat_map(|g| &g.decides).any(told), "{text}");
        assert!(t.obligations.iter().any(told), "{text}{:?}", t.obligations);
        assert_eq!(
        assert_eq!(
        assert_eq!(decl(&c, "uses").depends_on_refused, ["t"], "{text}");
        assert_eq!(levels_of(decl(&c, "t")), (0, owed), "{filled}");
        check("h : (n m : ℕ) (P : ℕ → Type 0) → n ≡ m → P n → P m\nh n m P e u = subst ? e u\n");
        check(&format!(
        check_file_with(
        let allow_holes = true;
        let c = check(&format!("{text}\nuses : ℕ\nuses = t zero\n"));
        let c = check(filled);
        let t = decl(&c, "t");
        let told = |o: &crate::report::Obligation| o.id.starts_with("?ℓ");
    (c.decls.iter().find(|d| d.name == name))
    (waiting, d.obligations.iter().filter(level).count())
    ));
    ));
    ));
    ));
    ));
    ));
    // (where a value of the family is held against a type, the level is that type's, whatever fills the hole)
    // the filled twin is admitted
    ] {
    ] {
    antt_terms::with_large_stack(move |stack| {
    assert!(decides[0].starts_with("?ℓ"), "{decides:?}");
    assert!(h.obligations.is_empty(), "{:?}", h.obligations);
    assert!(levels_of(decl(&c, "t")).1 >= 1);
    assert!(t.obligations.is_empty(), "{:?}", t.obligations);
    assert_eq!(decides.len(), 1, "{decides:?}");
    assert_eq!(decl(&c, "h").goals[0].goal_text(), "ℕ → Type 0");
    assert_eq!(decl(&c, "h").status, Status::Admitted);
    assert_eq!(decl(&c, "t").status, Status::Admitted);
    assert_eq!(decl(&c, "t").status, Status::Admitted);
    assert_eq!(decl(&c, "uses").status, Status::Admitted);
    assert_eq!(decl(&c, "uses").status, Status::Skipped);
    assert_eq!(decl(&one("id1 (on i ?)"), "t").status, Status::Rejected);
    assert_eq!(decl(&one("id1 (on i zero)"), "t").status, Status::Rejected);
    assert_eq!(decl(&one("id1 (q ?)"), "t").status, Status::Rejected);
    assert_eq!(h.status, Status::HasHoles, "{:?}", h.obligations);
    assert_eq!(levels_of(decl(&c, "t")), (0, 1));
    assert_eq!(levels_of(decl(&check("t : ℕ\nt = pc ?\n"), "t")), (2, 0));
    assert_eq!(levels_of(decl(&filled, "t")), (0, 2));
    assert_eq!(levels_of(decl(&one("idc (big ?)"), "t")), (0, 2));
    assert_eq!(levels_of(decl(&one("idc (up i ?)"), "t")), (0, 2));
    assert_eq!(levels_of(decl(&one("idc (up i zero)"), "t")), (0, 2));
    assert_eq!(levels_of(t), (0, 0), "{:?}", t.obligations);
    const OF: &str = "of {κ} : (ℕ → Type κ) → ℕ\nof P = zero\n\n";
    for (sketch, (waiting, owed), filled) in [
    for text in [
    let c =
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!("{OF}h : ℕ → ℕ\nh n = of (λ _. ℕ)\n"));
    let decides: Vec<&str> = (h.goals.iter().flat_map(|g| &g.decides))
    let filled = check("t : ℕ\nt = pc (Type 0)\n");
    let h = decl(&c, "h");
    let level = |o: &&crate::report::Obligation| o.id.starts_with("?ℓ");
    let one = |body: &str| {
    let src = format!("{PRE}{text}");
    let t = decl(&c, "t");
    let waiting = d
    }
    }
    })
    };
  suc : ℕ → ℕ
  tt : U
  zero : ℕ
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A level that only a hole's filling can decide waits for that hole, as a blank does (spec §5.7, "A blank that hangs on a hole").
/// (Lines of types at a dimension, `Line n i`, whose universe their type says.)
/// `id'` takes a term whose type hangs on the blank `m`, which waits for the hole. The type's universe does not hang on it, and decides the level. The filled twin is admitted.
/// A compound level, and a universe that no filling fits, are told at once: the first as unsolved, the second as a mismatch.
/// A cost: both levels of `Type (?ℓ ⊔ ?κ)` stand in the hole's goal, so they wait, though a filling need not decide
/// A hole for a family. The level of the family's universe stands in the hole's own type, and nowhere else: the declaration has a hole
/// A level that no filling of the hole can decide stays an obligation: it stands in nothing that is read for the hole. What uses the
/// and no obligation, it is admitted by its signature, and what uses it is checked. The level is listed with the goal.
/// context, and a term that waits.)
/// declaration rests on a refusal. So it is in a declaration with no hole.
/// either. They are told once the hole is filled.
/// hole can name. A constructor that waits for the hole has no level yet. Each beside a filling of the hole that decides the level. (Not pinned here: the type of a variable of the hole's
/// How many levels are listed under the goals of `d`, and how many are its obligations.
/// More roads by which a level belongs to a hole: the type of a blank that belongs to it; the value of a definition that the text at the
/// told, before the filling and after.
/// What stands in a TERM that waits does not belong to the hole. `gt`'s level stands in the call `gt ?`, with which nothing is compared, and no filling decides it: it is
abbrev k : (A : Type 0) → A → ℕ
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
const PRE: &str = "\
const WRAPPED: &str = "abbrev sel : ℕ → ℕ → ℕ\nsel zero a = suc a\nsel (suc m) a = zero\n\ndata W (n : ℕ) : Type 0 where\n  wc : W n\n\nabbrev R : (n : ℕ) → W n → Type 0\nR n wc = n ≡ n\n\nabbrev id' {ℓ} : {A : Type ℓ} → A → A\nid' x = x\n\nLine : ℕ → (i : 𝕀) → Type 0 [ ]\nLine n = λ i. ℕ\n\non : (i : 𝕀) (n : ℕ) → Line n i\nunfolding Line\non i n = n\n\ng : (i : 𝕀) (n : ℕ) (w : W n) → R n w → Line n i\ng i n w d = on i n\n\ndata Q : ℕ → Type 0 where\n  q : (n : ℕ) → Q n\n\nabbrev evq : {n : ℕ} → Q n → ℕ\nevq (q n) = n\n\ngt {κ} : (n : ℕ) → Q n\ngt n = q n\n\nh3 : (i : 𝕀) (x : Q (suc zero)) → Line (evq x) i\nh3 i x = on i (evq x)\n\nUp : ℕ → (i : 𝕀) → Type 1 [ ]\nUp n = λ i. Type 0\n\nup : (i : 𝕀) (n : ℕ) → Up n i\nunfolding Up\nup i n = ℕ\n\ndata Big : ℕ → Type 1 where\n  big : (n : ℕ) → Big n\n\nidc {ℓ κ} : {A : Type (ℓ ⊔ κ)} → A → A\nidc x = x\n\nid1 {ℓ} : {A : Type (ℓ + 1)} → A → A\nid1 x = x\n\n";
data U {ℓ} : Type ℓ where
data ℕ : Type 0 where
fn a_compound_level_in_a_goal_is_told_a_round_late() {
fn a_level_belongs_to_a_hole_by_more_roads() {
fn a_level_in_a_term_that_waits_is_told() {
fn a_level_that_the_hole_cannot_decide_is_still_told() {
fn a_universe_is_read_beside_a_blank_that_waits() {
fn check(text: &str) -> Checked {
fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
fn levels_of(d: &DeclReport) -> (usize, usize) {
fn the_level_of_a_holes_own_type_waits_for_the_hole() {
fn two_levels_in_comparisons_of_universes_are_told_at_once() {
infix 4 ◌≡◌
k A a = zero
pc A = zero
pc {ℓ κ} : Type (ℓ ⊔ κ) → ℕ
ph a = zero
ph {ℓ κ} : {A : Type ℓ} → A → ℕ
refl {a = a} = λ i. a
refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
subst P p u = coe 0 1 (i. P (p i)) u
subst {ℓ κ} : {A : Type ℓ} (P : A → Type κ) {a b : A} → a ≡ b → P a → P b
use crate::session::{CheckOptions, Checked, DeclReport, Status, check_file_with};
}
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
