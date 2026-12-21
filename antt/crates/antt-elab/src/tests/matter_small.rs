




                .collect();
                .map(|e| code(e).map_or_else(|| e.words().into_owned(), String::from))
            continue;
            let told: Vec<_> = (d.errors.iter())
            wrong.push(format!("ROW {k} FOUND {found}\nROW {k} WANTED {wanted}"));
            wrong.push(format!("ROW {k} NOT FOUND AMONG {told:?}"));
        "abbrev idD : (k : ℕ) → D k → D k\nidD k e = e\n\nabbrev const2 : {k : ℕ} → D k → D k → ℕ\nconst2 a b = zero\n\nt : (n : ℕ) → D n → ℕ\nt n e = const2 (unfold ◌+◌ in idD (zero + n) e) (mk _)\n",
        "axiom f : ℕ → ℕ\n\naxiom e : f zero ≡ zero\n\nt : zero ≡ zero\nt = simp (e, f) (λ _. zero)\n",
        "data P : Type 0 where\n  pair : ℕ → ℕ → P\n\ndata Eq (x : P) : P → Type 0 where\n  rfl : Eq x x\n\nt : ℕ → ℕ → ℕ\nt zero b = b\nt (suc a) b = let e : Eq go (pair a b) = rfl in a\n  where\n    go : P\n    go = pair _ b\n",
        "data T : Type 0 where\n  c : T\n  l : Path {_} T c c\n",
        "data U {ℓ} : Type ℓ where\n  u : U\n\nt : ℕ → ℕ\nt n = go\n  where\n    go : ℕ\n    go = let x : U = u in zero\n",
        "data U {ℓ} : Type ℓ where\n  u : U\n\nt : ℕ\nt = unfold ◌+◌ in (let x : U = u in zero)\n",
        "f : ℕ → ℕ\nf n = zero\n\ne : f zero ≡ zero\nunfolding f\ne = λ _. zero\n\ndata S : D zero ≡ D zero → Type 1 where\n  s : (p : D zero ≡ D zero) → S p\n\nt : S (simp (e, f) (λ _. D zero))\nt = s _\n",
        "f : ℕ → ℕ\nf n = zero\n\ne : f zero ≡ zero\nunfolding f\ne = λ _. zero\n\nt : zero ≡ zero\nt = simp (e, f) (λ _. zero)\n",
        "mod _ (i : 𝕀) (p : [ i = 0 ]) where\n  t : ℕ\n  t = zero\n",
        "mod _ (i : 𝕀) [ i = 0 ] where\n  t : ℕ\n  t = zero\n",
        "mod _ (n : unfold ◌+◌ in ℕ) where\n  t : ℕ\n  t = zero\n",
        "record R : Type 0 where\n  x : ℕ\n\nmade : ℕ → R\nmade n = record { x = n }\n\nt : ℕ\nt = x\n  where\n    open made _ use x\n",
        "t : (i : 𝕀) → unfold ◌+◌ in ([ i = 0 ] → ℕ)\nt i = [ i = 0 ↦ zero ]\n",
        "t : (i j k : 𝕀) → [ i = 0 ∨ j = 0 ] → ℕ\nt i j k = let p : [ k = 0 ] → ℕ = unfold ◌+◌ in zero in zero\n",
        "t : (unfold ◌+◌ in 𝕀) → ℕ\nt i = zero\n",
        "t : Type 0\nt = Type 4294967295\n",
        "t : ℕ → ℕ\nt n = go n\n  where\n    go : D _ → ℕ\n    go d = zero\n",
        "t : ℕ → ℕ\nt n = zero\n  where\n    go : (A : Type _) → ℕ\n    go A = zero\n",
        "t : ℕ → ℕ\nt zero = zero\nt (suc n) = unfold ◌+◌ in (zero + t n)\n",
        "t : ℕ\nt = let T : Type _ = Type 16777216 in zero\n",
        "t {ℓ κ} : (A : Type ℓ) (B : Type κ) → A → A\nt A B a = let T : Type (ℓ ⊔ _) = B in a\n",
        "T",
        "t",
        "t",
        "t",
        "t",
        "t",
        "t",
        "t",
        "t",
        "t",
        "t",
        "t",
        "t",
        "t",
        "t",
        "t",
        "t",
        "t",
        "t",
        "t",
        "t",
        assert_eq!(found.kind(), e.kind, "{text}");
        if found != wanted {
        let c = check(src.clone());
        let code = |e: &crate::elab::error::ElabError| e.message.matter().map(|found| found.code());
        let d = (c.decls.iter().find(|d| d.name == *declaration)).expect(declaration);
        let found = e.message.matter().expect("it has a code");
        let found = short(e, &src);
        let Some(e) = (d.errors.iter()).find(|e| code(e) == wanted["code"].as_str()) else {
        let src = format!("{NUMBERS}{MORE}{text}");
        let wanted: Value = serde_json::from_str(matter).expect(matter);
        r#"{"at_least":"ℓ","code":"written-level-above-what-is-needed","needed":"κ"}"#,
        r#"{"axiom":"f = scratch.T.f","code":"axiom-to-open"}"#,
        r#"{"code":"cofibration-parameter-of-a-block","written_so":false}"#,
        r#"{"code":"cofibration-parameter-of-a-block","written_so":true}"#,
        r#"{"code":"definition-to-open-does-not-unfold-here","definition":"f = scratch.T.f","in_a_signature":false}"#,
        r#"{"code":"definition-to-open-does-not-unfold-here","definition":"f = scratch.T.f","in_a_signature":true}"#,
        r#"{"code":"inferred-level-beyond-the-bound","least":16777217,"most":16777216}"#,
        r#"{"code":"level-beyond-the-bound-for-written-levels","most":16777216}"#,
        r#"{"code":"level-left-blank"}"#,
        r#"{"code":"not-determined-by-the-opened-value","open":{"form":"metavariable","which":{"introduced_at":"_","shown_as":"?0","stands_for":{"a_part":false,"of":{"form":"blank"}}}}}"#,
        r#"{"code":"not-determined-by-the-where-block","function":"go","open":{"form":"level","introduced_at":"U","shown_as":"?ℓ0","stands_for":{"not_yet_data":"what-a-metavariable-stands-for"}},"tried":[]}"#,
        r#"{"code":"not-determined-by-the-where-block","function":"go","open":{"form":"metavariable","which":{"introduced_at":"_","shown_as":"?0","stands_for":{"a_part":false,"of":{"form":"blank"}}}},"tried":[]}"#,
        r#"{"code":"type-of-a-where-function-mentions-something-open","decided_by":{"not_yet_data":"what-decides-a-metavariable"},"function":"go","mentions":{"form":"level","introduced_at":"Type _","shown_as":"?ℓ0","stands_for":{"not_yet_data":"what-a-metavariable-stands-for"}},"outer":"t"}"#,
        r#"{"code":"type-of-a-where-function-mentions-something-open","decided_by":{"not_yet_data":"what-decides-a-metavariable"},"function":"go","mentions":{"form":"metavariable","which":{"introduced_at":"_","shown_as":"?0","stands_for":{"a_part":false,"of":{"form":"blank"}}}},"outer":"t"}"#,
        r#"{"code":"unfold-in-mentions-something-open","decided_by":{"not_yet_data":"what-decides-a-metavariable"},"mentions":{"form":"level","introduced_at":"U","shown_as":"?ℓ0","stands_for":{"not_yet_data":"what-a-metavariable-stands-for"}}}"#,
        r#"{"code":"unfold-in-mentions-something-open","decided_by":{"not_yet_data":"what-decides-a-metavariable"},"mentions":{"form":"metavariable","which":{"introduced_at":"const2 (unfold ◌+◌ in idD (zero + n) e","shown_as":"?0","stands_for":{"a_part":false,"of":{"binder":"k","form":"implicit","head":"const2"}}}}}"#,
        r#"{"code":"unfold-in-of-no-type","sort":null}"#,
        r#"{"code":"unfold-in-of-no-type","sort":{"form":"interval"}}"#,
        r#"{"code":"unfold-in-outside-a-definition"}"#,
        r#"{"code":"unfold-in-read-more-than-once"}"#,
        r#"{"code":"unfold-in-uses-a-recursive-call"}"#,
        }
        };
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
    for (k, (text, declaration, matter)) in ROWS.iter().enumerate() {
    let mut wrong = Vec::new();
    }
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! by field. (The words are held to the old expressions where the places are converted, `ElabError::of_checked`; nothing but these rows reads a field that no word prints.)
//! The findings on forms, `where` blocks and modules, each on a real text: what a Rust caller gets, field
/// Each row: a text, which stands after [`NUMBERS`] and [`MORE`]; the declaration that is refused; the matter of its first error that has the row's code, EVERY FIELD ([`short`]). In the order of the codes.
/// Paths with `refl`, an abstract `◌+◌`, and a family `D` over ℕ.
];
const MORE: &str = "infix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\ninfixl 6 ◌+◌\n◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\ndata D : ℕ → Type 0 where\n  mk : (n : ℕ) → D n\n\n";
const ROWS: &[(&str, &str, &str)] = &[
fn each_finding_has_its_fields() {
use serde_json::Value;
use super::matter_term::{NUMBERS, check, short};
}
