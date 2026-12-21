// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The comparisons that had to wait for a metavariable and have failed since (`Elab::horizon`), each on a real text: what a Rust caller gets, field by field. A boundary's comparison that its maker
//! described has the finding that it has where it fails at once, with `waited` filled; the others have a finding of their own over the pair as the solver recorded it.

use super::matter_term::{NUMBERS, check, short};

/// Each row: a text, which stands after the natural numbers and declares `t` last; the matter of `t`'s first error, every field ([`short`]; a `reason` is the number of its clauses).
const ROWS: &[(&str, &str)] = &[
    // (the bare pair, of values)
    (
        "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\nabbrev app2 : {F : ℕ → Type 0} → F zero → ((n : ℕ) → F n) → ℕ\napp2 t f = zero\n\nabbrev allNil : {A : Type 0} → (n : ℕ) → List A\nallNil n = nil\n\nabbrev t : ℕ\nt = app2 zero allNil\n",
        r#"{"code":"comparison-failed-after-waiting","pair":{"beneath":null,"sides":{"form":"values","left":"List ?0","right":"ℕ"}},"reason":0,"waited":{"holed":[],"shown":[{"decided":[],"form":"what-is-shown","shown":[{"at":"allNil","form":"introduced","shown_as":"?0","stands_for":{"a_part":false,"of":{"binder":"A","form":"implicit","head":"allNil"}}}]}]}}"#,
    ),
    // (beneath a binder that conversion went under)
    (
        "abbrev plus : ℕ → ℕ → ℕ\nplus zero k = k\nplus (suc j) k = suc (plus j k)\n\ndata Box (f : ℕ → ℕ) : Type 0 where\n  box : Box f\n\ntake : {c : ℕ} → Box (λ x. plus c x) → Id ℕ c (suc zero) → ℕ\ntake b e = zero\n\nt : Box (λ x. x) → ℕ\nt b = take b refl\n",
        r#"{"code":"comparison-failed-after-waiting","pair":{"beneath":[{"dimension":false,"name":"x"}],"sides":{"form":"values","left":"suc x","right":"x"}},"reason":0,"waited":{"holed":[],"shown":[]}}"#,
    ),
    // (of levels, which the reason names over again: said once)
    (
        "data Big : Type 2 where\n  big : Big\n\ndata List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\ndata Listℓ {ℓ} (A : Type ℓ) : Type ℓ where\n  nilℓ : Listℓ A\n  consℓ : A → Listℓ A → Listℓ A\n\nabbrev mk {ℓ} : {A : Type ℓ} → ℕ → Listℓ A\nmk n = nilℓ\n\ndata Prod {ℓ m} (A : Type ℓ) (B : Type m) : Type (ℓ ⊔ m) where\n  pair : A → B → Prod A B\n\nabbrev need1 : (T : Type 1) → T → ℕ\nneed1 T t = zero\n\nabbrev lenL : {X : Type 0} → List X → ℕ\nlenL l = zero\n\nabbrev appU2 {ℓ} : {A : Type (ℓ + 1)} → (A → ℕ) → A → ℕ\nappU2 f a = zero\n\nabbrev t : ℕ\nt = need1 (Prod _ (Listℓ _)) (pair big (mk zero))\n",
        r#"{"code":"comparison-failed-after-waiting","pair":{"beneath":null,"sides":{"form":"levels","left":"2 ⊔ ?ℓ0","right":"1"}},"reason":1,"waited":{"holed":[],"shown":[]}}"#,
    ),
    // (a boundary's comparison of which its maker left no description: a level equation met under it)
    (
        "data Bool : Type 0 where\n  true false : Bool\n\nabbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\ndata W {ℓ} : Type 0 where\n  mk : W\n\nabbrev K4 {ℓ1 ℓ2} : Path {1} (Type 0) (W {ℓ1 ⊔ ℓ2}) (W {ℓ1 ⊔ ℓ2}) → (A : Type ℓ1) → (B : Type ℓ2) → Bool\nK4 p A B = true\n\nabbrev t : Bool\nt = K4 (λ i. W {1}) (Type 1) Bool\n",
        r#"{"code":"boundary-condition-failed-after-waiting","pair":{"beneath":null,"sides":{"form":"levels","left":"1","right":"2"}},"reason":1,"waited":{"holed":[],"shown":[]}}"#,
    ),
    // (a tube against the cap)
    (
        "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\ndata Tag : Type 1 where\n  ta : {A : Type 0} → List A → Tag\n  tb : Tag\n\nabbrev K : Tag → (c : Tag) → Id {1} Tag c tb → Tag\nK x c e = x\n\nabbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev t : 𝕀 → Tag\nt = λ i. let c : Tag = _ in K (hcom 0 1 c [ i = 0 ↦ j. ta nil ]) c refl\n",
        r#"{"code":"tube-does-not-start-at-the-cap","face":"i = 0","former":{"form":"hcom"},"got":"ta {A = ?1 0 0} nil","reason":0,"start":"j = 0","unnamed":[],"waited":{"holed":[],"shown":[{"decided":[{"blank":"_","when":{"end":"","whole":"refl"}}],"form":"what-is-shown","shown":[{"at":"ta nil","form":"introduced","shown_as":"?1","stands_for":{"a_part":false,"of":{"constructor":"ta","field":"A","form":"field"}}}]}]},"want":"tb"}"#,
    ),
    // (two tubes)
    (
        "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\ndata Tag : Type 1 where\n  ta : {A : Type 0} → List A → Tag\n  tb : Tag\n\nabbrev K : Tag → (c : Tag) → Id {1} Tag c tb → Tag\nK x c e = x\n\nabbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev t : (Tag → Path {1} Tag tb tb) → (i k : 𝕀) → Tag\nt q i k = let c : Tag = _ in K (hcom 0 1 c [ i = 0 ↦ j. c | k = 0 ↦ j. q (ta nil) j ]) c refl\n",
        r#"{"code":"parts-disagree","earlier":"i = 0","face":"k = 0 ∧ i = 0","former":{"form":"hcom"},"got":"q (ta {A = ?1 q 0 0 j} nil) j","reason":0,"unnamed":[],"waited":{"holed":[],"shown":[{"decided":[{"blank":"_","when":{"end":"","whole":"refl"}}],"form":"what-is-shown","shown":[{"at":"ta nil","form":"introduced","shown_as":"?1","stands_for":{"a_part":false,"of":{"constructor":"ta","field":"A","form":"field"}}}]}]},"want":"tb"}"#,
    ),
    // (a face of a cubical subtype)
    (
        "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\ndata Tag : Type 1 where\n  ta : {A : Type 0} → List A → Tag\n  tb : Tag\n\nabbrev K : Tag → (c : Tag) → Id {1} Tag c tb → Tag\nK x c e = x\n\nabbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\ninfix 5 ◌⊠◌\nabbrev ◌⊠◌ : (i : 𝕀) → (Tag [ i = 0 ↦ tb ]) → Tag\n◌⊠◌ = λ i n. n\n\nabbrev KA : {A : Type 0} → Tag → (c : Tag) → Id {1} Tag c (ta {A = A} nil) → Tag\nKA x c e = x\n\nabbrev t : (i : 𝕀) → Tag\nt = λ i. let c : Tag = _ in KA (i ⊠ c) c refl\n",
        r#"{"code":"differs-from-the-faces-of-its-subtype","face":"i = 0","got":"ta {A = ?1 0} nil","reason":0,"unnamed":[],"waited":{"holed":[],"shown":[{"decided":[{"blank":"_","when":{"end":"","whole":"refl"}}],"form":"what-is-shown","shown":[{"at":"KA (i ⊠ c","form":"introduced","shown_as":"?1","stands_for":{"a_part":false,"of":{"binder":"A","form":"implicit","head":"KA"}}}]}]},"want":"tb"}"#,
    ),
    // (a face of a path type)
    (
        "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\ndata Tag : Type 1 where\n  ta : {A : Type 0} → List A → Tag\n  tb : Tag\n\nabbrev K : Tag → (c : Tag) → Id {1} Tag c tb → Tag\nK x c e = x\n\nabbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev f : Tag → Tag\nf tb = tb\nf (ta xs) = tb\n\nabbrev K2 : {c : Tag} → Path {1} Tag (f c) (f c) → Id {1} Tag c tb → Tag\nK2 p e = tb\n\nabbrev t : Tag\nt = K2 (λ i. ta nil) refl\n",
        r#"{"beneath":null,"code":"differs-from-the-boundary-of-its-extension-type","face":"i = 0","got":"ta {A = ?0 0} nil","reason":0,"unnamed":[],"waited":{"holed":[],"shown":[{"decided":[],"form":"what-is-shown","shown":[{"at":"ta nil","form":"introduced","shown_as":"?0","stands_for":{"a_part":false,"of":{"constructor":"ta","field":"A","form":"field"}}}]}]},"want":"f tb","what":{"not_yet_data":"what-meets-a-boundary"}}"#,
    ),
    // (a text at `[φ ∨ ψ] → A`, between two alternatives: fixtures/surface/reject/cubical/PartsOfAPartialElementDisagreeOnceABlankIsDecided.antt)
    (
        "abbrev sel : {A : Type 0} → ℕ → A → A → A\nsel zero a b = a\nsel (suc n) a b = b\n\nt : (G : 𝕀 → 𝕀 → Type 0) (l1 l3 : (j : 𝕀) → G 0 j) (l2 : (i : 𝕀) → G i 0) (i j : 𝕀) → ℕ\nt G l1 l3 l2 i j = let x : ℕ = _ in let r : [ 0 = i ∨ 0 = j ] → G i j = sel x (search only (l1 j, l2 i)) (search only (l3 j, l2 i)) in let e : Id {0} ℕ x (suc zero) = refl in zero\n",
        r#"{"code":"text-differs-between-alternatives","earlier":"i = 0","face":"j = 0 ∧ i = 0","got":"sel {A = G 0 0} 1 (l2 0) (l2 0)","reason":0,"unnamed":[],"waited":{"holed":[],"shown":[{"decided":[{"blank":"_","when":{"end":"","whole":"refl"}}],"form":"what-is-shown","shown":[]}]},"want":"sel {A = G 0 0} 1 (l1 0) (l3 0)"}"#,
    ),
    // (a boundary's comparison of which its maker's description does not speak, of values: the second component of a `vin`)
    (
        "abbrev Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev Fib : (A C : Type 0) (f : A → C) (c : C) → Type 0\nFib A C f c = (a : A) × Path C (f a) c\n\nabbrev Contr : (C : Type 0) → Type 0\nContr C = (c : C) × ((x : C) → Path C x c)\n\nabbrev Eqv : (A C : Type 0) → Type 0\nEqv A C = (f : A → C) × ((c : C) → Contr (Fib A C f c))\n\nabbrev f : ℕ → ℕ\nf zero = zero\nf (suc n) = suc n\n\nabbrev t : (e : Eqv ℕ ℕ) (a : ℕ) (i : 𝕀) → V i ℕ ℕ e\nt e a i = let c : ℕ = _ in let r : V i ℕ ℕ e = vin i a (f c) in let q : Id ℕ c zero = refl in r\n",
        r#"{"code":"boundary-condition-failed-after-waiting","pair":{"beneath":null,"sides":{"form":"values","left":"0","right":"e.0 a"}},"reason":0,"waited":{"holed":[],"shown":[{"decided":[{"blank":"_","when":{"end":"","whole":"refl"}}],"form":"what-is-shown","shown":[]}]}}"#,
    ),
];

/// What each row's error says, whole, in the rows' order. Only a test that spells a finding's sentence keeps its wording from changing unnoticed.
const SAYS: &[&str] = &[
    "`List ?0` ≟ `ℕ`: does not hold (this comparison, made at this position, had to wait for a metavariable; it failed once that was solved, or when re-run at the end of the declaration; the two sides as the solver recorded them) — here `?0` is the implicit argument {A} of `allNil` (introduced at 16:15)",
    "beneath `x`, `suc x` ≟ `x`: does not hold (this comparison, made at this position, had to wait for a metavariable; it failed once that was solved, or when re-run at the end of the declaration; the two sides as the solver recorded them)",
    "`2 ⊔ ?ℓ0` ≟ `1`: these universe levels cannot be made equal, where `?ℓ0` is the level argument {m} of `Prod` (introduced at 32:12) (this comparison, made at this position, had to wait for a metavariable; it failed once that was solved, or when re-run at the end of the declaration)",
    "a boundary condition checked at this position does not hold once a metavariable it depended on was solved: `1` ≟ `2` — these universe levels cannot be made equal (the two sides as the solver recorded them, either way round)",
    "where `i = 0` this tube starts with `ta {A = ?1 0 0} nil` (at `j = 0`), but the cap is `tb` there — an `hcom`'s tubes must start at the cap (decided only once a metavariable the comparison depended on was solved; the comparison was made at this position) — here `?1` is the implicit field {A} of constructor `ta` (introduced at 20:56); the `_` at 20:24 was given its value when the text at 20:68–20:72 was checked",
    "where `k = 0 ∧ i = 0` this tube is `q (ta {A = ?1 q 0 0 j} nil) j`, but the earlier tube on `i = 0` is `tb` there — an `hcom`'s tubes must agree where they overlap (decided only once a metavariable the comparison depended on was solved; the comparison was made at this position) — here `?1` is the implicit field {A} of constructor `ta` (introduced at 20:75); the `_` at 20:25 was given its value when the text at 20:90–20:94 was checked",
    "on the face `i = 0` this term is `ta {A = ?1 0} nil`, but its type `… [ i = 0 ↦ … ]` requires `tb` there (decided only once a metavariable the comparison depended on was solved; the comparison was made at this position) — here `?1` is the implicit argument {A} of `KA` (introduced at 27:29); the `_` at 27:24 was given its value when the text at 27:42–27:46 was checked",
    "on the face `i = 0` this λ's body is `ta {A = ?0 0} nil`, but the extension (path) type requires `f tb` there (decided only once a metavariable the comparison depended on was solved; the comparison was made at this position) — here `?0` is the implicit field {A} of constructor `ta` (introduced at 27:14)",
    "where `j = 0 ∧ i = 0` this text is `sel {A = G 0 0} 1 (l2 0) (l2 0)`, but as elaborated under `i = 0` it is `sel {A = G 0 0} 1 (l1 0) (l3 0)` there — text at `[φ ∨ ψ] → A` is elaborated once under each alternative, and the results must agree where the alternatives overlap (decided only once a metavariable the comparison depended on was solved; the comparison was made at this position) — the `_` at 10:32 was given its value when the text at 10:168–10:172 was checked",
    "a boundary condition checked at this position does not hold once a metavariable it depended on was solved: `0` ≟ `e.0 a` (the two sides as the solver recorded them, either way round) — the `_` at 22:23 was given its value when the text at 22:87–22:91 was checked",
];

#[test]
fn each_finding_has_its_fields() {
    assert_eq!(SAYS.len(), ROWS.len());
    let mut wrong = Vec::new();
    for (k, (text, matter)) in ROWS.iter().enumerate() {
        let src = format!("{NUMBERS}{text}");
        let c = check(src.clone());
        let t = (c.decls.iter().find(|d| d.name == "t")).expect("declared");
        let Some(e) = t.errors.first() else {
            wrong.push(format!("ROW {k} IS NOT REFUSED"));
            continue;
        };
        let Some(found) = e.message.matter() else {
            wrong.push(format!("ROW {k} HAS NO MATTER: {}", e.words()));
            continue;
        };
        assert_eq!(found.kind(), e.kind, "{text}");
        let wanted: serde_json::Value = serde_json::from_str(matter).expect(matter);
        let found = short(e, &src);
        if found != wanted {
            wrong.push(format!("ROW {k} FOUND {found}\nROW {k} SAYS {}", e.words()));
        }
        if SAYS.get(k).copied() != Some(&*e.words()) {
            wrong.push(format!(
                "ROW {k} SAYS {:?}\nROW {k} WANTED {:?}",
                e.words(),
                SAYS[k]
