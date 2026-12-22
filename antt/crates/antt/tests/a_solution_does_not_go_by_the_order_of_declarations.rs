






























                        "{text}{d:?}"
                        antt_elab::session::Status::Admitted,
                        d.status,
                    );
                    assert_eq!(
                bodies.collect::<Option<Vec<_>>>().expect("bodies")
                continue;
                for d in &checked.decls {
                let bodies = of_w.flat_map(|v| v.auxiliaries).map(|it| it.2);
                let checked = antt_elab::session::check_file(&text, stack);
                let of_w = (views.into_iter().flatten()).filter(|v| v.name.contains(".w"));
                let views = antt_elab::report::kernel_views(&checked);
                }
            "{what}"
            if order.iter().any(|n| place(definition(n).1) > place(n)) {
            let above: Vec<&str> = order.iter().map(|n| definition(n).2).collect();
            let place = |name: &str| order.iter().position(|n| *n == name);
            let text = format!("{PRELUDE}{}\n{below}", above.join("\n"));
            terms.insert(antt_terms::with_large_stack(move |stack| {
            terms.len() == 1 || CONVERTIBLE_ALONE.contains(what),
            }
            }));
        "",
        "",
        "",
        "abbrev Fam : ℕ → ℕ → Type 0\nFam a zero = Box ℕ a\nFam a (suc k) = ℕ\n",
        "abbrev g : ℕ → ℕ → ℕ\ng a zero = a\ng a (suc k) = k\n",
        "abbrev gr : ℕ → ℕ → ℕ × ℕ\ngr a zero = (a, a)\ngr a (suc k) = (k, a)\n",
        "abbrev mk : ℕ → ℕ → ℕ × ℕ\nmk a q = (g a q, a)\n",
        "Fam",
        "g",
        "g",
        "gr",
        "mk",
        );
        .collect()
        .flat_map(|k| orders(&others(k)).into_iter().map(move |rest| (k, rest)))
        .map(|(k, rest)| [vec![names[k]], rest].concat())
        assert!(
        assert!(terms.iter().all(|it| !it.is_empty()), "{what}");
        for order in orders(names) {
        let mut terms = std::collections::BTreeSet::new();
        return vec![vec![]];
        }
    "a blank of a cubical subtype",
    "at a record type",
    "both come to blanks",
    "both records hold blanks",
    "the two meet at one head on the way",
    "the two meet at one head, at a record type",
    "two fields of one call",
    (
    (
    (
    (
    ("a blank of a cubical subtype", &["g", "mk", "idr"], "\
    ("a wrapper", &["g", "idf"], "\
    ("at a record type", &["g", "mk", "idr"], "\
    ("blanks in the fields of a record", &["gr", "two"], "\
    ("both come to blanks", &["g", "idf", "k"], "\
    ("both records hold blanks", &["g", "mk", "two"], "\
    ("both unfold, and the other side is stuck", &["g", "h", "k"], "\
    ("eliminators pile up on the other side", &["g", "g2", "h", "idf"], "\
    ("g2", "g", "abbrev g2 : ℕ → ℕ → ℕ\ng2 a q = g a q\n"),
    ("h", "", "abbrev h : ℕ → ℕ\nh zero = zero\nh (suc k) = k\n"),
    ("idf", "", "abbrev idf : ℕ → ℕ\nidf x = x\n"),
    ("idr", "", "abbrev idr : ℕ × ℕ → ℕ × ℕ\nidr x = x\n"),
    ("IdT", "", "abbrev IdT : Type 0 → Type 0\nIdT A = A\n"),
    ("k", "", "abbrev k : ℕ → ℕ\nk x = x\n"),
    ("the other side is stuck on a blank", &["idf", "h"], "\
    ("the two meet at one head on the way", &["g", "idf", "k"], "\
    ("the two meet at one head, at a record type", &["g", "two", "idr"], "\
    ("two fields of one call", &["g", "two", "k"], "\
    ("two", "", "abbrev two : ℕ → ℕ → ℕ × ℕ\ntwo a b = (a, b)\n"),
    ("types", &["IdT", "Fam"], "\
    ("under a face", &["g", "idf", "k"], "\
    (0..names.len())
    ),
    ),
    ),
    ),
    for (what, names, below) in SHAPES {
    if names.is_empty() {
    let definition = |name: &str| DEFINITIONS.iter().find(|d| d.0 == name).expect("listed");
    let others = |k| [&names[..k], &names[k + 1..]].concat();
    }
    }
  box : Box A n
  box_t : BoxT A
  suc : ℕ → ℕ
  zero : ℕ
"),
"),
"),
"),
"),
"),
"),
"),
"),
"),
"),
"),
"),
"),
";
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a blank is solved to does not turn on the order of definitions that do not rest on each other.
/// Each definition's name, the one that it names, and its text.
/// In these the order picks between spellings that convert.
/// What is tried, the definitions that are put in every order, and the text below them.
];
];
];
abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
const CONVERTIBLE_ALONE: &[&str] = &[
const DEFINITIONS: &[(&str, &str, &str)] = &[
const PRELUDE: &str = "\
const SHAPES: &[(&str, &[&str], &str)] = &[
data Box (A : Type 0) (n : A) : Type 0 where
data BoxT (A : Type 0) : Type 0 where
data ℕ : Type 0 where
fn every_order_gives_one_term() {
fn orders(names: &[&'static str]) -> Vec<Vec<&'static str>> {
infix 4 ◌≡◌
refl {a = a} = λ _. a
via : (i : 𝕀) (P : ℕ × ℕ → Type 0) (m : (ℕ × ℕ) [ i = 0 ∧ i = 1 ↦ (zero, zero) ]) → Box (ℕ × ℕ) (idr m) → P m → ℕ
via : (m n : ℕ) → Box (ℕ × ℕ) (idr (two m n)) → ℕ
via : (m n k q : ℕ) → two m n ≡ mk k q → Box ℕ k → ℕ
via : (P : Type 0 → Type 0) (M : Type 0) → BoxT (IdT M) → P M → ℕ
via : (P : ℕ × ℕ → Type 0) (m : ℕ × ℕ) → Box (ℕ × ℕ) (idr m) → P m → ℕ
via : (P : ℕ → Type 0) (m : ℕ) (c : ℕ) → ((i : 𝕀) → ℕ [ i = 0 ↦ k (idf m) | i = 1 ↦ c ]) → P m → ℕ
via : (P : ℕ → Type 0) (m : ℕ) → Box ℕ (idf m) → P m → ℕ
via : (P : ℕ → Type 0) (m : ℕ) → Box ℕ (idf m) → P m → ℕ
via : (P : ℕ → Type 0) (m : ℕ) → Box ℕ (k ((two m zero).0)) → P m → ℕ
via : (P : ℕ → Type 0) (m : ℕ) → Box ℕ (k (h (suc m))) → P m → ℕ
via : (P : ℕ → Type 0) (m : ℕ) → Box ℕ (k (idf m)) → P m → ℕ
via : (P : ℕ → Type 0) (m n : ℕ) → Box (ℕ × ℕ) (two m n) → P m → ℕ
via : (P : ℕ → Type 0) (m n : ℕ) → idf m ≡ h n → Box ℕ n → P m → ℕ
via : (P : ℕ → Type 0) (m n : ℕ) → idf m ≡ k n → Box ℕ n → P m → ℕ
via i P m x p = zero
via m n k q e x = m
via m n x = m
via P m c x p = m
via P m n r x p = m
via P m n r x p = m
via P m n x p = m
via P m x p = m
via P m x p = m
via P m x p = m
via P m x p = m
via P m x p = m
via P M x p = zero
via P m x p = zero
via2 : (P : Type 0 → Type 0) (M : Type 0) → IdT M → P M → ℕ
via2 : (P : ℕ → Type 0) (m n : ℕ) → idf m ≡ k n → Box ℕ m → P n → ℕ
via2 P m n r x p = m
via2 P M x p = zero
w : (a q : ℕ) → Box (ℕ × ℕ) (two (g a q) a) → ℕ
w : (a q : ℕ) → Box ℕ a → ℕ
w : (i : 𝕀) (P : ℕ × ℕ → Type 0) (a q : ℕ) → Box (ℕ × ℕ) (mk a q) → P (mk a q) → ℕ
w : (P : Type 0 → Type 0) (a b q : ℕ) → a ≡ b → BoxT (Fam a q) → P (Fam b q) → ℕ
w : (P : ℕ × ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box (ℕ × ℕ) (mk a q) → P (mk b q) → ℕ
w : (P : ℕ → Type 0) (a b : ℕ) → a ≡ b → Box ℕ a → P (h b) → ℕ
w : (P : ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box (ℕ × ℕ) (gr a q) → P (gr b q).0 → ℕ
w : (P : ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box ℕ ((two zero (g a q)).1) → P ((two zero (g b q)).1) → ℕ
w : (P : ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box ℕ (g a q) → P (g b q) → ℕ
w : (P : ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box ℕ (g a q) → P (g b q) → ℕ
w : (P : ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box ℕ (h (g a q)) → P (h (g b q)) → ℕ
w : (P : ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box ℕ (h (h (g2 a q))) → P (h (h (g2 b q))) → ℕ
w : (P : ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box ℕ (idf (g a q)) → P (idf (g b q)) → ℕ
w : (P : ℕ → Type 0) (a b q c : ℕ) → a ≡ b → g a q ≡ c → P (g b q) → ℕ
w a q x = via _ _ _ q refl x
w a q x = via _ _ x
w i P a q x p = via i P _ x p
w P a b e x p = via P _ _ refl x (rw e p)
w P a b q c e x p = via P _ c x (rw e p)
w P a b q e x p = via P _ _ refl x (rw e p)
w P a b q e x p = via P _ _ x (rw e p)
w P a b q e x p = via P _ x (rw e p)
w P a b q e x p = via P _ x (rw e p)
w P a b q e x p = via P _ x (rw e p)
w P a b q e x p = via P _ x (rw e p)
w P a b q e x p = via P _ x (rw e p)
w P a b q e x p = via P _ x (rw e p)
w P a b q e x p = via P _ x (rw e p)
w2 : (P : Type 0 → Type 0) (a b q : ℕ) → a ≡ b → Fam a q → P (Fam b q) → ℕ
w2 : (P : ℕ → Type 0) (a b q : ℕ) → a ≡ b → Box ℕ (g a q) → P (g b q) → ℕ
w2 : (P : ℕ → Type 0) (a b q c : ℕ) → a ≡ b → g a q ≡ c → P (g b q) → ℕ
w2 P a b q c e x p = via P _ c (λ i. x i) (rw e p)
w2 P a b q e x p = via2 P _ _ refl x (rw e p)
w2 P a b q e x p = via2 P _ x (rw e p)
}
}
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
