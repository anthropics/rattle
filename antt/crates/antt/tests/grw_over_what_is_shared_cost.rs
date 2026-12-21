// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: `grw` in a goal whose parts are shared. A value is a graph in memory, and the plain read-back
//! writes it as a tree, with a copy for each mention. A call must not pay for that tree, nor make the kernel pay.
//!
//! The texts are built here and are no fixtures: other tests normalize every definition of a fixture.

use antt_elab::session::{CheckOptions, Status, check_file_with};

/// The elaboration and kernel steps of `t` in `src`, which must be admitted.
fn steps_of_t(src: String, what: String) -> (u64, u64) {
    antt_terms::with_large_stack(move |stack| {
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
            .select("nat")
            .expect("nat is offered");
        let checked = check_file_with(
            &src,
            CheckOptions {
                natives,
                ..CheckOptions::on(stack)
            },
        );
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let d = (checked.decls.iter()).find(|d| d.name == "t").expect("t");
        assert_eq!(
            d.status,
            Status::Admitted,
            "{what}: `t` is a right proof. `grw` probably writes something out as a tree again. {:?}",
            d.errors.first().map(|e| e.message.finding())
        );
        (d.steps.elaboration, d.steps.kernel)
    })
}

/// `w n` is a full tree of `sep`s, n deep, whose two halves are one value at each level; `wb n` has `b` for its leftmost leaf. `under` makes the
/// goal's two sides of the two.
fn a_tree_of_stars(n: usize, under: fn(String) -> String) -> (u64, u64) {
    let (left, right) = (under(format!("w {n}")), under(format!("wb {n}")));
    let src = format!(
        "from Prim.Native.Nat use ℕ, zero, suc

mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr) (ex : (A : Type 0) → (A → Pr) → Pr)
    (id⊢ : (P : Pr) → ent P P)
    (via : (P R Q : Pr) → ent P Q → ent Q R → ent P R)
    (monoL : (P P' Q : Pr) → ent P P' → ent (sep P Q) (sep P' Q))
    (monoR : (P Q Q' : Pr) → ent Q Q' → ent (sep P Q) (sep P Q'))
    (ex-mono : (A : Type 0) (K K' : A → Pr) → ((x : A) → ent (K x) (K' x)) → ent (ex A K) (ex A K'))
    (a b : Pr) (ab : ent a b) where

  abbrev w : ℕ → Pr
  w zero = a
  w (suc n) = sep (w n) (w n)

  abbrev wb : ℕ → Pr
  wb zero = b
  wb (suc n) = sep (wb n) (w n)

  t : ent ({left}) ({right})
  t = grw (via, id⊢, monoL, monoR, ex-mono, ab)
"
    );
    steps_of_t(src, format!("a tree {n} deep"))
}

/// The tree is the goal's side.
fn a_tree(n: usize) -> (u64, u64) {
    a_tree_of_stars(n, |tree| tree)
}

/// It stands under a binder, which a congruence's premise goes under: what the part becomes is closed over that binder.
fn a_tree_under_a_binder(n: usize) -> (u64, u64) {
    a_tree_of_stars(n, |tree| format!("ex ℕ (λ x. {tree})"))
}

/// The same tree with `sep` a constructor, and written with `let`s: no call stands for a part, so it shares its parts through introductions alone, of which the
/// kernel infers no type. `head`, `own`, `pr`: the data type as its declaration begins, as its constructors name it, and as the text uses it. `under` makes the goal's two
/// sides of the two trees.
fn a_tree_of_constructors(
    n: usize,
    [head, own, pr]: [&str; 3],
    under: fn(String) -> String,
) -> (u64, u64) {
    let halves: String = (2..=n)
        .map(|i| format!("let z{i} : P = sep z{} z{} in ", i - 1, i - 1))
        .collect();
    let with_b: String = (2..=n)
        .map(|i| format!("let y{i} : P = sep y{} z{} in ", i - 1, i - 1))
        .collect();
    let left = under(format!("let z1 : P = sep a a in {halves}sep z{n} z{n}"));
    let right = under(format!(
        "let z1 : P = sep a a in {halves}let y1 : P = sep b a in {with_b}sep y{n} z{n}"
    ));
    let src = format!(
        "from Prim.Native.Nat use ℕ

data {head} : Type 1 where
  a b : {own}
  sep : {own} → {own} → {own}
  ex : (A : Type 0) → (A → {own}) → {own}

abbrev P : Type 1
P = {pr}

data ent : P → P → Type 1 where
  ax : (x y : P) → ent x y

id⊢ : (X : P) → ent X X
id⊢ X = ax X X

via : (X Z Y : P) → ent X Y → ent Y Z → ent X Z
via X Z Y p q = ax X Z

monoL : (X X' Y : P) → ent X X' → ent (sep X Y) (sep X' Y)
monoL X X' Y p = ax (sep X Y) (sep X' Y)

monoR : (X Y Y' : P) → ent Y Y' → ent (sep X Y) (sep X Y')
monoR X Y Y' p = ax (sep X Y) (sep X Y')

ex-mono : (A : Type 0) (K K' : A → P) → ((x : A) → ent (K x) (K' x)) → ent (ex A K) (ex A K')
ex-mono A K K' p = ax (ex A K) (ex A K')

ab : ent a b
ab = ax a b

t : ent ({left}) ({right})
t = grw (via, id⊢, monoL, monoR, ex-mono, ab)
"
    );
    steps_of_t(src, format!("a tree of constructors {n} deep"))
}

/// The tree is the goal's side, and its data type has a parameter, so that no constructor says of what type it is.
fn constructors_of_a_type_with_a_parameter(n: usize) -> (u64, u64) {
    a_tree_of_constructors(n, ["Pr (T : Type 0)", "Pr T", "Pr ℕ"], |tree| tree)
}

