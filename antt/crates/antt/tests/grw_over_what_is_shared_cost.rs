






































                ..CheckOptions::on(stack)
                natives,
            "a function of a pair is added",
            "a number is added",
            "a tree under a binder",
            "constructors of a type with a parameter",
            "constructors under a binder",
            "{name}, {n}: {at_n:?} steps, elaboration and kernel (bounds {bounds:?})"
            "{name}: at {n} it takes {at_n:?} steps, and at {one_more} {next:?}: more than half as much again"
            "{what}: `t` is a right proof. `grw` probably writes something out as a tree again. {:?}",
            &src,
            (265_000, 66_000),
            (302_000, 77_000),
            (457_000, 66_000),
            (587_000, 86_000),
            (733_000, 111_000),
            .expect("nat is offered");
            .select("nat")
            [24, 25],
            [24, 25],
            [24, 25],
            [8, 9],
            [8, 9],
            a_function_of_a_pair_is_added,
            a_number_is_added,
            a_tree_under_a_binder,
            at_n.0 <= bounds.0 && at_n.1 <= bounds.1,
            CheckOptions {
            constructors_of_a_type_with_a_parameter,
            constructors_under_a_binder,
            d.errors.first().map(|e| e.message.finding())
            d.status,
            next.0 * 2 < at_n.0 * 3 && next.1 * 2 < at_n.1 * 3,
            Status::Admitted,
            },
        "from Prim.Native.Nat use ℕ
        "from Prim.Native.Nat use ℕ, zero, suc
        "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌
        "let z1 : P = sep a a in {halves}let y1 : P = sep b a in {with_b}sep y{n} z{n}"
        (
        (
        (
        (
        (
        ("a tree of stars", a_tree, [24, 25], (410_000, 63_000)),
        (d.steps.elaboration, d.steps.kernel)
        ),
        ),
        ),
        ),
        ),
        );
        );
        );
        );
        .collect();
        .collect();
        .collect();
        .map(|i| format!("let y{i} : P = sep y{} z{} in ", i - 1, i - 1))
        .map(|i| format!("let z{i} : P = sep z{} z{} in ", i - 1, i - 1))
        .map(|i| format!("op {} {}", i % 5, 3 + i % 8))
        // The shape, whatever the figures come to.
        assert!(
        assert!(
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert_eq!(
        body.join(" ∷ "),
        let (at_n, next) = (family(n), family(one_more));
        let checked = check_file_with(
        let d = (checked.decls.iter()).find(|d| d.name == "t").expect("t");
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
        println!("{name}: {n} and {one_more}: {at_n:?} {next:?}");
        state("K"),
        state("m"),
    (a b : Pr) (ab : ent a b) where
    (ex-mono : (A : Type 0) (K K' : A → Pr) → ((x : A) → ent (K x) (K' x)) → ent (ex A K) (ex A K'))
    (id⊢ : (P : Pr) → ent P P)
    (mono : {mono}) (h : le m K)
    (monoL : (P P' Q : Pr) → ent P P' → ent (sep P Q) (sep P' Q))
    (monoR : (P Q Q' : Pr) → ent Q Q' → ent (sep P Q) (sep P Q'))
    (via : (P R Q : Pr) → ent P Q → ent Q R → ent P R)
    ));
    );
    );
    );
    // (its name, the family, two sizes, and the bounds at the first)
    // 8,035,405 + 5,321,044, sixfold for each one more, and seven were refused; with the pair, five took 4,486,392 + 2,792,334, and six were refused. Under a binder the
    // Before: a tree 16 deep took 7,277,178 + 5,116,557 steps, twice for each level more, and one 24 deep was refused. Six statements took
    // measured: 315,206 + 48,405; 354,375 + 50,637; 203,278 + 50,169; 232,313 + 58,933; the constructors: 563,951 + 85,304; 451,633 + 66,109
    // tree was refused from 16 deep on. Both trees of constructors were refused at 24 deep; under a binder, from 18 on.
    [head, own, pr]: [&str; 3],
    ];
    a_cell_after(n, "(rd 1 u).0", mono)
    a_cell_after(n, "q ((rd 1 u).0 , (rd 1 u).0)", mono)
    a_tree_of_constructors(n, ["Pr (T : Type 0)", "Pr T", "Pr ℕ"], |tree| tree)
    a_tree_of_constructors(n, ["Pr", "Pr", "Pr"], |tree| format!("ex ℕ (λ x. {tree})"))
    a_tree_of_stars(n, |tree| format!("ex ℕ (λ x. {tree})"))
    a_tree_of_stars(n, |tree| tree)
    antt_terms::with_large_stack(move |stack| {
    for (name, family, [n, one_more], bounds) in families {
    let (left, right) = (under(format!("w {n}")), under(format!("wb {n}")));
    let body: Vec<String> = (0..n)
    let families: [Row; 6] = [
    let halves: String = (2..=n)
    let left = under(format!("let z1 : P = sep a a in {halves}sep z{n} z{n}"));
    let mono = "(a b : ℕ) (c : Cell) → le a b → le (a + q c) (b + q c)";
    let mono = "(a b c : ℕ) → le a b → le (a + c) (b + c)";
    let right = under(format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let state = |x: &str| format!("((0, 0) ∷ (f n, 0) ∷ ({x}, 0) ∷ [])");
    let with_b: String = (2..=n)
    n: usize,
    steps_of_t(src, format!("a tree of constructors {n} deep"))
    steps_of_t(src, format!("a tree {n} deep"))
    steps_of_t(src, format!("{n} statements"))
    type Family = fn(usize) -> (u64, u64);
    type Row = (&'static str, Family, [usize; 2], (u64, u64));
    under: fn(String) -> String,
    }
    })
  [] : List A
  a b : {own}
  abbrev w : ℕ → Pr
  abbrev wb : ℕ → Pr
  ax : (x y : P) → ent x y
  ex : (A : Type 0) → (A → {own}) → {own}
  op : ℕ → ℕ → Stmt
  sep : {own} → {own} → {own}
  t : ent ({left}) ({right})
  t = grw (via, id⊢, monoL, monoR, ex-mono, ab)
  w (suc n) = sep (w n) (w n)
  w zero = a
  wb (suc n) = sep (wb n) (w n)
  wb zero = b
  → le (rd 2 (run q body {})).0 (rd 2 (run q body {})).0
  ◌∷◌ : A → List A → List A
"
"
",
#[test]
) -> (u64, u64) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! Cost guard: `grw` in a goal whose parts are shared. A value is a graph in memory, and the plain read-back
//! The texts are built here and are no fixtures: other tests normalize every definition of a fixture.
//! writes it as a tree, with a copy for each mention. A call must not pay for that tree, nor make the kernel pay.
/// `mono` is the congruence that goes past it.
/// `w n` is a full tree of `sep`s, n deep, whose two halves are one value at each level; `wb n` has `b` for its leftmost leaf. `under` makes the
/// goal's two sides of the two.
/// It is a pair of such calls: a record value, of which the kernel infers no type, so that it is checked against the argument's.
/// It stands under a binder, which a congruence's premise goes under: what the part becomes is closed over that binder.
/// kernel infers no type. `head`, `own`, `pr`: the data type as its declaration begins, as its constructors name it, and as the text uses it. `under` makes the goal's two
/// sides of the two trees.
/// statement names the state before it six times where it writes the next. What a statement adds is `added`, a number made of the state `u`, and
/// The congruence's third argument is a call over the state.
/// The elaboration and kernel steps of `t` in `src`, which must be admitted.
/// The number in a cell after `n` statements is bounded, given a bound on what stood there at first. A state is a list of cells, and each
/// The same tree with `sep` a constructor, and written with `let`s: no call stands for a part, so it shares its parts through introductions alone, of which the
/// The tree is the goal's side, and its data type has a parameter, so that no constructor says of what type it is.
/// The tree is the goal's side.
/// The tree stands under a λ, which the matcher proposes for an argument of the congruence.
ab : ent a b
ab = ax a b
abbrev body : List Stmt
abbrev Cell : Type 0
abbrev hd : St → Cell
abbrev P : Type 1
abbrev rd : ℕ → St → Cell
abbrev run : (Cell → ℕ) → List Stmt → St → St
abbrev setV : ℕ → Cell → Cell
abbrev St : Type 0
abbrev tl : St → St
abbrev wr : ℕ → Cell → St → St
body = {} ∷ []
Cell = ℕ × ℕ
data ent : P → P → Type 1 where
data List (A : Type 0) : Type 0 where
data Stmt : Type 0 where
data {head} : Type 1 where
ex-mono : (A : Type 0) (K K' : A → P) → ((x : A) → ent (K x) (K' x)) → ent (ex A K) (ex A K')
ex-mono A K K' p = ax (ex A K) (ex A K')
fn a_cell_after(n: usize, added: &str, mono: &str) -> (u64, u64) {
fn a_function_of_a_pair_is_added(n: usize) -> (u64, u64) {
fn a_number_is_added(n: usize) -> (u64, u64) {
fn a_tree(n: usize) -> (u64, u64) {
fn a_tree_of_constructors(
fn a_tree_of_stars(n: usize, under: fn(String) -> String) -> (u64, u64) {
fn a_tree_under_a_binder(n: usize) -> (u64, u64) {
fn constructors_of_a_type_with_a_parameter(n: usize) -> (u64, u64) {
fn constructors_under_a_binder(n: usize) -> (u64, u64) {
fn steps_of_t(src: String, what: String) -> (u64, u64) {
fn what_grw_builds_is_as_shared_as_what_it_walked() {
hd (x ∷ xs) = x
hd [] = (0, 0)
id⊢ : (X : P) → ent X X
id⊢ X = ax X X
infixr 5 ◌∷◌
mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr) (ex : (A : Type 0) → (A → Pr) → Pr)
monoL : (X X' Y : P) → ent X X' → ent (sep X Y) (sep X' Y)
monoL X X' Y p = ax (sep X Y) (sep X' Y)
monoR : (X Y Y' : P) → ent Y Y' → ent (sep X Y) (sep X Y')
monoR X Y Y' p = ax (sep X Y) (sep X Y')
P = {pr}
rd (suc n) u = rd n (tl u)
rd zero u = hd u
run q (op k d ∷ ss) u = run q ss (wr 2 (setV ((rd 2 u).0 + {added}) (rd 2 u)) (wr d (setV ((rd 2 u).0 + k) (rd d u)) u))
run q [] u = u
setV v c = (v, c.1)
St = List Cell
t : (f : ℕ → ℕ) (q : Cell → ℕ) (n m K : ℕ) (le : ℕ → ℕ → Type 0) (tr : (a b c : ℕ) → le a b → le b c → le a c) (rf : (a : ℕ) → le a a)
t : ent ({left}) ({right})
t = grw (via, id⊢, monoL, monoR, ex-mono, ab)
t f q n m K le tr rf mono h = grw (tr, rf, mono, h)
tl (x ∷ xs) = xs
tl [] = []
use antt_elab::session::{CheckOptions, Status, check_file_with};
via : (X Z Y : P) → ent X Y → ent Y Z → ent X Z
via X Z Y p q = ax X Z
wr (suc n) c u = hd u ∷ wr n c (tl u)
wr zero c u = c ∷ tl u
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
}
