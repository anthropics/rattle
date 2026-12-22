



































                ..CheckOptions::on(stack)
                natives,
             what an equation is applied to, or what stands beneath a binder. {:?}",
            "a constructor's application",
            "a side condition",
            "a variable that stands twice",
            "alone",
            "applied to the λ's variable",
            "applied, in a pair",
            "{name}: 8 statements took {eight:?} steps, elaboration and kernel (bounds {bounds:?}; {when_set:?} when set)"
            "{name}: 8 statements took {eight:?} steps, elaboration and kernel (bounds {bounds:?}; {when_set:?} when set)"
            "{name}: one statement more takes {nine:?} steps for {eight:?}: more than half as much again"
            "{name}: one statement more takes {nine:?} steps for {eight:?}: more than half as much again"
            "{n} statements took {steps} elaboration steps (bound {bound}; {when_set} when set)"
            "{n} statements: `t` is a right proof. `simp` probably writes something out as a tree again: what stood at a place, \
            &src,
            (119_000, 57_000),
            (123_506, 39_088),
            (136_964, 66_325),
            (161_000, 51_000),
            (178_000, 87_000),
            (189_099, 40_679),
            (205_253, 41_721),
            (246_000, 53_000),
            (267_000, 55_000),
            (68_198, 29_042),
            (89_000, 38_000),
            (91_145, 43_366),
            ..CheckOptions::on(stack)
            .expect("nat is offered");
            .expect("nat is offered");
            .select("nat")
            .select("nat")
            ALONE_UNDER_A_LAMBDA,
            APPLIED_IN_A_PAIR_UNDER_A_LAMBDA,
            APPLIED_UNDER_A_LAMBDA,
            CheckOptions {
            CONDITION,
            CONS,
            d.errors.first().map(|e| e.message.finding())
            d.status,
            eight.0 <= bounds.0 && eight.1 <= bounds.1,
            eight.0 <= bounds.0 && eight.1 <= bounds.1,
            natives,
            nine.0 * 2 < eight.0 * 3 && nine.1 * 2 < eight.1 * 3,
            nine.0 * 2 < eight.0 * 3 && nine.1 * 2 < eight.1 * 3,
            Status::Admitted,
            steps <= bound,
            TWICE,
            },
         abbrev body : List Stmt\nbody = {} ∷ []\n\n\
         t : (f : ℕ → ℕ) (n m : ℕ) {binds}{given} → wpS {g}body (End ({end})) ((0, 0) ∷ (f n, 0) ∷ (m, 0) ∷ [])\n\
         t f n m {g}{names} = simp {list} {proof}\n",
         wpS {g}(op k d ∷ ss) Ψ u = ({asks}) × wpS {g}ss Ψ (wr 2 (setV ((rd 2 u).0 + (rd 1 u).0) (rd 2 u)) (wr d (setV ((rd 2 u).0 + k) (rd d u)) u))\n\n\
         wpS {g}[] Ψ u = Ψ u\n\
        "(P : ℕ → Type 0) (p : (x : ℕ) → P x) (h : (x : ℕ) → P x → g x ≡ x)",
        "5 statements took {} elaboration steps (bound 407,000; 313,490 when set)",
        "8 statements took {} elaboration steps (bound 474,000; 364,234 when set)",
        "one statement more takes {} steps for {}: more than half as much again",
        "one statement more takes {} steps for {}: twice as much or more",
        "P p h",
        "{PRELUDE}abbrev wpS : {takes}List Stmt → (St → Type 0) → St → Type 0\n\
        "{PRELUDE}t : (P : ℕ → Type 0) (g : ℕ → ℕ) (x : ℕ) (e : g x ≡ x)\n  → ({})\n  → {}\nt P g x e h = simp e h\n",
        (
        (
        (
        (
        (
        (
        ("a pair", PAIR, (122_000, 58_000), (93_954, 44_327)),
        ("an argument", ARGUMENT, (118_000, 56_000), (90_611, 43_048)),
        ("the state", STATE, (86_000, 37_000), (66_193, 28_329)),
        (16, sixteen, 124_000, 98_593),
        (8, eight, 30_000, 23_553),
        (9, nine, 37_000, 29_419),
        (d.steps.elaboration, d.steps.kernel)
        ),
        ),
        ),
        ),
        ),
        ),
        );
        );
        );
        );
        );
        );
        );
        ..
        .collect();
        .map(|i| format!("op {} {}", i % 5, 3 + i % 8))
        // The shape, whatever the figures come to.
        // The shape, whatever the figures come to. (Under 1.24 when set.)
        arrows("P (g x)")
        arrows("P x"),
        asks,
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert_eq!(
        assert_eq!(d.status, Status::Admitted);
        body.join(" ∷ ")
        eight.0
        eight.0
        eight.0
        eight.0 <= 474_000,
        end,
        five.0
        five.0 <= 407_000,
        given: (given, names),
        let (eight, nine) = (steps_of(&family, 8), steps_of(&family, 9));
        let (eight, nine) = (steps_of(&family, 8), steps_of(&family, 9));
        let checked = check_file_with(
        let checked = check_file_with(&src, options);
        let d = (checked.decls.iter()).find(|d| d.name == "t").expect("t");
        let d = (checked.decls.iter()).find(|d| d.name == "t").expect("t");
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
        let options = CheckOptions {
        list,
        nine.0 * 2 < eight.0 * 3,
        nine.0 < eight.0 * 2,
        nine.0,
        nine.0,
        None => Default::default(),
        println!("{name}: 8 and 9 statements: {eight:?} {nine:?}");
        println!("{name}: 8 and 9 statements: {eight:?} {nine:?}");
        Some(ty) => (format!("({ty}) → "), "g ", format!("(g : {ty}) ")),
        };
    ),
    );
    );
    );
    );
    );
    );
    ..ARGUMENT
    ..ARGUMENT
    ..ARGUMENT
    ..ARGUMENT
    ..ARGUMENT
    ..ARGUMENT
    ..ARGUMENT
    ..PLAIN
    ..STATE
    // (177,429 at five), so there is no guard on the shape.
    // for the head's value: 479,004 elaboration steps at five statements. This goal grows sixfold a statement when it is proved by hand too
    // measured when set: 23,553 + 8,673; 29,419 + 10,124; 98,593 + 23,411
    // measured when set: 313,490 + 372,760
    // measured when set: 364,234 + 97,127; 530,033 + 134,072
    // Otherwise each of these takes 4 to 11 million elaboration steps at six statements, and 2.7 to 7.5 million of the kernel's,
    // Otherwise the walk reads such a head back as a tree at each place, whether or not it uses the term, and evaluates the tree
    // Otherwise: 840,162 elaboration steps at six statements, and refused at eight.
    // sixfold for each statement more. From seven or eight on the call meets its own count of steps, so that a right proof is refused.
    // The second reading read what stands beneath a binder back as a tree: to see which variables it mentions, for the kernel to infer its type, and
    // The shape, whatever the figures come to: one statement more cost sixfold. (1.25 when set.)
    // The shape: one statement more cost four- to sixfold. (1.46 when set.)
    // to make a λ of it, whose value then shared nothing; and the kernel checked that λ as a tree against the argument's type.
    /// the hypotheses of `t` after `f`, `n`, `m` (and `g`), and their names
    /// the list that `simp` is given
    /// the type of `g`, a function that the weakest precondition takes and the equation is about, if there is one
    /// what a statement asks of the state `u`
    /// what the last cell that is read holds in the end
    ] {
    ] {
    ] {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    asks: "(rd 2 u).0 ≡ (rd 2 u).0",
    asks: "g ((rd 2 u).0 , (rd 1 u).0) ≡ g ((rd 2 u).0 , (rd 1 u).0)",
    asks: "g (rd 2 u ∷ u) ≡ g (rd 2 u ∷ u)",
    asks: "g (rd 2 u).0 (rd 2 u).0 ≡ g (rd 2 u).0 (rd 2 u).0",
    asks: "g (rd 2 u).0 ≡ g (rd 2 u).0",
    asks: "g (λ y. ((rd 2 u).0 + y , y)) ≡ g (λ y. ((rd 2 u).0 + y , y))",
    asks: "g (λ y. (rd 2 u).0 + y + (rd 1 u).0) ≡ g (λ y. (rd 2 u).0 + y + (rd 1 u).0)",
    asks: "g (λ y. (rd 2 u).0) ≡ g (λ y. (rd 2 u).0)",
    asks: "g 1 u ≡ g 1 u",
    asks: "g u ≡ g u",
    asks: &'static str,
    assert!(
    assert!(
    assert!(
    assert!(
    end: "f n",
    end: "f n",
    end: "n",
    end: "n",
    end: &'static str,
    for (n, (steps, _), bound, when_set) in [
    for (name, family, bounds, when_set) in [
    for (name, family, bounds, when_set) in [
    g: None,
    g: Option<&'static str>,
    g: Some("(j : 𝕀) → St → ℕ [ j = 0 ↦ 0 ]"),
    g: Some("(ℕ → Cell) → ℕ"),
    g: Some("(ℕ → ℕ) → ℕ"),
    g: Some("(ℕ → ℕ) → ℕ"),
    g: Some("Cell → ℕ"),
    g: Some("St → ℕ"),
    g: Some("ℕ → ℕ → ℕ"),
    g: Some("ℕ → ℕ"),
    given: (
    given: ("(cm : (x y : ℕ) → x + y ≡ y + x)", "cm"),
    given: ("(h : (c : Cell) → g c ≡ c.0)", "h"),
    given: ("(h : (s : St) → g s ≡ 0)", "h"),
    given: ("(h : (w : ℕ → ℕ) → g (λ y. (w y , y)) ≡ w 0)", "h"),
    given: ("(h : (w : ℕ → ℕ) → g (λ y. w y) ≡ w 0)", "h"),
    given: ("(h : (x : ℕ) → g (λ y. x) ≡ x)", "h"),
    given: ("(h : (x : ℕ) → g x x ≡ x)", "h"),
    given: ("(h : (x : ℕ) → g x ≡ x)", "h"),
    given: ("(h : f n ≡ n)", "h"),
    given: ("(h : f n ≡ n)", "h"),
    given: (&'static str, &'static str),
    let (eight, nine) = (steps_of(&PERMUTATION, 8), steps_of(&PERMUTATION, 9));
    let (eight, nine, sixteen) = (at(8), at(9), at(16));
    let (takes, g, binds) = match family.g {
    let arrows = |each: &str| vec![each; 8000].join(" → ");
    let at = |n| steps_of(&PLAIN, n);
    let body: Vec<String> = (0..n)
    let Family {
    let five = steps_of(&STUCK_OUT_S, 5);
    let proof = (0..n).fold("refl".to_string(), |rest, _| format!("(refl , {rest})"));
    let src = format!(
    let src = format!(
    list: "(h, p)",
    list: "cm",
    list: "h",
    list: "h",
    list: "h",
    list: &'static str,
    println!("5 statements: {five:?}");
    println!("8 and 9 statements: {eight:?} {nine:?}");
    println!("8, 9, 16 statements: {eight:?} {nine:?} {sixteen:?}");
    }
    }
    }
    } = family;
    })
    });
    };
  [] : List A
  op : ℕ → ℕ → Stmt
  ◌∷◌ : A → List A → List A
"#;
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//! **What an equation is applied to**. Where the equation takes an argument, `h : (x : ℕ) → g x ≡ x` at `g (rd 2 u).0`, the
//! **What stands beneath a binder**. Where the side that is looked for holds a λ, `h : (w : ℕ → ℕ) → g (λ y. w y) ≡ w 0`, the matcher's second
//! An equation that permutes its variables is applied only where that makes the term smaller, and the order counted a graph as a tree. Both grew
//! argument was read back as a tree three times over: for the kernel to infer its type, which the matcher holds against the variable's; into the
//! back in two steps, `f n`, and is no folded call over the state. The text is the one by which the fault was found, with its own `≡`, `refl` and `List`. It is
//! built here and is no fixture: other tests normalize every definition of a fixture.
//! Cost guard: `simp` on a weakest precondition that goes through a LIST of statements. A state is a
//! Each time an equation has fitted at a place, `simp` reads back what stood there, to ask whether the rewrite would leave it as it is
//! eight, in the end sixfold for each one more; at nine the call met its own count of steps, so that a right proof
//! four- to sixfold a statement, the first in the kernel's steps too, and were refused at seven and at eight statements.
//! graph in memory and a tree of 6ⁿ nodes when it is written out.
//! instance, so that the kernel checked the tree in the round's line and again in the proof; and the line's end, the next goal, was a tree of values.
//! list of cells, and each statement names the state before it six times where it writes the next. So the state after n statements is a small
//! reading finds what stands for `w` beneath the binder. It read that back as a tree, made a λ of the tree, and the kernel checked the λ as a tree: fivefold a
//! statement, and refused at six.
//! The numbers are the native ones on purpose. With unary numbers the same text never showed the fault: there what stands at a place is read
//! was refused. Now it is read back as a graph.
//! written, and keeps it to tell equations that go on for ever. It read it back as a tree: 412,805 steps at seven statements, 2,409,063 at
/// A family of texts. A statement asks one equation of the state and makes two writes: its line names the state six times.
/// A term that is rewritten under each of many binders is looked up among what was found at its own depth.
/// It has a side condition, which a fact of the list proves at the same argument.
/// Its variable stands twice in the side that is looked for: the second place is held against the first.
/// matcher's second reading, which makes a λ of what stands there.
/// So too, and the λ's body is more than the variable's application, so that the λ is no η-expansion.
/// The argument is a constructor's application.
/// The argument is an introduction, a pair, whose parts are calls over the state.
/// The argument is the state itself.
/// The elaboration and kernel steps of `t`, a proof by `simp` over a body of `n` statements, which must be admitted.
/// The equation permutes its variables, so it is applied only where that makes the term smaller in the order on terms.
/// The equation takes an argument, and what stands for it is a call over the state.
/// The side that is looked for holds a λ, and the equation's variable stands applied to the λ's variable. What stands for it is found beneath the binder, by the
/// The text by which the fault was found: the equation takes no argument.
/// The variable stands alone beneath the binder.
/// What a statement asks holds a stuck `out_s` over the state: `g 1 u` is of a subtype, and stands where a number is wanted.
abbrev Cell : Type 0
abbrev End : ℕ → St → Type 0
abbrev hd : St → Cell
abbrev rd : ℕ → St → Cell
abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
abbrev setV : ℕ → Cell → Cell
abbrev St : Type 0
abbrev tl : St → St
abbrev wr : ℕ → Cell → St → St
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
Cell = ℕ × ℕ
const ALONE_UNDER_A_LAMBDA: Family = Family {
const APPLIED_IN_A_PAIR_UNDER_A_LAMBDA: Family = Family {
const APPLIED_UNDER_A_LAMBDA: Family = Family {
const ARGUMENT: Family = Family {
const CONDITION: Family = Family {
const CONS: Family = Family {
const PAIR: Family = Family {
const PERMUTATION: Family = Family {
const PLAIN: Family = Family {
const PRELUDE: &str = r#"from Prim.Native.Nat use ℕ, zero, suc, ◌+◌
const STATE: Family = Family {
const STUCK_OUT_S: Family = Family {
const TWICE: Family = Family {
data List (A : Type 0) : Type 0 where
data Stmt : Type 0 where
End n u = rd 1 u ≡ (n, 0)
fn a_stuck_cubical_head_is_not_read_back_and_evaluated_again() {
fn one_term_under_many_binders_takes_steps_by_their_number() {
fn steps_of(family: &Family, n: usize) -> (u64, u64) {
fn the_order_on_terms_goes_through_a_graph_once() {
fn what_an_equation_is_applied_to_is_not_written_out_as_a_tree() {
fn what_stands_beneath_a_binder_is_not_written_out_as_a_tree() {
fn what_stood_at_a_place_is_not_written_out_as_a_tree() {
hd (x ∷ xs) = x
hd [] = (0, 0)
infix 4 ◌≡◌
infixr 5 ◌∷◌
rd (suc n) u = rd n (tl u)
rd zero u = hd u
refl {a = a} = λ _. a
setV v c = (v, c.1)
St = List Cell
struct Family {
tl (x ∷ xs) = xs
tl [] = []
use antt_elab::session::{CheckOptions, Status, check_file_with};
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
};
};
};
};
};
};
};
};
};
};
};
};
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]
