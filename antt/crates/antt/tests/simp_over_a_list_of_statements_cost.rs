// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: `simp` on a weakest precondition that goes through a LIST of statements. A state is a
//! list of cells, and each statement names the state before it six times where it writes the next. So the state after n statements is a small
//! graph in memory and a tree of 6ⁿ nodes when it is written out.
//!
//! Each time an equation has fitted at a place, `simp` reads back what stood there, to ask whether the rewrite would leave it as it is
//! written, and keeps it to tell equations that go on for ever. It read it back as a tree: 412,805 steps at seven statements, 2,409,063 at
//! eight, in the end sixfold for each one more; at nine the call met its own count of steps, so that a right proof
//! was refused. Now it is read back as a graph.
//!
//! **What an equation is applied to**. Where the equation takes an argument, `h : (x : ℕ) → g x ≡ x` at `g (rd 2 u).0`, the
//! argument was read back as a tree three times over: for the kernel to infer its type, which the matcher holds against the variable's; into the
//! instance, so that the kernel checked the tree in the round's line and again in the proof; and the line's end, the next goal, was a tree of values.
//! An equation that permutes its variables is applied only where that makes the term smaller, and the order counted a graph as a tree. Both grew
//! four- to sixfold a statement, the first in the kernel's steps too, and were refused at seven and at eight statements.
//!
//! **What stands beneath a binder**. Where the side that is looked for holds a λ, `h : (w : ℕ → ℕ) → g (λ y. w y) ≡ w 0`, the matcher's second
//! reading finds what stands for `w` beneath the binder. It read that back as a tree, made a λ of the tree, and the kernel checked the λ as a tree: fivefold a
//! statement, and refused at six.
//!
//! The numbers are the native ones on purpose. With unary numbers the same text never showed the fault: there what stands at a place is read
//! back in two steps, `f n`, and is no folded call over the state. The text is the one by which the fault was found, with its own `≡`, `refl` and `List`. It is
//! built here and is no fixture: other tests normalize every definition of a fixture.

use antt_elab::session::{CheckOptions, Status, check_file_with};

const PRELUDE: &str = r#"from Prim.Native.Nat use ℕ, zero, suc, ◌+◌

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

infixr 5 ◌∷◌
data List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A

abbrev Cell : Type 0
Cell = ℕ × ℕ

abbrev St : Type 0
St = List Cell

abbrev hd : St → Cell
hd [] = (0, 0)
hd (x ∷ xs) = x

abbrev tl : St → St
tl [] = []
tl (x ∷ xs) = xs

abbrev rd : ℕ → St → Cell
rd zero u = hd u
rd (suc n) u = rd n (tl u)

abbrev wr : ℕ → Cell → St → St
wr zero c u = c ∷ tl u
wr (suc n) c u = hd u ∷ wr n c (tl u)

abbrev setV : ℕ → Cell → Cell
setV v c = (v, c.1)

data Stmt : Type 0 where
  op : ℕ → ℕ → Stmt

abbrev End : ℕ → St → Type 0
End n u = rd 1 u ≡ (n, 0)

"#;

/// A family of texts. A statement asks one equation of the state and makes two writes: its line names the state six times.
struct Family {
    /// the type of `g`, a function that the weakest precondition takes and the equation is about, if there is one
    g: Option<&'static str>,
    /// what a statement asks of the state `u`
    asks: &'static str,
    /// the hypotheses of `t` after `f`, `n`, `m` (and `g`), and their names
    given: (&'static str, &'static str),
    /// the list that `simp` is given
    list: &'static str,
    /// what the last cell that is read holds in the end
    end: &'static str,
}

/// The text by which the fault was found: the equation takes no argument.
const PLAIN: Family = Family {
    g: None,
    asks: "(rd 2 u).0 ≡ (rd 2 u).0",
    given: ("(h : f n ≡ n)", "h"),
    list: "h",
    end: "n",
};

/// The elaboration and kernel steps of `t`, a proof by `simp` over a body of `n` statements, which must be admitted.
fn steps_of(family: &Family, n: usize) -> (u64, u64) {
    let body: Vec<String> = (0..n)
        .map(|i| format!("op {} {}", i % 5, 3 + i % 8))
        .collect();
    let proof = (0..n).fold("refl".to_string(), |rest, _| format!("(refl , {rest})"));
    let Family {
        asks,
        given: (given, names),
        list,
        end,
        ..
    } = family;
    let (takes, g, binds) = match family.g {
        Some(ty) => (format!("({ty}) → "), "g ", format!("(g : {ty}) ")),
        None => Default::default(),
    };
    let src = format!(
        "{PRELUDE}abbrev wpS : {takes}List Stmt → (St → Type 0) → St → Type 0\n\
         wpS {g}[] Ψ u = Ψ u\n\
         wpS {g}(op k d ∷ ss) Ψ u = ({asks}) × wpS {g}ss Ψ (wr 2 (setV ((rd 2 u).0 + (rd 1 u).0) (rd 2 u)) (wr d (setV ((rd 2 u).0 + k) (rd d u)) u))\n\n\
         abbrev body : List Stmt\nbody = {} ∷ []\n\n\
         t : (f : ℕ → ℕ) (n m : ℕ) {binds}{given} → wpS {g}body (End ({end})) ((0, 0) ∷ (f n, 0) ∷ (m, 0) ∷ [])\n\
         t f n m {g}{names} = simp {list} {proof}\n",
        body.join(" ∷ ")
    );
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
            "{n} statements: `t` is a right proof. `simp` probably writes something out as a tree again: what stood at a place, \
             what an equation is applied to, or what stands beneath a binder. {:?}",
            d.errors.first().map(|e| e.message.finding())
        );
        (d.steps.elaboration, d.steps.kernel)
    })
}

#[test]
fn what_stood_at_a_place_is_not_written_out_as_a_tree() {
    // measured when set: 23,553 + 8,673; 29,419 + 10,124; 98,593 + 23,411
    let at = |n| steps_of(&PLAIN, n);
    let (eight, nine, sixteen) = (at(8), at(9), at(16));
    println!("8, 9, 16 statements: {eight:?} {nine:?} {sixteen:?}");
    for (n, (steps, _), bound, when_set) in [
        (8, eight, 30_000, 23_553),
        (9, nine, 37_000, 29_419),
        (16, sixteen, 124_000, 98_593),
    ] {
        assert!(
            steps <= bound,
            "{n} statements took {steps} elaboration steps (bound {bound}; {when_set} when set)"
        );
    }
    // The shape, whatever the figures come to: one statement more cost sixfold. (1.25 when set.)
    assert!(
        nine.0 * 2 < eight.0 * 3,
        "one statement more takes {} steps for {}: more than half as much again",
        nine.0,
        eight.0
    );
}

/// The equation takes an argument, and what stands for it is a call over the state.
const ARGUMENT: Family = Family {
    g: Some("ℕ → ℕ"),
    asks: "g (rd 2 u).0 ≡ g (rd 2 u).0",
    given: ("(h : (x : ℕ) → g x ≡ x)", "h"),
    list: "h",
    end: "f n",
};

/// Its variable stands twice in the side that is looked for: the second place is held against the first.
const TWICE: Family = Family {
    g: Some("ℕ → ℕ → ℕ"),
    asks: "g (rd 2 u).0 (rd 2 u).0 ≡ g (rd 2 u).0 (rd 2 u).0",
    given: ("(h : (x : ℕ) → g x x ≡ x)", "h"),
    ..ARGUMENT
};

/// It has a side condition, which a fact of the list proves at the same argument.
const CONDITION: Family = Family {
    given: (
        "(P : ℕ → Type 0) (p : (x : ℕ) → P x) (h : (x : ℕ) → P x → g x ≡ x)",
        "P p h",
    ),
    list: "(h, p)",
    ..ARGUMENT
};

