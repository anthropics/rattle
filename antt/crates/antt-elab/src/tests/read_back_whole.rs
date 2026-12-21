// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `rw` and `simp` leave unchanged keeps its sharing, also under binders.
//!
//! The texts are a small generator of verification conditions in continuation-passing style. `wp (seq a b) s Q` names its
//! continuation `Q` twice, so the continuation of a program nested N deep to the left is a graph of N nodes and a tree of 2ᴺ. `simp`
//! changes the first field of a record type. The second field's type, which it leaves alone, holds that continuation.
//! Where it stands under binders it is written once for each depth, so four levels more cost twice as much, and not sixteen times.

use crate::session::{Status, check_file};

const PRELUDE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
    infix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n\
    ◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\n\
    infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nm + zero = m\nm + suc n = suc (m + n)\n\n\
    zero-add : (n : ℕ) → zero + n ≡ n\nzero-add zero = λ i. zero\nzero-add (suc n) = λ i. suc (zero-add n i)\n\n";

const LOGIC: &str = "data Body : Type 0 where\n  tick : Body\n  test : Body\n  tested : Body\n  seq : Body → Body → Body\n\n\
    abbrev after : (ℕ → Type 0) → (ℕ → Type 0) → ℕ → Type 0\nafter K Q s = K s\n\n\
    abbrev step : ℕ → (ℕ → Type 0) → Type 0\nstep s K = K (suc s)\n\n\
    g : ℕ → ℕ\ng n = n\n\nR2 : ℕ → ℕ → Type 0\nR2 a b = ℕ\n\n";

/// `wp`, with `{rest}` for what `test` and `tested` say of the continuation `Q` and the state `s`, and `{more}` for what `seq`'s continuation says of
/// its state `s'` before it goes on; the programs `p0` … `p{n}`, which begin
/// with `test`, and `q0` … `q{n}`, which begin with `tested`; and `t`, which proves `wp p{n}` from `wp q{n}` by `simp zero-add`.
fn text(n: usize, rest: &str, more: &str) -> String {
    let mut src = format!(
        "{PRELUDE}{LOGIC}abbrev wp : Body → ℕ → (ℕ → Type 0) → Type 0\n\
         wp tick s Q = step s (λ s'. Q s')\n\
         wp test s Q = (zero + s ≡ s) × {rest}\n\
         wp tested s Q = (s ≡ s) × {rest}\n\
         wp (seq a b) s Q = wp a s (after (λ s'. {more}wp b s' Q) Q)\n\n\
         abbrev p0 : Body\np0 = test\n\nabbrev q0 : Body\nq0 = tested\n\n"
    );
    for k in 1..=n {
        for p in ["p", "q"] {
            src += &format!("abbrev {p}{k} : Body\n{p}{k} = seq {p}{} tick\n\n", k - 1);
        }
    }
    src + &format!(
        "t : (Q : ℕ → Type 0) (x : ℕ) → wp q{n} x Q → wp p{n} x Q\nt Q x h = simp zero-add h\n"
    )
}

/// The steps of `t`, which is admitted: the elaboration's, its calls' among them, and the kernel's.
fn steps_of_t(src: String) -> u64 {
    let steps = all_steps_of_t(src);
    steps.elaboration + steps.kernel
}

fn all_steps_of_t(src: String) -> crate::session::DeclSteps {
    antt_terms::with_large_stack(move |stack| {
        let checked = check_file(&src, stack);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let d = (checked.decls.iter()).find(|d| d.name == "t").expect("t");
        assert_eq!(d.status, Status::Admitted, "`t` is well typed: {d:?}");
        d.steps
    })
}

#[test]
fn the_steps_of_simp_grow_with_the_graph_and_not_with_the_tree() {
    let at_8 = steps_of_t(text(8, "Q s", ""));
    let at_12 = steps_of_t(text(12, "Q s", ""));
    assert!(
        at_12 < 2 * at_8,
        "four more levels cost {at_8} -> {at_12} steps. Written as a tree the continuation is 16 times as large"
    );
}

/// The continuation stands in a function type's domain and in its codomain, which is one binder deeper. It is written once for each depth, so the cost is a square.
#[test]
fn a_term_is_shared_between_two_depths() {
    let at_8 = steps_of_t(text(8, "(Q s → Q s)", ""));
    let at_12 = steps_of_t(text(12, "(Q s → Q s)", ""));
    assert!(
        at_12 < 3 * at_8,
        "four more levels cost {at_8} -> {at_12} steps"
    );
}

/// Under `y` the continuation is applied to `y`, so what is built from that mentions the binder and stays below it; the continuation itself
/// does not, and is bound above.
#[test]
fn what_mentions_a_binder_stays_below_it() {
    let at_8 = steps_of_t(text(8, "((y : ℕ) → Q y → Q s)", ""));
    let at_12 = steps_of_t(text(12, "((y : ℕ) → Q y → Q s)", ""));
    assert!(
        at_12 < 3 * at_8,
        "four more levels cost {at_8} -> {at_12} steps"
    );
}

/// The continuation stands under a dimension, in a path type written out, and beside it.
#[test]
fn a_term_is_shared_under_a_dimension() {
    let rest = "(((i : 𝕀) → (Q s → Q s) [ i = 0 ↦ λ e. e | i = 1 ↦ λ e. e ]) × Q s)";
    let at_8 = steps_of_t(text(8, rest, ""));
    let at_12 = steps_of_t(text(12, rest, ""));
    assert!(
        at_12 < 3 * at_8,
        "four more levels cost {at_8} -> {at_12} steps"
    );
}

/// `seq`'s continuation holds a term of 17 nodes twice that mentions its own variable `s'`. That term is bound under `s'`. The continuation
/// around it mentions no `s'`, and is bound above.
#[test]
fn a_term_that_binds_what_a_part_of_it_mentions_is_shared_all_the_same() {
    let g8 = "(g (g (g (g (g (g (g (g s'))))))))";
    let more = format!("R2 {g8} {g8} × ");
    let at_8 = steps_of_t(text(8, "Q s", &more));
    let at_12 = steps_of_t(text(12, "Q s", &more));
    assert!(
        at_12 < 3 * at_8,
        "four more levels cost {at_8} -> {at_12} steps"
    );
}

/// The fields of a record type stand side by side under the first field's variable `x`. A term of 17 nodes that mentions `x` stands twice in the
/// second field, and is bound there. `h` of it is written in the second field with a placeholder, and stands in the third field too, at the
/// same depth: there it is out of the `let`'s reach, and is rebuilt.
#[test]
fn a_term_that_holds_a_placeholder_is_not_served_out_of_reach_of_the_let() {
    let s = "(g (g (g (g (g (g (g (g x))))))))";
    let decls = "h : ℕ → ℕ\nh n = n\n\nOne : ℕ → Type 0\nOne a = ℕ\n\nKeep : ℕ → Type 0 → Type 0\nKeep a b = ℕ\n\n\
                 abbrev Pn : ℕ → Type 0\nPn n = ℕ\n\nG : ℕ → ℕ\nG n = n\n\nR3 : ℕ → ℕ → ℕ → Type 0\nR3 a b c = ℕ\n\nTwo : ℕ → (A : Type 0) → A → Type 0\nTwo a A b = ℕ\n\n";
    let fields = format!("((x : ℕ) × ((u : ℕ) → R2 (h {s}) {s}) × One (h {s}))");
    // (here the term is closed, and only its type mentions the binder `w`)
    let closed = s.replace('x', "zero");
    let by_the_type = format!("(((w : ℕ) → Two (h {closed}) (Pn w) {closed}) → One (h {closed}))");
    // (here `h …` is served within reach, in `G (h …)`, which must then know that it holds the placeholder too)
    let handed_on = format!("((x : ℕ) × ((u : ℕ) → R3 (G (h {s})) (h {s}) {s}) × One (G (h {s})))");
    for part in [fields, by_the_type, handed_on] {
        for proof in ["rw (zero-add y) e", "simp zero-add e"] {
            steps_of_t(format!(
                "{PRELUDE}{LOGIC}{decls}t : (y : ℕ) → Keep y {part} → Keep (zero + y) {part}\nt y e = {proof}\n"
            ));
        }
    }
}

/// The goal stands under a λ, so the walk cannot tell whether the type of `y` has moved. The condition that `simp` leaves unchanged mentions `y`, as
/// the state that it begins from. Its calls and its continuations take their types from definitions, which do not move, so they are shared
/// all the same.
#[test]
fn what_only_mentions_a_variable_whose_type_may_have_moved_is_shared() {
    let src = |n: usize| {
        text(n, "Q s", "")
            .replace(
                &format!("wp q{n} x Q → wp p{n} x Q"),
                &format!("E (λ y. wp q{n} y Q) → E (λ y. wp p{n} y Q)"),
            )
            .replace("t : (Q", "E : (ℕ → Type 0) → Type 0\nE f = ℕ\n\nt : (Q")
    };
    let at_8 = steps_of_t(src(8));
    let at_12 = steps_of_t(src(12));
    assert!(
        at_12 < 2 * at_8,
        "four more levels cost {at_8} -> {at_12} steps"
    );
}

const TREES: &str = "data T (A : Type 0) : Type 0 where\n  leaf : T A\n  node : T A → T A → T A\n\n\
    F : ℕ → Type 0\nF n = ℕ\n\ndata R : Type 0 where\n  r : R\n\nmk : (n : ℕ) → T (F n) → R\nmk n t = r\n\nP : R → Type 0\nP r = ℕ\n\n";

/// A full tree of `node`s, `depth` deep. Equal closed data is one node of the store, so its two halves are one value.
fn tree(depth: usize) -> String {
    match depth {
        0 => "leaf".to_string(),
        _ => format!("(node {0} {0})", tree(depth - 1)),
    }
}

/// The tree does not change, but its type does: `T (F (zero + y))` becomes `T (F y)`. Written out, it checks at either. A `let` for a half of it
/// would fix the old type, and the kernel would refuse a right proof. An introduction that is typed by its place is written out.
#[test]
fn an_introduction_whose_places_type_changes_is_written_out() {
    for proof in ["rw (zero-add y) h", "simp zero-add h"] {
        let big = tree(5);
        let src = format!(
            "{PRELUDE}{TREES}t : (y : ℕ) → P (mk y {big}) → P (mk (zero + y) {big})\nt y h = {proof}\n"
        );
        steps_of_t(src);
    }
}

/// The same where the type comes from a variable: `f`'s type changes, so the type that `f` gives its argument does. `P (f …)` does not change, and
/// is read back with its sharing kept. But the tree is an argument of `f`, so its place is not settled, and no part of it is shared.
#[test]
fn an_introduction_under_a_variable_whose_type_changes_is_written_out() {
    for proof in ["rw (zero-add y) h", "simp zero-add h"] {
        let big = tree(5);
        let src = format!(
            "{PRELUDE}{TREES}t : (y : ℕ) → ((f : T (F y) → R) → P (f {big})) → (f : T (F (zero + y)) → R) → P (f {big})\n\
             t y h = {proof}\n"
        );
        steps_of_t(src);
    }
}

/// The same one step further in: `f`'s type changes, so the type of the variable `u` of the λ that `f` is given does. `u zero … zero` is a stuck
/// value of 19 nodes that stands at two places. Its head is `u`, so its type may have moved, and it is not shared either.
#[test]
fn a_stuck_value_on_a_variable_that_a_lambda_binds_under_a_variable_whose_type_changes_is_written_out()
 {
    let nine = "ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ";
    let side = |n: &str| {
        format!(
            "(f : (({nine} → T (F {n})) → T (F {n})) → R) → \
             P (f (λ u. let s : T (F {n}) = u zero zero zero zero zero zero zero zero zero in node s s))"
        )
    };
    for proof in ["rw (zero-add y) h", "simp zero-add h"] {
        let (from, to) = (side("y"), side("(zero + y)"));
        steps_of_t(format!(
            "{PRELUDE}{TREES}t : (y : ℕ) → ({from}) → {to}\nt y h = {proof}\n"
        ));
    }
}

/// A list of one variable `n` times, beside a change. The kernel's read-back is linear in it, and so is this one: nothing is kept for the
/// variable, which is too small to be named, and each tail of the list is met once.
#[test]
fn a_long_list_of_one_variable_costs_as_its_length() {
    let list = |n: usize| format!("{}nil{}", "(cons x ".repeat(n), ")".repeat(n));
    let src = |n: usize| {
        format!(
            "{PRELUDE}data L : Type 0 where\n  nil : L\n  cons : ℕ → L → L\n\nhd : L → ℕ\nhd l = zero\n\n\
             P2 : ℕ → ℕ → Type 0\nP2 a b = ℕ\n\n\
             t : (x y : ℕ) → P2 y (hd {0}) → P2 (zero + y) (hd {0})\nt x y h = simp zero-add h\n",
            list(n)
        )
    };
    let (at_200, at_400) = (steps_of_t(src(200)), steps_of_t(src(400)));
    assert!(
        at_400 < 3 * at_200,
        "twice the length costs {at_200} -> {at_400} steps"
    );
}

/// `simp zero-add ?` is what an author writes first, to see what is left of a long body. The hole's placeholder is a metavariable whose type is
/// the goal. A goal that was too large to write out for the report is not written out for the placeholder either.
#[test]
fn a_hole_for_all_that_simp_leaves_costs_as_the_graph() {
    let steps = |n: usize| {
        let src =
            text(n, "Q s", "").replace("t Q x h = simp zero-add h", "t Q x h = simp zero-add ?");
        antt_terms::with_large_stack(move |stack| {
            let checked = check_file(&src, stack);
            assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
            let d = (checked.decls.iter()).find(|d| d.name == "t").expect("t");
            assert_eq!(d.status, Status::HasHoles, "{d:?}");
            d.steps.elaboration
        })
    };
    let (at_18, at_24) = (steps(18), steps(24));
    assert!(
        at_24 < 2 * at_18,
