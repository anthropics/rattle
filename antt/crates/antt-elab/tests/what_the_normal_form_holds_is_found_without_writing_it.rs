// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the scan of a right-hand side's normal form finds is found without writing the normal form.
//!
//! The first text has the shape of a known fault. `f y l` is a match on `l` whose cases mention `y`.
//! On a variable `l` it is stuck. Its normal form has a case for each of the four constructors, and each case holds the normal form of
//! `y`: nested n deep, 4ⁿ copies of the innermost. Folded, it is n calls.
//!
//! `k` is a blank made outside the binder `z`. Under `z` it is compared with `h _ BIG`, whose blank is made under `z`. So that blank has to
//! be pruned of `z`, if the occurrence is still there in the normal form. It is: nothing above it is a call. `BIG` names nothing that
//! the question turns on, so it is left out of the reading.

use antt_elab::session::{CheckOptions, Status, check_file_with};
use antt_terms::store::Limits;
use antt_text::digest::Hashed as _;

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data L : Type 0 where
  a b c d : L

infix 4 ◌≡◌

abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]

abbrev refl {ℓ} : {A : Type ℓ} {x : A} → x ≡ x
refl {x = x} = λ i. x

abbrev f : ℕ → L → ℕ
f y l = elim l [ a ↦ suc y | b ↦ suc (suc y) | c ↦ y | d ↦ suc (suc (suc y)) ]

";

/// The status of `goal` in `PRELUDE` and then `rest`, and its elaboration steps.
fn goal(rest: &str) -> (Status, u64) {
    let (status, steps, _) = goal_within(rest, None);
    (status, steps)
}

/// [`goal`], and the words of its first error, if it has one; with at most `steps` steps to a task, if that is given.
fn goal_within(rest: &str, steps: Option<u64>) -> (Status, u64, String) {
    let (status, [elaboration, _], said) = goal_in_full(rest, steps);
    (status, elaboration, said)
}

/// [`goal_within`], with the elaboration's steps and the kernel's.
fn goal_in_full(rest: &str, steps: Option<u64>) -> (Status, [u64; 2], String) {
    let text = format!("{PRELUDE}{rest}");
    antt_terms::with_large_stack(move |stack| {
        let limits = Limits::on(stack);
        let limits = steps.map_or(limits, |steps| limits.with_max_steps(steps));
        let checked = check_file_with(&text, CheckOptions::under(limits));
        let goal = (checked.decls.iter())
            .find(|d| d.name == "goal")
            .expect("the text declares it");
        let said = goal.errors.first().map(|e| e.message.to_string());
        (
            goal.status,
            [goal.steps.elaboration, goal.steps.kernel],
            said.unwrap_or_default(),
        )
    })
}

/// `call (… (call innermost) …)`, `depth` calls; `call` has `_` where its argument goes.
fn nest(call: &str, depth: usize, innermost: &str) -> String {
    (0..depth).fold(innermost.to_string(), |y, _| {
        format!("({})", call.replace('_', &y))
    })
}

/// `goal`, whose blank `k` is compared under `z` with `under_z`, and then `beside`.
fn compared(under_z: &str, beside: &str) -> String {
    format!(
        "\
goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (two h : ℕ → ℕ → ℕ) (l : L) → ℕ
goal need lam two h l =
  let k : ℕ = _ in
  two (lam (λ z. need k ({under_z}) refl)) ({beside})
"
    )
}

/// That each of `steps`, taken at double the size of the one before, is under 2.5 times that one. (The square of the size tends to 4
/// times.)
fn grows_with_the_size(steps: [u64; 3]) {
    let [s, m, l] = steps;
    assert!(
        2 * m < 5 * s && 2 * l < 5 * m,
        "steps at doubling sizes: {s}, {m}, {l}"
    );
}

/// The text above.
#[test]
fn a_pruning_beside_a_nest_of_stuck_matches_costs_the_text() {
    grows_with_the_size([8, 16, 32].map(|depth| {
        let big = nest("f _ l", depth, "zero");
        let beside = format!("need k (h zero {big}) refl");
        let (status, steps) = goal(&compared(&format!("h _ {big}"), &beside));
        assert_eq!(status, Status::Admitted);
        assert!(steps < 1_000 * depth as u64, "{steps} at depth {depth}");
        steps
    }));
}

/// The nest and the blank stand as arguments of `hh`, which is abstract, as a definition is unless it is marked. Its call does not unfold,
/// and an argument that names nothing else is left out, like one of a variable. (No pruning is made beneath such a call: the pair waits,
/// and the comparison beside it settles `k`.)
#[test]
fn a_blank_beside_a_nest_under_an_abstract_definition_costs_the_text() {
    grows_with_the_size([8, 16, 32].map(|depth| {
        let big = nest("f _ l", depth, "zero");
        let beside = format!("need k (hh (h zero zero) {big}) refl");
        let goal_text = compared(&format!("hh (h _ zero) {big}"), &beside);
        let (status, steps) = goal(&format!("hh : ℕ → ℕ → ℕ\nhh x y = x\n\n{goal_text}"));
        assert_eq!(status, Status::Admitted);
        steps
    }));
}

/// A variable that `k` may not name stands beside the nest, under no call: refused, and for the same price.
#[test]
fn a_variable_out_of_scope_beside_a_nest_of_stuck_matches_costs_the_text() {
    grows_with_the_size([8, 16, 32].map(|depth| {
        let big = nest("f _ l", depth, "zero");
        let (status, steps, said) = goal_within(&compared(&format!("h z {big}"), "zero"), None);
        assert_eq!(status, Status::Rejected);
        assert!(said.contains("`z` is not among them"), "{said}");
        steps
    }));
}

/// Each call names the blank, so each is unfolded. What a value names is asked once for each of its nodes, and the outermost call holds
/// the others: the cost is not the square of the depth.
#[test]
fn a_chain_of_calls_that_all_name_the_blank_costs_its_length() {
    grows_with_the_size([100, 200, 400].map(|depth| {
        let (status, steps) = goal(&format!(
            "\
abbrev wrap : ℕ → ℕ
wrap x = suc x

goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (two : ℕ → ℕ → ℕ) → ℕ
goal need lam two =
  let k : ℕ = _ in
  two (lam (λ z. need k {} refl)) (need k {} refl)
",
            nest("wrap _", depth, "_"),
            nest("wrap _", depth, "zero"),
        ));
        assert_eq!(status, Status::Admitted);
        steps
    }));
}

/// As above, through functions, with `z` in place of the blank. When `ap` is unfolded, its argument is applied, and the next call of `ap` is a new value, with a new function
/// for its argument. What that function's term mentions is remembered from the first time. Were the function read each time, each call
/// would cost what is left of the chain.
#[test]
fn a_chain_of_calls_through_functions_costs_its_length() {
    grows_with_the_size([100, 200, 400].map(|depth| {
        let (status, steps) = goal(&format!(
            "\
abbrev ap : (ℕ → ℕ) → ℕ
ap k = suc (k zero)

abbrev cz : ℕ → ℕ → ℕ
cz x y = x

goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) → ℕ
goal need lam =
  let k : ℕ = _ in
  lam (λ z. need k {} refl)
",
            nest("ap (λ u. _)", depth, "(cz zero z)"),
        ));
        assert_eq!(status, Status::Admitted);
        steps
    }));
}

/// Here the blank is the innermost argument, so every case of every match holds it, and nothing can be left out. The reading is a graph of
/// about 4 × depth parts, with 4 ^ depth paths to the blank. Whether conversion reads a place hangs on the path to it. But the four
/// paths from a match to the match inside it come to one node of the value, so the scan goes into what lies below once or twice, and
/// not once for each path.
#[test]
fn a_blank_that_every_case_of_a_nest_holds_costs_about_the_size_of_the_text() {
    grows_with_the_size([8, 16, 32].map(|depth| {
        let (status, steps) = goal(&compared(
            &format!("h zero {}", nest("f _ l", depth, "_")),
            &format!("need k (h zero {}) refl", nest("f _ l", depth, "zero")),
        ));
        assert_eq!(status, Status::Admitted);
        steps
    }));
}

/// The same with a variable that `k` may not name in the blank's place: refused, and for the same price.
#[test]
fn a_variable_out_of_scope_that_every_case_of_a_nest_holds_costs_about_the_size_of_the_text() {
    grows_with_the_size([8, 16, 32].map(|depth| {
        let under_z = format!("h zero {}", nest("f _ l", depth, "z"));
        let (status, steps, said) = goal_within(&compared(&under_z, "zero"), None);
        assert_eq!(status, Status::Rejected);
        assert!(said.contains("`z` is not among them"), "{said}");
        steps
    }));
}

/// `fx g k l` is a match on `l`, each of whose cases hands the function `k` to `g`, as its second argument.
const FX: &str = "\
abbrev fx : (ℕ → (ℕ → ℕ) → ℕ) → (ℕ → ℕ) → L → ℕ
fx g k l = elim l [ a ↦ g zero k | b ↦ suc (g zero k) | c ↦ g (suc zero) k | d ↦ suc (suc (g zero k)) ]

";

/// The whole nest stands in a case of a match that is stuck on the blank `G p`. Whatever is found there is flexible, wherever it stands,
/// so the scan asks nothing about its paths, and goes into a part once or twice whatever the values are. (The
/// functions' bodies are values made anew on each walk.)
#[test]
fn beneath_a_match_that_is_stuck_on_a_blank_a_nest_costs_about_the_size_of_the_text() {
    grows_with_the_size([8, 16, 32].map(|depth| {
        let (status, steps) = goal(&format!(
            "\
{FX}abbrev cs2 : ℕ → ℕ → ℕ
cs2 n w = elim n [ zero ↦ zero | suc _ ↦ w ]

goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (two h : ℕ → ℕ → ℕ) (gg : ℕ → (ℕ → ℕ) → ℕ) (l : L) → ℕ → ℕ
goal need lam two h gg l =
  let G : ℕ → ℕ = λ y. _ in
  λ p.
    let k : ℕ = _ in
    two (lam (λ z. need k (cs2 (G p) (h zero {})) refl)) (lam (λ y. need (G y) zero refl))
",
            nest("fx gg (λ t. _) l", depth, "z"),
        ));
        assert_eq!(status, Status::Admitted);
        steps
    }));
}

/// Not cured: the same nest under nothing that is stuck on a blank. A function that is a later argument of a call of a variable is
/// expected at a type that the walk on the value makes anew each time, and so are the values of its body. So no place comes again,
/// and the scan takes each of the 4 ^ depth paths. Each coming again counts a step, so the step limit ends the walk, whatever the
/// verdict then is; and it asks for the place of a part a few times only, so that the walk is not slower than its steps.
#[test]
fn the_step_limit_ends_a_walk_on_which_no_place_comes_again() {
    let text = |depth| {
        let under_z = format!("h zero {}", nest("fx gg (λ t. _) l", depth, "_"));
        let beside = format!(
            "need k (h zero {}) refl",
            nest("fx gg (λ t. _) l", depth, "zero")
        );
        let goal = compared(&under_z, &beside)
            .replace("(l : L) → ℕ", "(gg : ℕ → (ℕ → ℕ) → ℕ) (l : L) → ℕ");
        format!("{FX}{}", goal.replace("two h l =", "two h gg l ="))
    };
    assert_eq!(goal(&text(3)).0, Status::Admitted);
    goal_within(&text(16), Some(200_000));
}

/// `y` is `(g (u z)).f zero`, a call whose head is a projection. `u z : One` is not read, since `One` has one element. The scan comes to
/// `y` three times. Twice under `K`: there the walk on the value follows it down to `u z`, and answers "not read". Once under `w`, a
/// variable of a case, of which the walk knows no type: there it is lost, and conversion is asked whether the term depends on `z`. It does not, so
/// the one element is written there and the blank is solved, with the second text's equation or without.
#[test]
fn a_variable_that_is_not_read_is_no_failure_where_the_walk_is_lost() {
    let solves = "need k (usey K2 K m ((g Tt).f zero)) refl";
    for beside in ["zero", solves] {
        let (status, _, said) = goal_within(
            &format!(
                "\
record One : Type 0 where

abbrev Tt : One
Tt = record {{}}

record R : Type 0 where
  f : ℕ → ℕ

data M : Type 0 where
  c1 : (ℕ → ℕ) → M
  c2 : M

abbrev usey : ((ℕ → ℕ) → ℕ → ℕ) → (ℕ → ℕ → ℕ) → M → ℕ → ℕ
usey K2 K m y = K2 (λ q. K y y) (elim m [ c1 w ↦ w y | c2 ↦ zero ])

goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (two : ℕ → ℕ → ℕ) (u : ℕ → One) (g : One → R) (K2 : (ℕ → ℕ) → ℕ → ℕ) (K : ℕ → ℕ → ℕ) (m : M) → ℕ
goal need lam two u g K2 K m =
  let k : ℕ = _ in
  two (lam (λ z. need k (usey K2 K m ((g (u z)).f zero)) refl)) ({beside})
"
            ),
            None,
        );
        assert_eq!(status, Status::Admitted, "{beside}: {said}");
    }
}

/// Each pair prunes a blank of `y`, which wakes the next pair, and then asks conversion whether its own term depends on `y`. The type of `y` is too
/// large to write as a tree. The last pair names `y` where it is read, and is refused for that.
#[test]
fn a_test_of_scope_does_not_write_out_the_type_of_its_variable() {
    let links = 5;
    let each = |f: &dyn Fn(usize) -> String| (1..=links).map(f).collect::<String>();
    let doubled = |f: &dyn Fn(usize) -> String| (1..=26).map(f).collect::<String>();
    let link = |k: usize| match links + 1 - k {
        1 => "→ Under (λ y. P m1 → P (G zero (n1 y).0 (F (s y).0)))".to_string(),
        k => format!(
            "→ Under (λ y. P m{k} → P (G (n{} (e m{k})).0 (n{k} y).0 (F (s y).0))) ",
            k - 1
        ),
    };
    let given = "(P : ℕ → Type 0) (G : ℕ → ℕ → ℕ → ℕ) (J : T26 → ℕ → ℕ) (e : ℕ → T26)";
    let text = format!(
        "\
F : ℕ → ℕ
F n = n

abbrev T0 : Type 0
T0 = ℕ

{}abbrev Under : (T26 → Type 0) → Type 0
Under B = (y : let U0 : Type 0 = ℕ in {}U26) → B y

by : {given} (s s' {}: T26 → ℕ × ℕ) ({}: ℕ) {}→ ((y : T26) → P (s y).0 → P (s' y).0) → Under (λ y. P (s y).0 → P (J y (n{links} (e (s y).0)).0)) {} → ℕ
by P G J e s s' {}= λ {}_ _. zero

goal : {given} → ℕ
goal P G J e = by P G J e _ _ {}{}
",
        doubled(&|k| format!("abbrev T{k} : Type 0\nT{k} = T{0} × T{0}\n\n", k - 1)),
        doubled(&|k| format!("let U{k} : Type 0 = U{0} × U{0} in ", k - 1)),
        each(&|k| format!("n{k} r{k} ")),
        each(&|k| format!("m{k} ")),
        each(&|k| format!("→ ((y : T26) → P (n{k} y).0 → P (r{k} y).0) ")),
        each(&link),
        "_ _ _ ".repeat(links),
        "_ _ ".repeat(links),
        "_ _ _ ".repeat(links),
        "(λ y p. p) ".repeat(2 * links + 2),
    );
    let (status, _, said) = goal_within(&text, Some(400_000));
    assert_eq!(status, Status::Rejected, "{said}");
    assert!(said.contains("`y` is not among them"), "{said}");
}

/// Each `g` is split by fields, its second field is pruned of `x`, and then it meets a long term that names the field before twice.
#[test]
fn a_pruned_field_leaves_the_solutions_before_it_folded() {
    let links = 20;
    let each = |f: &dyn Fn(usize) -> String| (1..=links).map(f).collect::<String>();
    let link = |k: usize| {
        let before = match k {
            1 => "n".to_string(),
            _ => format!("(g{} n).1", k - 1),
        };
        format!(
            "→ ((x y : ℕ) → Eq (g{k} x).1 (g{k} y).1) → ((x : ℕ) → Eq (g{k} x) (M {before} {before} 30)) "
        )
    };
    let text = format!(
        "\
data Eq {{A : Type 0}} (x : A) : A → Type 0 where
  rf : Eq x x

by : (M : ℕ → ℕ → ℕ → ℕ × ℕ) (n : ℕ) ({}: ℕ → ℕ × ℕ) {}→ ℕ
by M n {}= zero

goal : (ℕ → ℕ → ℕ → ℕ × ℕ) → ℕ → ℕ
goal M n = by M n {}{}
",
        each(&|k| format!("g{k} ")),
        each(&link),
        "_ _ _ ".repeat(links),
        "_ ".repeat(links),
        "(λ x y. rf) (λ x. rf) ".repeat(links),
    );
    let (status, _, said) = goal_within(&text, Some(200_000));
    assert_eq!(status, Status::Admitted, "{said}");
}

/// Each `g` is split under `x` and meets a long term without `x`. Then `p`, which may not use `x`, meets `g x`.
#[test]
fn fields_that_are_read_together_name_no_idle_variable() {
    let links = 20;
    let each = |f: &dyn Fn(usize) -> String| (1..=links).map(f).collect::<String>();
    let link = |k: usize| {
        let before = match k {
            1 => "n".to_string(),
            _ => format!("p{}.1", k - 1),
        };
        format!(
            "→ ((x : ℕ) → Eq (g{k} x).1 (r{k} x).1) → ((x : ℕ) → Eq (g{k} x) (M {before} {before} 30)) \
             → ((x : ℕ) → Eq (r{k} x) (g{k} x)) → ((x : ℕ) → Eq p{k} (g{k} x)) "
        )
    };
    let text = format!(
        "\
data Eq {{A : Type 0}} (x : A) : A → Type 0 where
  rf : Eq x x

by : (M : ℕ → ℕ → ℕ → ℕ × ℕ) (n : ℕ) {}{}→ ℕ
by M n {}= zero

goal : (ℕ → ℕ → ℕ → ℕ × ℕ) → ℕ → ℕ
goal M n = by M n {}{}
",
        each(&|k| format!("(g{k} r{k} : ℕ → ℕ × ℕ) (p{k} : ℕ × ℕ) ")),
        each(&link),
        "_ ".repeat(7 * links),
        "_ ".repeat(3 * links),
        "(λ x. rf) ".repeat(4 * links),
    );
    let (status, _, said) = goal_within(&text, Some(200_000));
    assert_eq!(status, Status::Admitted, "{said}");
}

/// The blank of `F` stands on `idf p` and `z`. It can be pruned of `z` only if its arguments are variables, and `idf p` is one once it
/// is computed. `idf p` names nothing that it may not, but an argument of an open blank is read at its head all the same.
#[test]
fn an_argument_of_a_blank_is_read_at_its_head() {
    let (status, _) = goal(
        "\
abbrev idf : ℕ → ℕ
idf x = x

goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (two : ℕ → ℕ → ℕ) → ℕ → ℕ
goal need lam two =
  let F : ℕ → ℕ → ℕ = λ y v. _ in
  λ p.
    let k : ℕ = _ in
    two (lam (λ z. need k (suc (F (idf p) z)) refl)) (lam (λ y. need (F y zero) y refl))
",
    );
    assert_eq!(status, Status::Admitted);
}

/// The blank of `F` stands under a match that is stuck on the variable `x`. The match's motive and cases name nothing, and are left out one
/// by one. Left out together with the eliminator, as one part, they would change the chain of applications, and with it the path by which
/// conversion is asked whether it reads the blank's place: the pruning would be lost.
#[test]
fn an_eliminator_keeps_its_place_above_what_is_left_out() {
    let (status, _) = goal(
        "\
abbrev cs : ℕ → ℕ
cs n = elim n [ zero ↦ zero | suc _ ↦ zero ]

goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (two : ℕ → ℕ → ℕ) (x : ℕ → ℕ) → ℕ → ℕ
goal need lam two x =
  let F : ℕ → ℕ → ℕ = λ y v. _ in
  λ p.
    let k : ℕ = _ in
    two (lam (λ z. need k (cs (x (F p z))) refl)) (lam (λ y. need (F y zero) y refl))
",
    );
    assert_eq!(status, Status::Admitted);
}

/// `g p z` names `z` and is unfolded, to `suc (keep a40 p)`, whose normal form is `suc p`. Read back, `a40` has 2⁴⁰ leaves, and no memory
/// of nodes helps, since each application makes new ones. But what a function names is asked of its term and its environment, and
/// it is never applied: forty functions, each asked once. The call of `keep` names nothing that it may not, and is left out.
#[test]
fn a_function_is_asked_what_it_names_and_not_applied() {
    let lets: String = (2..=40)
        .map(|k| {
            let a = format!("a{}", k - 1);
            format!("  let a{k} : ℕ → T = λ u. nd ({a} u) ({a} u) in\n")
        })
        .collect();
    let (status, steps) = goal(&format!(
        "\
data T : Type 0 where
  lf : T
  nd : T → T → T

abbrev keep : (ℕ → T) → ℕ → ℕ
keep t x = x

abbrev g : ℕ → ℕ → ℕ
g x y =
  let a1 : ℕ → T = λ u. nd lf lf in
{lets}  suc (keep a40 x)

goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (p : ℕ) → ℕ
goal need lam p =
  let k : ℕ = _ in
  lam (λ z. need k (g p z) refl)
"
    ));
    assert_eq!(status, Status::Admitted);
    assert!(steps < 10_000, "{steps}");
}

/// Here `t` is postponed, and the normal form drops it. To compute it takes 2⁴⁰ steps. What it names is asked of its term and its
/// environment, and it stays postponed.
#[test]
fn a_postponed_part_is_asked_what_it_names_and_not_computed() {
    let lets: String = (2..=40)
        .map(|k| {
            let a = format!("a{}", k - 1);
            format!("  let a{k} : ℕ → T = λ u. nd ({a} u) ({a} (suc u)) in\n")
        })
        .collect();
    let (status, steps) = goal(&format!(
        "\
data T : Type 0 where
  lf : T
  nd : T → T → T

abbrev keep : T → ℕ → ℕ
keep t x = x

abbrev g : ℕ → ℕ → ℕ
g x y =
  let a1 : ℕ → T = λ u. nd lf lf in
{lets}  let t : T = a40 x in
  suc (keep t x)

goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (p : ℕ) → ℕ
goal need lam p =
  let k : ℕ = _ in
  lam (λ z. need k (g p z) refl)
"
    ));
    assert_eq!(status, Status::Admitted);
    assert!(steps < 10_000, "{steps}");
}

/// The same with `a40` a tree: forty nodes as a value, each asked once, and 2⁴⁰ leaves if it were written.
#[test]
fn a_value_costs_its_nodes_however_large_it_would_be_written() {
    let lets: String = (2..=40)
        .map(|k| format!("  let a{k} : T = nd a{} a{} in\n", k - 1, k - 1))
        .collect();
    let (status, steps) = goal(&format!(
        "\
data T : Type 0 where
  lf : T
  nd : T → T → T

abbrev keep : T → ℕ → ℕ
keep t x = x

abbrev g : ℕ → ℕ → ℕ
g x y =
  let a1 : T = nd lf lf in
{lets}  suc (keep a40 x)

goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (p : ℕ) → ℕ
goal need lam p =
  let k : ℕ = _ in
  lam (λ z. need k (g p z) refl)
"
    ));
    assert_eq!(status, Status::Admitted);
    assert!(steps < 10_000, "{steps}");
}

/// `W …` names `z` and is unfolded. Its argument `idn zero` then stands twice: as a field of `mk`, where it is left out, and as the cap of
/// a composition. Whether the match on that composition waits for the blank `p` hangs on the cap's being a constructor. So there
/// it is read, though the same value was left out a moment before; `z` then stands under a match that waits, and the pair waits too.
#[test]
fn a_part_of_a_composition_is_read_though_the_same_value_was_left_out_beside_it() {
    let (status, _) = goal(
        "\
data P : Type 0 where
  mk : ℕ → ℕ → P

abbrev idn : ℕ → ℕ
idn x = x

abbrev cs : ℕ → ℕ → ℕ
cs x z = elim x [ zero ↦ zero | suc _ ↦ z ]
