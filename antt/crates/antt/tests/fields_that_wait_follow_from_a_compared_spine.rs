// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! At a record type the fields that wait on conversion's stack follow from a field whose head and spine were compared
//! ("decisions in place").

use antt_elab::session::{CheckOptions, Status, check_file_with};

/// `Sealed` does not unfold outside an `unfolding` line.
const WORDS: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]

record Empty : Type 0 where

record Box (A : Type 0) : Type 0 where
  v : A

Sealed : Type 0
Sealed = ℕ

abbrev same : ℕ → ℕ
same t = t
";

/// The status of `goal`, and its steps in elaboration and in the kernel, under a limit of a million steps.
fn goal(text: String) -> (Status, u64, u64) {
    antt_terms::with_large_stack(move |stack| {
        let mut options = CheckOptions::on(stack);
        options.limits.max_steps = 1_000_000;
        let checked = check_file_with(&format!("{WORDS}\n{text}"), options);
        let t = checked.decls.iter().find(|d| d.name == "goal");
        let t = t.expect("goal");
        (t.status, t.steps.elaboration, t.steps.kernel)
    })
}

/// A call against the neutral that it comes to, in another spelling, at forty records that hold the level below twice. `again` is declared
/// before `shut`, so the call of `shut` gives way to a neutral first. `leaf`: the fields of the lowest record.
/// `first`: what stands before the two. `head`: `shut`, a point of a line, or the variable `y`.
fn tower(leaf: &str, first: &str, head: &str, arguments: usize, body: &str) -> (Status, u64, u64) {
    let records: String = (1..=40)
        .map(|k| {
            let below = k - 1;
            format!("record X{k} : Type 0 where\n{first}  a : Box X{below}\n  b : Box X{below}\n\n")
        })
        .collect();
    let arrows = "ℕ → ".repeat(arguments);
    let (left, right) = (
        "(u (same t)) ".repeat(arguments),
        "(u t) ".repeat(arguments),
    );
    goal(format!(
        "\
record X0 : Type 0 where
{leaf}
{records}abbrev again : X40 → X40
again x = x

axiom shut : {arrows}X40

goal : (u : ℕ → ℕ) (t : ℕ) (line : shut ≡ shut) (l : 𝕀) (y : {arrows}X40) (P : X40 → Type 0) → P (again ({head} {left})) → P ({head} {right})
goal u t line l y P h = {}
",
        body.replace("RIGHT", &format!("P ({head} {right})"))
    ))
}

#[test]
fn the_cost_does_not_double_with_each_level() {
    let leaves = [
        "  n : ℕ\n",
        "  f : ℕ → ℕ\n",
        "  n : Sealed\n",
        "  p : zero ≡ zero\n",
        "  n : ℕ\n  p : n ≡ n\n",
    ];
    for leaf in leaves {
        for first in ["", "  e : Empty\n", "  p : zero ≡ zero\n"] {
            for head in ["shut", "line l", "y"] {
                // (in a `where` function the elaborator makes the comparison too)
                for body in ["h", "k\n  where\n    k : RIGHT\n    k = h"] {
                    let (status, elaboration, kernel) = tower(leaf, first, head, 1, body);
                    let what = format!("{leaf}{first}{head}, {body}: {elaboration}, {kernel}");
                    assert_eq!(status, Status::Admitted, "{what}");
                    assert!(elaboration < 30_000 && kernel < 30_000, "{what}");
                }
            }
        }
    }
}

/// The arguments of the first leaf wait on the stack too. The pair is kept once they have held.
#[test]
fn a_leaf_with_many_arguments_decides_too() {
    for arguments in [15, 31, 70] {
        let (status, _, kernel) = tower("  n : ℕ\n  p : n ≡ n\n", "", "shut", arguments, "h");
        assert_eq!(status, Status::Admitted, "{arguments}");
        assert!(kernel < 20_000, "{arguments}: {kernel} steps");
    }
}

/// Each of 8,192 levels leaves an empty field on the stack. To read the two spines whole for each would pass the limit on toil.
#[test]
fn a_long_spine_is_not_read_whole_for_each_field() {
    let size = format!("{}suc zero{}", "double (".repeat(13), ")".repeat(13));
    let (status, _, kernel) = goal(format!(
        "\
abbrev double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))

abbrev T : ℕ → Type 0
T zero = ℕ
T (suc n) = T n × Empty

abbrev X : Type 0
X = T ({size})

abbrev again : X → X
again x = x

axiom shut : ℕ → X

goal : (u : ℕ → ℕ) (t : ℕ) (P : X → Type 0) → P (again (shut (u t))) → P (shut (u t))
goal u t P h = h
"
    ));
    assert_eq!(status, Status::Admitted, "{kernel} steps");
}

/// The blank is solved beneath sixteen failed attempts. The unifier then begins again, if it is still shown the fields that wait.
#[test]
fn after_a_solution_the_unifier_is_still_asked() {
    let fields: String = (0..640).map(|k| format!("  f{k} : ℕ\n")).collect();
    let nest = |open: &str, inner: &str, close: &str| {
        format!("{}{inner}{}", open.repeat(16), close.repeat(16))
    };
    let right = nest("f (once (keep (", "r", ") t))");
    let (left, blank) = (nest("f (once (", "r", "))"), nest("f (once (", "_", "))"));
    let (status, elaboration, _) = goal(format!(
        "\
refl : {{A : Type 0}} {{x : A}} → x ≡ x
