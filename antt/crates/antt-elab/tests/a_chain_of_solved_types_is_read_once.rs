// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `let x₁ = dup x₀ in let x₂ = dup x₁ in …` leaves a chain of solved metavariables for the types, `?Aₖ := ?Aₖ₋₁ × ?Aₖ₋₁`. A hole beneath
//! them, with a hypothesis whose type names `xₙ`, has that type read back for its placeholder. Each link is read once at a depth, so
//! the hole costs the square of the chain's length at most, and not 2ⁿ. So too under a dimension and in a face.

use antt_elab::session::{CheckOptions, Status, check_file_with};

/// The elaboration steps and microseconds of `f`, whose hole stands under `lets` doublings. `head`: `f`'s signature and the left side of its clause. `last`: what stands
/// under the `let`s, with `X` for the last of them.
fn steps_of(head: &str, lets: usize, last: &str) -> (u64, u64) {
    let doublings: Vec<String> = (1..=lets)
        .map(|k| format!("  let x{k} = dup x{} in\n", k - 1))
        .collect();
    let text = format!(
        "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev dup : {{A : Type 0}} → A → A × A
dup x = (x , x)

data Tk {{Y : Type 0}} (y : Y) : Type 0 where
  tk : Tk y

abbrev k5 : {{Y : Type 0}} (y : Y) → (Tk y → ℕ) → ℕ
k5 y g = zero

abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev k4 : {{Y : Type 0}} (y : Y) → Path Y y y → ℕ
k4 y p = zero

{head}
  let x0 = a in
{}  {}
",
        doublings.concat(),
        last.replace('X', &format!("x{lets}"))
    );
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let checked = check_file_with(&text, options);
        let f = (checked.decls.iter())
            .find(|d| d.name == "f")
            .expect("the text declares it");
        assert_eq!(f.status, Status::HasHoles);
        (f.steps.elaboration, f.counters.elab_micros)
    })
}

/// Four more doublings cost the hole next to nothing, in steps and in the time that it takes to show the goal.
fn four_more_cost_next_to_nothing(head: &str, last: &str) {
    let (at_16, at_20) = (steps_of(head, 16, last), steps_of(head, 20, last));
    assert!(
        // (the time is the clock's, in microseconds, so it has room for a busy machine: read as a tree it is sixteen times)
        at_20.0 < at_16.0 + at_16.0 / 2 && at_20.1 < 6 * at_16.1 + 1_000_000,
        "[needs a calm machine] {at_16:?} at 16, {at_20:?} at 20"
    );
}

#[test]
fn four_more_doublings_cost_a_hole_next_to_nothing() {
    four_more_cost_next_to_nothing("f : ℕ → ℕ\nf a =", "k5 X (λ q. ?)");
}

/// The hole carries a boundary: `xₙ` stands in the faces of its type, and another evaluator reads a face.
#[test]
fn nor_where_the_hole_carries_a_boundary() {
    four_more_cost_next_to_nothing("f : ℕ → ℕ\nf a =", "k4 X (λ i. ?)");
}

/// A dimension is in the context, so each `?Aₖ` is applied to it too.
#[test]
fn nor_under_a_dimension() {
    four_more_cost_next_to_nothing("f : ℕ → (i : 𝕀) → ℕ\nf a i =", "k5 X (λ q. ?)");
}

/// What the two texts below share. `h p = p 0` and `hT p = E (p 0)` are `where` functions, so a call of one is a solved metavariable's
/// call, and it computes by the boundary that `p`'s type states. The chain of `s0` makes metavariables of type `T` that end as auxiliary definitions at that type.
const TWO_PLACES: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data B : Type 0 where
  tt : B

abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev g : ℕ → ℕ
g n = zero

data E (b : ℕ) : Type 0 where
  e : E b

data Pr (A C : Type 0) : Type 0 where
  pr : A → C → Pr A C

abbrev usei : {A : Type 0} → A → ℕ
usei x = zero

data W {A : Type 0} (w : A → A) : A → Type 0 where
  v0 : (t : A) → W w t
  vs : {t : A} → W w t → W w (w t)

abbrev z0 : {A : Type 0} (w : A → A) (t : A) → W w t
z0 w t = v0 t

abbrev s0 : {A : Type 0} (w : A → A) {t : A} → W w t → W w (w t)
s0 w u = vs u

";

/// Whether every declaration is admitted of the text that has `f`, with `T` and `t0` as given, and `more` declared before it.
fn is_admitted(more: &str, ty: &str, t0: &str) -> bool {
    let text = format!(
        "{TWO_PLACES}{more}f : ℕ → ℕ
f a =
  usei {{A = (T → T) → ℕ}} (λ w.
    let y = s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (z0 w t0)))))))))))))))))) in
    zero)
  where
    h : Path ℕ zero zero → ℕ
    h p = p 0
    hT : Path ℕ zero zero → Type 0
    hT p = E (p 0)
    T : Type 0
    T = {ty}
    t0 : T
    t0 = {t0}
"
    );
    antt_terms::with_large_stack(move |stack| {
        let checked = check_file_with(&text, CheckOptions::on(stack));
        (checked.decls.iter()).all(|d| d.status == Status::Admitted)
    })
}

/// The type `hT p` stands at two places, at one depth, on two variables `p` of one level. At the first it computes to `E (g z)`, by
/// `p`'s type there, which names that place's `z`. Taken for the second, it would name the other `z`, of another type.
#[test]
fn a_call_on_another_variable_of_the_same_level_is_another_call() {
    assert!(is_admitted(
        "",
        "Pr ((z : ℕ) (p : Path ℕ (g z) zero) → hT p) ((z : B) (p : Path ℕ zero zero) → hT p)",
        "pr (λ z p. e) (λ z p. e)"
    ));
}

/// `h` stands at two places as a function, and reads back to a λ whose variable has the type that the place gives it.
#[test]
fn a_call_that_is_a_function_is_read_at_each_place() {
    assert!(is_admitted(
        "data D (b : ℕ) (k : Path ℕ b zero → ℕ) : Type 0 where\n  d : D b k\n\n",
        "Pr ((z : ℕ) → D (g z) h) ((z : B) → D zero h)",
        "pr (λ z. d) (λ z. d)"
    ));
}

/// Whether every declaration is admitted of a text like [`is_admitted`]'s, with `links` links in the chain, each at `{A = T}`, and `local` for `f`'s `where` functions.
fn is_admitted_with(more: &str, links: usize, local: &str) -> bool {
    let chain = format!(
        "{}z0 {{A = T}} w t0{}",
        "s0 {A = T} w (".repeat(links),
