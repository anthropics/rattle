










































                .expect("the text declares it");
                .expect("the text declares it");
                .find(|d| d.name == "f")
                .find(|d| d.name == "f")
                format!("  let e{k} : ℕ → ℕ = λ x. elim x [ zero ↦ zero | suc m ↦ add ({e} m) ({e} m) ] in\n")
                let e = format!("e{}", k - 1);
            ")".repeat(60)
            "\
            "s0 {A = T} w (".repeat(60),
            "{TWO_PLACES}abbrev add : ℕ → ℕ → ℕ
            "{}z0 {{A = T}} w t0{}",
            ..CheckOptions::on(stack)
            .collect();
            .collect();
            .expect("the text declares it");
            .find(|d| d.name == "f")
            .map(|k| format!("  let x{k} = nd x{} x{} in\n", k - 1, k - 1))
            .map(|k| {
            allow_holes: true,
            assert_eq!(f.status, Status::Admitted);
            assert_eq!(f.status, Status::Admitted);
            f.steps.elaboration
            f.steps.elaboration
            let checked = check_file_with(&text, CheckOptions::on(stack));
            let checked = check_file_with(&text, CheckOptions::on(stack));
            let f = (checked.decls.iter())
            let f = (checked.decls.iter())
            links.concat()
            links.concat()
            })
        "",
        ")".repeat(links)
        "[needs a calm machine] {at_16:?} at 16, {at_20:?} at 20"
        "\
        "data D (b : ℕ) (k : Path ℕ b zero → ℕ) : Type 0 where\n  d : D b k\n\n",
        "Pr ((z : ℕ) (p : Path ℕ (g z) zero) → hT p) ((z : B) (p : Path ℕ zero zero) → hT p)",
        "Pr ((z : ℕ) → D (g z) h) ((z : B) → D zero h)",
        "pr (λ z p. e) (λ z p. e)"
        "pr (λ z. d) (λ z. d)"
        "s0 {A = T} w (".repeat(links),
        "{TWO_PLACES}{more}f : ℕ → ℕ
        "{TWO_PLACES}{more}f : ℕ → ℕ
        "{TWO_TYPES}    c : Two (λ p. p 0)
        "{TWO_VALUES}    T : Type 0
        "{}z0 {{A = T}} w t0{}",
        &types("    T : Type 0\n    T = Two (λ p. p 0)\n")
        (checked.decls.iter()).all(|d| d.status == Status::Admitted)
        (checked.decls.iter()).all(|d| d.status == Status::Admitted)
        (f.steps.elaboration, f.counters.elab_micros)
        );
        );
        );
        .collect();
        .map(|k| format!("  let x{k} = dup x{} in\n", k - 1))
        // (the time is the clock's, in microseconds, so it has room for a busy machine: read as a tree it is sixteen times)
        18,
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        assert_eq!(f.status, Status::HasHoles);
        at_20.0 < at_16.0 + at_16.0 / 2 && at_20.1 < 6 * at_16.1 + 1_000_000,
        D,
        doublings.concat(),
        last.replace('X', &format!("x{lets}"))
        let chain = format!(
        let checked = check_file_with(&text, CheckOptions::on(stack));
        let checked = check_file_with(&text, CheckOptions::on(stack));
        let checked = check_file_with(&text, options);
        let f = (checked.decls.iter())
        let links: Vec<String> = (1..=lets)
        let links: Vec<String> = (1..=n)
        let options = CheckOptions {
        let text = format!(
        let text = format!(
        |rest: &str| format!("{TWO_TYPES}{rest}    t0 : T\n    t0 = pr (λ z. d) (λ z. d)\n");
        })
        })
        };
    ));
    ));
    ));
    );
    );
    );
    );
    );
    );
    );
    // inside a constructor's application, which is then written for its place too
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(at_14 < 2 * at_6, "{at_6} steps at 6, {at_14} at 14");
    assert!(at_24 < 4 * at_12, "{at_12} steps at 12, {at_24} at 24");
    assert!(is_admitted(
    assert!(is_admitted(
    assert!(is_admitted_with(
    assert!(is_admitted_with(&d2, 60, &local));
    assert!(is_admitted_with(D, 18, &types(h)));
    assert!(is_admitted_with(D, 60, &under));
    assert!(is_admitted_with(R, 60, &in_a_face));
    c : Pr (ℕ → R) (B → R)
    c = pr (λ z. d) (λ z. d)
    c = Two (λ p. p 0)
    four_more_cost_next_to_nothing("f : ℕ → (i : 𝕀) → ℕ\nf a i =", "k5 X (λ q. ?)");
    four_more_cost_next_to_nothing("f : ℕ → ℕ\nf a =", "k4 X (λ i. ?)");
    four_more_cost_next_to_nothing("f : ℕ → ℕ\nf a =", "k5 X (λ q. ?)");
    h : Path ℕ zero zero → ℕ
    h p = p 0
    hT : Path ℕ zero zero → Type 0
    hT p = E (p 0)
    let (at_12, at_24) = (steps(12), steps(24));
    let (at_16, at_20) = (steps_of(head, 16, last), steps_of(head, 20, last));
    let (at_6, at_14) = (steps(6), steps(14));
    let chain = format!(
    let d2 = format!("{R}data D2 (x : Pr (ℕ → R) (B → R)) : Type 0 where\n  d2 : D2 x\n\n");
    let doublings: Vec<String> = (1..=lets)
    let h = "    h : Path ℕ zero zero → ℕ\n    h p = p 0\n    T : Type 0\n    T = Two h\n";
    let in_a_face = format!(
    let local = format!("{TWO_VALUES}    T : Type 0\n    T = D2 c\n    t0 : T\n    t0 = d2\n");
    let steps = |lets: usize| {
    let steps = |n: usize| {
    let text = format!(
    let text = format!(
    let text = format!(
    let types =
    let under = format!(
    let y = s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (s0 w (z0 w t0)))))))))))))))))) in
    let y = {chain} in
    let y = {chain} in
    T : Type 0
    T : Type 0
    T = (i : 𝕀) → (Pr (ℕ → R) (B → R)) [ i = 0 ↦ c | i = 1 ↦ c ]
    T = (i : 𝕀) → (Two (λ p. p 0)) [ i = 0 ↦ c | i = 1 ↦ c ]
    T = {ty}
    t0 : T
    t0 : T
    t0 : T
    t0 = {t0}
    t0 = λ i. c
    t0 = λ i. c
    Two k = Pr ((z : ℕ) → D (g z) k) ((z : B) → D zero k)
    Two k = pr (λ z. r (g z) k) (λ z. r zero k)
    zero)
    zero)
    zero)
    })
    })
    })
    };
    };
  dk : DK b k
  e : E b
  let e0 : ℕ → ℕ = λ x. x in
  let t0 : T = dk in
  let x0 : ℕ → ℕ = λ u. u in
  let x0 = a in
  nd : A → A → Nd A
  pr : A → C → Pr A C
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  tk : Tk y
  tk : Tk y
  tt : B
  usei {{A = (T → T) → ℕ}} (λ w.
  usei {{A = (T → T) → ℕ}} (λ w.
  usei {{A = (T → T) → ℕ}} (λ w.
  v0 : (t : A) → W w t
  vs : {t : A} → W w t → W w (w t)
  where
  where
  zero : ℕ
  zero : ℕ
  zero : ℕ
"
"
"
",
",
",
";
";
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `let x₁ = dup x₀ in let x₂ = dup x₁ in …` leaves a chain of solved metavariables for the types, `?Aₖ := ?Aₖ₋₁ × ?Aₖ₋₁`. A hole beneath
//! the hole costs the square of the chain's length at most, and not 2ⁿ. So too under a dimension and in a face.
//! them, with a hypothesis whose type names `xₙ`, has that type read back for its placeholder. Each link is read once at a depth, so
/// `h` stands at two places as a function, and reads back to a λ whose variable has the type that the place gives it.
/// `p`'s type there, which names that place's `z`. Taken for the second, it would name the other `z`, of another type.
/// `Two k` holds `k` at two places, at one depth, under two variables `z` of one level. At the first, `k`'s variable `p` has a type that
/// A dimension is in the context, so each `?Aₖ` is applied to it too.
/// A λ that stands at one place is written by the type of that place, as ever. Here `p 0` fires to `zero`, and `eₙ zero` computes. Left
/// A λ, and what is built over it, is written twice at most. `x₀` is a λ, and each `xₖ₊₁ = nd xₖ xₖ` holds the one before twice. Were nothing kept
/// again, `p` gets no type, and `λ p. p 0` is written, which is right at every place. (Once, with read-back going by the type, these
/// call, and it computes by the boundary that `p`'s type states. The chain of `s0` makes metavariables of type `T` that end as auxiliary definitions at that type.
/// Four more doublings cost the hole next to nothing, in steps and in the time that it takes to show the goal.
/// names that place's `z`.
/// One λ of the value, `λ p. p 0`, stands at two places. By the type that the first place gives `p` it would be written `λ p. g z`, which is
/// right at that place alone: at the second, `z` is another variable, of another type. So that writing is not kept. Where the λ is met
/// stuck, `eₙ (p 0)` would have its cases read, each of which mentions `eₙ₋₁` twice: 2ⁿ steps. (Where such a λ stands at two places it does
/// take them: `elaborator/s5-metavariables.md`, "With that change".)
/// that a place's type had a hand in writing, this would take 2ⁿ steps.
/// The elaboration steps and microseconds of `f`, whose hole stands under `lets` doublings. `head`: `f`'s signature and the left side of its clause. `last`: what stands
/// The hole carries a boundary: `xₙ` stands in the faces of its type, and another evaluator reads a face.
/// The same in a value.
/// The same under a dimension binder and in a face, which have tables of their own.
/// The type `hT p` stands at two places, at one depth, on two variables `p` of one level. At the first it computes to `E (g z)`, by
/// three were refused.)
/// under the `let`s, with `X` for the last of them.
/// What the two texts below share. `h p = p 0` and `hT p = E (p 0)` are `where` functions, so a call of one is a solved metavariable's
/// Whether every declaration is admitted of a text like [`is_admitted`]'s, with `links` links in the chain, each at `{A = T}`, and `local` for `f`'s `where` functions.
/// Whether every declaration is admitted of the text that has `f`, with `T` and `t0` as given, and `more` declared before it.
abbrev dup : {{A : Type 0}} → A → A × A
abbrev g : ℕ → ℕ
abbrev idf : {{A : Type 0}} → A → A
abbrev k4 : {{Y : Type 0}} (y : Y) → Path Y y y → ℕ
abbrev k5 : {{Y : Type 0}} (y : Y) → (Tk y → ℕ) → ℕ
abbrev k5 : {{Y : Type 0}} (y : Y) → (Tk y → ℕ) → ℕ
abbrev Path : (A : Type 0) → A → A → Type 0
abbrev Path : (A : Type 0) → A → A → Type 0
abbrev s0 : {A : Type 0} (w : A → A) {t : A} → W w t → W w (w t)
abbrev usei : {A : Type 0} → A → ℕ
abbrev z0 : {A : Type 0} (w : A → A) (t : A) → W w t
add x y = x
const D: &str = "data D (b : ℕ) (k : Path ℕ b zero → ℕ) : Type 0 where\n  d : D b k\n\n";
const R: &str = "data R : Type 0 where\n  r : (b : ℕ) → (Path ℕ b zero → ℕ) → R\n\n";
const TWO_PLACES: &str = "\
const TWO_TYPES: &str = "    Two : (Path ℕ zero zero → ℕ) → Type 0
const TWO_VALUES: &str = "    Two : (Path ℕ zero zero → ℕ) → Pr (ℕ → R) (B → R)
data B : Type 0 where
data DK (b : ℕ) (k : Path ℕ b zero → ℕ) : Type 0 where
data E (b : ℕ) : Type 0 where
data Nd (A : Type 0) : Type 0 where
data Pr (A C : Type 0) : Type 0 where
data Tk {{Y : Type 0}} (y : Y) : Type 0 where
data Tk {{Y : Type 0}} (y : Y) : Type 0 where
data W {A : Type 0} (w : A → A) : A → Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
dup x = (x , x)
f : ℕ → ℕ
f : ℕ → ℕ
f a =
f a =
f a =
f a =
fn a_call_on_another_variable_of_the_same_level_is_another_call() {
fn a_call_that_is_a_function_is_read_at_each_place() {
fn a_chain_of_constructors_over_a_function_is_written_twice_at_most() {
fn a_function_at_one_place_is_written_by_its_type() {
fn a_function_at_two_places_is_not_written_by_the_type_of_the_first() {
fn four_more_cost_next_to_nothing(head: &str, last: &str) {
fn four_more_doublings_cost_a_hole_next_to_nothing() {
fn is_admitted(more: &str, ty: &str, t0: &str) -> bool {
fn is_admitted_with(more: &str, links: usize, local: &str) -> bool {
fn nor_under_a_dimension() {
fn nor_under_a_dimension_binder_or_in_a_face() {
fn nor_where_the_hole_carries_a_boundary() {
fn steps_of(head: &str, lets: usize, last: &str) -> (u64, u64) {
g n = zero
idf x = x
k4 y p = zero
k5 y g = zero
k5 y g = zero
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
s0 w u = vs u
use antt_elab::session::{CheckOptions, Status, check_file_with};
usei x = zero
z0 w t = v0 t
{head}
{local}"
{}  k5 x{lets} (λ q. idf zero)
{}  let T : Type 0 = DK zero (λ p. e{n} (p 0)) in
{}  {}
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
}
}
