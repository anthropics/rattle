









            "abbrev {f}₀ : {types}ℕ → ℕ\n{f}₀ {xs}y = add big {y}\n\nabbrev {f} : {types}ℕ → ℕ\n{f} {xs}y = {f}₀ {xs}y\n\n"
        "\
        )
        assert_eq!(t.status, antt_elab::session::Status::Admitted, "{t:?}");
        dear("f", "y"),
        dear("g", "(suc y)"),
        format!(
        format!("P (f {a}{first}) (g {a}{first})")
        let checked = antt_elab::session::check_file(&text, stack);
        let first = format!("(pair a a a a a a a a {x}).0");
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        of("c")
        of("d"),
        t.steps.elaboration
    );
    antt_terms::with_large_stack(move |stack| {
    assert!(all.iter().all(|&n| n < 3 * all[0]), "{all:?}");
    let (types, a) = ("ℕ → ".repeat(before), "a ".repeat(before));
    let all: Vec<u64> = (40..70).map(steps).collect();
    let dear = |f: &str, y: &str| {
    let of = |x: &str| {
    let text = format!(
    let xs: String = (0..before).map(|k| format!("x{k} ")).collect();
    })
    };
    };
  suc : ℕ → ℕ
  v : V n
  zero : ℕ
",
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Two fields of calls that differ in an argument which the field does not read do not sink every attempt around them.
/// From 54 arguments on, the allowance of decisions in place runs out inside the walk of `pair`'s.
/// The steps of elaborating `t`. Its hypothesis is compared with a type in which `{d}` is open, behind `before` other arguments.
abbrev add : ℕ → ℕ → ℕ
abbrev big : ℕ
abbrev pair : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
abbrev twice : ℕ → ℕ
add (suc n) m = suc (add n m)
add zero m = m
axiom id : {{A : Type 0}} → A → A
axiom P : ℕ → ℕ → Type 0
axiom take : {{d : ℕ}} (a : ℕ) → ℕ → {} → V d → ℕ
big = twice (twice (twice (twice (twice (twice (twice (twice (twice (suc zero)))))))))
data ℕ : Type 0 where
fn steps(before: usize) -> u64 {
fn the_cost_does_not_jump_where_the_allowance_runs_out() {
pair a _ _ _ _ _ _ _ b = (a, b)
t : (a c d : ℕ) → {} → V d → ℕ
t a c d p w = take a (id a) p w
twice n = add n n
{}{}data V (n : ℕ) : Type 0 where
}
}
