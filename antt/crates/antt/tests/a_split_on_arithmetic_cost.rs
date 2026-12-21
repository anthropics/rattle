
































                 call on literals, and conversion compares two such splits by their cases",
                "`{name}` took {} kernel steps, over twice the {when_set} measured when this bound was set: a case split probably waits again on a native operation's \
                ..CheckOptions::on(stack)
                .find(|d| d.name == name)
                .unwrap_or_else(|| panic!("no declaration {name}"));
                d.steps.kernel
                d.steps.kernel <= 2 * when_set,
                natives,
            "abbrev up{k} : ℕ → ℕ\nup{k} zero = 1\nup{k} (suc n) = suc (suc n)\n
            "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌^◌
            );
            ..CheckOptions::on(stack)
            .expect("nat is offered");
            .expect("nat is offered");
            .select("nat")
            .select("nat")
            assert!(
            assert_eq!(d.status, Status::Admitted, "{d:?}");
            CheckOptions {
            let d = (checked.decls.iter())
            natives,
            TEXT,
            },
        "compare (3 ^ 1000000) (a + 1)",
        "compare (a + 1) (3 ^ 1000000)",
        "F zero a = elim a as (λ _. ℕ) [ zero ↦ 0 | suc m ↦ 1 ]\nF (suc n) a = F n (min a a)";
        "from Prim.Native.Nat use ℕ, zero, suc
        "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌/◌, ◌^◌, min, compare\nfrom Prim.Native.Nat.Ordering use lt, eq, gt\n\n{}{}{t}\n",
        "from Prim.Native.Nat use ℕ, zero, suc, ◌-◌\n\n{first}{second}t : Id ℕ (f1 96 3) (f2 96 3)\nt = refl\n"
        "steps: {short} at 1,000 levels, {long} at 2,000"
        )
        ));
        );
        .into(),
        // (kernel steps when set; the bound is twice each figure)
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert!(steps < 1_000_000, "{field}: {steps} steps");
        assert!(steps < 500, "{steps} kernel steps");
        assert_eq!(t.status, Status::Admitted, "{t:?}");
        cost_of_t(twins(counting, &t))
        for (name, when_set) in [("by-the-digits", WHEN_SET.0), ("both", WHEN_SET.1)] {
        format!(
        format!("abbrev {f} : ℕ → ℕ → ℕ\n{clauses}\n\n")
        let checked = check_file_with(
        let checked = check_file_with(&text, options);
        let clauses = clauses.replace('F', f).replace("ONE", one);
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
        let options = CheckOptions {
        let split = format!("F n a = elim ({call}) as (λ _. ℕ) [ lt ↦ n | eq ↦ 0 | gt ↦ ONE ]");
        let steps = cost_of_t(format!(
        let steps = cost_of_t(twins(&split, t));
        let t = "t : (x : ℕ) → Id ℕ (f 0 x) (g 0 x)\nt x = refl";
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        let t = format!("t : (x : ℕ) → Id ℕ (f {n} x) (g {n} x)\nt x = refl");
        long < 3 * short,
        t.steps.kernel.max(t.steps.elaboration)
        twin("f", "1"),
        twin("g", "0 + 1")
        }
        };
    )
    ));
    );
    );
    ] {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(|stack| {
    assert!(
    assert!(steps < 10_000, "{steps} steps");
    assert!(steps < 500, "{steps} kernel steps");
    assert!(steps < 5000, "{steps} steps");
    assert!(steps < 700_000, "{steps} kernel steps");
    for call in [
    for field in ["m", "18446744073709551616"] {
    format!(
    let (first, second) = (copy(1), copy(2));
    let (short, long) = (steps(1000), steps(2000));
    let copy = |k: u32| {
    let counting = "F zero a = a\nF (suc n) a = elim (compare a 5) as (λ _. ℕ) [ lt ↦ F n (a + 1) | eq ↦ 0 | gt ↦ ONE ]";
    let doubling =
    let halving = "F zero a = a\nF (suc n) zero = 0\nF (suc n) (suc a) = F n ((suc a + 0) / 2)";
    let steps = cost_of_t(
    let steps = cost_of_t(format!(
    let steps = cost_of_t(twins(doubling, "t : Id ℕ (f 200 7) 1\nt = refl"));
    let steps = cost_of_t(twins(halving, t));
    let steps = |n: u32| {
    let t = "t : Id ℕ (f 65536 3) (g 65536 3)\nt = refl";
    let twin = |f: &str, one: &str| {
    }
    }
    })
    });
    };
    };
    };
  c : ℕ
  c : ℕ
  cons : ℕ → L → L
  nil : L
  s : S → S
  z : S
"
"
";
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
//! `both`, where both cases recurse, the walk doubled with each unit, and a true statement met the step limit at a count of 22.
//! `f` recurses on a count, which is a literal, and stops as soon as its number, halved at each turn, has run
//! and the early stop cannot fire, while the count still does: 54 kernel steps for each unit of the count's VALUE, 884,903 in all. In
//! Cost guard: a case split does not wait on a native operation's call on literals.
//! on the folded call `3 / 2`, and two such splits were compared by their cases, under fresh variables. There the number is unknown
//! out: after as many turns as the number has binary digits. `id1` is the older definition, so conversion unfolds `f 16384 3` on the
//! right first, and the two sides meet as two copies of one half-finished computation. The inner split once waited
/// A call that stands twice under the next is made once.
/// A call's argument may itself be a call on literals: 3,539,144 steps before, in elaboration and kernel together.
/// A look-up's premise holds a numeral of eight million bits, and is sought among 2,000 successors (s4 §4.11a, K5). To peel the numeral at each meets the step limit.
/// A nest of calls over a variable is gone over once, and not from each level at which a split meets it.
/// A split on a native call behind three wrappers fires once.
/// Kernel steps of `by-the-digits` and of `both` when set.
/// No call is made under a call that stays stuck, on whichever side the variable stands.
/// One function under the names `f` and `g`, with `ONE` written in two ways, and then `t`.
/// The steps of the check of `t`, which must be admitted (the more of elaboration's and the kernel's).
/// What stands under `suc` in a look-up's premise is not run when it is held against a numeral of the goal (s4 §4.11a, K5).
abbrev a{k} : ℕ → ℕ\na{k} n = up{k} n - 0\n\nabbrev b{k} : ℕ → ℕ\nb{k} n = a{k} n\n\nabbrev c{k} : ℕ → ℕ\nc{k} n = b{k} n\n
abbrev f : ℕ → ℕ → ℕ
abbrev f{k} : ℕ → ℕ → ℕ\nf{k} zero x = x
abbrev g : ℕ → ℕ → ℕ
abbrev id1 : ℕ → ℕ
abbrev last : ℕ → ℕ
abbrev successors : ℕ → ℕ → L → L
abbrev want : (X : Type 0) ⦃c : X⦄ → X
abbrev want : (X : Type 0) ⦃c : X⦄ → X
base = record { c = zero }
both : Id ℕ (id1 (g 22 3)) (g 22 3)
both = refl
by-the-digits : Id ℕ (id1 (f 16384 3)) (f 16384 3)
by-the-digits = refl
const TEXT: &str = "from Prim.Native.Nat use ℕ, zero, suc, ◌/◌
const WHEN_SET: (u64, u64) = (251, 740);
data L : Type 0 where
data S : Type 0 where
f (suc n) (suc a) = f n (suc a / 2)
f (suc n) zero = 0
f zero a = a
fn a_field_that_meets_a_numeral_is_not_run() {
fn a_nest_of_calls_over_a_variable_is_gone_over_once() {
fn a_shared_call_is_made_once() {
fn a_split_does_not_wait_on_a_call_under_a_call() {
fn a_split_on_a_call_behind_wrappers_fires_once() {
fn a_wide_numeral_is_sought_among_successors_at_no_price() {
fn cost_of_t(text: String) -> u64 {
fn nothing_is_computed_under_a_call_that_stays_stuck() {
fn twins(clauses: &str, t: &str) -> String {
fn two_copies_of_a_recursion_on_a_count_cost_by_the_turns_that_it_takes() {
f{k} (suc n) x = elim (c{k} n) as (λ _. ℕ) [ zero ↦ zero | suc m ↦ let y : ℕ = up{k} x in let r : ℕ = f{k} n y in elim (up{k} r) as (λ _. ℕ) [ zero ↦ r | suc _ ↦ up{k} r ] ]\n\n"
g (suc n) (suc a) = g n (suc a / 2)
g (suc n) zero = g n (1 / 1)
g zero a = a
id1 x = x
instance base : {n : ℕ} → C n z
instance more : {{a b : ℕ}} {{l : L}} ⦃q : W (cons (2 ^ 8000000) nil)⦄ → W (cons a (cons b l))
instance one : {{n : ℕ}} → W (cons n nil)
instance step : {n : ℕ} {m : S} ⦃p : C (suc (last n)) m⦄ → C n (s m)
last (suc n) = last n
last zero = zero
more = record {{ c = zero }}
one = record {{ c = zero }}
record C (n : ℕ) (m : S) : Type 0 where
record W (l : L) : Type 0 where
step = record { c = zero }
successors (suc n) x l = cons (suc (x + n)) (successors n x l)
successors zero x l = l
t : (m : ℕ) → W (successors 2000 {field} (cons (2 ^ (7999999 + 1)) nil))
t : C 100000000 (s z)
t = want _
t m = want _
use antt_elab::session::{CheckOptions, Status, check_file_with};
want X ⦃c⦄ = c
want X ⦃c⦄ = c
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
