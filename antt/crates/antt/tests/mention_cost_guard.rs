







                "`{name}` at k = 12 takes {c} elaboration steps ({report})"
                "`{name}`'s elaboration steps grow with the depth of an argument's type ({report}) — matches §6.5's mention test is paying for the type's size again"
                b * 10 <= a * 11 && c * 10 <= a * 11,
                c < 15_000,
            "abbrev T{i} : Type 0 → Type 0 → Type 0\nT{i} A B = (l : T{p} B B) × T{p} A B\n",
            "{name} at k = {k}: {:?}",
            ("s", (|c: &(u64, u64)| c.0) as fn(&(u64, u64)) -> u64),
            ("u", |c: &(u64, u64)| c.1),
            );
            );
            .collect::<Vec<_>>()
            .iter()
            .join("; ");
            .map(|(k, (s, u))| format!("k = {k}: s {s}, u {u}"))
            .zip(&counts)
            // flat today (600 / 706 at every k); a tenth of slack for drift, none for growth
            assert!(
            assert!(
            d.errors
            d.status,
            let (a, b, c) = (get(&counts[0]), get(&counts[1]), get(&counts[2]));
            p = i - 1
            Status::Admitted,
        "\nabbrev s : (A : Type 0) → ℕ → T{k} A ℕ → ℕ\ns A zero t = zero\ns A (suc n) t = n\n\nabbrev u : (A : Type 0) → ℕ → List (T{k} A ℕ) → ℕ\nu A zero t = zero\nu A (suc n) t = n\n"
        ));
        );
        ] {
        assert_eq!(
        d.steps.elaboration
        for (name, get) in [
        let counts: Vec<(u64, u64)> = ks.iter().map(|&k| steps(k)).collect();
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        let ks = [4usize, 8, 12];
        let report = ks
        println!("{report}");
        s.push_str(&format!(
        }
    (get("s"), get("u"))
    ));
    antt_terms::with_large_stack(|_| {
    assert!(c.stopped.is_none(), "k = {k}: {:?}", c.stopped);
    for i in 1..=k {
    let c = check_file(&program(k), antt_terms::StackBudget::UNLIMITED);
    let get = |name: &str| {
    let mut s = String::from(PRELUDE);
    s
    s.push_str(&format!(
    }
    });
    };
  cons : A → List A → List A
  nil : List A
  suc : ℕ → ℕ
  zero : ℕ
";
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (kernel 214 / 254) where the exact test took 913 / 5,713 / 328,273 at k = 4 / 8 / 14. The
//! (matches §6.5): at every split the
//! A guard for the cost of matches §6.5's "what does this entry's type mention" question
//! clause compiler asks it of every context entry, and the first build answered it up to
//! CONVERSION — re-evaluating the type with the variable replaced and comparing — which costs a
//! does. The programs are the performance note's lib-free family: `Tₖ A B = (l : Tₖ₋₁ B B) ×
//! elaboration steps for kernel checks of 10³). Now occurrence in the read-back answers it where
//! full comparison of the type whenever the answer is yes (the cubical port's Hopf module: 10⁷
//! guard checks k = 4, 8, 12: the counts must not grow with k (slack for small drift), and k = 12
//! match (`s`: the Σ itself; `u`: inside a `List`, a data-typed entry the pinned set must not
//! must stay under a bound twenty times today's — the old growth was ×4 per two levels.
//! only a motive's telescope depends on the answer, and the exact test runs only where pinning
//! read the parameters of). Measured: 600 and 706 elaboration steps at every k
//! Tₖ₋₁ A B`, whose normal form doubles per level, standing as the type of an argument BESIDE a
/// Elaboration steps of `s` and `u` at nesting depth `k`; both must be admitted.
abbrev T0 : Type 0 → Type 0 → Type 0
const PRELUDE: &str = "\
data List (A : Type 0) : Type 0 where
data ℕ : Type 0 where
fn program(k: usize) -> String {
fn steps(k: usize) -> (u64, u64) {
fn what_an_entrys_type_mentions_costs_nothing_in_the_types_depth() {
T0 A B = (b : B) × A
use antt_elab::session::{Status, check_file};
}
}
}
