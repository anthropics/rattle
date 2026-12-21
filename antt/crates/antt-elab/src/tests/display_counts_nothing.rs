// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a run that decides counts is the same whatever the display answers.

use crate::elab::seen::{DISPLAY, Display};
use crate::session::{ArgumentPlace, CheckOptions, MemoryModules, WantedArgument, check_modules};

/// Each declaration with its status, and what its elaboration and the kernel counted.
type Told = Vec<(String, String, [u64; 4])>;

fn under(display: Display, texts: Vec<String>, with: fn(CheckOptions) -> CheckOptions) -> Told {
    antt_terms::with_large_stack(move |stack| {
        DISPLAY.set(display);
        let roots: Vec<String> = (0..texts.len()).map(|k| format!("lib.M{k}")).collect();
        let mut modules = MemoryModules(roots.iter().cloned().zip(texts).collect());
        let opts = with(CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        });
        let checked = check_modules(&roots, &mut modules, opts).expect("it opens");
        let told = (checked.modules.iter()).flat_map(|m| {
            let name = |d: &str| format!("{}.{d}", m.name);
            (m.decls.iter()).map(move |d| {
                let (steps, bytes) = (d.steps, d.memory.elaboration_peak_charged_bytes);
                let counted = [
                    steps.elaboration,
                    steps.largest_task.elaboration,
                    bytes,
                    steps.kernel,
                ];
                (name(&d.name), format!("{:?}", d.status), counted)
            })
        });
        told.collect()
    })
}

fn alike(one: &Told, other: &Told, what: &str) {
    let apart = (one.iter().zip(other)).find(|(a, b)| a != b);
    assert_eq!(
        apart, None,
        "{what}: steps, those of the largest task, bytes, the kernel's steps"
    );
    assert_eq!(one.len(), other.len(), "{what}");
}

fn alike_under_every_display(texts: Vec<String>) -> Told {
    use Display::{AsItIs, Long, Mute, OutOfReach, WithImplicits};
    let [first, others @ ..] = std::thread::scope(|s| {
        [AsItIs, Mute, Long, OutOfReach, WithImplicits]
            .map(|display| (display, texts.clone()))
            .map(|(display, texts)| s.spawn(move || (display, under(display, texts, |it| it))))
            .map(|run| run.join().expect("it ends"))
    });
    for (display, other) in others {
        alike(&first.1, &other, &format!("{display:?}"));
    }
    first.1
}

/// A dropped refusal of `rw`, notes of `search`, prints under clauses, and holes, one of them beside a parent instance.
const TRIES: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool

data P (a b : Bool) : Type 0 where
  p : P a b

data Q : Type 0 where
  q : Q

abbrev not : Bool → Bool
not true = false
not false = true

abbrev k : ℕ → Bool → Bool
k n b = elim n [ zero ↦ not (not b) | suc m ↦ not b ]

shut : Bool → Bool
shut b = not (not b)

lem : (x : Bool) → Path Bool (not (not (not x))) (not x)
lem true = λ i. false
lem false = λ i. true

any : (x y : Bool) → P x y
any x y = p

idf : {A : Type 0} → A → A
idf x = x

w : (n : ℕ) (b : Bool) → P (shut b) (k n b) → Q
w n b x = q

record R : Type 0 where
  a : Bool
  proof : P a a

hint : (n : ℕ) (b : Bool) → Q
hint n b = w n b (first_of (rw (lem b), search (any)))

abbrev note : (n : ℕ) (b : Bool) → Q
note n b = first_of (search (w n b (search (any, idf b))), search (q))

abbrev field : (r : R) → P r.a r.a
field r = search (idf r.proof)

bytes : (n m : ℕ) (b : Bool) → Q
bytes zero m b = w m b (first_of (search (q), search (any)))
bytes (suc zero) m b = w m b (first_of (search (q), search (any)))
bytes (suc (suc n)) m b = w m b (first_of (search (q), search (any)))

record S : Type 0 where
  x : Bool
  y : Bool

again : (n m : ℕ) (s : S) (c : Bool) → Path Bool s.x c → P c (elim m as (λ _. Bool) [ zero ↦ c | suc j ↦ s.y ]) → P s.x (elim m as (λ _. Bool) [ zero ↦ s.x | suc j ↦ s.y ])
again zero m s c e h = rw e h
again (suc n) m s c e h = rw e h

record Noted (r : R) : Type 0 where
  it : Path (P r.a r.a) (search (idf r.proof)) r.proof

abbrev calls : (n : ℕ) (b : Bool) → P b b
calls zero b = p
calls (suc n) b = search (calls n _)

holes : (n : ℕ) (b : Bool) (r : R) → P b b → Q
holes zero b r x = idf ?
holes (suc n) b r x = w n b ?

record Semi (A : Type 0) : Type 0 where
  op : A → A → A

record Mon (A : Type 0) : Type 0 where
  semi : Semi A

instance abbrev mon_semi : {A : Type 0} ⦃m : Mon A⦄ → Semi A
mon_semi ⦃m⦄ = m.semi

twice : {A : Type 0} ⦃s : Semi A⦄ → A → A
twice ⦃s⦄ x = s.op x x

parent : (A : Type 0) ⦃m : Mon A⦄ (x : A) → Path A (twice x) x
parent A x = idf ?
";

#[test]
