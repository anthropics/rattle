





















































                    "{name}"
                    (status, kind),
                    (Status::Rejected, Some(EK::NoProofFound)),
                ")".repeat(i + 1)
                "deep-enough",
                "suc (".repeat(i + 1),
                "too-shallow",
                "was found. It stopped 1 lemma deep,",
                "Wrap ({}many{}) → ",
                "{name}: {:?}",
                "{name}: {said}"
                "{name}: {} steps, and {} of the kernel's",
                (c.decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no {name}"));
                ),
                .any(|note| note.contains("what others read: `q`")),
                .iter()
                d.errors.first().map(|e| e.kind.clone())
                d.status,
                d.steps.elaboration < 200_000 && d.steps.kernel < 100_000,
                d.steps.elaboration,
                d.steps.kernel
                false => assert_eq!(status, Status::Admitted, "{name}"),
                said.contains("broke off after 1000000 steps"),
                status,
                true => assert_eq!(
            "a-negation-alone",
            "a-premise-that-nothing-proves",
            "at-a-level",
            "at-two-levels",
            "at-two-levels-the-other-way",
            "no-clash",
            "one-constructor",
            "{notes:?}"
            "{said}"
            "{said}"
            "{said}"
            (
            ("from-the-empty-type", Status::Admitted),
            ("nothing-absurd", Status::Rejected),
            ("too-few", "was found. It stopped ", "enough"),
            (d.name.clone(), d.status, kind)
            (d.status, d.errors[0].kind.clone()),
            (Status::Rejected, EK::NoProofFound),
            )
            ),
            );
            );
            );
            // (the count, and the one comparison that runs past it)
            assert!(
            assert!(
            assert!(own < 2_500_000, "{name}: {own} steps");
            assert!(said.contains(begins), "{refused}: {said}");
            assert_eq!(
            assert_eq!(d.errors[0].kind, EK::NoProofFound, "{name}: {said}");
            assert_eq!(d.errors[0].kind, EK::NoProofFound, "{refused}: {said}");
            assert_eq!(d.status, Status::Admitted, "{n}");
            assert_eq!(of(admitted).status, Status::Admitted, "{admitted}");
            assert_eq!(status, Status::Admitted, "{name}: {kind:?}");
            d.notes.iter().map(|(_, note)| note.clone()).collect()
            format!(
            let d =
            let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no {n}"));
            let d = (c.decls.iter().find(|d| d.name == name)).expect("a report");
            let d = of(refused);
            let kind = d.errors.first().map(|e| e.kind.clone());
            let own = super::search::own_steps(d);
            let said = crate::message::antt_syntax::message(&d.errors[0].message);
            let said = crate::message::antt_syntax::message(&d.errors[0].message);
            match refused.contains(&name.as_str()) {
            notes
            said.contains("The look for a proof of an empty type, which comes last, broke off after 1000000 steps: if the goal should follow from a hypothesis that ends in one, apply that by hand"),
            said.contains("was found. Not every way was tried. "),
            |n: &str| (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no {n}"));
            }
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        );
        );
        );
        );
        .collect()
        .collect();
        .collect();
        .filter(|d| d.status != Status::Axiom)
        .map(|d| {
        .map(|i| format!("  let b{} : T = nd b{i} b{i} in\n", i + 1))
        .map(|i| {
        // (no search before it has met a bound: but not every way was tried, and the refusal's class says so)
        ] {
        ] {
        ];
        all = names.join(" "),
        assert!(
        assert!(
        assert!(
        assert_eq!(
        assert_eq!(d.status, Status::Admitted);
        assert_eq!(notes("by-a-field"), [""; 0]);
        assert_eq!(notes("by-a-lemma"), ["`search` made no use of `idle`"]);
        assert_eq!(notes("by-a-term-that-feeds-a-lemma"), [""; 0]);
        for (name, status) in [
        for (name, status, kind) in statuses(c) {
        for (name, status, kind) in statuses(c) {
        for (refused, begins, admitted) in [
        for name in ["hypotheses", "listed"] {
        let d = (c.decls.iter().find(|d| d.name == "beside-the-empty-type")).expect("a report");
        let d = (c.decls.iter().find(|d| d.name == "dear")).expect("a report");
        let notes = |n: &str| -> Vec<String> {
        let notes: Vec<&str> = d.notes.iter().map(|(_, note)| note.as_str()).collect();
        let of =
        let refused = [
        let said = crate::message::antt_syntax::message(&d.errors[0].message);
        list = names.join(", "),
        }
        }
        }
        }
        }
        })
        })
        };
    (c.decls.iter())
    );
    );
    );
    );
    );
    );
    );
    );
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
    let lets: String = (0..20)
    let names: Vec<String> = (0..16).map(|i| format!("w{i}")).collect();
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = src.to_string();
    let types: String = (0..16)
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    });
    });
    });
    });
    });
    });
    });
    });
  again : Wrap (suc (suc many))
  neg : ℕ → Z
  off : Flag
  on : Flag
  pos : ℕ → Z
  suc : ℕ → ℕ
  tt
  tt
  w : Wrap (suc many)
  wrap : (n : ℕ) → Wrap n
  wrap : (n : ℕ) → Wrap n
  zero : ℕ
"
"
"
"
"
"
"
"#;
",
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
-- (an empty type with a level parameter is left alone, whichever way round: the kernel was handed the lemma's own level)
-- 2 ^ 18
-- 2 ^ 21
-- an empty type of the file's own
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `search` proves any goal from a proof of an empty type (spec §4.13, "An empty type"), end to end.
/// A goal whose parts are shared is written with no tree: each of the twenty `let`s doubles the tree.
/// An entry that the proof of the empty type takes is not told as idle: a lemma that takes an argument, a listed record of which a field is taken. One that it does not take is.
/// bound there is a proof.
/// Each of these was refused. A proof of a data type with no constructor: a hypothesis, a field, what a hypothesis or a listed lemma proves from what is in reach; the prelude's `⊥`, a type of the
/// empty type with a level parameter, which is left alone.
/// file's own, an `abbrev` for one. The goal may stand in any universe.
/// Nothing here proves an empty type, and each is refused as it was: a negation with nothing that it denies; equations; an empty type that only a premise which nothing proves leads to; an
/// Of each declaration that is no axiom: its name, its status, its first error's kind.
/// The count of steps is looked at before each comparison, at a hypothesis and at a listed term as at a field: sixteen comparisons that are each dear do not run on past it.
/// The look and the search for an empty type have one count of steps, and a refusal says where it was met. Here the premise of the one hypothesis that ends in `⊥` is dear to hold against
/// the one field: two numerals that differ at the far end. No search before this one asks for that premise.
/// The search for a proof of an empty type goes by the call's own bounds. Where it meets one, and no search before it has, the refusal does not say that every way was tried: with a greater
/// What a search proves keeps its proof, though an empty type is in reach. (The call stands in the body of an `abbrev`, where a note shows the proof that was found.)
a-negation-alone : ¬ Q → P
a-negation-alone n = search
a-negation-beside-what-it-denies : ¬ Q → Q → P
a-negation-beside-what-it-denies n q = search
a-premise-that-nothing-proves : (Q → ⊥) → (P → Q) → F zero
a-premise-that-nothing-proves n f = search
abbrev beside-the-empty-type : ⊥ → Q → Q
abbrev dbl : ℕ → ℕ
abbrev dbl : ℕ → ℕ
abbrev many : ℕ
abbrev many : ℕ
abbrev Void : Type 0
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
an-argument-that-the-empty-type-does-not-show : ((x : ℕ) → F x → ⊥) → F zero → P
an-argument-that-the-empty-type-does-not-show n f = search
at-a-level : Q → P
at-a-level q = search never-at-a-level
at-two-levels : (Q → Empty {{0}}) → Empty {{1}} → P
at-two-levels n e = search
at-two-levels-the-other-way : Empty {{1}} → (Q → Empty {{0}}) → P
at-two-levels-the-other-way e n = search
axiom Big : Type 3
axiom F : ℕ → Type 0
axiom idle : Q → Q
axiom made : (x : ℕ) → F x
axiom nd : T → T → T
axiom never-at-a-level {{ℓ}} : Q → Empty {{ℓ}}
axiom never-f : (x : ℕ) → F x → Never
axiom never-q : Q → Never
axiom never-q : Q → Never
axiom Of : T → Type 0
axiom P : Type 0
axiom Q : Type 0
axiom R : Type 0
axiom T : Type 0
behind-an-abbreviation : (Q → Void) → Q → P
behind-an-abbreviation n q = search
beside-the-empty-type h q = search
by-a-field : (r : Q × ⊥) → P
by-a-field r = search r
by-a-lemma : Q → P
by-a-lemma q = search (never-q, idle)
by-a-listed-lemma : Q → P
by-a-listed-lemma q = search never-q
by-a-term-that-feeds-a-lemma : P
by-a-term-that-feeds-a-lemma = search (never-f, made zero)
const PRE: &str = r#"data ℕ : Type 0 where
data Empty {{ℓ}} : Type ℓ where
data Flag : Type 0 where
data Never : Type 0 where
data Wrap : ℕ → Type 0 where
data Wrap : ℕ → Type 0 where
data Z : Type 0 where
dbl (suc n) = suc (suc (dbl n))
dbl (suc n) = suc (suc (dbl n))
dbl zero = zero
dbl zero = zero
dear : (c : DearToCompare) → (Wrap many → ⊥) → P
dear c never = search
deep-enough : (Q → ⊥) → (R → Q) → R → P
deep-enough n f r = search depth 2
enough : ((x : ℕ) → F x → ⊥) → F zero → P
enough n f = search fits 1000
fn a_bound_that_the_search_for_an_empty_type_meets_is_told() {
fn a_shared_goal_is_written_with_no_tree() {
fn any_goal_follows_from_a_proof_of_an_empty_type() {
fn statuses(c: &Checked) -> Vec<(String, Status, Option<EK>)> {
fn the_count_is_looked_at_between_comparisons() {
fn the_look_for_an_empty_type_breaks_off_in_words() {
fn what_the_proof_takes_is_not_told_as_idle() {
fn what_was_proved_before_keeps_its_proof() {
fn where_nothing_proves_an_empty_type_nothing_follows() {
fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
from-an-empty-type-of-ones-own : Never → P
from-an-empty-type-of-ones-own h = search
from-the-empty-type : (b0 : T) → ⊥ → Unit {{0}}
from-the-empty-type : ⊥ → P
from-the-empty-type b0 h =
from-the-empty-type h = search
hypotheses : {types}(Wrap many → ⊥) → P
hypotheses {all} never = search
in-a-field : (r : Q × ⊥) → P
in-a-field r = search
in-a-high-universe : ⊥ → Big
in-a-high-universe h = search
infix 4 ◌≡◌
listed : {types}(Wrap many → ⊥) → P
listed {all} never = search ({list})
many = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero)))))))))))))))))))))
many = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero))))))))))))))))))
no-clash : (f g : Flag) → f ≡ on → g ≡ off → P
no-clash f g h₁ h₂ = search
nothing-absurd : (b0 : T) → on ≡ on → Unit {{0}}
nothing-absurd b0 h =
one-constructor : (a b : ℕ) → pos a ≡ pos b → P
one-constructor a b h = search
record DearToCompare : Type 0 where
too-few : ((x : ℕ) → F x → ⊥) → F zero → P
too-few n f = search fits 1
too-shallow : (Q → ⊥) → (R → Q) → R → P
too-shallow n f r = search depth 1
two-deep : (Q → P) → ¬ P → Q → F zero
two-deep f n q = search
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};
Void = ⊥
{lets}  let q : Of b20 = search in
{lets}  let q : Of b20 = search in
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
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
