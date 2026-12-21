// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `search L` rewrites a goal that nothing else proves by the equations of `L` (spec §4.13, "Rewriting"), end to end.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{DeclReport, Status, check_file};
use serde_json::json;

/// `back` stands for a round trip that is the identity by a lemma and not by computation, as `getD (set l i a) i d` is `a`.
const PRE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

record St : Type 0 where
  x : ℕ
  k : ℕ

back : St → St
back s = s

back-is : (s : St) → back s ≡ s
unfolding back
back-is s = λ _. s

backP : ℕ × (ℕ × ℕ) → ℕ × (ℕ × ℕ)
backP p = p

backP-is : (p : ℕ × (ℕ × ℕ)) → backP p ≡ p
unfolding backP
backP-is p = λ _. p

twice : St → ℕ
twice s = s.x

ruleset trips = (back-is, backP-is)

data Le : ℕ → ℕ → Type 0 where
  le-refl : (n : ℕ) → Le n n

data Ok : St → Type 0 where
  ok : (s : St) → Ok s

back2 : St → St
back2 s = s

back2-is : (s : St) → Ok s → back2 s ≡ s
unfolding back2
back2-is s o = λ _. s

ping : ℕ → ℕ
ping n = n

pong : ℕ → ℕ
pong n = n

ping-pong : (n : ℕ) → ping n ≡ pong n
unfolding ping pong
ping-pong n = λ _. n

pong-ping : (n : ℕ) → pong n ≡ ping n
unfolding ping pong
pong-ping n = λ _. n
"#;

/// The report of `it`, which `text` declares after [`PRE`].
fn report(text: &str) -> DeclReport {
    let src = format!("{PRE}\n{text}\n");
    antt_terms::with_large_stack(move |_| {
        let mut c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let at = (c.decls.iter().position(|d| d.name == "it")).unwrap_or_else(|| {
            panic!(
                "no report: {:?}",
                c.decls
                    .iter()
                    .map(|d| (&d.name, &d.errors))
                    .collect::<Vec<_>>()
            )
        });
        c.decls.swap_remove(at)
    })
}

/// The status of `it`, and the kind of its first error.
fn verdict(text: &str) -> (Status, Option<EK>) {
    let d = report(text);
    (d.status, d.errors.first().map(|e| e.kind.clone()))
}

const ADMITTED: (Status, Option<EK>) = (Status::Admitted, None);
const NO_PROOF: (Status, Option<EK>) = (Status::Rejected, Some(EK::NoProofFound));

/// What `it`'s first error says, all of it.
fn refusal(text: &str) -> String {
    let d = report(text);
    assert_eq!(d.status, Status::Rejected, "{text}");
    d.errors[0].message.to_string()
}

#[test]
fn a_goal_that_nothing_else_proves_is_rewritten() {
    for text in [
        // (under a record's projection; under a pair's; under a function that is no constructor)
        "it : (k : ℕ) → (back (record { x = zero; k = k })).x ≡ zero\nit k = search trips",
        "it : (a b : ℕ) → (backP (a, (zero, b))).1.0 ≡ zero\nit a b = search trips",
        "it : (s : St) → twice (back s) ≡ twice s\nit s = search trips",
        // (a goal that is no path, which a lemma proves once it is rewritten)
        "it : (k : ℕ) → Le (back (record { x = zero; k = k })).x zero\nit k = search (trips, le-refl)",
        // (an equation with a premise, which a lemma of the list proves; which a hypothesis proves)
        "it : (k : ℕ) → (back2 (record { x = zero; k = k })).x ≡ zero\nit k = search (back2-is, ok)",
        "it : (s : St) → Ok s → (back2 s).x ≡ s.x\nit s o = search back2-is",
        // (a listed hypothesis that is a path is an equation)
        "it : (a b : ℕ) → a ≡ b → Le a b\nit a b h = search (h, le-refl)",
        // (a function type is entered first; the instance names a variable that is bound inside the goal)
        "it : (k : ℕ) → (j : ℕ) → Le (back (record { x = j; k = k })).x j\nit k = search (trips, le-refl)",
        "data All : (ℕ → ℕ) → Type 0 where\n  all : (f : ℕ → ℕ) → All f\n\n\
         it : All (λ (j : ℕ). (back (record { x = j; k = j })).x) ≡ All (λ (j : ℕ). j)\nit = search trips",
        // (an argument of the function type is a hypothesis for an equation's premise)
        "it : (s : St) → Ok s → (back2 s).x ≡ s.x\nit s = search back2-is",
    ] {
        assert_eq!(verdict(text), ADMITTED, "{text}");
    }
}

/// A second call, `simp L (search L)`, sees the goal. The rule sees every goal that the search comes to. Here the goal itself holds nothing to rewrite: it is a lemma's
/// premise that does.
#[test]
fn a_rewriting_that_only_a_premise_needs() {
    let fine = "data Fine : ℕ → Type 0 where\n  fine : (k : ℕ) → Le (back (record { x = zero; k = k })).x zero → Fine k\n\n";
    assert_eq!(
        verdict(&format!(
            "{fine}it : (k : ℕ) → Fine k\nit k = search (trips, le-refl, fine)"
        )),
        ADMITTED
    );
    assert_eq!(
        verdict(&format!(
            "{fine}it : (k : ℕ) → Fine k\nit k = simp trips (search (le-refl, fine))"
        ))
        .0,
        Status::Rejected
    );
}

#[test]
fn what_it_does_not_prove() {
    for text in [
        // (the same goals with a false right side)
        "it : (k : ℕ) → (back (record { x = zero; k = k })).x ≡ suc zero\nit k = search trips",
        "it : (k : ℕ) → Le (back (record { x = zero; k = k })).x (suc zero)\nit k = search (trips, le-refl)",
        // (a premise that nothing proves)
        "it : (s : St) → (back2 s).x ≡ s.x\nit s = search back2-is",
        // (hypotheses are not rewritten; and the goal is rewritten past a hypothesis that it would have met half way)
        "it : (P : ℕ → Type 0) (k : ℕ) → P (back (record { x = zero; k = k })).x → P zero\nit P k h = search trips",
        "it : (P : ℕ → Type 0) (s : St) → P (back s).x → P (back (back s)).x\nit P s h = search trips",
        // (a hypothesis that is a path and is not listed is no equation)
        "it : (a b : ℕ) → a ≡ b → Le a b\nit a b h = search le-refl",
        // (nothing is opened as a definition)
        "it : (s : St) → twice (back s) ≡ s.x\nit s = search (trips, twice)",
    ] {
        assert_eq!(verdict(text), NO_PROOF, "{text}");
    }
}

/// The place stands under a dimension that the goal binds, and the equation's premise mentions that dimension. It is searched for where it stands.
#[test]
fn a_premise_that_mentions_a_dimension_of_the_goal() {
    let line = "axiom f : ℕ → ℕ\naxiom Fit : ℕ → Type 0\naxiom f-if : (n : ℕ) → Fit n → f n ≡ n\naxiom Ln : ((i : 𝕀) → ℕ [ ]) → Type 0\n\n";
    assert_eq!(
        verdict(&format!(
            "{line}it : (a b : ℕ) (p : a ≡ b) (o : (n : ℕ) → Fit n) → Ln (λ i. p i) → Ln (λ i. f (p i))\nit a b p o q = search f-if"
        )),
        ADMITTED
    );
    assert_eq!(
        verdict(&format!(
            "{line}it : (a b : ℕ) (p : a ≡ b) → Ln (λ i. p i) → Ln (λ i. f (p i))\nit a b p q = search f-if"
        )),
        NO_PROOF
    );
    // (under the face `j = 0` the premise `Fit (p j)` is `Fit a`, and mentions the dimension no longer)
    assert_eq!(
        verdict(&format!(
            "{line}axiom Q : Type 0 → Type 0\n\n\
             it : (a b : ℕ) (p : a ≡ b) → Fit a → Q ((j : 𝕀) → ℕ [ j = 0 ↦ p j ]) → Q ((j : 𝕀) → ℕ [ j = 0 ↦ f (p j) ])\nit a b p o q = search f-if"
        )),
        ADMITTED
    );
}

/// An equation over a record of laws. For `simp` a declared constant of the list settles the record. To `search` such a constant is a lemma, so the entry is written applied.
#[test]
fn an_equation_over_a_record_of_laws_is_listed_applied() {
    let laws = "record Mg : Type 1 where\n  car : Type 0\n  e : car\n  op : car → car → car\n\n\
                axiom unit-l : (M : Mg) (a : M.car) → M.op M.e a ≡ a\naxiom mul : ℕ → ℕ → ℕ\n\n\
                abbrev MM : Mg\nMM = record { car = ℕ; e = zero; op = mul }\n\n\
                it : (a : ℕ) (Q : ℕ → Type 0) → Q a → Q (mul zero a)\nit a Q q =";
    assert_eq!(verdict(&format!("{laws} simp (unit-l, MM) q")), ADMITTED);
    assert_eq!(verdict(&format!("{laws} search (unit-l MM)")), ADMITTED);
    assert_eq!(verdict(&format!("{laws} search (unit-l, MM)")), NO_PROOF);
}

/// `←` turns an entry round for the rewriting, and for nothing else.
#[test]
fn a_marked_entry_rewrites_from_right_to_left() {
    let goal = "it : (Q : ℕ → Type 0) (a : ℕ) → Q (ping a) → Q (pong a)\nit Q a h = search";
    assert_eq!(verdict(&format!("{goal} (← ping-pong)")), ADMITTED);
    assert_eq!(verdict(&format!("{goal} ping-pong")), NO_PROOF);
    // (so in a set)
    assert_eq!(
        verdict(&format!("ruleset turned = (← ping-pong)\n\n{goal} turned")),
        ADMITTED
    );
    // (as a lemma it is applied as it is stated)
    assert_eq!(
        verdict("it : (a : ℕ) → ping a ≡ pong a\nit a = search (← ping-pong)"),
        ADMITTED
    );
    // (an entry that ends in no path cannot be turned)
    assert_eq!(
        verdict("it : (a : ℕ) → Le a a\nit a = search (← le-refl)"),
        (Status::Rejected, Some(EK::RewriteNeedsPath))
    );
}

/// The rule counts as one lemma, and what is left is proved one lemma lower. So are the equations' premises.
#[test]
fn it_counts_as_a_lemma_toward_the_depth() {
    let field = "it : (k : ℕ) → (back (record { x = zero; k = k })).x ≡ zero\nit k = search trips";
    assert_eq!(verdict(&format!("{field} depth 0")), NO_PROOF);
    assert_eq!(verdict(&format!("{field} depth 1")), ADMITTED);
    let mixed = "it : (k : ℕ) → Le (back (record { x = zero; k = k })).x zero\nit k = search (trips, le-refl)";
    assert_eq!(verdict(&format!("{mixed} depth 1")), NO_PROOF);
    assert_eq!(verdict(&format!("{mixed} depth 2")), ADMITTED);
    let premise = "it : (k : ℕ) → (back2 (record { x = zero; k = k })).x ≡ zero\nit k = search (back2-is, ok)";
    assert_eq!(verdict(&format!("{premise} depth 1")), NO_PROOF);
    assert_eq!(verdict(&format!("{premise} depth 2")), ADMITTED);
}

/// The premises of the equations draw on the call's count of lemmas that may fit. Where it is spent on them, the refusal says that the count was spent,
/// and not that every way was tried.
#[test]
fn a_count_that_is_spent_on_the_premises_is_told() {
    let three = "axiom v : ℕ → ℕ\naxiom Yes : ℕ → Type 0\naxiom yes : (n : ℕ) → Yes n\naxiom v-if : (n : ℕ) → Yes n → v n ≡ n\n\
                 axiom pr : ℕ → ℕ → ℕ\naxiom Pq : ℕ → Type 0\n\n\
                 it : (a b c : ℕ) → Pq (pr a (pr b c)) → Pq (pr (v a) (pr (v b) (v c)))\nit a b c h = search (v-if, yes)";
    assert_eq!(verdict(three), ADMITTED);
    // (too small a count is told as that; from some count on the proof is found)
    let mut found = false;
    for fits in 1..=20 {
        let d = report(&format!("{three} fits {fits}"));
        match d.status {
            Status::Admitted => found = true,
            _ => {
                let said = d.errors[0].message.to_string();
                let told = format!("It stopped when its count of {fits} was spent");
                assert!(!found && said.contains(&told), "{fits}: {said}");
            }
        }
    }
    assert!(found);
    assert_eq!(verdict(&format!("{three} fits 1")), NO_PROOF);
}

/// Three equations fit one term, and the premise of each holds that term's like again: a tree of rewritings below rewritings, three ways at each. No lemma ever fits, yet the count of
/// lemmas that may fit bounds the tree, since each premise that is searched for takes one.
#[test]
fn the_count_bounds_the_rewritings_below_rewritings() {
    let d = report(
        "axiom t : ℕ → ℕ\naxiom pr : ℕ → ℕ → ℕ\naxiom Pz : ℕ → Type 0\n\
         axiom t-1 : (n : ℕ) → Pz (t (pr zero n)) → t n ≡ n\naxiom t-2 : (n : ℕ) → Pz (t (pr (suc zero) n)) → t n ≡ n\n\
         axiom t-3 : (n : ℕ) → Pz (t (pr (suc (suc zero)) n)) → t n ≡ n\n\n\
         it : (a : ℕ) → Le (t a) a\nit a = search (t-1, t-2, t-3, le-refl) depth 9",
    );
    assert_eq!(d.status, Status::Rejected);
    let said = d.errors[0].message.to_string();
    assert!(said.contains("its count of 1000 was spent"), "{said}");
    assert!(
        d.steps.elaboration < 700_000,
        "{} steps",
        d.steps.elaboration
    );
}

/// A declared lemma that the list writes, as an entry in a refusal's data.
fn lemma(name: &str) -> serde_json::Value {
    json!({ "written": name, "item": super::matter_decl::admitted(name), "brought_by": null })
}

/// How `ping-pong` and `pong-ping` go on for ever.
fn ring() -> serde_json::Value {
    json!({ "form": "undo-one-another", "entries": [lemma("ping-pong"), lemma("pong-ping")] })
}

/// A rewriting that was stopped, since it goes on for ever as `why` says.
fn stop(why: serde_json::Value) -> serde_json::Value {
    json!({ "form": "would-never-end", "why": why })
}

/// Every value in `v` of the form `would-never-end`, outermost first.
fn stops_in(v: &serde_json::Value, out: &mut Vec<serde_json::Value>) {
    match v {
        serde_json::Value::Object(o) => {
            if o.get("form").and_then(|f| f.as_str()) == Some("would-never-end") {
                out.push(v.clone());
            }
            o.values().for_each(|v| stops_in(v, out));
        }
        serde_json::Value::Array(a) => a.iter().for_each(|v| stops_in(v, out)),
        _ => {}
    }
}

/// Sets that would rewrite for ever end in a refusal that says so, and soon.
#[test]
fn equations_that_go_on_for_ever_end_the_rule() {
    let more = "mix : ℕ → ℕ → ℕ\nmix a b = zero\n\nmix-comm : (a b : ℕ) → mix a b ≡ mix b a\nunfolding mix\nmix-comm a b = λ _. zero\n\n\
                grow : ℕ → ℕ\ngrow n = zero\n\ngrow-more : (n : ℕ) → grow n ≡ grow (suc n)\nunfolding grow\ngrow-more n = λ _. zero\n\n\
                wrap : ℕ → ℕ\nwrap n = n\n\nwrap-more : (n : ℕ) → wrap n ≡ wrap (wrap n)\nunfolding wrap\nwrap-more n = λ _. n\n\n";
    for (text, says) in [
        // (commutativity is applied only where that makes the term smaller, and comes to rest)
        (
            "it : (a b : ℕ) → Le (mix a b) zero\nit a b = search (mix-comm, le-refl)",
            None,
        ),
        (
            "it : (a : ℕ) → Le (ping a) zero\nit a = search (ping-pong, pong-ping, le-refl)",
            Some("undo one another"),
        ),
        (
            "it : (a : ℕ) → Le (grow a) zero\nit a = search (grow-more, le-refl)",
            Some("fits its own result again"),
        ),
        (
            "it : (a : ℕ) → Le (wrap a) zero\nit a = search (wrap-more, le-refl)",
            Some("contains that same term"),
        ),
    ] {
        let d = report(&format!("{more}{text}"));
        assert_eq!(d.status, Status::Rejected, "{text}");
        assert_eq!(d.errors[0].kind, EK::NoProofFound, "{text}");
        assert!(
            d.steps.elaboration < 10_000,
            "{text}: {} steps",
            d.steps.elaboration
        );
        let said = d.errors[0].message.to_string();
        if let Some(says) = says {
            assert!(
                said.contains("would never end") && said.contains(says),
                "{text}: {said}"
            );
            assert!(said.contains("Not every way was tried"), "{text}: {said}");
        }
    }
    // The clause WHOLE, as far as the words that follow it, and what the refusal's data hold of the stop. It quotes `simp`'s sentence (`what_goes_on_for_ever_is_said_whole` in tests/simp.rs has those), without the "`simp`: " that two of
    // the four begin with; the other two begin "`simp` came back …", and are quoted as they are.
    let mut wrong = Vec::new();
    for (text, clause, datum) in [
        (
            "it : (a : ℕ) → Le (ping a) zero\nit a = search (ping-pong, pong-ping, le-refl)",
            "a goal was left as it stood, because to rewrite it, as `simp` does, would never end. `simp` came back to a goal that it had already rewritten: `ping-pong`, `pong-ping` undo one another, so it would apply them for ever. Take one of them out of the list; what is tried: ",
            stop(ring()),
        ),
        (
            "it : (a : ℕ) → Le (grow a) zero\nit a = search (grow-more, le-refl)",
            "a goal was left as it stood, because to rewrite it, as `simp` does, would never end. `grow-more` fits its own result again, whatever its arguments are: what it rewrites a term to holds an instance of the side that it rewrites. `simp` has applied it to its own result 8 rounds in a row, and stops here by a rule of thumb, without proof that `grow-more` would be applied for ever. Take `grow-more` out of the list; if the proof needs it, apply it by hand; what is tried: ",
            stop(
                json!({ "form": "fits-its-own-result", "entry": lemma("grow-more"), "rounds": 8 }),
            ),
        ),
        (
            "it : (a : ℕ) → Le (wrap a) zero\nit a = search (wrap-more, le-refl)",
            "a goal was left as it stood, because to rewrite it, as `simp` does, would never end. `wrap-more` has rewritten a term to one that contains that same term, and then that copy too, 3 rounds in a row. `simp` stops here by a rule of thumb, without proof that `wrap-more` would be applied for ever. Take `wrap-more` out of the list; if the proof needs it, apply it by hand; what is tried: ",
            stop(
                json!({ "form": "puts-its-own-term-back", "entry": lemma("wrap-more"), "rounds": 3 }),
            ),
        ),
    ] {
        let said = report(&format!("{more}{text}")).errors[0]
            .message
            .to_string();
        let from = said
            .find("a goal was left as it stood")
            .unwrap_or(said.len());
        let (_, matter) =
            super::matter_decl::found(&format!("{PRE}\n{more}{text}\n")).expect("has a matter");
        let mut stops = Vec::new();
        stops_in(&matter, &mut stops);
        let led_in = said[..from].ends_with(". In the search that rewrites, ");
        if !led_in || !said[from..].starts_with(clause) || stops != [datum] {
            wrong.push(format!(
                "SAID {:?}\nDATA {}",
                &said[from..],
                serde_json::json!(stops)
            ));
        }
    }
    assert!(
        wrong.is_empty(),
        "these say something else:\n{}",
        wrong.join("\n")
    );
    // (commutativity that serves: one turn makes the two sides alike)
    assert_eq!(
        verdict(&format!(
            "{more}it : (a b : ℕ) → Le (mix b a) (mix a b)\nit a b = search (mix-comm, le-refl)"
        )),
        ADMITTED
    );
}

/// An equation that fits its own result at any arguments is left out once it has looped, and the others rewrite the goal.
#[test]
fn an_equation_that_fits_its_own_result_is_left_out() {
    let more = "axiom get : ℕ → ℕ → ℕ\naxiom bk : ℕ → ℕ\naxiom R : ℕ → ℕ → Type 0\n\
                axiom again : (i d : ℕ) → get i d ≡ get i (get i d)\naxiom bk-is : (n : ℕ) → bk n ≡ n\n\n";
    for list in ["bk-is, again", "again, bk-is"] {
        let text = format!(
            "{more}it : (i n : ℕ) → R (get i zero) n → R (get i zero) (bk n)\nit i n r = search ({list})"
        );
        let d = report(&text);
        assert_eq!(d.status, Status::Admitted, "{list}");
        let told = |(_, note): &(_, String)| note.contains("does not rewrite by `again`");
        assert!(d.notes.iter().any(told), "{list}: {:?}", d.notes);
    }
}

/// Several rewritings that were stopped: each is told in its own clause, in the order in which it was met, and one that says what another has said is told once; so in the data.
#[test]
fn rewritings_that_would_never_end_are_each_told_once() {
    let text = "grow : ℕ → ℕ\ngrow n = zero\n\ngrow-more : (n : ℕ) → grow n ≡ grow (suc n)\nunfolding grow\ngrow-more n = λ _. zero\n\n\
                axiom Q : ℕ → Type 0\naxiom by-1 : (a : ℕ) → Le (ping a) zero → Q a\naxiom by-2 : (a : ℕ) → Le (grow a) zero → Q a\naxiom by-3 : (a : ℕ) → Le (ping (suc a)) zero → Q a\n\n\
                it : (a : ℕ) → Q a\nit a = search (by-1, by-2, by-3, ping-pong, pong-ping, grow-more, le-refl)";
    let said = refusal(text);
    let from = said
        .find(". In the search that rewrites")
        .unwrap_or(said.len());
    let to = said.find("; what is tried: ").unwrap_or(said.len());
    let (at, matter) =
        super::matter_decl::found(&format!("{PRE}\n{text}\n")).expect("has a matter");
    let mut stops = Vec::new();
    stops_in(&matter, &mut stops);
    assert_eq!(
        (&said[from..to], at.as_str(), stops.len()),
        (
            ". In the search that rewrites, a goal was left as it stood, because to rewrite it, as `simp` does, would never end. `simp` came back to a goal that it had already rewritten: `ping-pong`, `pong-ping` undo one another, so it would apply them for ever. Take one of them out of the list. In the search that rewrites, a goal was left as it stood, because to rewrite it, as `simp` does, would never end. `grow-more` fits its own result again, whatever its arguments are: what it rewrites a term to holds an instance of the side that it rewrites. `simp` has applied it to its own result 8 rounds in a row, and stops here by a rule of thumb, without proof that `grow-more` would be applied for ever. Take `grow-more` out of the list; if the proof needs it, apply it by hand",
            "search (by-1, by-2, by-3, ping-pong, pong-ping, grow-more, le-refl)",
            2
        ),
        "{}",
        serde_json::json!(stops)
    );
    let grows = json!({ "form": "fits-its-own-result", "entry": lemma("grow-more"), "rounds": 8 });
    assert_eq!(stops, [stop(ring()), stop(grows)]);
}

/// Where a proof is found all the same, a rewriting that was stopped is told in a note, whole. (The goals are rewritten only in the last search, which is made if the others find nothing: so here the proof needs a rewriting too. The premise of
/// `by-le` would be rewritten for ever; that of `by-wz` comes to rest, and `le-refl` proves what is left.)
#[test]
fn a_rewriting_that_would_never_end_is_noted_where_a_proof_is_found() {
    let text = "wz : ℕ → ℕ\nwz n = n\n\nwz-is : (n : ℕ) → wz n ≡ n\nunfolding wz\nwz-is n = λ _. n\n\n\
                axiom Q : ℕ → Type 0\naxiom by-le : (a : ℕ) → Le (ping a) zero → Q a\naxiom by-wz : (a : ℕ) → Le (wz a) a → Q a\n\n\
                it : (a : ℕ) → Q a\nit a = search (by-le, by-wz, le-refl, ping-pong, pong-ping, wz-is)";
    let d = report(text);
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    let src = format!("{PRE}\n{text}\n");
    let notes: Vec<(&str, &str)> = (d.notes.iter())
        .filter(|(_, m)| m.contains("would never end"))
        .map(|(at, m)| (at.text(&src), &**m))
        .collect();
    assert_eq!(
        notes,
        [(
            "search (by-le, by-wz, le-refl, ping-pong, pong-ping, wz-is)",
            "`search`: a goal was left as it stood, because to rewrite it, as `simp` does, would never end. `simp` came back to a goal that it had already rewritten: `ping-pong`, `pong-ping` undo one another, so it would apply them for ever. Take one of them out of the list"
        )]
    );
}

#[test]
fn a_path_constructor_that_has_rewritten_is_not_told_as_idle() {
    let d = report(
        "data Seg : Type 0 where\n  l r : Seg\n  seg : Path Seg l r\n\n\
         it : (f : Seg → ℕ) → f l ≡ f r\nit f = search seg",
    );
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    assert!(d.notes.is_empty(), "{:?}", d.notes);
}

#[test]
fn an_equation_whose_premise_wants_the_equation_ends() {
    let d = report(
        "axiom again : (s : St) → Ok (back2 s) → back2 s ≡ s\n\nit : (s : St) → (back2 s).x ≡ s.x\nit s = search again",
    );
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.errors[0].kind, EK::NoProofFound);
    assert!(
        d.steps.elaboration < 20_000,
        "{} steps",
        d.steps.elaboration
    );
}

/// `n` writes under `len`, which take a round each.
fn writes(n: usize) -> String {
    let chain = (0..n).fold("l".to_string(), |l, _| format!("(put {l} a)"));
    format!(
        "axiom L : Type 0\naxiom len : L → ℕ\naxiom put : L → ℕ → L\naxiom len-put : (l : L) (a : ℕ) → len (put l a) ≡ len l\n\n\
         it : (l : L) (a : ℕ) → len {chain} ≡ len l\nit l a = search len-put"
    )
}

/// Where the kernel refuses a rewrite at many places, `search` does not spend its call on finding those at fault.
#[test]
fn telling_the_places_of_a_refused_line_apart_ends_with_the_count_of_steps() {
    // (The kernel refuses to rewrite `back s` beside `v`, at 2¹¹, 2¹⁴ and 2²⁰ places. The look for a proof of the empty type, which comes later, proves the goal.)
    for (depth, left) in [(11, false), (14, true), (20, true)] {
        let lets: String = (1..=depth)
            .map(|i| format!("let a{i} : T = sep a{0} a{0} in ", i - 1))
            .collect();
        let text = format!(
            "{PRE}\ndata W : St → Type 0 where\n  w : (s : St) → W s\n\ndata T : Type 0 where\n  leaf : (s : St) → W s → T\n  sep : T → T → T\n\n\
             t : (s : St) (v : W (back s)) (P : T → Type 0) (X : Type 0) (x : X) (h : X → ⊥) → (let a0 : T = leaf (back s) v in {lets}P a{depth})\n\
             t s v P X x h = search back-is\n"
        );
        let without = text.clone();
