






















                        .iter()
                        .map(|(x, ty)| format!("{x} : {}", text(ty)))
                    it.binders
                "record D{} : Type 1 where\n  l : D{j}\n  r : D{j}\n\n",
                "{:?} {} {:?} {:?}",
                ),
                it.computed.as_ref().map(text),
                it.within.as_ref().map(|(under, it)| (under, text(it))),
                j + 1
                text(&it.stated),
                Vec::from_iter(
            "((n : ℕ) → P n) → P zero",
            "(c : Around) → (n : ℕ) × Path ℕ n c.m",
            "(n : ℕ) → P n × P (suc n)",
            "(n : ℕ) → P n → (k : ℕ) × P k",
            "(n : ℕ) → P n → P (suc n)",
            "(n : ℕ) → P n → P n",
            "(n : ℕ) → P n → Unit {0} × (ℕ → Path ℕ n n)",
            "= assumption",
            "= assumption",
            "= assumption",
            "c = (assumption, λ _. c.m)",
            "h = assumption",
            "has the type `(n : ℕ) → P n`",
            "has the type `(x : ℕ) × P x`",
            "has the type `P (suc n)`",
            "has the type `P 0`",
            "n p = assumption p_up",
            "n p = assumption",
            "n p = first_of (assumption p_one, search)",
            "record D{} : Type 0 where\n  l : D{n}\n  r : D{n}\n\n",
            "Unit {0} × Path ℕ (twice (suc zero)) (suc (suc zero))",
            "{by}: {said} {steps}"
            )
            )),
            _ => None,
            format!(
            n + 1
            r#"["m : ℕ", "x : P (suc (suc (twice m)))", "x' : Out m"] P (twice (suc (suc m))) Some("P (suc (suc (suc (suc (twice m)))))") Some((3, "In (suc (suc (suc (suc (twice m)))))"))"#,
            r#"[] Next n None None"#,
            Related::PartLeft(it) => Some(format!(
            said.is_empty() && steps < by_hand + 2_000,
        "",
        "(n : ℕ) → P n → P n × P (twice (suc n))",
        "axiom D0 : Type 0\n\n{}",
        "h c = assumption",
        "Holds → Around → P zero × P zero",
        "n p = assumption",
        "{PRE}\nabbrev Next : ℕ → Type 0\nNext n = P (suc n)\n\nit : (n : ℕ) → P n → Next n × ((m : ℕ) → P (twice (suc m)) → Out m → In (twice (suc (suc m))))\nit n p = assumption\n"
        "{said} {steps}"
        "{said}"
        (
        (
        (
        (
        (
        (
        (
        (
        ("(n : ℕ) → Out n → Out n", "n o = assumption"),
        ("(n : ℕ) → Out n → P (suc n)", "= assumption"),
        ("(n : ℕ) → Out n → P (suc n)", "n o = assumption"),
        ("(n : ℕ) → Out n → P n", "n o = assumption"),
        ("(n : ℕ) → P (suc n) × P n → In n", "n r = assumption"),
        ("(n : ℕ) → P n → (k : ℕ) × P (first n k)", "= assumption"),
        ("(n : ℕ) → P n → P (suc n)", "= assumption p_up"),
        ("(n : ℕ) → P n → P (suc n)", "n p = assumption (p_up n p)"),
        ("(n : ℕ) → P n → P n", "= assumption"),
        ("(n : ℕ) → ℕ", "n = let m : ℕ = n in assumption"),
        ("Any {1}", "= assumption any"),
        ("Around → (b : Big) × P zero", "c = assumption"),
        ("Around → P (suc zero)", "= assumption"),
        ("Around → P (suc zero)", "c = first_of (assumption, hlevel)"),
        ("Further → P (suc zero) × ℕ", "c = assumption"),
        ("Holds → P zero", "h = assumption h.big"),
        ("Holds → P zero", "h = assumption", "here not `h.big`"),
        ("P (suc zero)", "= assumption p_one"),
        ("P (twice zero) → P zero", "p = assumption"),
        ("Unit {2} × P zero", "= assumption both"),
        ("ℕ → ((k : ℕ) × P k) → (k : ℕ) × P k", "n r = assumption"),
        ("ℕ → ℕ → ℕ", "m n = assumption"),
        (0..30).map(link).collect::<String>()
        (said.unwrap_or_default(), d.steps.elaboration)
        )
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        );
        .collect();
        .map(|j| {
        [
        ]
        assert!(
        assert!(said.contains(told), "{said}");
        assert_eq!(json["binders"][1]["type"], "P (suc (suc (twice m)))");
        assert_eq!(json["normal"], "P (suc n)");
        assert_eq!(said, "");
        assert_eq!(said, "");
        assert_eq!(said, "", "{goal}");
        assert_eq!(said.is_none(), d.status == Status::Admitted);
        assert_eq!(told_after(before, goal, &proof).0, "", "{call}");
        assert_eq!(told_after(before, goal, proof).0, "", "{goal}");
        before,
        format!(
        let (said, _) = told_after("", goal, proof);
        let (said, _) = told_after("", goal, proof);
        let (said, _) = told_after(&before, goal, "d p = assumption");
        let (said, steps) = steps(by);
        let (said, steps) = told_after(many, &format!("P zero → Many {n}"), "p = assumption");
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        let goal = "(c : Further) → (n : ℕ) × Path ℕ n c.around.m";
        let json = crate::report::related_json(&d.errors[0].related[0], &|_| ().into());
        let json = crate::report::related_json(&d.errors[0].related[1], &|_| ().into());
        let parts = d.errors[0].related.iter().filter_map(|it| match it {
        let proof = format!("c = (first_of ({call}, search zero), λ _. c.around.m)");
        let said = d.errors.first().map(|e| e.message.to_string());
        let text = |it| crate::message::antt_syntax::part(it).into_owned();
        parts.take(2).collect::<Vec<_>>()
        said.contains("computed, `P (twice (suc n))` reads `P (suc (suc (twice n)))`"),
        said.contains("here not `c.") && steps < 20_000,
        steps
        told,
        })
        });
    );
    );
    );
    );
    );
    );
    );
    // (a later part that computes long does not take the refusal away, and costs the next call of `first_of` nothing)
    // (a record that holds 2³⁰ fields is not walked whole for what lies near)
    ] {
    ] {
    ] {
    antt_terms::with_large_stack(move |_| {
    assert!(
    assert!(
    assert!(said.contains("`P 0`"), "{said}");
    assert!(said.contains("has the type `P 1`"), "{said}");
    assert!(said.contains("here not `h.big`"), "{said}");
    assert!(said.contains("nor that of some further part"), "{said}");
    assert!(said.contains(told) && said.contains(computed), "{said}");
    assert!(said.is_empty() && steps < 10_000, "{said} {steps}");
    assert!(steps < 100_000, "{steps}");
    assert!(two < one * 4, "{one}, then {two}");
    assert_eq!(
    assert_eq!(said, "");
    assert_eq!(said, "");
    assert_eq!(said, "");
    assert_eq!(said.matches("`P (suc").count(), 11, "{said}");
    for (goal, proof) in [
    for (goal, proof) in [
    for (goal, proof, told) in [
    for by in ["search", "assumption"] {
    for call in ["assumption", "search (first (assumption) zero)"] {
    for goal in ["D30 → P zero → P zero", "D30 → P zero → D29"] {
    let (one, two) = (steps(100), steps(200));
    let (said, _) = told_after(
    let (said, _) = told_after(
    let (said, _) = told_after("", &goal, "h = assumption");
    let (said, _) = told_after("", &goal, "n = assumption");
    let (said, _) = told_after("", goal, "n p = assumption");
    let (said, _) = told_after(before, "(Around → P (suc zero)) × P zero", "= assumption");
    let (said, _) = told_after(before, "Holds → P zero", "h = assumption");
    let (said, by_hand) = steps("p");
    let (said, steps) = told_after(&all, &goal, proof);
    let (said, steps) = told_after(&before, "R300 → P zero", "r = assumption");
    let (said, steps) = told_after(&twice, "D30 → P (suc (suc zero))", "c = assumption");
    let all = format!("axiom all : {goal}\n");
    let before = "record Facts : Type 1 where
    let before = format!(
    let before = format!("record R0 : Type 0 where\n  it : P zero\n\n{chain}");
    let chain: String = (0..300).map(link).collect();
    let computed = "reads `(m : ℕ) → P (suc (suc (twice m)))`";
    let goal = "(f : ℕ → ℕ → ℕ) (x y : ℕ) → P zero → Run f 200 x y";
    let goal = "(n : ℕ) → P n → P zero × P n × ((m : ℕ) → P (twice (suc m))) × In n";
    let goal = format!("(n : ℕ) → {}", many.join(" × "));
    let goal = format!("{long} → P (suc zero) × {long}");
    let link = |n: usize| format!("record R{} : Type 0 where\n  down : R{n}\n\n", n + 1);
    let link = |n: usize| {
    let long = format!("Path ℕ ({long}) (suc ({long}))");
    let long = format!("{}suc zero{}", "twice (".repeat(24), ")".repeat(24));
    let many = "abbrev Many : ℕ → Type 0\nMany zero = P zero\nMany (suc k) = P zero × Many k\n";
    let many: Vec<String> = [1, 1].into_iter().chain(2..13).map(part).collect();
    let part = |n: usize| format!("P ({}n{})", "suc (".repeat(n), ")".repeat(n));
    let proof = "h = first_of (assumption, assumption (all h))";
    let run = "abbrev Run : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ → Type 0\nRun f zero x y = P (first zero x) × Unit {0}\nRun f (suc k) x y = Run f k (f x y) (f y x)\n";
    let src = format!(
    let src = format!("{PRE}\n{before}\nit : {goal}\nit {proof}\n");
    let steps = |by: &str| told_after(run, goal, &format!("f x y p = ({by}, tt)"));
    let steps = |n| {
    let told = "the type `P 0`, nor `(m : ℕ) → P (twice (suc m))`, nor `P (suc n)`";
    let told = antt_terms::with_large_stack(move |_| {
    let twice = format!("{before}\nabbrev D0 : Type 1\nD0 = Facts\n\n{twice}");
    let twice: String = (0..30)
    use crate::elab::error::Related;
    }
    }
    }
    }
    }
    }
    })
    });
    };
    };
  again : P n
  around : Around
  big : Big
  carrier : Type 0
  here : P (suc zero)
  here : P n
  inner : In n
  it : Facts
  law : P zero
  m : ℕ
  n : ℕ
  next : P (suc n)
  some : (b : Big) × P zero
  suc : ℕ → ℕ
  zero : ℕ
"#;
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
//! `assumption L` proves a goal by its parts from what is at hand (spec §4.13), end to end.
/// Cost guard: a part of a goal that a long run computes holds the run's whole state.
/// Cost guard: the proof of a pair is not read back at each pair around it.
/// What is said of `it : goal`, proved by `proof`: nothing if it is admitted.
abbrev first : ℕ → ℕ → ℕ
abbrev twice : ℕ → ℕ
axiom any {ℓ} : Any {ℓ}
axiom Any {ℓ} : Type 0
axiom both {ℓ} : Unit {ℓ} × P zero
axiom P : ℕ → Type 0
axiom p_one : P (suc zero)
axiom p_up : (n : ℕ) → P n → P (suc n)
axiom Q : (n : ℕ) → P n → Type 0
const PRE: &str = r#"data ℕ : Type 0 where
first a b = a
fn a_fact_may_lie_at_any_depth() {
fn a_goal_is_not_read_back_where_nothing_is_open() {
fn a_part_that_is_left_is_told_as_data() {
fn a_record_above_type_0_is_entered_last_if_it_holds_no_type() {
fn a_refusal_names_the_part() {
fn every_part_that_is_left_is_named() {
fn nested_pairs_cost_in_proportion() {
fn the_fragment() {
fn the_part_that_is_left_is_told_computed() {
fn told_after(before: &str, goal: &str, proof: &str) -> (String, u64) {
record Around : Type 1 where
record Big : Type 1 where
record Further : Type 1 where
record Holds : Type 1 where
record In (n : ℕ) : Type 0 where
record Out (n : ℕ) : Type 0 where
twice (suc n) = suc (suc (twice n))
twice zero = zero
use crate::session::{Status, check_file};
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
