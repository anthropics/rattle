


















                ..CheckOptions::under(limits)
                allow_holes,
             abbrev mutual\n  f : E → Bool\n  f e0 = ?a\n  f (e1 y) = g y\n  g : F → Bool\n  g f0 = after ?b refl\n  g (f1 x) = f x\n",
            "allow_holes: {allow_holes}"
            "D",
            "data D : Type 0 where\n  mk : Id Bool (after ?a refl) true → D\n",
            "f",
            "mutual\n  data E : Type 0 where\n    e0 : E\n    e1 : F → E\n  data F : Type 0 where\n    f0 : F\n    f1 : E → F\n\
            "R",
            "record R : Type 0 where\n  fld : Id Bool (after ?a refl) true\n",
            && said.contains("stopped at the step limit"),
            &["a", "b"][..],
            &["a"][..],
            &["a"][..],
            ..CheckOptions::under(limits)
            .collect();
            .filter(|d| d.status != Status::Admitted)
            .map(|d| (d.name.as_str(), d.status, d.errors.len(), d.goals.len()))
            allow_holes,
            c.verdict(),
            check_file_with(&text, opts)
            let _lies = super::TheDoorLies::here();
            let limits = antt_terms::store::Limits::on(stack).with_max_steps(FEW);
            let opts = CheckOptions {
            Verdict::StepLimit,
            };
        "a goal of a check that ended says nothing of a stop"
        "f : Bool → Bool\nf false = ?first\nf true = after ?second refl\n",
        "t : Bool\nt = after ?a refl\n\nu : Bool\nu = before refl true\n\nv : Bool\nv = ?c\n",
        "this text no longer stops in a comparison that is shown: {m}"
        "{:#?}",
        "{PRE}{}v : (P : Id Bool (honest true (even big)) true → Type 0) → P refl → P refl\nv P h = ?h\n",
        "{printed}"
        "{printed}"
        "{probe:#?}"
        "{said}"
        &g.boundary,
        &g.cofibration,
        &g.context,
        &g.id,
        &g.name,
        (
        (
        (
        (cut.goals[0].context.iter()).any(|e| e.name == "n"),
        ),
        ),
        ),
        );
        assert!(d.not_checked(), "{d:#?}");
        assert!(goals().all(|g| g.met_before_a_stop), "{name}");
        assert_eq!(
        assert_eq!((d.blame(), d.goals.len()), (blame, 1), "{:?}", d.errors);
        assert_eq!(c.verdict(), Verdict::StepLimit, "{name}: {seen:?}");
        assert_eq!(d.blame(), Blame::Run, "allow_holes: {allow_holes}");
        assert_eq!(d.errors.len(), 1, "{name}: {seen:?}");
        assert_eq!(d.goals.len(), 1, "{:#?}", d.goals);
        assert_eq!(names, holes, "{name}: {seen:?}");
        check_file_with(&text, opts)
        cut.goals[0].context
        g.span,
        glued,
        instance axiom nat : Has (If (even big))\n\nunit : {A : Type 0} ⦃o : Has A⦄ → A\nunit ⦃o⦄ = o.it\n\n\
        let c = antt_terms::with_large_stack(move |stack| {
        let c = run("t : Bool\nt = after ?here refl\n", Some(FEW), allow_holes);
        let c = run_within(text, Some(FEW));
        let d = decl(&c, "t");
        let d = decl(&c, "v");
        let d = decl(&c, name);
        let goals = || c.decls.iter().flat_map(|d| &d.goals);
        let limits = antt_terms::store::Limits::on(stack);
        let limits = steps.map_or(limits, |n| limits.with_max_steps(n));
        let names: Vec<_> = goals().filter_map(|g| g.name.as_deref()).collect();
        let opts = CheckOptions {
        let seen: Vec<_> = (c.decls.iter())
        let text = text.clone();
        m.contains("comparing"),
        panic!("{:#?}", d.goals)
        printed.starts_with("Bool  (normal form not shown: antt stopped checking this declaration early: its error and notes say why. This goal is as it stood when antt reached the hole"),
        printed.starts_with("Bool  (normal form not shown: antt stopped early while it judged the probe around this hole. This goal is as it stood when antt reached the hole"),
        probe.probe.is_none() && !probe.met_before_a_stop,
        said.starts_with(crate::report::PROBE_NOT_JUDGED_NOTE)
        Some(FEW),
        Some(FEW),
        stopped_at_the_step_limit(d);
        stopped_at_the_step_limit(d);
        super::HONEST_AND_LIAR
        t : ℕ\nt = let j = unit in let f = suc j in assumption\n";
        v.goals[0].normal_note, None,
        });
        };
    (
    (c.decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no {name}"))
    )
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // (the kernel alone is handed the computation)
    ] {
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(cut.goals[0].met_before_a_stop && !whole.goals[0].met_before_a_stop);
    assert!(d.goals.is_empty(), "{:#?}", d.goals);
    assert!(decl(&c, "u").goals.is_empty(), "{:#?}", decl(&c, "u").goals);
    assert!(inside.met_before_a_stop);
    assert!(m.contains("stopped at the step limit"), "{m}");
    assert_eq!(
    assert_eq!(as_met(&cut.goals[0]), as_met(&whole.goals[0]));
    assert_eq!(cut.goals.len(), 1, "{:#?}", cut.goals);
    assert_eq!(cut.goals[0].id, "t/?0");
    assert_eq!(cut.goals[0].name.as_deref(), Some("here"));
    assert_eq!(d.blame(), Blame::User);
    assert_eq!(d.status, Status::HasHoles, "{:?}", d.errors);
    assert_eq!(d.status, Status::Rejected, "{d:#?}");
    assert_eq!(decl(&c, "t").goals.len(), 1);
    assert_eq!(inside.name.as_deref(), Some("inside"));
    assert_eq!(names, [Some("a"), Some("b")], "{:#?}", d.goals);
    assert_eq!(names, [Some("first"), Some("second")], "{:#?}", d.goals);
    assert_eq!(v.goals.len(), 1);
    assert_eq!(v.status, Status::HasHoles);
    assert_eq!(whole.status, Status::HasHoles, "{:?}", whole.errors);
    for (allow_holes, blame) in [(true, Blame::Run), (false, Blame::User)] {
    for (text, name, holes) in [
    for allow_holes in [false, true] {
    let (whole, cut) = (decl(&whole, "t"), decl(&cut, "t"));
    let (whole, cut) = (run_within(text, None), run_within(text, Some(FEW)));
    let [probe, inside] = &d.goals[..] else {
    let c = run_within(
    let c = run_within(
    let c = run_within("t : Bool\nt = after ?a (after ?b refl) refl\n", Some(FEW));
    let c = run_within("t : Bool\nt = before refl ?late\n", Some(FEW));
    let c = run_within("t : Bool\nt = {! after ?inside refl !}\n", Some(FEW));
    let d = decl(&c, "f");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let d = decl(&c, "t");
    let glued = g.goal.as_ref().map(|t| t.glued.as_str());
    let m = d.errors[0].message.to_string();
    let m = d.errors[0].message.to_string();
    let names: Vec<_> = d.goals.iter().map(|g| g.name.as_deref()).collect();
    let names: Vec<_> = d.goals.iter().map(|g| g.name.as_deref()).collect();
    let printed = goal_type_text(&cut.goals[0]);
    let printed = goal_type_text(inside);
    let said = (d.notes.iter().find(|(at, _)| *at == probe.span)).map_or("", |(_, said)| said);
    let text = "record Has (A : Type 0) : Type 0 where\n  it : A\n\nabbrev If : Bool → Type 0\nIf true = ℕ\nIf false = Bool\n\n\
    let text = "t : ℕ → Bool\nt n = after ?here refl\n";
    let text = format!(
    let text = format!("{PRE}{text}");
    let v = decl(&c, "v");
    run(text, steps, false)
    stopped_at_the_step_limit(cut);
    stopped_at_the_step_limit(d);
    stopped_at_the_step_limit(d);
    stopped_at_the_step_limit(d);
    stopped_at_the_step_limit(decl(&c, "t"));
    stopped_at_the_step_limit(decl(&c, "u"));
    stopped_at_the_step_limit(decl(&run_within(text, Some(FEW)), "t"));
    }
    }
    }
    })
    };
#[test]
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
//! A declaration whose check stops at a resource limit shows the goals of the holes that had been met.
/// `unit`'s omitted `⦃o⦄` waits under no `let`, and `assumption` has it looked up under two, where the step limit stops it.
/// A hole that had not been met shows nothing: nothing is known of it.
/// A probe is judged in a run of its own, after the declaration's. Where that run stops at a limit, the probe is not judged, and the goals of the
/// An identity type as a data family, Booleans, unary numbers, and `even big`, which takes the kernel some 50,000 steps to compute and the elaborator six times as many. `after` takes a
/// Boolean and then a proof whose check computes it, `before` the other way round.
/// does not tell whose goals are shown: here the second run meets the same two holes. The first run's are set aside for a second run that
/// Each sort of declaration has a task of its own, and each keeps its goals: a data type, a record, a block of functions (whose refusal at a
/// ends sooner or runs on further, and no text is known that shows the difference.)
/// holes that the run had met inside the probe's contents join the declaration's. Their sentence speaks of the probe, since the declaration's
/// In a function by clauses: the holes of the clauses that were read before the stop.
/// limit stands with the first member).
/// One declaration's goals are not another's: each task begins with none.
/// own check has ended. The declaration has holes, as it has with steps enough.
/// Steps enough for the prelude and for a hole, and too few for `even big`.
/// The goal beside it does not make the limit the user's fault: antt could not tell, with the flag and without it, as before there was a goal
/// The hole is met, and then the check of a later argument meets the limit: the goal is shown as a run with steps enough shows it, and says
/// The task is run a second time to print the two types that were being compared, before the refusal is made. Each goal is shown once. (This
/// to show.
/// Under `--allow-holes` a hole is no fault. So where the kernel's check of the signature meets a limit, antt could not tell.
/// What a goal shows of its hole from the moment that the hole is met.
/// what it lacks.
const FEW: u64 = 10_000;
const PRE: &str = "data Id (A : Type 0) (a : A) : A → Type 0 where\n  refl : Id A a a\n\ndata Bool : Type 0 where\n  false true : Bool\n\ndata ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev add : ℕ → ℕ → ℕ\nadd zero n = n\nadd (suc m) n = suc (add m n)\n\nabbrev mul : ℕ → ℕ → ℕ\nmul zero n = zero\nmul (suc m) n = add n (mul m n)\n\nabbrev even : ℕ → Bool\neven zero = true\neven (suc zero) = false\neven (suc (suc n)) = even n\n\nabbrev big : ℕ\nbig = mul 180 180\n\nafter : Bool → Id Bool (even big) true → Bool\nafter b p = b\n\nbefore : Id Bool (even big) true → Bool → Bool\nbefore p b = b\n\n";
fn a_data_type_a_record_and_a_block_keep_their_goals_too() {
fn a_hole_inside_a_probe_whose_run_stopped_shows_its_goal() {
fn a_hole_that_stands_after_the_stop_shows_no_goal() {
fn a_hole_that_was_met_before_the_stop_shows_its_goal() {
fn a_limit_in_a_look_up_that_is_made_under_more_lets() {
fn a_limit_in_the_signature_of_a_sketch_is_the_runs() {
fn as_met(g: &Goal) -> impl PartialEq + std::fmt::Debug + '_ {
fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
fn run(text: &str, steps: Option<u64>, allow_holes: bool) -> Checked {
fn run_within(text: &str, steps: Option<u64>) -> Checked {
fn stopped_at_the_step_limit(d: &DeclReport) {
fn the_clauses_that_were_read_before_the_stop_show_their_goals() {
fn the_next_declaration_begins_with_no_goal() {
fn the_run_that_words_the_refusal_does_not_double_the_goals() {
fn the_verdict_is_still_that_antt_could_not_tell() {
use crate::report::{Goal, goal_type_text};
use crate::session::{Blame, CheckOptions, Checked, DeclReport, Status, Verdict, check_file_with};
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
}
}
