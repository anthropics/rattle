





















                    if said.contains("deep recursion")
                &errors[..],
                &format!("{DATA}{text}"),
                .errors
                .iter()
                .map(|e| (e.kind.clone(), e.message.finding()));
                [(EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit), said)]
                CheckOptions::under(limits.with_stack(StackBudget::at_thread_entry(STACK))),
            "{place}: expected one ResourceLimit error that says \"deep recursion\": {errors:?}"
            "{place}: the deep text should be rejected: {errors:?}"
            "{place}: the small text should be admitted: {shallow:?}"
            (c.status, errors.collect())
            ),
            );
            assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
            let c = checked.decls.last().expect("c");
            let checked = check_file_with(
            let errors = c
            let limits = antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED);
            matches!(
            shallow.0,
            status,
            Status::Admitted,
            Status::Rejected,
        "c : (({} : ℕ){steps} → ℕ) → ℕ → ℕ
        "c : (A : Type 0) (L : (i : 𝕀) → Type 0 [ i = 0 ↦ A | i = 1 ↦ A ]) → Box A → ℕ
        ("a chain of solutions", solutions_in_a_long_chain),
        ("derived::free_levels", an_argument_type),
        ("derived::mentions", an_index),
        ("MetaCxt::inlined_size", solutions_one_over_the_next),
        ("Unifier::blocker", coercions),
        ("unify::stuck_on, under Scan::go", a_candidate),
        );
        );
        );
        .collect();
        .expect("no stray panic")
        .join()
        .map(|i| format!(" → C a{i} a{}", i + 1))
        .spawn(move || {
        .stack_size(STACK)
        .unwrap()
        // (an overflow ends the whole test program: under `--nocapture` the last of these lines says where)
        assert!(
        assert!(c.notes.is_empty(), "{:?}", c.notes);
        assert_eq!(
        assert_eq!(
        assert_eq!(c.status, Status::HasHoles, "{:?}", c.errors);
        assert_eq!(said, crate::elab::GOAL_NOT_SHOWN);
        body += &format!("let b{j} : ℕ = _ in ");
        body += &format!("let b{j} : ℕ = _ in ");
        body += &format!("let e{j} : P b{j} = mk (q{k} b{}) in ", j + 1);
        body += &format!("let e{j} : ℕ = g b{j}{blanks} b{}{made} in ", j + 1);
        let (blanks, made) = (" _".repeat(links - 1), " (step _)".repeat(links));
        let (status, errors) = check(text(true));
        let c = checked.decls.last().expect("c");
        let checked = check_file_with(&text, CheckOptions::under(limits));
        let limits = antt_terms::store::Limits::on(StackBudget::at_thread_entry(ROOM));
        let said = &c.goals[0].goal.as_ref().expect("a type").glued;
        let shallow = check(text(false));
        let text = format!("{DATA}c : P (suc 300000)\nc = ?\n");
        lets += &format!("let q{k} : {ty} = λ y. q{j} (q{j} y) in ", j = k - 1);
        names.join(" ")
        println!("{place}");
        })
    )
    )
    // where the text beside it takes a walk deeper than the stack has room for
    ];
    assert!(!crate::elab::error::Limit::of(met.resource).is_stated_in_a_file());
    assert!(words.contains("passes a fixed limit"), "{words}");
    assert_eq!(antt_text::words::the_commands_flag(met.resource), None);
    const ROOM: usize = 192 << 20;
    doubling(doublings, "ℕ → ℕ", once)
    for (place, text) in rows {
    for j in 0..=blanks {
    for j in 0..=calls {
    for j in 0..blanks {
    for j in 0..calls {
    for k in 1..=doublings {
    format!(
    format!(
    format!("abbrev c : (v : ℕ) → ({lets}P (q{k} v)) → ℕ\nc v (mk k) = zero\n")
    format!("abbrev c : (v a : ℕ) → ({lets}P (q{k} a)) → P a → ℕ\nc v a w (mk b) = zero\n")
    format!("c : ℕ → ℕ\nc v = {body}let e : P b{blanks} = mk v in zero\n")
    format!("c : ℕ → ℕ\nc v = {lets}let m : ℕ = _ in let e : P m = mk (q{k} v) in zero\n")
    let (k, blanks) = if deep { (8, 64) } else { (2, 4) };
    let (links, calls) = if deep { (64, 128) } else { (2, 2) };
    let k = if deep { 13 } else { 3 };
    let k = if deep { 14 } else { 3 };
    let k = if deep { 14 } else { 3 };
    let k = if deep { 14 } else { 3 };
    let lets = doubling(k, "Box A → Box A", "λ y. coe 0 1 (i. Box (L i)) y");
    let lets = eliminations(k);
    let lets = eliminations(k);
    let lets = eliminations(k);
    let limits = antt_terms::store::Limits::on(StackBudget::UNLIMITED);
    let met = crate::values::met(antt_values::Limit::ForAll, limits, (0, 0));
    let mut body = eliminations(k);
    let mut body = String::new();
    let mut lets = format!("let q0 : {ty} = {once} in ");
    let names: Vec<String> = (0..=links).map(|i| format!("a{i}")).collect();
    let once = "λ y. elim y [ zero ↦ zero | suc k ↦ zero ]";
    let rows: [(&str, Text); 6] = [
    let steps: String = (0..links)
    let words = antt_text::words::in_words(&met).to_string();
    lets
    std::thread::Builder::new()
    super::clauses_depth::on_a_stack_of(ROOM, || {
    }
    }
    }
    }
    }
    }
    })
  box : A → Box A
  mk : (k : ℕ) → P k
  mq : (w : Box A) → Q A w
  step : (k : ℕ) → C (suc k) k
  suc : ℕ → ℕ
  zero : ℕ
";
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! along such a chain of values or solutions, must use no stack or refuse at the stack limit.
//! elimination is one flat value: evaluation adds a frame to it without stack, and read-back folds the
//! frames into a term as deep as they are many. A walk that the elaborator makes over such a term, or
//! Terms deeper than the stack, made with no recursion as deep as they are. A stuck elimination of a stuck
/// [`doubling`] of an elimination, which is stuck on whatever the argument is stuck on.
/// `c`'s status and its errors, checked after [`DATA`] on a thread with [`STACK`] bytes of stack.
/// A declaration `c` in two sizes: one that any stack has room for, and a deep one.
/// A goal that holds a long numeral is told, as not shown, on a stack that has no room for a frame at each of its links.
/// Blanks `b0`, `b1`, … of which each is solved by a short chain of eliminations of the next.
/// Coercions along a line of data types, each stuck on its argument: these nest in the value.
/// evaluated before the function's body. (A top-level definition's call would wait unevaluated.)
/// first. They are written side by side, as arguments of `g`, so that the text nests little.
/// Local definitions `q0` to `q{doublings}` of type `ty`: `q0` is `once`, and each of the others applies
/// the one before it twice. So `q{doublings}` applies `once` 2^`doublings` times, an argument being
/// The smallest stack a budget can be made for.
/// Thousands of blanks, each solved by the successor of the next, and then a candidate that names the
/// What is made once for all tasks has a limit of its own. Its words name no option, and no checked file states it.
c A L v = {lets}let m : Box A = _ in let e : Q A (coe 0 1 (i. Box (L i)) m) = mq (q{k} v) in zero\n"
c g v = {body}let m : ℕ = _ in let e : P m = mk (suc b0) in let l : P b{calls} = mk v in zero\n",
const DATA: &str = "\
const STACK: usize = 2 * StackBudget::MARGIN;
data Box (A : Type 0) : Type 0 where
data C : ℕ → ℕ → Type 0 where
data P : ℕ → Type 0 where
data Q (A : Type 0) : Box A → Type 0 where
data ℕ : Type 0 where
fn a_candidate(deep: bool) -> String {
fn a_goal_with_a_long_numeral_is_read_in_a_loop() {
fn a_walk_handed_more_depth_than_there_is_stack_does_not_overflow_it() {
fn an_argument_type(deep: bool) -> String {
fn an_index(deep: bool) -> String {
fn check(text: String) -> (Status, Vec<(EK, String)>) {
fn coercions(deep: bool) -> String {
fn doubling(doublings: u32, ty: &str, once: &str) -> String {
fn eliminations(doublings: u32) -> String {
fn solutions_in_a_long_chain(deep: bool) -> String {
fn solutions_one_over_the_next(deep: bool) -> String {
fn the_limit_on_what_is_made_for_all_tasks_has_its_own_words() {
type Text = fn(deep: bool) -> String;
use antt_terms::StackBudget;
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{CheckOptions, Status, check_file_with};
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
