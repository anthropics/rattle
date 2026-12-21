



























        "cast",
        "f",
        "f",
        "f",
        &[(&[], body)],
        &[(&[], lam("A B x", here(N("x"))))],
        &[(&[], lam("A x", here(Blank)))],
        &[(&[], lam("A x", here(Hole)))],
        &endo(),
        &endo(),
        &pi([("P", family()), a, b], N("Nat")),
        &ty,
        &World::new(),
        &World::new(),
        &World::new(),
        [("P", family()), ("n", N("Nat")), ("", a), ("", b)],
        assert_eq!((made.stop, made.unsolved), (None, vec![]));
        assert_eq!(items, ["f"]);
        let (made, items) = picks(&with_pick(sign_first), given, N("b"));
        N("Nat"),
        None
        panic!("one blank: {:?}", made.unsolved)
        unreachable!("no call is written")
        w,
    (0..n).fold(N("zero"), |t, _| app("suc", [t]))
    (no.kind(), no.at)
    )
    );
    );
    );
    );
    // (the host's own walks over the text get the room that the core is denied)
    assert!(!made.unsolved.is_empty());
    assert!(made.unsolved.is_empty() && items.iter().any(|it| it == name));
    assert!(matches!(row.kernel, Kernel::Def(_)));
    assert_eq!((&made.stop, items), (&None, vec![]));
    assert_eq!((made.stop, items), (None, vec!["same".into()]));
    assert_eq!((made.stop, items), (None, vec![]));
    assert_eq!((made.stop, items), (None, vec![]));
    assert_eq!((made.stop, made.signature), (None, Signature::Admitted));
    assert_eq!((made.stop, made.unsolved), (None, vec![]));
    assert_eq!((told.at, &told.origin), (HERE, &BlankOrigin::Written));
    assert_eq!(items, [""; 0]);
    assert_eq!(items, ["id"]);
    assert_eq!(items, ["Nat"]);
    assert_eq!(items, ["twice"]);
    assert_eq!(made.rows[0].kernel, Kernel::Unadmitted);
    assert_eq!(refused(said), (Kind::TypeMismatch, HERE));
    assert_eq!(refused(said), (Kind::TypeMismatch, HERE));
    assert_eq!(refused(said), (Kind::TypeMismatch, HERE));
    assert_eq!(refused(said).0, at_a_limit);
    assert_eq!(refused(said).0, Kind::ExpectedFunctionType);
    assert_eq!(refused(said).0, Kind::MissingCases);
    assert_eq!(refused(said).0, Kind::NotStrictlyPositive);
    assert_eq!(refused(said).0, Kind::NotStructural);
    assert_eq!(refused(said).0, Kind::TypeMismatch);
    assert_eq!(row.determined[0], Some(How::ByArguments(1)));
    assert_eq!(row.telescope[0].as_ref().map(|it| &*it.name), Some("A"));
    assert_eq!(said, at_a_limit);
    assert_eq!(Vec::from_iter(made.holes.iter().map(|it| it.place)), [HERE]);
    check(
    check(w, "same", &ty, &[(&[], lam("P p", here(N("p"))))])
    define(&mut w, "double", &on_nat(), &clauses);
    define(&mut w, "id", &ty, &[(&[], lam("x", N("x")))]);
    define(&mut w, "pick", &ty, &[(&[], lam("P n a b", N("n")))]);
    define(&mut w, "sign", &on_nat(), &clauses);
    fn run(&self, _: &Tree, _: CallId, _: &Task, _: &mut dyn Around) -> Answer {
    fn tactic(&self, _: Item) -> Option<&Tactic> {
    for (sign_first, given) in [(true, [1, 3]), (false, [3, 1])] {
    let (made, items) = check(
    let (made, items) = check(
    let (made, items) = check(&with_id(), "twice", &endo(), &[(&[], body)]);
    let (made, items) = check(&World::new(), "id", &ty, &[(&[], lam("x", N("x")))]);
    let (made, items) = check(w, name, ty, clauses);
    let (made, items) = picks(&with_pick(true), [1, 3], Blank);
    let (made, items) = transports(&w, app("double", [nat(2)]), nat(4));
    let (made, items) = w.run(&nat_type, &NoTactics);
    let [a, b] = [a, b].map(|n| ("", app("P", [nat(n)])));
    let [a, b] = wanted;
    let [Meta::Blank(open)] = Vec::from_iter(made.unsolved.iter().map(|it| it.open))[..] else {
    let applied = lam("A x", here(app("x", [N("x")])));
    let at_a_limit = Kind::KernelRejected(KernelKind::ResourceLimit);
    let body = lam("B y", app("id", [app("id", [N("y")])]));
    let body = lam("P a b", app("pick", [N("P"), Blank, here(N("a")), last]));
    let body = |deep| lam("B y", (0..deep).fold(N("y"), |t, _| app("id", [t])));
    let clauses: [(&[T], T); 2] = [(&[nat(0)], nat(0)), (&[app("suc", [N("n")])], nat(1))];
    let clauses: [(&[T], T); 2] = [(&[nat(0)], nat(0)), (&[app("suc", [N("n")])], step)];
    let deep = move || refused(check(&with_id(), "f", &endo(), &[(&[], body(20_000))])).0;
    let field = pi([("", N("D"))], N("D"));
    let mut w = with_double(false);
    let mut w = with_id();
    let mut w = World::new();
    let mut w = World::new();
    let mut wanted = [app("sign", [N("n")]), N("n")].map(|it| app("P", [it]));
    let nat_type = w.data("Nat", &[("zero", N("Nat")), ("suc", on_nat())]);
    let no = made.stop.expect("a refusal");
    let row = &made.rows[0];
    let said = check(
    let said = check(&w, "f", &endo(), &[(&[], body(1))]);
    let said = check(&w, "f", &on_nat(), &[(&[N("n")], app("f", [N("n")]))]);
    let said = check(&w, "f", &on_nat(), &[(&[nat(0)], nat(0))]);
    let said = check(&World::new(), "f", &endo(), &[(&[], applied)]);
    let said = picks(&with_pick(true), [1, 0], N("b"));
    let said = thread.expect("a thread").join().expect("no panic");
    let said = transports(&w, app("double", [nat(2)]), nat(5));
    let said = transports(&with_double(true), app("double", [nat(2)]), nat(4));
    let said = w.run(&tree, &NoTactics);
    let step = app("suc", [app("suc", [app("double", [N("n")])])]);
    let thread = std::thread::Builder::new().stack_size(1 << 28).spawn(deep);
    let told = &made.told.blanks[open.0 as usize];
    let tree = w.data("D", &[("c", pi([("", field)], N("D")))]);
    let ty = pi(
    let ty = pi([("A", Type), ("B", Type), ("", N("A"))], N("B"));
    let ty = pi([("P", family()), ("", app("P", [a]))], app("P", [b]));
    let ty = pi([("{A}", Type), ("", N("A"))], N("A"));
    let ty = pi([("{A}", Type), ("", N("A"))], N("A"));
    let w = with_double(false);
    let w = with_double(false);
    let w = with_double(false);
    let w = World::new();
    pi([("", N("Nat"))], N("Nat"))
    pi([("", N("Nat"))], Type)
    pi([("A", Type), ("", N("A"))], N("A"))
    w
    w
    w
    w.keep(&["Nat", "zero", "suc"], made);
    w.keep(&[name], made);
    w.mode.steps = 5;
    w.opaque = false;
    w.opaque = opaque;
    w.run(&w.function(name, ty, clauses), &NoTactics)
    wanted.rotate_left(usize::from(!sign_first));
    }
    }
    }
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
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Groups through the core, with the kernel behind the door.
/// (A : Type) → A → A
/// (P : Nat → Type) → P a → P b → Nat, by pick P _
/// (P : Nat → Type) → P a → P b, by the identity
/// `sign` takes all but zero to one; `pick P n` takes a `P (sign n)` and a `P n`, in the order given.
/// The kind and place of the refusal. Nothing stands in the kernel for what is refused.
fn a_blank_that_nothing_forces_stays_open() {
fn a_comparison_waits_for_the_text_that_forces_its_blank() {
fn a_data_type_may_not_stand_left_of_an_arrow_in_its_own_fields() {
fn a_hole_is_told_and_no_body_reaches_the_kernel() {
fn a_limit_of_steps_or_of_the_stack_is_no_refusal_of_the_text() {
fn a_match_covers_its_cases_and_recursion_descends() {
fn a_mismatch_is_refused_with_its_kind_and_place() {
fn an_abstract_definition_does_not_compute_outside() {
fn an_implicit_argument_is_solved_where_it_is_forced() {
fn check(w: &World, name: &'static str, ty: &T, clauses: &[(&[T], T)]) -> (Made, Vec<String>) {
fn clauses_compute_as_written() {
fn define(w: &mut World, name: &'static str, ty: &T, clauses: &[(&[T], T)]) {
fn endo() -> T {
fn family() -> T {
fn nat(n: usize) -> T {
fn on_nat() -> T {
fn picks(w: &World, [a, b]: [usize; 2], last: T) -> (Made, Vec<String>) {
fn refused((made, items): (Made, Vec<String>)) -> (Kind, Place) {
fn the_identity_is_admitted_and_its_row_says_how_the_implicit_place_is_found() {
fn transports(w: &World, a: T, b: T) -> (Made, Vec<String>) {
fn with_double(opaque: bool) -> World {
fn with_id() -> World {
fn with_pick(sign_first: bool) -> World {
impl Tactics for NoTactics {
mod common;
struct NoTactics;
use antt_tree::call::{Answer, Around, Tactic, Tactics, Task};
use antt_tree::finding::{BlankOrigin, KernelKind, Kind, Meta};
use antt_tree::made::{Made, Signature};
use antt_tree::rows::{How, Kernel};
use antt_tree::syntax::CallId;
use antt_tree::{Item, Place, Tree};
use common::T::{self, Blank, Hole, N, Type};
use common::{HERE, World, app, here, lam, pi};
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
}
}
}
}
}
}
}
}
}
