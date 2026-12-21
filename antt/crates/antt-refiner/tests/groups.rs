// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Groups through the core, with the kernel behind the door.

mod common;

use antt_tree::call::{Answer, Around, Tactic, Tactics, Task};
use antt_tree::finding::{BlankOrigin, KernelKind, Kind, Meta};
use antt_tree::made::{Made, Signature};
use antt_tree::rows::{How, Kernel};
use antt_tree::syntax::CallId;
use antt_tree::{Item, Place, Tree};
use common::T::{self, Blank, Hole, N, Type};
use common::{HERE, World, app, here, lam, pi};

struct NoTactics;

impl Tactics for NoTactics {
    fn tactic(&self, _: Item) -> Option<&Tactic> {
        None
    }
    fn run(&self, _: &Tree, _: CallId, _: &Task, _: &mut dyn Around) -> Answer {
        unreachable!("no call is written")
    }
}

fn check(w: &World, name: &'static str, ty: &T, clauses: &[(&[T], T)]) -> (Made, Vec<String>) {
    w.run(&w.function(name, ty, clauses), &NoTactics)
}

fn define(w: &mut World, name: &'static str, ty: &T, clauses: &[(&[T], T)]) {
    let (made, items) = check(w, name, ty, clauses);
    assert!(made.unsolved.is_empty() && items.iter().any(|it| it == name));
    w.keep(&[name], made);
}

/// The kind and place of the refusal. Nothing stands in the kernel for what is refused.
fn refused((made, items): (Made, Vec<String>)) -> (Kind, Place) {
    assert_eq!(items, [""; 0]);
    let no = made.stop.expect("a refusal");
    (no.kind(), no.at)
}

/// (A : Type) → A → A
fn endo() -> T {
    pi([("A", Type), ("", N("A"))], N("A"))
}

fn with_id() -> World {
    let mut w = World::new();
    let ty = pi([("{A}", Type), ("", N("A"))], N("A"));
    define(&mut w, "id", &ty, &[(&[], lam("x", N("x")))]);
    w
}

fn nat(n: usize) -> T {
    (0..n).fold(N("zero"), |t, _| app("suc", [t]))
}

fn on_nat() -> T {
    pi([("", N("Nat"))], N("Nat"))
}

fn family() -> T {
    pi([("", N("Nat"))], Type)
}

fn with_double(opaque: bool) -> World {
    let mut w = World::new();
    let nat_type = w.data("Nat", &[("zero", N("Nat")), ("suc", on_nat())]);
    let (made, items) = w.run(&nat_type, &NoTactics);
    assert_eq!(items, ["Nat"]);
    w.keep(&["Nat", "zero", "suc"], made);
    let step = app("suc", [app("suc", [app("double", [N("n")])])]);
    let clauses: [(&[T], T); 2] = [(&[nat(0)], nat(0)), (&[app("suc", [N("n")])], step)];
    w.opaque = opaque;
    define(&mut w, "double", &on_nat(), &clauses);
    w.opaque = false;
    w
}

/// (P : Nat → Type) → P a → P b, by the identity
fn transports(w: &World, a: T, b: T) -> (Made, Vec<String>) {
    let ty = pi([("P", family()), ("", app("P", [a]))], app("P", [b]));
    check(w, "same", &ty, &[(&[], lam("P p", here(N("p"))))])
}

#[test]
fn the_identity_is_admitted_and_its_row_says_how_the_implicit_place_is_found() {
    let ty = pi([("{A}", Type), ("", N("A"))], N("A"));
    let (made, items) = check(&World::new(), "id", &ty, &[(&[], lam("x", N("x")))]);
    assert_eq!((made.stop, made.signature), (None, Signature::Admitted));
    assert_eq!(items, ["id"]);
    let row = &made.rows[0];
    assert!(matches!(row.kernel, Kernel::Def(_)));
    assert_eq!(row.telescope[0].as_ref().map(|it| &*it.name), Some("A"));
    assert_eq!(row.determined[0], Some(How::ByArguments(1)));
}

#[test]
fn an_implicit_argument_is_solved_where_it_is_forced() {
    let body = lam("B y", app("id", [app("id", [N("y")])]));
    let (made, items) = check(&with_id(), "twice", &endo(), &[(&[], body)]);
    assert_eq!((made.stop, made.unsolved), (None, vec![]));
    assert_eq!(items, ["twice"]);
}

/// `sign` takes all but zero to one; `pick P n` takes a `P (sign n)` and a `P n`, in the order given.
fn with_pick(sign_first: bool) -> World {
    let mut w = with_double(false);
    let clauses: [(&[T], T); 2] = [(&[nat(0)], nat(0)), (&[app("suc", [N("n")])], nat(1))];
    define(&mut w, "sign", &on_nat(), &clauses);
    let mut wanted = [app("sign", [N("n")]), N("n")].map(|it| app("P", [it]));
    wanted.rotate_left(usize::from(!sign_first));
    let [a, b] = wanted;
    let ty = pi(
        [("P", family()), ("n", N("Nat")), ("", a), ("", b)],
        N("Nat"),
    );
    define(&mut w, "pick", &ty, &[(&[], lam("P n a b", N("n")))]);
