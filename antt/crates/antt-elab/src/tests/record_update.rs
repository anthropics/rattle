// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `record r { f = e }` refuses. What it admits: fixtures/surface/accept/records/RecordUpdate.antt.

use super::modules::run_as;

const LIB: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\n\
    pub record W : Type 0 where\n  pub a : N\n  pub b : N\n\n\
    pub record Shut : Type 0 where\n  pub a : N\n  b : N\n\n\
    pub record Box (A : Type 0) : Type 0 where\n  pub it : A\n  pub k : N\n";

/// A literal that keeps two fields of a value of its own type is shown as an update, which reads back. Not at another parameter, nor for one field.
#[test]
fn a_goal_shows_an_update() {
    let head = "from lib.Low use N, z, s\n\nrecord T : Type 0 where\n  a : N\n  b : N\n  c : N\n\nrecord In : Type 0 where\n  t : T\n\n\
                record B (A : Type 0) : Type 0 where\n  it : A\n  k : N\n  l : N\n\ndata P {A : Type 0} (x : A) : Type 0 where\n\n\
                data L {ℓ} (A : Type ℓ) : Type ℓ where\n\nabbrev M : Type 0\nM = N\n\n";
    let rows = [
        (
            "(i : In)",
            "T",
            "a = z; b = i.t.b; c = i.t.c",
            "(record i.t {a = 0})",
        ),
        (
            "(x : B N)",
            "B N",
            "it = z; k = x.k; l = x.l",
            "(record x {it = 0})",
        ),
        (
            "(x : B (L M × M))",
            "B (L N × N)",
            "it = x.it; k = z; l = x.l",
            "(record x {k = 0})",
        ),
        (
            "(x : B T)",
            "B N",
            "it = z; k = x.k; l = x.l",
            "record {it = 0; k = x.k; l = x.l}",
        ),
        (
            "(x y : T)",
            "T",
            "a = z; b = x.b; c = y.c",
            "record {a = 0; b = x.b; c = y.c}",
        ),
    ];
    for (binders, ty, fields, shown) in rows {
        let stated = format!("P {{A = {ty}}} (record {{ {fields} }})");
        let c = run_as(
            &[("lib.Low", LIB)],
            "lib.App",
            &format!("{head}f : {binders} → {stated}\nf = ?\n"),
        );
        let goal = &c.decls.last().expect("f").goals[0];
        let goal = &goal.goal.as_ref().expect("a goal").glued;
        assert!(goal.ends_with(&format!(" {shown}")), "{goal}");
        let pasted = format!("{head}f : ({binders} → {stated}) → {goal}\nf g = g\n");
        let c = run_as(&[("lib.Low", LIB)], "lib.App", &pasted);
        assert!(c.decls.iter().all(|d| d.errors.is_empty()), "{goal}");
    }
    // (of variables of the context: at the parameter that the line of `x` shows, and not at another)
    for (at, shown) in [("A", "(record x {k = 0})"), ("C", "m = x.m}")] {
        let text = format!(
            "{head}record K (A : Type 0) : Type 0 where\n  k : N\n  l : N\n  m : N\n\n\
             f : (A C : Type 0) (x : K A) → P {{A = K {at}}} (record {{ k = z; l = x.l; m = x.m }})\nf A C x = ?\n"
        );
        let c = run_as(&[("lib.Low", LIB)], "lib.App", &text);
        let goal = c.decls.last().expect("f").goals[0].goal_text();
        assert!(goal.ends_with(shown), "{goal}");
    }
}

#[test]
fn an_update_is_refused_where_its_literal_is() {
    let rows = [
        (
            "f : W → W\nf w = record w { c = z }",
            "`c` is not a field of record `W` — its fields are `a`, `b`",
        ),
        (
            "record In : Type 0 where\n  w : W\n  open w use b\n\nf : In → In\nf i = record i { a = z }",
            "`a` is not a field of record `In`. A record further in has one: write `w.a = …`",
        ),
        // a way to a field further in
        (
            "record In : Type 0 where\n  w : W\n  open w use *\n\nf : In → In\nf i = record i { a = z; w.a = z }",
            "field `w.a` is given twice",
        ),
        (
            "f : Box W → Box W\nf x = record x { it.a = z; it = x.it }",
            "`it.a` lies inside the field `it`, which this update gives whole",
        ),
        (
            "f : Box W → Box W\nf x = record x { it = x.it; it.a = z }",
            "`it.a` lies inside the field `it`, which this update gives whole",
        ),
        (
            "f : Box W → Box W\nf x = record x { it.c = z }",
            "record `W` has no field `c`",
        ),
        (
            "f : Box W → Box W\nf x = record x { k.a = z }",
            "`.a` projects from a record, but this has type `N`",
        ),
        (
            "f : Box Shut → Box Shut\nf x = record x { it.a = z }",
            "private",
        ),
        (
            "f : Box Shut → Box Shut\nf x = record x { it.b = z }",
            "private",
        ),
        (
            "record D : Type 1 where\n  A : Type 0\n  b : Box A\n\nf : D → D\nf d = record d { A = N; b.k = z }",
            "give the field `b` whole",
        ),
        (
            "record D : Type 1 where\n  A : Type 0\n  x : A\n\nrecord E : Type 1 where\n  d : D\n\nf : E → E\nf e = record e { d.A = N }",
