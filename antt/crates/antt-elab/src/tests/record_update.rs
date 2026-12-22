








                data L {ℓ} (A : Type ℓ) : Type ℓ where\n\nabbrev M : Type 0\nM = N\n\n";
                record B (A : Type 0) : Type 0 where\n  it : A\n  k : N\n  l : N\n\ndata P {A : Type 0} (x : A) : Type 0 where\n\n\
             f : (A C : Type 0) (x : K A) → P {{A = K {at}}} (record {{ k = z; l = x.l; m = x.m }})\nf A C x = ?\n"
            "(i : In)",
            "(record i.t {a = 0})",
            "(record x {it = 0})",
            "(record x {k = 0})",
            "(x : B (L M × M))",
            "(x : B N)",
            "(x : B T)",
            "(x y : T)",
            "`.a` projects from a record, but this has type `N`",
            "`a` is not a field of record `In`. A record further in has one: write `w.a = …`",
            "`c` is not a field of record `W` — its fields are `a`, `b`",
            "`it.a` lies inside the field `it`, which this update gives whole",
            "`it.a` lies inside the field `it`, which this update gives whole",
            "a = z; b = i.t.b; c = i.t.c",
            "a = z; b = x.b; c = y.c",
            "are parted by `;`",
            "B (L N × N)",
            "B N",
            "B N",
            "expected `{`",
            "expected a field name",
            "expected type `Box W`",
            "expected type `N`, but this has type `W`",
            "expected type `N`, but this has type `W`",
            "f : (N → W) → W\nf g = record g z { a = z }",
            "f : Box N → Box W\nf x = record x { it = record { a = z; b = z } }",
            "f : Box Shut → Box Shut\nf x = record x { it.a = z }",
            "f : Box Shut → Box Shut\nf x = record x { it.b = z }",
            "f : Box W → Box W\nf x = record x { it = x.it; it.a = z }",
            "f : Box W → Box W\nf x = record x { it.a = z; it = x.it }",
            "f : Box W → Box W\nf x = record x { it.c = z }",
            "f : Box W → Box W\nf x = record x { k.a = z }",
            "f : Box W\nf = record { it.a = z; it.b = z; k = z }",
            "f : N → N\nf n = let m = record n { a = z } in n",
            "f : N → N\nf n = record n { a = z }",
            "f : N\nf = (record (record { a = z; b = z }) { a = z }).a",
            "f : W → N\nf (record w { a = x }) = x",
            "f : W → N\nf w = record w { a = z }",
            "f : W → W\nf w = record w { a = w }",
            "f : W → W\nf w = record w { a = z, b = z }",
            "f : W → W\nf w = record w { a = z; a = z }",
            "f : W → W\nf w = record w { c = z }",
            "field `a` is given twice",
            "field `w.a` is given twice",
            "give the field `b` whole",
            "give the field `d.x` too: its type names `d.A`",
            "it = x.it; k = z; l = x.l",
            "it = z; k = x.k; l = x.l",
            "it = z; k = x.k; l = x.l",
            "its fields are `w`, `a`, `b`",
            "lib.App",
            "needs a type here",
            "private",
            "private",
            "record `W` has no field `c`",
            "record D : Type 1 where\n  A : Type 0\n  b : Box A\n\nf : D → D\nf d = record d { A = N; b.k = z }",
            "record D : Type 1 where\n  A : Type 0\n  x : A\n\nrecord E : Type 1 where\n  d : D\n\nf : E → E\nf e = record e { d.A = N }",
            "record In : Type 0 where\n  w : W\n  open w use *\n\nf : In → In\nf i = record i { a = z; w.a = z }",
            "record In : Type 0 where\n  w : W\n  open w use *\n\nf : In → In\nf i = record i { c = z }",
            "record In : Type 0 where\n  w : W\n  open w use b\n\nf : In → In\nf i = record i { a = z }",
            "record {a = 0; b = x.b; c = y.c}",
            "record {it = 0; k = x.k; l = x.l}",
            "T",
            "T",
            "this is not a pattern",
            "which is not a record type",
            "which is not a record type",
            "{head}record K (A : Type 0) : Type 0 where\n  k : N\n  l : N\n  m : N\n\n\
            &[("lib.Low", LIB)],
            &format!("{head}f : {binders} → {stated}\nf = ?\n"),
            .chain((c.decls.iter().flat_map(|d| &d.errors)).map(|e| e.message.to_string()))
            .collect();
            off.push(format!("{text}\nwanted: {wanted:?}\nsaid: {said:#?}"));
         f : (w : T) → Prim.Id T {nest} (record {{ a = z; b = z; c = w.c; d = w.d }})\nf w = Prim.refl\n"
         f : (x : Box W) → Prim.Id (Box W) {nest} (record {{ it = record {{ a = z; b = z }}; k = x.k }})\nf x = Prim.refl\n"
        "from c.Lib use N, z, Box\n\nrecord T : Type 0 where\n  a : N\n  b : N\n  c : N\n  d : N\n\n\
        "from c.Lib use N, z, W, Box\n\n\
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("f : N → W\nf n = record (f n) { a = z }", "smaller"),
        ("f : Shut → Shut\nf w = record w { a = z }", "private"),
        ("f : W → N\nf = λ record w { a = x }. x", "expected `{`"),
        ("f : W → W\nf w = record w { a : N }", "expected `=`"),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        );
        );
        // a value that states no type
        // a way to a field further in
        // it is no type, no pattern, and takes one name or one bracket group
        // the type does not change
        abbrev d : D\nd = record { n = z; v = record { a = z; b = z } }\n\n\
        assert!(c.decls.iter().all(|d| d.errors.is_empty()), "{goal}");
        assert!(goal.ends_with(&format!(" {shown}")), "{goal}");
        assert!(goal.ends_with(shown), "{goal}");
        crate::elab::error::ElabErrorKind::TypeMismatch
        f : N\nf = g (record d { n = _; v.a = z }) Prim.refl Prim.refl\n";
        f.errors[0].kind,
        format!("(record {r} {{ it.{} = z }})", ["a", "b"][k % 2])
        format!("(record {r} {{ {} = z }})", ["a", "b"][k % 2])
        g : (d : D) → Prim.Id N d.n (s z) → Prim.Id N (H d.n d.v) z → N\ng _ _ _ = z\n\n\
        if !said.first().is_some_and(|first| first.contains(wanted)) {
        let c = run_as(
        let c = run_as(&[("c.Lib", LIB)], "c.App", &entry);
        let c = run_as(&[("lib.Low", LIB)], "lib.App", &pasted);
        let c = run_as(&[("lib.Low", LIB)], "lib.App", &text);
        let entry = format!("from c.Lib use N, z, s, W, Shut, Box\n\n{text}\n");
        let goal = &c.decls.last().expect("f").goals[0];
        let goal = &goal.goal.as_ref().expect("a goal").glued;
        let goal = c.decls.last().expect("f").goals[0].goal_text();
        let pasted = format!("{head}f : ({binders} → {stated}) → {goal}\nf g = g\n");
        let said: Vec<String> = (c.stopped.iter().map(|e| e.words().into_owned()))
        let stated = format!("P {{A = {ty}}} (record {{ {fields} }})");
        let text = format!(
        record D : Type 0 where\n  n : N\n  v : F n\n\nabbrev H : (n : N) → F n → N\nH z v = v.a\nH (s _) v = v.k\n\n\
        }
    );
    );
    );
    // (of variables of the context: at the parameter that the line of `x` shows, and not at another)
    ];
    ];
    assert!(c.stopped.is_none() && c.decls.iter().all(|d| d.errors.is_empty()));
    assert!(c.stopped.is_none() && c.decls.iter().all(|d| d.errors.is_empty()));
    assert!(c.stopped.is_none() && c.decls.iter().all(|d| d.errors.is_empty()));
    assert!(off.is_empty(), "{}", off.join("\n\n"));
    assert_eq!(
    for (at, shown) in [("A", "(record x {k = 0})"), ("C", "m = x.m}")] {
    for (binders, ty, fields, shown) in rows {
    for (text, wanted) in rows {
    let c = run_as(&[("c.Lib", LIB)], "c.App", &text);
    let c = run_as(&[("c.Lib", LIB)], "c.App", &text);
    let c = run_as(&[("c.Lib", LIB)], "c.App", text);
    let c = run_as(&[("c.Lib", LIB)], "c.App", text);
    let f = c.decls.last().expect("f");
    let head = "from lib.Low use N, z, s\n\nrecord T : Type 0 where\n  a : N\n  b : N\n  c : N\n\nrecord In : Type 0 where\n  t : T\n\n\
    let mut off = Vec::new();
    let nest = (0..40).fold("w".to_string(), |r, k| {
    let nest = (0..40).fold("x".to_string(), |r, k| {
    let rows = [
    let rows = [
    let text = "from c.Lib use N, z, s, W, Box\n\nabbrev F : N → Type 0\nF z = W\nF (s _) = Box N\n\n\
    let text = "from c.Lib use N, z, W, Box\n\nf : Box W → Box W\nf x = record x { it = record x.it { a = z } }\n";
    let text = format!(
    let text = format!(
    pub record Box (A : Type 0) : Type 0 where\n  pub it : A\n  pub k : N\n";
    pub record Shut : Type 0 where\n  pub a : N\n  b : N\n\n\
    pub record W : Type 0 where\n  pub a : N\n  pub b : N\n\n\
    }
    }
    }
    });
    });
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What `record r { f = e }` refuses. What it admits: fixtures/surface/accept/records/RecordUpdate.antt.
/// A literal that keeps two fields of a value of its own type is shown as an update, which reads back. Not at another parameter, nor for one field.
/// The old value is bound once under a dotted label too, where the update by hand writes it twice.
/// The old value is bound once: forty updates, one inside the other, are forty records.
/// The updated field waits for its type as a kept field does: nothing reads it at a type that it turns out not to have.
const LIB: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\n\
fn a_goal_shows_an_update() {
fn a_nest_of_dotted_updates_computes_each_value_once() {
fn a_nest_of_updates_computes_each_value_once() {
fn an_update_is_refused_where_its_literal_is() {
fn an_updated_field_waits_for_its_type() {
fn the_value_may_be_a_dotted_name() {
use super::modules::run_as;
}
}
}
}
}
}
