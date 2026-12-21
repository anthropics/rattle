









































































            "{:?}",
            "{:?}",
            ..CheckOptions::on(stack)
            ..CheckOptions::on(stack)
            ..CheckOptions::on(stack)
            ..CheckOptions::on(stack)
            allow_holes: true,
            allow_holes: true,
            allow_holes: true,
            allow_holes: true,
            c.stopped.is_none(),
            c.stopped.is_none(),
            c.stopped.map(|e| e.message.to_string())
            c.stopped.map(|e| e.message.to_string())
        "lib.App.Of (Type ℓ) T (Type (ℓ + 1))"
        "Q (between f u k)"
        "Q (h (arr T T) pf)"
        "{:?}",
        "{outside}"
        "{}",
        );
        );
        assert!(
        assert!(
        assert!(d.errors.is_empty(), "{n}: {}", d.errors[0].message);
        c
        c
        check_with(src, "lib.App", modules, options)
        check_with(src, "lib.App", modules, options)
        d.auxiliary.iter().any(|a| a.name.ends_with("h.@abbrev")),
        d.auxiliary.iter().map(|a| &a.name).collect::<Vec<_>>()
        d.errors.first().expect("refused").message.to_string()
        let blocks = [("Lib.Blocks".to_string(), blocks.to_string())];
        let c = check_with(app, "Lib.App", modules, options);
        let c = check_with(SRC, "lib.App", modules, options);
        let d = c.decls.iter().find(|d| d.name == n).expect(n);
        let d = c.decls.iter().find(|d| d.name == n).expect(n);
        let modules = &mut MemoryModules(blocks.into_iter().collect());
        let modules = &mut MemoryModules(Default::default());
        let modules = &mut MemoryModules(Default::default());
        let modules = &mut MemoryModules(Default::default());
        let options = CheckOptions {
        let options = CheckOptions {
        let options = CheckOptions {
        let options = CheckOptions {
        let shown = d.goals[0].goal.as_ref().expect("a type");
        outside.contains("`Q (arr T T)`") && !outside.contains('@'),
        shown.normal.clone().unwrap_or_else(|| shown.glued.clone())
        told("refused-in-the-block")
        told("refused-in-the-block").contains("`Q h`"),
        typed(&c, "at-other-levels", "x"),
        typed(&c, "by-the-lemma-at-a-term", "x"),
        typed(&c, "read-between-and-named", "x"),
        };
        };
        };
        };
      helper : Q h
      helper = lem
    );
    );
    );
    );
    );
    );
    // (`u` settles `M`, but `f` is read before it, and its type mentions `M`: a print would write `{M = M}`, which no text can)
    // (`v1` wants `u1`, an explicit argument, which a later binder hides: that choice does not stand, and the next does)
    // (a variable that can be named, with all that its type wants, goes before one that wants what cannot be: `b`, as before, though `a` was passed)
    // (the body is a parameter, the argument for it a λ, and an argument of the `abbrev`'s own is left over: it is put in)
    // (the body is a record value, and a field of it is applied)
    // (the twin at `ℓ + 1` is `Type (ℓ + 1)`; `at-a-level A T` would be read at `ℓ`, as `Type ℓ`)
    abbrev pub between : Ty
    abbrev pub carried : Ty
    abbrev pub one : Ty
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(
    assert!(d.errors.is_empty(), "{name}: {}", d.errors[0].message);
    assert!(d.errors.is_empty(), "{name}: {}", d.errors[0].message);
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(goal(&c, "in-an-inner-block"), "Q h");
    assert_eq!(goal(&c, "in-the-block"), "Q h");
    assert_eq!(goal(&c, "with-its-own-argument"), "Q (over unit)");
    assert_eq!(goal(&c, "written-outside"), "Q (h T pf)");
    assert_eq!(normal("in-the-block"), "Q (by-cases U)");
    assert_eq!(normal("outside"), "Q (by-cases T pf U)");
    assert_eq!(typed(&c, "a-field-applied", "x"), "Q (arr T U)");
    assert_eq!(typed(&c, "an-explicit-one", "x"), "Q (arr k k)");
    assert_eq!(typed(&c, "at-a-lambda", "x"), "Q (arr T T)");
    assert_eq!(typed(&c, "at-a-lambda-over-a-dimension", "x"), "Q unit");
    assert_eq!(typed(&c, "at-a-typed-lambda", "x"), "Q (arr T T)");
    assert_eq!(typed(&c, "by-the-lemma", "x"), "Q (h T pf)");
    assert_eq!(typed(&c, "in-scope", "x"), "Q (carried u v k)");
    assert_eq!(typed(&c, "no-choice-moves", "x"), "Q (one b k)");
    assert_eq!(typed(&c, "not-in-scope", "x"), "Q (carried u v k)");
    assert_eq!(typed(&c, "nothing-to-name", "x"), "Q (arr T T)");
    assert_eq!(typed(&c, "read-between", "x"), "Q (arr k k)");
    assert_eq!(typed(&c, "the-second-pair", "x"), "Q (carried u2 v2 k)");
    assert_eq!(typed(&c, "there", "x"), "Q (arr (h T pf) unit)");
    assert_eq!(typed(&c, "through-a-helper", "x"), "Q h");
    between = arr k k
    carried = arr k k
    d.goals[0].goal.as_ref().expect("a type").glued.clone()
    e.expect(entry).ty.as_ref().expect("a type").glued.clone()
    in-an-inner-block : Q h
    in-an-inner-block = ?
    lem = mkQ (arr k k)
    lem-between = mkQ (arr k k)
    lem-one = mkQ (arr k k)
    let app = "\
    let blocks = "\
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = checked();
    let c = checked();
    let c = checked();
    let c = checked();
    let c = checked();
    let c = checked();
    let d = c.decls.iter().find(|d| d.name == "h").expect("h");
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let e = (d.goals[0].context.iter()).find(|e| e.name == entry);
    let normal = |n: &str| {
    let outside = told("refused-outside");
    let src = "\
    let src = "\
    let told = |n: &str| {
    of : (X : Type (ℓ + 1)) → Of X
    one = arr k k
    pub lem : Q carried
    pub lem-between : Q between
    pub lem-one : Q one
    where
    })
    });
    });
    });
    };
    };
  abbrev hid : Ty
  abbrev pub at-a-level : Type (ℓ + 1)
  abbrev pub by-cases : Ty → Ty
  abbrev pub fi : 𝕀 → Ty
  abbrev pub fid : Ty → Ty
  abbrev pub h : Ty
  abbrev pub h : Ty
  abbrev pub h : Ty
  abbrev pub ops : Ops
  abbrev pub over : Ty → Ty
  arr : Ty → Ty → Ty
  arr : Ty → Ty → Ty
  arr : Ty → Ty → Ty
  arr : Ty → Ty → Ty
  at-a-level = Type ℓ
  at-other-levels : Ty
  at-other-levels = let x = lib.App.leveled (Type ℓ) T in ?
  by-cases (arr A B) = arr h A
  by-cases unit = h
  fi = f
  fid = f
  h = arr T T
  h = arr T T
  h = arr T T
  hid = arr h unit
  in-the-block : (U : Ty) → Q (by-cases U)
  in-the-block : Q h
  in-the-block = ?
  in-the-block U = ?
  lem = mkQ (arr (arr T T) unit)
  lem = mkQ (arr T T)
  lemf T = mkQ (f T)
  lemi i = mkQ (f i)
  lemo U = mkQ (arr T U)
  leveled = of (Type ℓ)
  mkH : (T : Ty) (p : P T) → H T p
  mkP : (T : Ty) → P T
  mkP : (T : Ty) → P T
  mkP : (T : Ty) → P T
  mkP : (T : Ty) → P T
  mkQ : (T : Ty) → Q T
  mkQ : (T : Ty) → Q T
  mkQ : (T : Ty) → Q T
  mkQ : (T : Ty) → Q T
  mod _ (k : Ty) where
  mod _ (k : Ty) where
  mod _ (k : Ty) where
  mod _ (U : Ty) where
  op : Ty → Ty
  ops = record { op = λ U. arr T U }
  over U = arr T U
  pub data Of : Type (ℓ + 1) → Type (ℓ + 2) where
  pub lem : Q h
  pub lem : Q hid
  pub lemf : (T : Ty) → Q (fid T)
  pub lemi : (i : 𝕀) → Q (fi i)
  pub lemo : (U : Ty) → Q (ops.op U)
  pub leveled : Of at-a-level
  refused-in-the-block : Q h
  refused-in-the-block = mkQ T
  through-a-helper : Ty
  through-a-helper = let x = helper in ?
  unit : Ty
  unit : Ty
  unit : Ty
  unit : Ty
  with-its-own-argument : Q (over unit)
  with-its-own-argument = ?
";
";
";
";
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
//! be written, and else its body.
//! items, and a mention of it from inside the block is elaborated to the one that no text can write. A goal gives the `abbrev`'s own name where a text with it can
//! What a print shows of a twin (spec §4.12). An `abbrev` of a `mod _` block that does not use all the block's parameters is admitted in two
/// A refusal's sides are folded like a goal. They have no context at hand, so outside the block they show the body.
/// A stuck call is still shown as a call, though the function's own eliminator cites a sibling by its twin.
/// A twin at other levels than the blocks' own is not written at the blocks' variables, which have their types at the blocks' levels alone.
/// An implicit parameter of the block is often "(not in scope)" in a goal: no text there can name it. The type of a later explicit argument settles it, so it is
/// context has a variable of the right type for each that the twin lacks.
/// for an implicit one that the print would write, the body is.
/// In its block, at the block's own variables: the bare name. So too in a block inside it, and with arguments of the `abbrev`'s own after them.
/// not written either, and the `abbrev` keeps its name. What has to be written has to be named: where no text can name a variable for an explicit parameter, or
/// Outside the block. What the author wrote there is no twin. What comes from a lemma's type is one, and is written at all the block's parameters where the
/// sibling's name is written.
/// The one goal of `name`, as antt prints it.
/// The type that the one goal of `name` shows for `entry`.
/// There are twins in this text at all: else the tests below would hold of anything.
/// What is copied in the place of a part is asked about too. Another module's private `abbrev` is printed as its body, and that body cites a sibling's twin: the
/// Where no variable of the context has the type, no text with the name can be written, and a blank would be decided by nothing: the body is.
a-field-applied : (T U : Ty) → Ty
a-field-applied T U = let x = lemo T (mkP T) U in ?
abbrev F : Ty → Type 0
an-explicit-one : {M : Ty} (u : P M) (v : H M u) (k : Ty) → Ty
an-explicit-one _ v k = let x = lem _ v k in ?
at-a-lambda : (T : Ty) → Ty
at-a-lambda T = let x = lemf (λ y. arr y y) (mkP unit) T in ?
at-a-lambda-over-a-dimension : (i : 𝕀) → Ty
at-a-lambda-over-a-dimension i = let x = lemi (λ j. unit) (mkP unit) i in ?
at-a-typed-lambda : (T : Ty) → Ty
at-a-typed-lambda T = let x = lemf (λ (y : Ty). arr y y) (mkP unit) T in ?
by-the-lemma : (T : Ty) (pf : P T) → Ty
by-the-lemma T pf = let x = lem T pf in ?
by-the-lemma-at-a-term : (T : Ty) (pf : P (arr T T)) → Ty
by-the-lemma-at-a-term T pf = let x = lem (arr T T) pf in ?
const SRC: &str = "\
F (arr a b) = Ty
F unit = Ty
fn a_stuck_call_is_still_shown_as_a_call() {
fn an_implicit_parameter_that_no_text_can_name() {
fn checked() -> Checked {
fn else_the_body() {
fn goal(c: &Checked, name: &str) -> String {
fn in_a_refusal() {
fn in_its_block_the_bare_name() {
fn in_what_an_unfolding_answers() {
fn not_at_other_levels() {
fn outside_at_the_whole_telescope() {
fn the_text_has_twins() {
fn typed(c: &Checked, name: &str, entry: &str) -> String {
from Lib.Blocks use Ty, P, Q, h, lem, arr, unit
in-scope : {M : Ty} (u : P M) (v : H M u) (k : Ty) → Ty
in-scope {M} u v k = let x = lem u v k in ?
mod _ (f : Ty → Ty) (pf : P unit) where
mod _ (f : 𝕀 → Ty) (pf : P unit) where
mod _ (T : Ty) (pf : P T) where
mod _ (T : Ty) (pf : P T) where
mod _ (T : Ty) (pf : P T) where
mod _ (T : Ty) (pf : P T) where
mod _ {M : Ty} (f : F M) (u : P M) where
mod _ {M : Ty} (u : P M) (v : H M u) where
mod _ {M : Ty} (u : P M) where
mod _ {ℓ} (A : Type ℓ) (T : Ty) where
no-choice-moves : {A : Ty} (B : Ty) (a : P A) (b : P B) (k : Ty) → Ty
no-choice-moves B a b k = let x = lem-one a k in ?
not-in-scope : {M : Ty} (u : P M) (v : H M u) (k : Ty) → Ty
not-in-scope u v k = let x = lem u v k in ?
nothing-to-name : (T : Ty) → Ty
nothing-to-name T = let x = lem T (mkP T) in ?
outside : (T : Ty) (pf : P T) (U : Ty) → Q (by-cases T pf U)
outside T pf U = ?
pub data H : (T : Ty) → P T → Type 0 where
pub data P : Ty → Type 0 where
pub data P : Ty → Type 0 where
pub data P : Ty → Type 0 where
pub data P : Ty → Type 0 where
pub data Q : Ty → Type 0 where
pub data Q : Ty → Type 0 where
pub data Q : Ty → Type 0 where
pub data Q : Ty → Type 0 where
pub data Ty : Type 0 where
pub data Ty : Type 0 where
pub data Ty : Type 0 where
pub data Ty : Type 0 where
pub record Ops : Type 0 where
read-between : {M : Ty} (f : F M) (u : P M) (k : Ty) → Ty
read-between f u k = let x = lem-between f u k in ?
read-between-and-named : {M : Ty} (f : F M) (u : P M) (k : Ty) → Ty
read-between-and-named {M} f u k = let x = lem-between f u k in ?
refused-outside : (T : Ty) (pf : P T) → Q T
refused-outside T pf = lem T pf
the-second-pair : {M : Ty} {N : Ty} (u1 : P M) (v1 : H M u1) (u2 : P N) (v2 : H N u2) (k : Ty) → Ty → Ty
the-second-pair u1 v1 u2 v2 k = let x = lem u2 v2 k in λ u1. ?
there : (T : Ty) (pf : P T) → Ty
there T pf = let x = lem T pf in ?
use crate::session::{CheckOptions, Checked, MemoryModules, check_with};
written-outside : (T : Ty) (pf : P T) → Q (h T pf)
written-outside T pf = ?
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
