// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a print shows of a twin (spec §4.12). An `abbrev` of a `mod _` block that does not use all the block's parameters is admitted in two
//! items, and a mention of it from inside the block is elaborated to the one that no text can write. A goal gives the `abbrev`'s own name where a text with it can
//! be written, and else its body.

use crate::session::{CheckOptions, Checked, MemoryModules, check_with};

const SRC: &str = "\
pub data Ty : Type 0 where
  unit : Ty
  arr : Ty → Ty → Ty

pub data P : Ty → Type 0 where
  mkP : (T : Ty) → P T

pub data Q : Ty → Type 0 where
  mkQ : (T : Ty) → Q T

mod _ (T : Ty) (pf : P T) where
  abbrev pub h : Ty
  h = arr T T

  abbrev pub over : Ty → Ty
  over U = arr T U

  pub lem : Q h
  lem = mkQ (arr T T)

  in-the-block : Q h
  in-the-block = ?

  with-its-own-argument : Q (over unit)
  with-its-own-argument = ?

  mod _ (U : Ty) where
    in-an-inner-block : Q h
    in-an-inner-block = ?

  refused-in-the-block : Q h
  refused-in-the-block = mkQ T

  through-a-helper : Ty
  through-a-helper = let x = helper in ?
    where
      helper : Q h
      helper = lem

mod _ (f : Ty → Ty) (pf : P unit) where
  abbrev pub fid : Ty → Ty
  fid = f

  pub lemf : (T : Ty) → Q (fid T)
  lemf T = mkQ (f T)

at-a-lambda : (T : Ty) → Ty
at-a-lambda T = let x = lemf (λ y. arr y y) (mkP unit) T in ?

at-a-typed-lambda : (T : Ty) → Ty
at-a-typed-lambda T = let x = lemf (λ (y : Ty). arr y y) (mkP unit) T in ?

mod _ (f : 𝕀 → Ty) (pf : P unit) where
  abbrev pub fi : 𝕀 → Ty
  fi = f

  pub lemi : (i : 𝕀) → Q (fi i)
  lemi i = mkQ (f i)

at-a-lambda-over-a-dimension : (i : 𝕀) → Ty
at-a-lambda-over-a-dimension i = let x = lemi (λ j. unit) (mkP unit) i in ?

pub record Ops : Type 0 where
  op : Ty → Ty

mod _ (T : Ty) (pf : P T) where
  abbrev pub ops : Ops
  ops = record { op = λ U. arr T U }

  pub lemo : (U : Ty) → Q (ops.op U)
  lemo U = mkQ (arr T U)

a-field-applied : (T U : Ty) → Ty
a-field-applied T U = let x = lemo T (mkP T) U in ?

refused-outside : (T : Ty) (pf : P T) → Q T
refused-outside T pf = lem T pf

mod _ {ℓ} (A : Type ℓ) (T : Ty) where
  abbrev pub at-a-level : Type (ℓ + 1)
  at-a-level = Type ℓ

  pub data Of : Type (ℓ + 1) → Type (ℓ + 2) where
    of : (X : Type (ℓ + 1)) → Of X

  pub leveled : Of at-a-level
  leveled = of (Type ℓ)

  at-other-levels : Ty
  at-other-levels = let x = lib.App.leveled (Type ℓ) T in ?

written-outside : (T : Ty) (pf : P T) → Q (h T pf)
written-outside T pf = ?

by-the-lemma : (T : Ty) (pf : P T) → Ty
by-the-lemma T pf = let x = lem T pf in ?

by-the-lemma-at-a-term : (T : Ty) (pf : P (arr T T)) → Ty
by-the-lemma-at-a-term T pf = let x = lem (arr T T) pf in ?

nothing-to-name : (T : Ty) → Ty
nothing-to-name T = let x = lem T (mkP T) in ?
";

fn checked() -> Checked {
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let modules = &mut MemoryModules(Default::default());
        let c = check_with(SRC, "lib.App", modules, options);
        assert!(
            c.stopped.is_none(),
            "{:?}",
            c.stopped.map(|e| e.message.to_string())
        );
        c
    })
}

/// The one goal of `name`, as antt prints it.
fn goal(c: &Checked, name: &str) -> String {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    assert!(d.errors.is_empty(), "{name}: {}", d.errors[0].message);
    d.goals[0].goal.as_ref().expect("a type").glued.clone()
}

/// The type that the one goal of `name` shows for `entry`.
fn typed(c: &Checked, name: &str, entry: &str) -> String {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    assert!(d.errors.is_empty(), "{name}: {}", d.errors[0].message);
    let e = (d.goals[0].context.iter()).find(|e| e.name == entry);
    e.expect(entry).ty.as_ref().expect("a type").glued.clone()
}

/// There are twins in this text at all: else the tests below would hold of anything.
#[test]
fn the_text_has_twins() {
    let c = checked();
    let d = c.decls.iter().find(|d| d.name == "h").expect("h");
    assert!(
        d.auxiliary.iter().any(|a| a.name.ends_with("h.@abbrev")),
        "{:?}",
        d.auxiliary.iter().map(|a| &a.name).collect::<Vec<_>>()
    );
}

/// In its block, at the block's own variables: the bare name. So too in a block inside it, and with arguments of the `abbrev`'s own after them.
#[test]
fn in_its_block_the_bare_name() {
    let c = checked();
    assert_eq!(goal(&c, "in-the-block"), "Q h");
    assert_eq!(goal(&c, "with-its-own-argument"), "Q (over unit)");
    assert_eq!(goal(&c, "in-an-inner-block"), "Q h");
    assert_eq!(typed(&c, "through-a-helper", "x"), "Q h");
}

/// Outside the block. What the author wrote there is no twin. What comes from a lemma's type is one, and is written at all the block's parameters where the
/// context has a variable of the right type for each that the twin lacks.
#[test]
fn outside_at_the_whole_telescope() {
    let c = checked();
    assert_eq!(goal(&c, "written-outside"), "Q (h T pf)");
    assert_eq!(typed(&c, "by-the-lemma", "x"), "Q (h T pf)");
    assert_eq!(
        typed(&c, "by-the-lemma-at-a-term", "x"),
        "Q (h (arr T T) pf)"
    );
}

/// An implicit parameter of the block is often "(not in scope)" in a goal: no text there can name it. The type of a later explicit argument settles it, so it is
/// not written either, and the `abbrev` keeps its name. What has to be written has to be named: where no text can name a variable for an explicit parameter, or
/// for an implicit one that the print would write, the body is.
#[test]
fn an_implicit_parameter_that_no_text_can_name() {
    let src = "\
pub data Ty : Type 0 where
  unit : Ty
  arr : Ty → Ty → Ty

pub data P : Ty → Type 0 where
  mkP : (T : Ty) → P T

pub data Q : Ty → Type 0 where
  mkQ : (T : Ty) → Q T

pub data H : (T : Ty) → P T → Type 0 where
  mkH : (T : Ty) (p : P T) → H T p

mod _ {M : Ty} (u : P M) (v : H M u) where
  mod _ (k : Ty) where
    abbrev pub carried : Ty
    carried = arr k k

