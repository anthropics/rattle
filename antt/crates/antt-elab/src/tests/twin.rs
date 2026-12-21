// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which abbreviations get a twin, what the two items are, and who cites the twin (spec §4.12; `crate::elab::twin`).
//! Prints are tested in `twin_prints.rs`.

use antt_terms::globals::DefBody;
use antt_terms::syntax::{DefId, Tm, TmId};

use crate::elab::twin::{Wrapper, wrapper_of};
use crate::session::{CheckOptions, Checked, MemoryModules, check_with};

fn twin_name(h: &str) -> String {
    antt_text::names::Made::Abbrev.below(h)
}

const TYPES: &str = "\
data Ty : Type 0 where
  unit : Ty
  arr : Ty → Ty → Ty

data P : Ty → Type 0 where
  mkP : (T : Ty) → P T

data Q : Ty → Type 0 where
  mkQ : (T : Ty) → Q T

";

/// `TYPES` and then `text`, checked as the module `lib.App`. Every declaration but those with a written hole is admitted.
fn checked(text: &str) -> Checked {
    let c = checked_whatever_it_says(text);
    for d in &c.decls {
        assert!(d.errors.is_empty(), "{}: {}", d.name, d.errors[0].message);
    }
    c
}

fn checked_whatever_it_says(text: &str) -> Checked {
    let src = format!("{TYPES}{text}");
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let modules = &mut MemoryModules(Default::default());
        let c = check_with(&src, "lib.App", modules, options);
        assert!(
            c.stopped.is_none(),
            "{:?}",
            c.stopped.map(|e| e.message.to_string())
        );
        c
    })
}

fn definition(c: &Checked, name: &str) -> DefId {
    let kernel_name = c.kernel_name(name);
    (c.globals.lookup(&kernel_name)).unwrap_or_else(|| panic!("no definition {kernel_name}"))
}

fn twin(c: &Checked, name: &str) -> Option<DefId> {
    c.globals.lookup(&twin_name(&c.kernel_name(name)))
}

fn type_of(c: &Checked, d: DefId) -> TmId {
    c.globals.def(d).expect("a definition").ty
}

fn body_of(c: &Checked, d: DefId) -> TmId {
    match c.globals.def(d).expect("a definition").body {
        DefBody::Checked(body) => body,
        _ => panic!("no checked body"),
    }
}

/// How many Πs lead `t`.
fn pis(c: &Checked, mut t: TmId) -> u32 {
    let mut n = 0;
    while let Tm::Pi(_, _, cod) = c.globals.terms().get(t) {
        (t, n) = (cod, n + 1);
    }
    n
}

/// The definitions that `t` names.
fn named_in(c: &Checked, t: TmId) -> Vec<DefId> {
    let ts = c.globals.terms();
    let (mut todo, mut found) = (vec![t], Vec::new());
    while let Some(part) = todo.pop() {
        if let Tm::Def(d, _) = ts.get(part) {
            found.push(d);
        }
        ts.each_child(part, &mut |child| todo.push(child));
    }
    found
}

/// Whether the kernel's type of `lemma` names the abbreviation `h`, and whether it names `h`'s twin. (An abstract definition's type also names the definition
/// that holds its body.)
fn cites(c: &Checked, lemma: &str, h: &str) -> (bool, bool) {
    let named = named_in(c, type_of(c, definition(c, lemma)));
    let its_twin = twin(c, h).expect("a twin");
    (named.contains(&definition(c, h)), named.contains(&its_twin))
}

/// What `name`'s body says as a wrapper, held to be the wrapper of its own twin.
fn wrapper(c: &Checked, name: &str) -> Wrapper {
    let w = wrapper_of(c.globals.terms(), body_of(c, definition(c, name))).expect("a wrapper");
    assert_eq!(Some(w.twin), twin(c, name), "{name}");
    w
}

/// The twin is over the used parameters alone. The abbreviation keeps its type, and is the twin at those parameters.
#[test]
fn the_two_items() {
    let c = checked(
        "\
mod _ (T : Ty) (pf : P T) (U : Ty) where
  abbrev h : Ty
  h = arr T T
",
    );
    let w = wrapper(&c, "h");
    assert_eq!((w.lambdas, w.kept), (3, vec![0]));
    assert_eq!(pis(&c, type_of(&c, definition(&c, "h"))), 3);
    assert_eq!(pis(&c, type_of(&c, w.twin)), 1);
    let report = c.decls.iter().find(|d| d.name == "h").expect("h");
    let listed: Vec<&str> = report.auxiliary.iter().map(|a| &*a.name).collect();
    assert_eq!(listed, [twin_name(&c.kernel_name("h"))]);
}

/// A parameter that the type of a used parameter mentions is used: `T` stands in no term of `by-a-type`, only in the types of `pf` and `f`. So is a parameter
/// that the signature alone mentions.
#[test]
fn what_counts_as_used() {
    let c = checked(
        "\
mod _ (T : Ty) (pf : P T) (f : P T → Ty) (U : Ty) where
  abbrev by-a-type : Ty
  by-a-type = f pf

  abbrev by-the-signature : Q U → Ty
  by-the-signature _ = unit
",
    );
    assert_eq!(wrapper(&c, "by-a-type").kept, [0, 1, 2]);
    assert_eq!(wrapper(&c, "by-the-signature").kept, [3]);
}

/// The type of the block's FIRST parameter may bind variables of its own. (It stands under no parameter, so the count of parameters before it is 0.)
#[test]
fn the_first_parameters_type_binds_a_variable() {
    let c = checked(
        "\
mod _ (f : (x : Ty) → P x) (U : Ty) where
  abbrev at-unit : P unit
  at-unit = f unit
",
    );
    assert_eq!(wrapper(&c, "at-unit").kept, [0]);
}

/// A block's parameter over the interval is dropped and kept like any other.
#[test]
fn a_parameter_over_the_interval() {
    let c = checked(
        "\
mod _ (f : 𝕀 → Ty) (i : 𝕀) (T : Ty) where
  abbrev drops-it : Ty
  drops-it = T

  abbrev keeps-it : Ty
  keeps-it = f i

  of-the-first : Q drops-it
  of-the-first = mkQ T

  of-the-second : Q keeps-it
  of-the-second = mkQ (f i)
",
    );
    assert_eq!(wrapper(&c, "drops-it").kept, [2]);
    assert_eq!(wrapper(&c, "keeps-it").kept, [0, 1]);
    assert_eq!(cites(&c, "of-the-first", "drops-it"), (false, true));
    assert_eq!(cites(&c, "of-the-second", "keeps-it"), (false, true));
}

/// A mention from inside the block is the twin at the used variables: so a lemma's type does not carry the block's proof. A mention that an
/// author writes outside the block, at all the arguments, stays as written.
#[test]
fn a_mention_from_inside_the_block_cites_the_twin() {
    let c = checked(
        "\
mod _ (T : Ty) (pf : P T) where
  abbrev h : Ty
  h = arr T T

  lem : Q h
  lem = mkQ (arr T T)

outside : (T : Ty) (pf : P T) → Q (h T pf) → Ty
outside T pf _ = T
",
    );
    assert_eq!(cites(&c, "lem", "h"), (false, true));
    assert_eq!(cites(&c, "outside", "h"), (true, false));
}

/// A sibling is cited by its twin, so it brings only what it uses: the set goes through siblings with no rule of its own.
#[test]
fn a_sibling_brings_only_what_it_uses() {
    let c = checked(
        "\
mod _ (T : Ty) (pf : P T) where
  abbrev h : Ty
  h = arr T T

  abbrev twice : Ty
  twice = arr h h
",
    );
    assert_eq!(wrapper(&c, "twice").kept, [0]);
}

/// A mention from a block inside the abbreviation's own cites the twin too. From a block that shares only some of the abbreviation's parameters it does not.
#[test]
fn nested_blocks() {
    let c = checked(
        "\
mod _ (T : Ty) (pf : P T) where
  abbrev outer : Ty
  outer = arr T T

  mod _ (U : Ty) (qf : P U) where
    abbrev inner : Ty
    inner = arr T U

    from-further-in : Q outer
    from-further-in = mkQ (arr T T)

  from-further-out : (U : Ty) (qf : P U) → Q (inner U qf)
  from-further-out U qf = mkQ (arr T U)
",
    );
    assert_eq!(wrapper(&c, "inner").kept, [0, 2]);
    assert_eq!(cites(&c, "from-further-in", "outer"), (false, true));
    assert_eq!(cites(&c, "from-further-out", "inner"), (true, false));
}

/// The block's level parameters all stay, and an abbreviation's own parameters come after the kept ones.
#[test]
fn levels_and_own_parameters() {
    let c = checked(
        "\
mod _ {ℓ} (A : Type ℓ) (a : A) (T : Ty) where
  abbrev to : Ty → Type ℓ
  to _ = A

  lem : to T → A
  lem x = x
",
    );
    let w = wrapper(&c, "to");
    assert_eq!((w.lambdas, w.kept), (3, vec![0]));
    assert_eq!(c.globals.def(w.twin).expect("a definition").level_params, 1);
    assert_eq!(pis(&c, type_of(&c, w.twin)), 2);
    assert!(named_in(&c, type_of(&c, definition(&c, "lem"))).contains(&w.twin));
}

/// A level parameter that only a dropped parameter's type names stays on the twin, unused.
#[test]
fn a_level_that_only_a_dropped_parameter_names() {
    let c = checked(
        "\
mod _ {ℓ} (A : Type ℓ) (T : Ty) where
  abbrev h : Ty
  h = arr T T

  lem : Q h
