// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Named blocks: how their names are printed and advised.

use crate::hash::Map;
use crate::session::{CheckOptions, Checked, MemoryModules, Status, check_with};

const BASE: &str = "pub data N : Type 0 where
  z : N
  s : N → N

unfoldable pub Is {l} : {A : Type l} → A → Type 0
Is x = N

pub far : N
far = z

pub record R : Type 0 where
  pub k : N

pub mod R where
  pub mod In where
    pub x : N
    x = z

pub unfolding Far = far

pub r : R
r = record { k = z }

pub mod W where
  pub mod r where
    pub k : N
    k = z
";
const USE: &str = "from lib.Base use N, z, s, Is\n";
/// `-- in X` and its like are places for more declarations.
const BLOCKS: &str = "pub top : N
top = z

pub data T : Type 0 where
  c : T

pub mod X (a : N) where
  pub f : N
  f = a

  pub data D : Type 0 where
    c : D
    d : N → D

  infixl 6 ◌+◌
  pub ◌+◌ : N → N → N
  x + y = a

  mod Y where
    pub g : N
    g = a

    pub lost : N
    lost = a

    pub top : N
    top = a
-- in Y
  pub from Y use g

  pub shown : Is g
  unfolding lib.Base.Is
  shown = z
  pub from lib.Base use far as near

  pub mod Z where
    pub h : N
    h = a

    unfoldable pub o : N
    o = a

  pub from Z use o
-- in X

mod T where
  pub more : T
  more = c

pub from T use more
-- after
";

fn run(text: &str, module: &str) -> Checked {
    let file = format!("{USE}\n{BLOCKS}");
    let map = Map::from_iter([("lib.Base".into(), BASE.into()), ("lib.File".into(), file)]);
    let (text, module) = (text.to_string(), module.to_string());
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        check_with(&text, &module, &mut MemoryModules(map), opts)
    })
}

/// The text with `more` at `place`: in `lib.File`, or in another module below the line `place`.
fn with(place: &str, more: &str) -> Checked {
    let pad = match place {
        "-- in Y" => "    ",
        "-- in X" => "  ",
        "-- after" => "",
        line => return run(&format!("{USE}{line}\n\n{more}"), "lib.App"),
    };
    let more = String::from_iter(more.lines().map(|it| format!("{pad}{it}\n")));
    let text = format!("{USE}\n{}", BLOCKS.replace(place, &more));
    run(&text, "lib.File")
}

/// The goal of type `Is (term)` at `place` shows `shown`, and that is read back there as the same.
#[track_caller]
fn shows(place: &str, term: &str, shown: &str) {
    let asked = with(place, &format!("t : Is ({term})\nt = ?\n"));
    assert!(asked.stopped.is_none(), "{:?}", asked.stopped);
    let goal = asked.decls.iter().flat_map(|d| &d.goals).next();
    let goal = goal.and_then(|g| g.goal.as_ref());
    assert_eq!(goal.map(|it| &*it.glued), Some(&*format!("Is {shown}")));
    let back = format!("t : Is ({term}) → Is {shown}\nt x = x\n");
    let refused = |d: &&crate::session::DeclReport| d.status != Status::Admitted;
    let back = with(place, &back);
    assert_eq!(back.decls.iter().find(refused).map(|d| &d.errors), None);
}

#[test]
fn a_name_is_bare_in_its_block_and_behind_it_after() {
    shows("-- in X", "X.f", "f");
    shows("-- in Y", "X.f", "f");
    shows("-- after", "X.f z", "(X.f 0)");
    shows("-- in X", "Y.lost", "Y.lost");
    shows("-- after", "X.Z.h z", "(X.Z.h 0)");
    shows("-- in X", "z + f", "(0 + f)");
    shows("-- after", "X.◌+◌ z z z", "(X.◌+◌ 0 0 0)");
    // (at other parameters, and where a nearer name hides it)
    shows("-- in X", "lib.File.X.f z", "(lib.File.X.f 0)");
    shows("-- in Y", "lib.File.top", "lib.File.top");
    shows("-- in Y", "Y.top", "top");
}

#[test]
fn a_name_that_is_shared_is_written_so_that_it_alone_is_meant() {
    shows("-- in X", "T.c", "T.c");
    shows("-- after", "T.c", "c");
    // (an opened field hides the file's name; a member of a brought type comes before the block's)
    let said = |text: &str| {
        let c = run(&format!("{USE}from lib.Base use R\n\n{text}"), "lib.App");
        let last = c.decls.last().expect("it is there");
        last.errors[0].message.to_string()
    };
    let opened = "k : N\nk = z\n\nmod W (r : R) where\n  open r use k\n\n  t : Is lib.App.k → Is k\n  t x = x\n";
    let words = said(opened);
    assert!(words.contains("`Is lib.App.k`"), "{words}");
    let veiled = "mod X where\n  from lib.Base use far\n\n  u : N\n  u = far\n\nfar : N\nfar = z\n\n\
        mod X where\n  t : Is lib.App.far → Is far\n  t x = x\n";
    let words = said(veiled);
    assert!(words.contains("`Is lib.App.far`"), "{words}");
    let again = "mod K where\n  infixl 6 ◌⊕◌\n  pub ◌⊕◌ : N → N → N\n  a ⊕ b = a\n\nmod W where\n  from K use ◌⊕◌\n  infixr 6 ◌⊕◌\n\n  \
        mod X where\n    from K use ◌⊕◌\n\n    t : (a : N) → Is (a ⊕ (a ⊕ a)) → N\n    t a x = x\n";
    let words = said(again);
    assert!(words.contains("`Is (a ⊕ (a ⊕ a))`"), "{words}");
    let set = "mod X (n : N) where\n  instance abbrev pub i : R\n  i = record { k = n }\n\n  mod Y (m : N) where\n    pub instances S = (i)\n";
    assert!(said(set).contains("where no parameters stand"));
