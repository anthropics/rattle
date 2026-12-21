








































            "from M z use u\n\nmod X where\n  t : N\n  t = u\n\n  from M use u\n",
            "M.u",
            "mod {block} (F : Is lib.Base.far → Type 0) (h : F z) where\n  from lib.Base use far\n  t : N\n  t = far\n"
            ..CheckOptions::on(stack)
            allow_holes: true,
        "-- after" => "",
        "-- in X" => "  ",
        "-- in Y" => "    ",
        "\nmod _ {l} where\n  mod X (n : Nope) where\n    pub f : N\n    f = z\n\nuse X {0} as Y\n";
        "\nmod X where\n  pub g : N\n  g = z\n\nmod _ (n : N) where\n  f : N → N\n  f X = X.g\n";
        "mod M (n : N) where\n  pub u : N\n  u = n\n\n  mod I where\n    pub k : N\n    k = n\n\n";
        "mod W where\n  t : lib.Base.R → N\n  t x = x\n\n  mod R where\n    pub a : N\n    a = z\n";
        (
        ("mod M n where\n  t : N → N\n  t I = I.k\n", "lib.App.M.I.k"),
        ("use M z as Q\n\nt : N → N\nt Q = Q.u\n", "lib.App.M.u"),
        ),
        );
        .decls
        .decls
        .expect("one is");
        .expect("so named");
        .find(|d| !d.errors.is_empty())
        .find(|d| d.name == "X.t")
        .iter()
        .iter()
        assert!(!words.contains(&format!("{path}`")), "{words}");
        assert!(words.contains("`Is lib.Base.far`"), "{words}");
        assert!(words.contains("no `unfolding` line can name"), "{words}");
        assert_eq!(c.normal_form("X.Z.h").expect("admitted"), "λ a. a");
        assert_eq!(c.type_of("X.Z.h", stack).expect("admitted"), "N → N");
        assert_eq!(passed_on.expect("admitted"), "(a : N) → Is (X.g a)");
        check_with(&text, &module, &mut MemoryModules(map), opts)
        last.errors[0].message.to_string()
        let c = check_with(&text, "lib.File", &mut base, CheckOptions::on(stack));
        let c = run(&format!("{USE}from lib.Base use R\n\n{text}"), "lib.App");
        let c = with("-- after", &text);
        let last = c.decls.last().expect("it is there");
        let mut base = MemoryModules(Map::from_iter([("lib.Base".into(), BASE.into())]));
        let notes = t.noted.iter().map(|it| it.message.to_string());
        let opts = CheckOptions {
        let passed_on = c.type_of("X.shown", stack);
        let t = c.decls.last().expect("it is there");
        let text = format!(
        let text = format!("{leak}t : Id N W.{it} z\nunfolding W.{it}\nt = Prim.refl\n");
        let text = format!("{USE}\n{BLOCKS}");
        let words = first_words(&format!("\n{block}{text}"));
        let words = first_words(&text);
        line => return run(&format!("{USE}{line}\n\n{more}"), "lib.App"),
        mod X where\n    from K use ◌⊕◌\n\n    t : (a : N) → Is (a ⊕ (a ⊕ a)) → N\n    t a x = x\n";
        mod X where\n  t : Is lib.App.far → Is far\n  t x = x\n";
        mod X {u} where\n  from Q {u + 1} use lem\n\n  pub ruleset S = (lem)\n";
        pub open1 : N\n  open1 = k\n\n  unfoldable pub open2 : N\n  open2 = V.k\n\n";
        Vec::from_iter(notes.chain(t.errors.iter().map(|it| it.message.to_string()))).join("\n")
        };
    // (an opened field hides the file's name; a member of a brought type comes before the block's)
    // (at other parameters, and where a nearer name hides it)
    ] {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(|stack| {
    assert!(!declared.contains("add `use"), "{declared}");
    assert!(!first_words(implicit).contains("parameters first"));
    assert!(!words.contains("type `R`"), "{words}");
    assert!(!words.contains("Y.f"), "{words}");
    assert!(asked.stopped.is_none(), "{:?}", asked.stopped);
    assert!(first_words(hidden).contains("write `lib.App.X`"));
    assert!(first_words(none).contains("`package.lib.App.X.g`"));
    assert!(first_words(text).contains("`Is B.top`"));
    assert!(nested.contains("add `use lib.Base.R`"), "{nested}");
    assert!(private.contains("‹private lib.File.W.k›"), "{private}");
    assert!(said(&rules).contains("where no parameters stand"));
    assert!(said(levels).contains("where no parameters stand"));
    assert!(said(set).contains("where no parameters stand"));
    assert!(shut.contains("‹out of reach lib.File.W.V.k›"), "{shut}");
    assert!(t.errors[0].message.to_string().contains("`unfolding f`"));
    assert!(words.contains("`Is (a ⊕ (a ⊕ a))`"), "{words}");
    assert!(words.contains("`Is (r).k`"), "{words}");
    assert!(words.contains("`Is lib.App.far`"), "{words}");
    assert!(words.contains("`Is lib.App.k`"), "{words}");
    assert!(words.contains("`unfolding Far`"), "{words}");
    assert!(words.contains("`unfolding lib.File.X.Z.o`"), "{words}");
    assert!(words.contains("‹out of reach lib.App.R.k›"), "{words}");
    assert_eq!(back.decls.iter().find(refused).map(|d| &d.errors), None);
    assert_eq!(c.decls.iter().flat_map(|d| &d.errors).count(), 1);
    assert_eq!(goal.map(|it| &*it.glued), Some(&*format!("Is {shown}")));
    c : D
    d : N → D
    for (text, path) in [
    for block in ["_", "V"] {
    for words in [private, shut] {
    g = a
    h = a
    k = z
    let (private, shut) = (said("open1"), said("open2"));
    let (text, module) = (text.to_string(), module.to_string());
    let again = "mod K where\n  infixl 6 ◌⊕◌\n  pub ◌⊕◌ : N → N → N\n  a ⊕ b = a\n\nmod W where\n  from K use ◌⊕◌\n  infixr 6 ◌⊕◌\n\n  \
    let asked = with(place, &format!("t : Is ({term})\nt = ?\n"));
    let back = format!("t : Is ({term}) → Is {shown}\nt x = x\n");
    let back = with(place, &back);
    let bare_too = "mod W where\n  pub from lib.Base use s, far";
    let beside = "mod R where\n  pub k : N\n  k = z\n\n  abbrev pub w : Type 0\n  w = Id N k k\n\nt : R.w → N\nt x = x\n";
    let block =
    let c = run(&format!("{USE}from lib.Base use R\n\n{nested}"), "lib.App");
    let c = run(&format!("{USE}{text}"), "lib.App");
    let c = run(&format!("{USE}{text}"), "lib.App");
    let declared = first_words("\nt : N\nt = R.In.x\n\nR : N\nR = z\n");
    let file = format!("{USE}\n{BLOCKS}");
    let gathered = "mod X where\n  pub from lib.File.X use f";
    let goal = asked.decls.iter().flat_map(|d| &d.goals).next();
    let goal = goal.and_then(|g| g.goal.as_ref());
    let hidden = "\ndata X : Type 0 where\n\nmod X where\n  u : N\n  u = z\n\nmod K where\n  mod X where\n    p : X → N\n    p _ = z\n";
    let implicit = "\nmod X {n : N} where\n  pub u : N\n  u = n\n\nt : N\nt = u\n";
    let inside = with("-- in X", "t : Id N f a\nt = Prim.refl\n");
    let later = "mod _ where\n  from lib.File use X.f\n\n  u : N\n  u = z";
    let leak = "pub mod W where\n  k : N\n  k = z\n\n  mod V where\n    pub k : N\n    k = z\n\n  \
    let levels = "mod Q {l} where\n  pub lem : (A : Type l) → Is A\n  unfolding lib.Base.Is\n  lem A = z\n\n\
    let lines = "\nmod V where\n  from lib.Base use r\n  use lib.Base.W.r\n";
    let map = Map::from_iter([("lib.Base".into(), BASE.into()), ("lib.File".into(), file)]);
    let more = String::from_iter(more.lines().map(|it| format!("{pad}{it}\n")));
    let nested =
    let nested = first_words("from lib.Base use R\n\nt : N\nt = R.In.x\n");
    let none =
    let notes = refused.noted.iter().map(|it| it.message.to_string());
    let open = "mod Y where\n  pub from lib.Base use far as f\n\nmod T where\n  mod Y where\n    t : Is lib.Base.far → N\n    t x = x\n";
    let opened = "k : N\nk = z\n\nmod W (r : R) where\n  open r use k\n\n  t : Is lib.App.k → Is k\n  t x = x\n";
    let pad = match place {
    let refused = c
    let refused = |d: &&crate::session::DeclReport| d.status != Status::Admitted;
    let rules = set.replace("instances S", "ruleset S");
    let said = |it: &str| {
    let said = |text: &str| {
    let set = "mod X (n : N) where\n  instance abbrev pub i : R\n  i = record { k = n }\n\n  mod Y (m : N) where\n    pub instances S = (i)\n";
    let t = inside
    let taken = "from lib.Base use far as g, far as more, far as c";
    let text =
    let text = "mod W where\n  use lib.File\n\n  t : Id N (File.X.o z) z\n  t = Prim.refl\n";
    let text = "use lib.File as B\n\nmod W where\n  mod B where\n    pub a : N\n    a = z\n\nt : Is B.top → N\nt x = x\n";
    let text = format!("{USE}\n{}", BLOCKS.replace(place, &more));
    let veiled = "mod X where\n  from lib.Base use far\n\n  u : N\n  u = far\n\nfar : N\nfar = z\n\n\
    let words = c.decls[0].errors[0].message.to_string();
    let words = first_words("from lib.Base use far, Far\n\nt : Id N far z\nt = Prim.refl\n");
    let words = first_words(&format!("{lines}  t : Is (r).k\n  t = z\n"));
    let words = first_words(text);
    let words = said(again);
    let words = said(beside);
    let words = said(open);
    let words = said(opened);
    let words = said(veiled);
    lost = a
    o = a
    pub g : N
    pub h : N
    pub k : N
    pub lost : N
    pub top : N
    pub x : N
    run(&text, "lib.File")
    shows("-- after", "lib.Base.far", "X.near");
    shows("-- after", "T.c", "c");
    shows("-- after", "X.f z", "(X.f 0)");
    shows("-- after", "X.g z", "(X.g 0)");
    shows("-- after", "X.Z.h z", "(X.Z.h 0)");
    shows("-- after", "X.◌+◌ z z z", "(X.◌+◌ 0 0 0)");
    shows("-- in X", "lib.File.X.f z", "(lib.File.X.f 0)");
    shows("-- in X", "T.c", "T.c");
    shows("-- in X", "X.f", "f");
    shows("-- in X", "Y.lost", "Y.lost");
    shows("-- in X", "z + f", "(0 + f)");
    shows("-- in Y", "lib.File.top", "lib.File.top");
    shows("-- in Y", "X.f", "f");
    shows("-- in Y", "Y.top", "top");
    shows("from lib.File.X use f", "lib.File.X.f z", "(f 0)");
    shows("from lib.File.X z use f", "lib.File.X.f z", "f");
    shows("use lib.File", "lib.File.X.f z", "(File.X.f 0)");
    shows("use lib.File.X", "lib.Base.far", "X.near");
    shows("use lib.File.X", "lib.File.X.Z.h z", "(X.Z.h 0)");
    shows(bare_too, "s lib.Base.far", "(s W.far)");
    shows(gathered, "lib.File.X.f z", "(X.f 0)");
    shows(later, "lib.File.X.f z", "(lib.File.X.f 0)");
    shows(taken, "lib.File.more", "lib.File.more");
    shows(taken, "lib.File.T.c", "lib.File.c");
    shows(taken, "lib.File.X.g z", "(lib.File.X.g 0)");
    top = a
    unfoldable pub o : N
    Vec::from_iter(notes.chain([refused.errors[0].message.to_string()])).join("\n")
    x = z
    }
    }
    }
    })
    })
    };
    };
    };
  c : T
  f = a
  infixl 6 ◌+◌
  mod Y where
  more = c
  pub data D : Type 0 where
  pub f : N
  pub from lib.Base use far as near
  pub from Y use g
  pub from Z use o
  pub k : N
  pub mod In where
  pub mod r where
  pub mod Z where
  pub more : T
  pub shown : Is g
  pub ◌+◌ : N → N → N
  s : N → N
  shown = z
  unfolding lib.Base.Is
  x + y = a
  z : N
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
#[test]
#[test]
#[test]
#[test]
#[test]
#[track_caller]
-- after
-- in X
-- in Y
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Named blocks: how their names are printed and advised.
/// `-- in X` and its like are places for more declarations.
/// The goal of type `Is (term)` at `place` shows `shown`, and that is read back there as the same.
/// The text with `more` at `place`: in `lib.File`, or in another module below the line `place`.
const BASE: &str = "pub data N : Type 0 where
const BLOCKS: &str = "pub top : N
const USE: &str = "from lib.Base use N, z, s, Is\n";
far = z
fn a_bundle_that_opens_the_definition_is_advised() {
fn a_line_is_advised_by_a_row_with_the_right() {
fn a_name_is_bare_in_its_block_and_behind_it_after() {
fn a_name_that_a_block_takes_holds_outside_it() {
fn a_name_that_is_shared_is_written_so_that_it_alone_is_meant() {
fn a_value_beside_a_later_name_for_a_module_is_bracketed() {
fn first_words(text: &str) -> String {
fn levels_for_a_refused_block_are_no_second_error() {
fn no_line_is_supposed_for_a_name_that_a_later_path_brings() {
fn no_path_is_advised_that_drops_arguments() {
fn run(text: &str, module: &str) -> Checked {
fn shows(place: &str, term: &str, shown: &str) {
fn the_advised_way_to_a_hidden_or_nested_name_is_one() {
fn the_commands_take_a_name_behind_its_blocks() {
fn the_parameters_of_a_block_are_shown_without_the_names_from_inside_it() {
fn what_a_block_keeps_is_marked_and_not_advised() {
fn what_a_block_passes_on_is_written_behind_it() {
fn with(place: &str, more: &str) -> Checked {
Is x = N
mod T where
pub data T : Type 0 where
pub far : N
pub from T use more
pub mod R where
pub mod W where
pub mod X (a : N) where
pub r : R
pub record R : Type 0 where
pub unfolding Far = far
r = record { k = z }
top = z
unfoldable pub Is {l} : {A : Type l} → A → Type 0
use crate::hash::Map;
use crate::session::{CheckOptions, Checked, MemoryModules, Status, check_with};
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
