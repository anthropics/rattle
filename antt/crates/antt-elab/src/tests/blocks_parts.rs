









































                "mod X where\n{f}mod X where\n  unfolding no\n  use lib.Base as Q\nmod X where\n  g : N\n  g = Q.z\n"
            "`No`",
            "`no`",
            "`pub mod X where`",
            "fixity",
            "further down",
            "no earlier",
            "no earlier",
            "opened again below",
            "opened again below",
            "where it was first opened",
            ),
            ..CheckOptions::on(stack)
            allow_holes: true,
            cache,
            false => above += &between,
            format!(
            format!("g : N\ng = z\nmod X where\n  f : N\n  f = g\nmod X where\n{g}"),
            format!("mod _ where\n mod X (n : N) where\n{f}mod X n where\n{g}"),
            format!("mod X (n : N) where\n{f}use X z as Y\nmod X n where\n{g}"),
            format!("mod X (n : No) where\n{f}mod X n where\n{g}"),
            format!("mod X n where\n{g}mod X (n : N) where\n{f}"),
            format!("mod X where\n  infixl 6 ◌+◌\n{f}mod X where\n{g}"),
            format!("mod X where\n pub mod Y (n : N) where\n{f}use X.Y z as W\nmod X where\n{g}"),
            format!("mod X where\n{f}mod _ where\n mod X where\n{g}"),
            format!("pub mod X where\n{f}mod X where\n{g}"),
            true => text += &format!("{between}pub mod X {{ℓ}} A a ◌∙◌ where\n"),
        "",
        "mod X where\n  use lib.Base as Q\n  from lib.File use b\n  $ : N × N\n  $ = (Q.z, b.it)\n";
        "{a (b ≥ a)} {A} x y ⦃c⦄",
        "{a b A} x y ⦃c⦄",
        "{a b} A x y ⦃c⦄",
        "{a b} {A : Type a} (x y : A) ⦃c : Box⦄",
        "{a b} {A} x y",
        "{a b} {A} y x ⦃c⦄",
        "{a} {b} {A} x y ⦃c⦄",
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
        ("lib.Base".into(), BASE.into()),
        ("lib.File".into(), format!("{USE}{more}")),
        (format!("mod X n where\n{g}"), "no earlier"),
        (format!("mod X where\n{f}mod X where\n{f}"), "already"),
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
        .collect()
        antt_text::session::print_items(&c.globals, &c.own_items(), stack).expect("it prints")
        assert!(run(text, &cut(|_| true), cache).accepted());
        assert!(said.contains(&format!("`mod X {line} where`")), "{said}");
        assert!(said.contains(words), "{text}{said}");
        assert_eq!(items(&cut(|at| at == k)), whole, "{k}");
        assert_ne!(refusals(&text.replace('$', it)), "", "{it}");
        check_with(&text, "lib.App", &mut MemoryModules(map), opts)
        dir: it.to_path_buf(),
        let between = format!("\nbetween{k} : N\nbetween{k} = z\n\n");
        let opts = CheckOptions {
        let said = refusals(&text);
        let said = refusals(&text.replace('$', it));
        match k > 0 && at(k) {
        text += part;
        threads: 0,
        }
        };
      v : V
      w : V
      w = v
    ] {
    ] {
    ]);
    abbrev pub c : N
    abbrev pub g : D
    abbrev pub h : N → D
    above + &text
    all
    all.chain(c.stopped.iter().map(|it| format!("{it:?}")))
    all.sort();
    antt_terms::with_large_stack(move |stack| {
    assert!(!run(&text(&other), file, None).accepted());
    assert!(run(&text(part), file, None).accepted());
    assert_eq!(goals, ["Is kept × Is f × Is lib.App.one", "Is (X.f 0)"]);
    assert_eq!(items(&cut(|_| true)), whole);
    assert_eq!(refusals(&text.replace('$', "nil")), "");
    assert_eq!(refusals(&text.replace('$', "X.f z")), "");
    assert_eq!(refusals(&text.replace('$', line)), "");
    assert_eq!(refusals(text), "");
    assert_eq!(refusals(text), "");
    assert_eq!(refusals(text), "");
    assert_eq!(refusals(text), "", "{text}");
    assert_ne!(refusals(&text.replace("f $ = z\n  f _", "f nil")), "");
    c : D
    c : D
    c = B.z
    data V : Type 0 where
    f : N
    f = z
    for (k, part) in BLOCK.split("-- cut\n").enumerate() {
    for (text, words) in [
    for cache in [None, Some(&*room.0), Some(&*room.0)] {
    for it in [
    for it in ["f", "n", "one", "get", "X.kept z", "X.g z", "X.f"] {
    for k in 1..8 {
    g : Id N mine.it z
    g = kept ∷ a ∷ c
    g = p
    h (s _) = X.Y.g
    h z = g
    instance abbrev more : Box
    let (f, g) = ("  f : N\n  f = z\n", "  g : N\n  g = z\n");
    let (mut above, mut text) = (String::new(), String::new());
    let all = all.map(|e| format!("{}\n", e.words()));
    let all = c.decls.iter().flat_map(|d| &d.errors);
    let c = run(text, "", None);
    let c = run(text, "", None);
    let c = run(text, "", None);
    let cache = cache.map(|it| Cache {
    let file = "pub b : Box\nb = record { it = z }\n";
    let goals = c.decls.iter().flat_map(|d| &d.goals);
    let goals = Vec::from_iter(goals.filter_map(|it| Some(&*it.goal.as_ref()?.glued)));
    let line = "{a b} {A} x y ⦃c⦄";
    let map = Map::from_iter([
    let mut all = Vec::from_iter(print.split("\n\n").map(|it| it.trim().to_string()));
    let other = part.replace("Base as", "File as").replace("Q.z", "Q.b.it");
    let part =
    let print = antt_terms::with_large_stack(move |stack| {
    let room = super::axioms::Room::new("blocks-parts");
    let text = "mod X (n : N) where
    let text = "mod X (n : N) where
    let text = "mod X (n : N) where
    let text = "mod X where
    let text = "mod X where
    let text = "mod X where
    let text = "mod X {a b} {A : Type a} (x y : A) (_ : N) ⦃c : Box⦄ where
    let text = "use lib.File.X
    let text = format!("{USE}{text}");
    let text = |again: &str| format!("{}{}", part.replace('$', "f"), again.replace('$', "g"));
    let whole = items(&cut(|_| false));
    mod V where
    more = record { it = s z }
    nil : L
    pub from lib.Base use one
    q : N
    q = one
    w : V
    w = v
    }
    }
    }
    }
    }
    }
    })
    });
    });
    ◌∷◌ : A → D → D
  abbrev f : N
  abbrev kept : A
  abbrev pub f : N
  abbrev pub last : D
  all = (refl, refl, refl)
  box = record { it = B.s uno }
  box = record { it = n }
  c : E
  c : T
  data D : Type 0 where
  data L : Type 0 where
  e : Id N get (s z)
  e = refl
  e2 : Id N get (s z)
  e2 = refl
  f $ = z
  f : A
  f : M → N
  f = n
  f = n
  f = one
  f = s z
  f = x
  f _ = z
  from lib.Base use one
  from lib.Base use one
  from lib.Base use one
  from lib.Base use one as uno
  g : A
  g = between
  g = y
  goal : Is kept × Is X.f × Is lib.App.one
  goal = ?here
  infixl 6 ◌∙◌
  infixr 5 ◌∷◌
  instance abbrev box : Box
  instance abbrev box : Box
  instance abbrev mine : Box
  instance abbrev other : Box
  kept : N
  kept : N
  kept = a ∙ a ∙ a
  kept = n
  kept = n
  last = h z (s z)
  mine = record { it = z }
  mod T where
  mod V where
  mod V where
  mod Y (p : Id N get z) where
  mod Y p where
  mod Y p where
  nil : M
  open box use it
  other = record { it = s z }
  p : Id N f one × Id N new z
  p : Id N k n × Id N W.f n × Id N (lib.App.X.f z) z
  p : Id N T.c B.z
  p = (refl, refl)
  p = (refl, refl, refl)
  p = refl
  pub all : Id N get (s (s z)) × Id N it get × Id D (h z z) (X.kept ∷ a ∷ c)
  pub data D : Type ℓ where
  pub f : N
  pub f : N
  pub from X use f
  pub from Y use h
  pub g : N
  pub it : N
  pub mod Y (n : N) where
  pub mod Y n where
  pub mod Y where
  pub mod Y where
  q : D × E
  q = (c, c)
  s : N → N
  two : M
  unfolding lib.Base.one
  unfolding one
  use lib.Base as B
  use lib.Base as B
  z : N
  z : N
";
";
";
";
";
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
#[test]
#[test]
-- cut
-- cut
-- cut
-- cut
-- cut
-- cut
-- cut
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A named block that is opened again.
/// [`BLOCK`], left at the cuts that `at` holds for.
/// At each `-- cut` the block is left, and a declaration of the file stands there.
/// The words of all refusals.
abbrev f : N
abbrev new : N
abbrev one : N
abbrev pub get : ⦃b : Box⦄ → N
after : Id (X.D N z (λ x _. x)) last (h z z)
after : Is (X.f z)
after = ?there
after = refl
between : N
between = $
const BASE: &str = "pub data N : Type 0 where
const BLOCK: &str = "pub mod X {ℓ} (A : Type ℓ) (a : A) (◌∙◌ : A → A → A) where
const USE: &str = "from lib.Base use N, z, s, Box, get, Is\n";
data E : Type 0 where
data M : Type 0 where
data T : Type 0 where
f = z
fn a_later_part_prints_as_the_first() {
fn a_spelling_of_the_block_means_its_entry_in_every_opening() {
fn another_module_sees_one_table() {
fn between_the_parts_the_block_is_closed() {
fn cut(at: impl Fn(usize) -> bool) -> String {
fn each_opening_may_begin_with_the_same_lines() {
fn inside_every_name_of_an_item_is_at_the_parameters() {
fn items(text: &str) -> Vec<String> {
fn refusals(text: &str) -> String {
fn refused() {
fn run(text: &str, more: &str, cache: Option<&std::path::Path>) -> Checked {
fn the_first_line_keeps_its_instances() {
fn the_line_has_the_names_of_the_first() {
fn the_parts_say_what_one_block_says() {
fn what_has_come_between_is_seen_and_hidden_as_from_one_block() {
from lib.File.X N z (λ x _. x) use last, all
from X N z (λ x _. x) use last, h
from X use f as k
get ⦃b⦄ = b.it
Is x = N
mod W where
mod W where
mod W where
mod X $ where
mod X n where
mod X n where
mod X n where
mod X where
mod X where
mod X where
new = z
one : N
one = s z
one = z
one = z
p : Id (X.D N z (λ x _. x)) last (X.Y.h N z (λ x _. x) z (s z))
p : Id N f z
p = refl
p = refl
pub Is : {A : Type 0} → A → Type 0
pub record Box : Type 0 where
record B : Type 0 where
unfoldable pub one : N
use crate::hash::Map;
use crate::session::{Cache, CheckOptions, Checked, MemoryModules, check_with};
use X.Y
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
