// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A named block that is opened again.

use crate::hash::Map;
use crate::session::{Cache, CheckOptions, Checked, MemoryModules, check_with};

const BASE: &str = "pub data N : Type 0 where
  z : N
  s : N → N

unfoldable pub one : N
one = s z

pub record Box : Type 0 where
  pub it : N

abbrev pub get : ⦃b : Box⦄ → N
get ⦃b⦄ = b.it

pub Is : {A : Type 0} → A → Type 0
Is x = N
";
const USE: &str = "from lib.Base use N, z, s, Box, get, Is\n";
/// At each `-- cut` the block is left, and a declaration of the file stands there.
const BLOCK: &str = "pub mod X {ℓ} (A : Type ℓ) (a : A) (◌∙◌ : A → A → A) where
  unfolding lib.Base.one
  infixl 6 ◌∙◌
  from lib.Base use one as uno
  use lib.Base as B
-- cut
  abbrev kept : A
  kept = a ∙ a ∙ a
-- cut
  instance abbrev box : Box
  box = record { it = B.s uno }
-- cut
  open box use it
  pub data D : Type ℓ where
    c : D
    ◌∷◌ : A → D → D
-- cut
  infixr 5 ◌∷◌
  pub mod Y (n : N) where
    abbrev pub g : D
    g = kept ∷ a ∷ c
-- cut
  pub mod Y n where
    abbrev pub h : N → D
    h z = g
    h (s _) = X.Y.g
-- cut
  pub from Y use h
  pub all : Id N get (s (s z)) × Id N it get × Id D (h z z) (X.kept ∷ a ∷ c)
  all = (refl, refl, refl)
-- cut
  abbrev pub last : D
  last = h z (s z)

from X N z (λ x _. x) use last, h

after : Id (X.D N z (λ x _. x)) last (h z z)
after = refl
";

fn run(text: &str, more: &str, cache: Option<&std::path::Path>) -> Checked {
    let map = Map::from_iter([
        ("lib.Base".into(), BASE.into()),
        ("lib.File".into(), format!("{USE}{more}")),
    ]);
    let text = format!("{USE}{text}");
    let cache = cache.map(|it| Cache {
        dir: it.to_path_buf(),
        threads: 0,
    });
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            cache,
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        check_with(&text, "lib.App", &mut MemoryModules(map), opts)
    })
}

/// The words of all refusals.
fn refusals(text: &str) -> String {
    let c = run(text, "", None);
    let all = c.decls.iter().flat_map(|d| &d.errors);
    let all = all.map(|e| format!("{}\n", e.words()));
    all.chain(c.stopped.iter().map(|it| format!("{it:?}")))
        .collect()
}

fn items(text: &str) -> Vec<String> {
    assert_eq!(refusals(text), "", "{text}");
    let c = run(text, "", None);
    let print = antt_terms::with_large_stack(move |stack| {
        antt_text::session::print_items(&c.globals, &c.own_items(), stack).expect("it prints")
    });
    let mut all = Vec::from_iter(print.split("\n\n").map(|it| it.trim().to_string()));
    all.sort();
    all
}

/// [`BLOCK`], left at the cuts that `at` holds for.
fn cut(at: impl Fn(usize) -> bool) -> String {
    let (mut above, mut text) = (String::new(), String::new());
    for (k, part) in BLOCK.split("-- cut\n").enumerate() {
        let between = format!("\nbetween{k} : N\nbetween{k} = z\n\n");
        match k > 0 && at(k) {
            true => text += &format!("{between}pub mod X {{ℓ}} A a ◌∙◌ where\n"),
            false => above += &between,
        }
        text += part;
    }
    above + &text
}

#[test]
fn the_parts_say_what_one_block_says() {
    let whole = items(&cut(|_| false));
    assert_eq!(items(&cut(|_| true)), whole);
    for k in 1..8 {
        assert_eq!(items(&cut(|at| at == k)), whole, "{k}");
    }
}

#[test]
fn another_module_sees_one_table() {
    let text = "use lib.File.X
from lib.File.X N z (λ x _. x) use last, all

p : Id (X.D N z (λ x _. x)) last (X.Y.h N z (λ x _. x) z (s z))
p = refl
";
    let room = super::axioms::Room::new("blocks-parts");
    for cache in [None, Some(&*room.0), Some(&*room.0)] {
        assert!(run(text, &cut(|_| true), cache).accepted());
    }
}

#[test]
fn between_the_parts_the_block_is_closed() {
    let text = "mod X (n : N) where
  from lib.Base use one
  instance abbrev box : Box
  box = record { it = n }
  pub f : N
  f = one
  kept : N
  kept = n

between : N
between = $

mod X n where
  pub g : N
  g = between
";
    assert_eq!(refusals(&text.replace('$', "X.f z")), "");
    for it in ["f", "n", "one", "get", "X.kept z", "X.g z", "X.f"] {
        assert_ne!(refusals(&text.replace('$', it)), "", "{it}");
    }
}

#[test]
fn what_has_come_between_is_seen_and_hidden_as_from_one_block() {
    let text = "mod X where
  from lib.Base use one
  abbrev f : N
  f = s z
  data D : Type 0 where
    c : D
  mod V where
    data V : Type 0 where
      v : V
    mod V where
      w : V
      w = v

abbrev f : N
f = z
abbrev one : N
one = z
abbrev new : N
new = z
data E : Type 0 where
  c : E

mod X where
  p : Id N f one × Id N new z
  unfolding one
  p = (refl, refl)
  q : D × E
  q = (c, c)
  mod V where
    w : V
    w = v

p : Id N f z
p = refl
