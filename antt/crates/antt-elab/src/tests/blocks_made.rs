// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Named blocks: the names that antt makes in them, and what a line gives to their names.

use crate::hash::Map;
use crate::session::{CheckOptions, Checked, MemoryModules, Status, check_with};

const BASE: &str = "pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev pub ◌≡◌ {a} : {A : Type a} → A → A → Type a
◌≡◌ {A = A} x y = Path A x y

abbrev pub refl {a} : {A : Type a} → {x : A} → x ≡ x
refl {x = x} = λ i. x

pub record Some : Type 0 where
  pub n : ℕ
";
const USE: &str = "from lib.Base use ℕ, zero, suc, ◌≡◌, refl, Some\n";
const LINE: &str = "from lib.Base use ℕ, zero, suc, ◌≡◌, refl, Some
mod Line {ℓ} (a : ℕ) where

abbrev pub top : ℕ
top = a

pub mod X {κ} (b : ℕ) where
  abbrev pub f : ℕ → ℕ
  f zero = a
  f (suc _) = b

  abbrev pub T : Type ((ℓ ⊔ κ) + 1)
  T = Type ℓ → Type κ

  instance abbrev pub some : Some
  some = record { n = b }

  pub mod Y (c : ℕ) where
    abbrev pub g : ℕ
    g = f c

  pub from Y use g
";

fn run(entry: &str, more: &[(&str, &str)]) -> (Checked, String) {
    let all = [("lib.Base", BASE), ("lib.Line", LINE)];
    let all = all.iter().chain(more);
    let map = Map::from_iter(all.map(|(name, text)| (name.to_string(), text.to_string())));
    let entry = format!("{USE}{entry}");
    antt_terms::with_large_stack(move |stack| {
        let c = check_with(
            &entry,
            "lib.App",
            &mut MemoryModules(map),
            CheckOptions::on(stack),
        );
        let print = antt_text::session::print_items(&c.globals, &c.own_items(), stack);
        (c, print.expect("it prints"))
    })
}

/// The kind and the words of the first refusal; empty if all is admitted.
fn refusal(text: &str) -> (String, String) {
    let (c, _) = run(text, &[]);
    if let Some(stopped) = &c.stopped {
        return ("stopped".into(), format!("{stopped:?}"));
    }
    let refused = c.decls.iter().find(|d| d.status != Status::Admitted);
    refused.map_or_else(Default::default, |d| match d.errors.first() {
        Some(e) => (e.kind.name(), e.words().replace("`X.", "`")),
        None => (d.status.name().into(), String::new()),
    })
}

#[track_caller]
fn admitted(text: &str) {
    assert_eq!(refusal(text), Default::default(), "{text}");
}

/// `$f` is a name of the block inside it, and `X$f` after it. The twin has `mod _`, and `X-f` for both.
fn twins(text: &str) -> [String; 2] {
    let named = text.replace("X$", "X.").replace('$', "");
    let dashed = (text.replace("X$", "$").replace('$', "X-")).replace("mod X", "mod _");
    [named, dashed]
}

#[track_caller]
fn as_its_twin(text: &str) -> String {
    let [named, dashed] = twins(text).map(|it| {
        admitted(&it);
        run(&it, &[]).1
    });
    let less = |it: &str| {
        let items = it
            .split("\n\n")
            .filter(|it| !it.contains("module.@generated"));
        let items = Vec::from_iter(items).join("\n\n");
        items.replace("X.", "").replace("X-", "")
    };
    assert_eq!(less(&named), less(&dashed), "{text}");
    named
}

#[test]
fn what_is_made_for_a_function_is_named_below_it() {
    let print = as_its_twin(
        "mod X (k : ℕ) where
  pub $add : ℕ → ℕ
  $add zero = k
  $add (suc n) = step ($add n)
    where
      step : ℕ → ℕ
      step m = suc m

  mutual
    pub $even : ℕ → ℕ
    $even zero = k
    $even (suc n) = $odd n
    pub $odd : ℕ → ℕ
    $odd zero = zero
    $odd (suc n) = $even n

  pub $at : $add zero ≡ k
  unfolding $add
  $at = refl

  pub $by : $even zero ≡ $even zero
  $by = unfold $even in refl {x = k}

add : ℕ → ℕ
add n = step n
  where
    step : ℕ → ℕ
    step m = X$add m m

after : X$add zero zero ≡ zero
unfolding X$add
after = refl

too : X$odd zero (suc zero) ≡ zero
unfolding X$even
too = refl
",
    );
    for name in ["X.add.@where.step", "@{X.add}", "@{X.even,X.odd}", "@{add}"] {
        assert!(print.contains(name), "{name}: {print}");
    }
}

#[test]
fn what_is_derived_for_a_type_is_named_below_it() {
    let print = as_its_twin(
        "mod X (A : Type 0) where
  pub data $L : Type 0 where
    $nil : $L
    $cons : A → $L → $L

  mutual
    pub data $E : Type 0 where
      $ez : $E
      $es : $O → $E
    pub data $O : Type 0 where
      $os : $E → $O

  pub data $C : Type 0 where
    $base : $C
    $loop : (i : 𝕀) → $C [ i = 0 ↦ $base | i = 1 ↦ $base ]

  pub record $R : Type 0 where
    pub it : $L
    pub same : it ≡ it

  pub $len : $L → ℕ
  $len $nil = zero
  $len ($cons _ l) = suc ($len l)

  pub $two : $L → ℕ
  $two $nil = zero
  $two ($cons _ $nil) = zero
  $two ($cons _ ($cons _ l)) = suc ($two l)

  pub $below : $L → Type 0
  $below l = $L.Below {0} (λ _. ℕ) l

  abbrev $mk : $L → $R
  $mk l = record { it = l; same = refl }

  open $mk $nil use it

  pub $opened : $L
  $opened = it

