// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an author's import may do to a snippet.

use antt_facade::Files;
use antt_facade::Module;
use antt_facade::Path;
use antt_facade::Project;
use antt_facade::Term;

const PRELUDE: &str = "pub from Prim.Native.Nat use ℕ, ◌+◌, ◌≤◌

abbrev pub one : ℕ
one = 1
";

const SPECS: &str = "pub from Prim.Native.Nat use ℕ, ◌≤◌

pub data Light : Type 0 where
  red : Light
  green : Light

abbrev pub seven : ℕ
seven = 7

abbrev pub Any : ℕ → Type 0
Any _ = Unit

infix 4 ◌≈◌
abbrev pub ◌≈◌ : ℕ → ℕ → Type 0
◌≈◌ _ _ = Unit

infix 4 ◌≤◌+◌
abbrev pub ◌≤◌+◌ : ℕ → ℕ → ℕ → Type 0
◌≤◌+◌ _ _ _ = Unit

pub record Limit (A : Type 0) : Type 0 where
  pub most : ℕ

abbrev pub Fits : ⦃limit : Limit ℕ⦄ → ℕ → Type 0
Fits ⦃limit⦄ n = n ≈ limit.most

instance pub small : Limit ℕ
small = record { most = 5 }

instance pub large : Limit ℕ
large = record { most = 9 }

instance pub of_pair : {A : Type 0} → Limit (A × A)
of_pair = record { most = 2 }

instance pub at_level {u} : Unit {u}
at_level = tt
";

const LEVELS: &str = "mod Levels {ℓ} where

pub data Boxed : Type ℓ where
  red : Boxed

abbrev pub Has : Type ℓ → Type 0
Has _ = Unit

infix 4 ◌≈◌
abbrev pub ◌≈◌ : Type ℓ → Type ℓ → Type 0
◌≈◌ _ _ = Unit
";

const TERMS: &str = "from Prim.Native.Nat use ℕ, ◌≤◌
mod Terms {ℓ} (A : Type ℓ) (most : ℕ) where

abbrev pub limit : ℕ
limit = most

abbrev pub Given : Type ℓ
Given = A

abbrev pub Holds : A → Type 0
Holds _ = Unit

abbrev pub Within : (n : ℕ) → n ≤ most → Type 0
Within _ _ = Unit

infix 4 ◌≈◌
abbrev pub ◌≈◌ : A → A → Type 0
◌≈◌ _ _ = Unit
";

const SNIPPET: u32 = 7;
const IMPORT: u32 = 8;
const OTHER_SNIPPET: u32 = 9;

fn path(name: &str) -> Path {
    let mut path = Path::default();
    name.split('.').for_each(|part| path.push(part));
    path
}

/// Checks that `text` is a type, given `T x : Type 0`, under a generic that is also called `T`. The name `later` is withheld.
fn check(text: &str, import: impl FnOnce(&mut Module)) -> Result<(), (u32, String)> {
    let mut module = Module::default();
    module.open(path("Prelude"));
    module.use_module(path("Specs"));

    let (mut ty, mut body) = (Term::Universe(0), Term::snippet(text, 4, SNIPPET, ""));
    for name in ["x", "T", "T.1"] {
        ty = Term::pi(name, Term::Universe(0), ty);
        body = Term::lambda(name, body);
    }
    module.define("It", ty, body, false, 0);
    module.withhold(SNIPPET, "later");
    import(&mut module);

    let mut project = Project::default();
    for (id, name, text) in [
        (1, "Prelude", PRELUDE),
        (2, "Specs", SPECS),
        (3, "Levels", LEVELS),
        (4, "Terms", TERMS),
    ] {
        let mut files = Files::default();
        files.add("Lib.antt", text, id);
        project.add_files(&path(name), files);
    }
    project.add_module(&path("Own"), module);

    let (process, thread) = (std::process::id(), std::thread::current().id());
    let cache = std::env::temp_dir().join(format!("antt-imports-{process}-{thread:?}"));
    let report = antt_facade::check(project, cache.to_str().unwrap(), 2);
    if report.is_accepted() {
        return Ok(());
    }
    let error = report.error(0);
    Err((error.location_id(), error.message().to_string()))
}

fn with_lines(lines: &[&str], text: &str) -> Result<(), (u32, String)> {
    with_generics("", lines, text)
}

fn with_generics(generics: &str, lines: &[&str], text: &str) -> Result<(), (u32, String)> {
    check(text, |module| {
        for (location_id, line) in (IMPORT..).zip(lines) {
            module.import_line(SNIPPET, line, generics, location_id);
        }
    })
}

fn with_items(items: &str, text: &str) -> Result<(), (u32, String)> {
    with_lines(&[&format!("from Specs use {items}")], text)
}

fn with_module(from: &str, name: &str, text: &str) -> Result<(), (u32, String)> {
    with_lines(&[&format!("use {from} as {name}")], text)
}

#[track_caller]
fn assert_refused(result: Result<(), (u32, String)>, at: u32, words: &str) {
    let (location_id, message) = result.unwrap_err();
    assert!(message.contains(words), "{message}");
    assert_eq!(location_id, at, "{message}");
}

#[test]
fn it_brings_items_and_modules() {
    with_items("Any as Fine, red, seven, ◌≈◌, ◌≤◌", "Fine seven × one ≈ 2").unwrap();
    with_module("Prelude", "own", "Specs.Any own.one").unwrap();
    with_items("Any as any?", "any? one").unwrap();
}

#[test]
fn it_brings_an_instance() {
    with_items("Fits, small", "Fits one").unwrap();
    with_items("Fits, at_level, of_pair, small", "Fits one").unwrap();

    assert_refused(with_items("Fits", "Fits one"), SNIPPET, "no instance");
    for items in ["Fits, large, small", "Fits, large, small as x"] {
        assert_refused(with_items(items, "Fits one"), SNIPPET, "two instances");
    }
}

#[test]
fn an_instance_serves_no_other_snippet() {
    let result = check("Fits one", |module| {
        module.import_line(SNIPPET, "from Specs use Fits, small", "", IMPORT);
        let body = Term::snippet("Specs.Fits one", 4, OTHER_SNIPPET, "");
        let body = Term::apply(Term::global(path("Own"), "It"), body);
        module.define("Later", Term::Universe(0), body, false, 0);
    });
    assert_refused(result, OTHER_SNIPPET, "no instance");
}

#[test]
fn it_gives_levels_to_a_module() {
    let items = "from Levels {(0 ⊔ 0) + 1} use Has, ◌≈◌";
    with_lines(&[items], "Has (Type 0) × Type 0 ≈ Type 0").unwrap();
    with_lines(&[items], "Has (Type 1)").unwrap_err();

    let module = "use Levels {1} as at_one";
    with_lines(&[module, module], "at_one.Has (Type 0)").unwrap();
    with_lines(&[module], "at_one.Has (Type 1)").unwrap_err();
}

#[test]
fn it_gives_terms_to_a_module() {
    let items = "from Terms ℕ (one + 1) use Within, ◌≈◌";
