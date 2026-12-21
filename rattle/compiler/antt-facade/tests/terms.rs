// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What each form of generated term means, and what a snippet sees around it.

use antt_facade::Error;
use antt_facade::Fields;
use antt_facade::Files;
use antt_facade::Level;
use antt_facade::Module;
use antt_facade::Path;
use antt_facade::Project;
use antt_facade::Term;

const PRELUDE: &str = "pub from Prim.Native.Nat use ℕ, ◌+◌\n";

const HELPERS: &str = "from Prim.Native.Nat use ℕ, ◌+◌
pub from Prim use search as find

pub data Shape : Type 0 where
  point : Shape
  sides : ℕ → ℕ → Shape

pub record Setting : Type 0 where
  pub limit : ℕ

abbrev pub seven : ℕ
seven = 7

hidden : ℕ
hidden = 8

abbrev pub same : ℕ → ℕ
same a = a

abbrev pub first : ℕ × ℕ → ℕ
first pair = pair.0

abbrev pub both : ℕ → ℕ → record { a : ℕ; b : ℕ }
both a b = record { a = a; b = b }

abbrev pub a_of : record { a : ℕ; b : ℕ } → ℕ
a_of it = it.a

abbrev pub at : (ℕ → ℕ) → ℕ → ℕ
at function a = function a

abbrev pub at_sides : (Shape → ℕ) → ℕ → ℕ → ℕ
at_sides function a b = function (sides a b)

abbrev pub at_point : (Shape → ℕ) → ℕ
at_point function = function point

abbrev pub after : Type 0 → ℕ → ℕ
after _ a = a

abbrev pub setting : ℕ → Setting
setting a = record { limit = a }

abbrev pub limit : ⦃it : Setting⦄ → ℕ
limit ⦃it⦄ = it.limit

abbrev pub OfNumber : ℕ → Type 0
OfNumber _ = Unit

abbrev pub OfShape : Shape → Type 0
OfShape _ = Unit
";

/// The value of the variable `given`, which is bound around each term that is computed.
const GIVEN: u128 = 100;

const USER_FILE: u32 = 3;
const SNIPPET: u32 = 7;
const LATER_SNIPPET: u32 = 8;
const IMPORT: u32 = 9;

fn path(name: &str) -> Path {
    let mut path = Path::default();
    name.split('.').for_each(|part| path.push(part));
    path
}

fn helper(item: &str) -> Term {
    Term::global(path("Helpers"), item)
}

fn natural() -> Term {
    Term::global(path("Prelude"), "ℕ")
}

fn call<const N: usize>(function: &str, arguments: [Term; N]) -> Term {
    arguments.into_iter().fold(helper(function), Term::apply)
}

fn plus(a: Term, b: Term) -> Term {
    let plus = Term::global(path("Prelude"), "◌+◌");
    Term::apply(Term::apply(plus, a), b)
}

/// A `let` has no type, so its value is a call, which has one.
fn let_number(name: &str, value: u128, body: Term) -> Term {
    Term::let_in(name, call("same", [Term::Number(value)]), body)
}

fn snippet(text: &str) -> Term {
    Term::snippet(text, 0, SNIPPET, "")
}

fn fields<const N: usize>(list: [(&str, Term); N]) -> Fields {
    let mut fields = Fields::default();
    list.into_iter()
        .for_each(|(name, term)| fields.push(name, term));
    fields
}

/// Checks the module as `Own`, and a file above it.
fn check(mut module: Module, file: &str) -> Result<(), Error> {
    let library = |text: &str, location_id| {
        let mut files = Files::default();
        files.add("Lib.antt", text, location_id);
        files
    };
    module.open(path("Prelude"));

    let mut project = Project::default();
    project.add_files(&path("Prelude"), library(PRELUDE, 1));
    project.add_files(&path("Helpers"), library(HELPERS, 2));
    project.add_module(&path("Own"), module);
    project.add_files(&path("User"), library(file, USER_FILE));

    let (process, thread) = (std::process::id(), std::thread::current().id());
    let cache = std::env::temp_dir().join(format!("antt-terms-{process}-{thread:?}"));
    let report = antt_facade::check(project, cache.to_str().unwrap(), 2);
    if report.is_accepted() {
        return Ok(());
    }
    Err(report.error(0))
}

/// Checks that the term computes to `value`.
fn check_value(term: Term, value: u128) -> Result<(), Error> {
    let mut module = Module::default();
    let ty = Term::pi("given", natural(), natural());
    module.define("it", ty, Term::lambda("given", term), false, 0);

    let claim = format!("holds : Id ℕ (it {GIVEN}) {value}\nholds = refl\n");
    check(module, &format!("from Own use it\nfrom Prelude use ℕ\n{claim}"))
}

#[track_caller]
fn assert_value(term: Term, value: u128) {
    check_value(term, value).unwrap();
}

#[track_caller]
fn assert_refused(result: Result<(), Error>, at: u32, words: &str) {
    let error = result.unwrap_err();
    assert!(error.message().contains(words), "{error:?}");
    assert_eq!(error.location_id(), at, "{error:?}");
}

#[test]
fn a_wrong_value_is_refused() {
    assert_value(Term::Local(0), GIVEN);
    let result = check_value(Term::Local(0), GIVEN + 1);
    assert_refused(result, USER_FILE, "expected type");
}

#[test]
fn a_number_has_two_halves() {
    assert_value(Term::number(1, 2), (1 << 64) + 2);
    assert_value(Term::number(u64::MAX, u64::MAX), u128::MAX);
}

#[test]
fn a_level_has_a_number() {
    let mut logic = Level::default();
    logic.raise_to_logic(0);

    assert_value(Term::LevelNumber(logic), 0);
    assert_value(Term::LevelNumber(Level::number(0)), 1);
    assert_value(Term::LevelNumber(Level::number(2)), 3);
}

#[test]
