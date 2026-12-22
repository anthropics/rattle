





































































        .for_each(|(name, term)| fields.push(name, term));
        // The second statement is below the first, in the author's file.
        assert_refused(check(module, ""), IMPORT, "doesn't export");
        assert_refused(check_value(nested(unbound), 0), 0, "isn't bound");
        assert_refused(result, LATER_SNIPPET, "in scope");
        assert_refused(result, SNIPPET, "in scope");
        assert_value(call("after", [ty, Term::Innermost(0)]), GIVEN);
        assert_value(nested(Term::Innermost(3 - number)), value);
        assert_value(nested(Term::Local(number)), value);
        assert_value(plus(number, Term::Innermost(0)), 1 + GIVEN);
        assert_value(Term::snippet(&text, column, SNIPPET, ""), 2 * GIVEN);
        call("at", [Term::lambda("x", Term::Innermost(0)), one()]),
        call("at_point", [by_cases(one(), one())]),
        check(module, "")
        check(module, "")
        check(module, "")
        check_twice(text, &[SNIPPET, LATER_SNIPPET], import).unwrap();
        files
        files.add("Lib.antt", text, location_id);
        let body = let_number("$n", 1, snippet(&text));
        let first = Term::snippet("Type l", 0, SNIPPET, "l");
        let indent = " ".repeat(column + "do ".len());
        let later = Term::snippet(text, 0, LATER_SNIPPET, "");
        let mut files = Files::default();
        let mut module = in_turn(natural, snippet(text), later);
        let mut module = in_turn(|| Term::UniverseAboveLevel(1), first, second);
        let mut module = Module::default();
        let mut module = Module::default();
        let result = check_twice(text, &[LATER_SNIPPET], import);
        let result = check_twice(text, &[SNIPPET], import);
        let second = Term::snippet("Type l", 0, LATER_SNIPPET, later);
        let text = format!("do let a = given\n{indent}a + a");
        let text = format!("elim $n [ {pattern} ↦ 0 | _ ↦ 1 ]");
        let_number("x", 1, Term::Innermost(0)),
        module.define("it", natural(), body, false, 0);
        module.define("it", natural(), snippet(item), false, 0);
        module.import_line(SNIPPET, &format!("from Helpers use {item}"), "", IMPORT);
        module.take_level();
        module.use_module(path("Prim.Native.Nat"));
        return Ok(());
        served.iter().for_each(|id| import(&mut module, *id));
        Term::let_instance(setting, helper("limit")),
        Term::pi("x", natural(), natural()),
        Term::RecordType(two_fields()),
        Term::Telescope(two_fields()),
    // Here the innermost variable is still `given`.
    ];
    ];
    arguments.into_iter().fold(helper(function), Term::apply)
    assert!(error.message().contains(words), "{error:?}");
    assert_eq!(error.location_id(), at, "{error:?}");
    assert_refused(matching("Nat.suc $n"), SNIPPET, "match anything");
    assert_refused(result, USER_FILE, "expected type");
    assert_refused(with_name(""), LATER_SNIPPET, "not a level parameter");
    assert_value(call("a_of", [record]), 1);
    assert_value(call("at_point", [cases()]), GIVEN);
    assert_value(call("at_sides", [cases(), a, b]), 1);
    assert_value(call("first", [pair]), 1);
    assert_value(nested(snippet("x + given")), 3 + GIVEN);
    assert_value(nested(Term::variable("x")), 3);
    assert_value(or_two(call("missing", [Term::Number(1)])), 2);
    assert_value(or_two(call("same", [Term::Number(1)])), 1);
    assert_value(or_two(helper("hidden")), 2);
    assert_value(or_two(helper("missing")), 2);
    assert_value(or_two(helper("seven")), 7);
    assert_value(or_two(Term::Number(1)), 1);
    assert_value(Term::let_instance(setting(5), helper("limit")), 5);
    assert_value(Term::let_instance(setting(6), limit), 6);
    assert_value(Term::LevelNumber(Level::number(0)), 1);
    assert_value(Term::LevelNumber(Level::number(2)), 3);
    assert_value(Term::LevelNumber(logic), 0);
    assert_value(Term::Local(0), GIVEN);
    assert_value(Term::number(1, 2), (1 << 64) + 2);
    assert_value(Term::number(u64::MAX, u64::MAX), u128::MAX);
    assert_value(Term::project(both(), "a"), 1);
    assert_value(Term::project(both(), "b"), 2);
    check(module, &format!("from Own use it\nfrom Prelude use ℕ\n{claim}"))
    check_value(term, value).unwrap();
    Err(report.error(0))
    fields
    for (number, value) in [GIVEN, 1, 2, 3].into_iter().enumerate() {
    for (text, import) in [("seven", item as fn(&mut Module, u32)), ("h.seven", whole)] {
    for column in [0, 8] {
    for item in ["hidden", "find"] {
    for number in numbers {
    for ty in types {
    for unbound in [Term::Local(4), Term::Innermost(4), Term::variable("y")] {
    if report.is_accepted() {
    is_a_type(Term::pi("a", shape(), of_shape())).unwrap();
    is_a_type(Term::RecordType(fields([("a", shape()), ("b", of_number())]))).unwrap();
    is_a_type(Term::Telescope(fields([("a", shape()), ("b", of_shape())]))).unwrap();
    let (a, b) = (Term::Number(1), Term::Number(2));
    let (process, thread) = (std::process::id(), std::thread::current().id());
    let both = || call("both", [Term::Number(1), Term::Number(2)]);
    let cache = std::env::temp_dir().join(format!("antt-terms-{process}-{thread:?}"));
    let cases = fields([("sides", sides), ("point", point)]);
    let cases = || by_cases(Term::Innermost(0), Term::Innermost(1));
    let check_twice = |text, served: &[u32], import: fn(&mut Module, u32)| {
    let cited = Term::global(path("Own"), "first");
    let claim = format!("holds : Id ℕ (it {GIVEN}) {value}\nholds = refl\n");
    let error = result.unwrap_err();
    let is_a_type = |ty| check_value(call("after", [ty, Term::Number(0)]), 0);
    let item = |module: &mut Module, id| module.import_line(id, "from Helpers use seven", "", IMPORT);
    let library = |text: &str, location_id| {
    let limit = Term::project(Term::Innermost(0), "limit");
    let matching = |pattern: &str| {
    let mut fields = Fields::default();
    let mut logic = Level::default();
    let mut module = Module::default();
    let mut module = Module::default();
    let mut path = Path::default();
    let mut project = Project::default();
    let nested = |term| let_number("x", 1, let_number("_", 2, let_number("x", 3, term)));
    let numbers = [
    let of_number = || call("OfNumber", [Term::Innermost(0)]);
    let of_shape = || call("OfShape", [Term::Innermost(0)]);
    let one = || Term::Number(1);
    let or_two = |first| Term::or_else(first, Term::Number(2));
    let pair = Term::pair(Term::Number(1), Term::Number(2));
    let plus = Term::global(path("Prelude"), "◌+◌");
    let record = Term::Record(fields([("b", Term::Number(2)), ("a", Term::Number(1))]));
    let report = antt_facade::check(project, cache.to_str().unwrap(), 2);
    let result = check_value(Term::Local(0), GIVEN + 1);
    let setting = call("setting", [one()]);
    let setting = |limit| call("setting", [Term::Number(limit)]);
    let shape = || helper("Shape");
    let sides = Term::lambda("a", Term::lambda("b", sides));
    let two_fields = || fields([("a", natural()), ("b", natural())]);
    let ty = Term::pi("given", natural(), natural());
    let types = [
    let whole = |module: &mut Module, id| module.import_line(id, "use Helpers as h", "", IMPORT);
    let with_name = |later| {
    list.into_iter()
    logic.raise_to_logic(0);
    matching("Nat.suc _").unwrap();
    module
    module.define("first", ty(), first, false, 0);
    module.define("it", ty, Term::lambda("given", term), false, 0);
    module.define("second", ty(), Term::let_in("_", cited, second), false, 0);
    module.open(path("Prelude"));
    name.split('.').for_each(|part| path.push(part));
    path
    project.add_files(&path("Helpers"), library(HELPERS, 2));
    project.add_files(&path("Prelude"), library(PRELUDE, 1));
    project.add_files(&path("User"), library(file, USER_FILE));
    project.add_module(&path("Own"), module);
    Term::apply(Term::apply(plus, a), b)
    Term::cases(path("Helpers"), cases)
    Term::global(path("Helpers"), item)
    Term::global(path("Prelude"), "ℕ")
    Term::let_in(name, call("same", [Term::Number(value)]), body)
    Term::snippet(text, 0, SNIPPET, "")
    with_name("l").unwrap();
    }
    }
    }
    }
    }
    }
    }
    }
    };
    };
    };
    };
  point : Shape
  pub limit : ℕ
  sides : ℕ → ℕ → Shape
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
#[test]
#[test]
#[track_caller]
#[track_caller]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What each form of generated term means, and what a snippet sees around it.
/// A `let` has no type, so its value is a call, which has one.
/// A module with two definitions of this type. The second cites the first, so it is read later.
/// Checks that the term computes to `value`.
/// Checks the module as `Own`, and a file above it.
/// The value of the variable `given`, which is bound around each term that is computed.
a_of it = it.a
abbrev pub a_of : record { a : ℕ; b : ℕ } → ℕ
abbrev pub after : Type 0 → ℕ → ℕ
abbrev pub at : (ℕ → ℕ) → ℕ → ℕ
abbrev pub at_point : (Shape → ℕ) → ℕ
abbrev pub at_sides : (Shape → ℕ) → ℕ → ℕ → ℕ
abbrev pub both : ℕ → ℕ → record { a : ℕ; b : ℕ }
abbrev pub first : ℕ × ℕ → ℕ
abbrev pub limit : ⦃it : Setting⦄ → ℕ
abbrev pub OfNumber : ℕ → Type 0
abbrev pub OfShape : Shape → Type 0
abbrev pub same : ℕ → ℕ
abbrev pub setting : ℕ → Setting
abbrev pub seven : ℕ
after _ a = a
at function a = function a
at_point function = function point
at_sides function a b = function (sides a b)
both a b = record { a = a; b = b }
const GIVEN: u128 = 100;
const HELPERS: &str = "from Prim.Native.Nat use ℕ, ◌+◌
const IMPORT: u32 = 9;
const LATER_SNIPPET: u32 = 8;
const PRELUDE: &str = "pub from Prim.Native.Nat use ℕ, ◌+◌\n";
const SNIPPET: u32 = 7;
const USER_FILE: u32 = 3;
first pair = pair.0
fn a_binder_ends_with_its_term() {
fn a_case_binds_only_its_own_variables() {
fn a_fallback_stands_only_for_a_missing_item() {
fn a_field_is_found_by_its_name() {
fn a_later_type_sees_the_binders_of_a_function_type_and_a_telescope() {
fn a_level_has_a_number() {
fn a_macros_variable_is_refused_in_a_pattern() {
fn a_name_for_the_level_serves_only_its_snippet() {
fn a_number_has_two_halves() {
fn a_pair_keeps_its_order() {
fn a_snippets_lines_line_up_with_its_column() {
fn a_variable_is_found_by_either_number_or_by_its_name() {
fn a_wrong_value_is_refused() {
fn an_import_serves_only_its_snippet() {
fn an_instance_is_found_in_the_body_of_its_let() {
fn assert_refused(result: Result<(), Error>, at: u32, words: &str) {
fn assert_value(term: Term, value: u128) {
fn by_cases(point: Term, sides: Term) -> Term {
fn call<const N: usize>(function: &str, arguments: [Term; N]) -> Term {
fn check(mut module: Module, file: &str) -> Result<(), Error> {
fn check_value(term: Term, value: u128) -> Result<(), Error> {
fn fields<const N: usize>(list: [(&str, Term); N]) -> Fields {
fn helper(item: &str) -> Term {
fn in_turn(ty: fn() -> Term, first: Term, second: Term) -> Module {
fn let_number(name: &str, value: u128, body: Term) -> Term {
fn natural() -> Term {
fn neither_a_private_item_nor_a_renamed_tactic_is_imported() {
fn path(name: &str) -> Path {
fn plus(a: Term, b: Term) -> Term {
fn snippet(text: &str) -> Term {
hidden : ℕ
hidden = 8
limit ⦃it⦄ = it.limit
OfNumber _ = Unit
OfShape _ = Unit
pub data Shape : Type 0 where
pub from Prim use search as find
pub record Setting : Type 0 where
same a = a
setting a = record { limit = a }
seven = 7
use antt_facade::Error;
use antt_facade::Fields;
use antt_facade::Files;
use antt_facade::Level;
use antt_facade::Module;
use antt_facade::Path;
use antt_facade::Project;
use antt_facade::Term;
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
