





































































            assert_refused(result, IMPORT + 1, "already has a meaning");
            let mut passing = Module::default();
            let result = with_lines(&lines, "Unit");
            module.import_line(SNIPPET, line, generics, location_id);
            passing.pass_on(path("Low"), "Light");
            project.add_module(&path("Middle"), passing);
            project.mark_indirect(&path("Low"));
        "",
        "Any as IsProp",
        "Any as one◌",
        "Any as ¬◌",
        "from A .. use b",
        "from A from B use *",
        "from A use *",
        "from A use B.c",
        "from A {_} use b",
        "from A-b use c",
        "from Terms ℕ (let it : ℕ = _ in it) use Within",
        "from Terms ℕ _ use Within",
        "from Terms ℕ Prim.search use Within",
        "from Terms ℕ use Within",
        "mod A",
        "pub from A use b",
        "seven as n, Any as n",
        "seven as one",
        "seven as result",
        "seven as result?",
        "seven as Specs",
        "unfoldable pub from A use b",
        "use A.{B.{c}}",
        "use A\nuse B",
        "◌≤◌+◌",
        ("seven as n-1", "import it `as n_1`"),
        ("seven as one", "from the prelude"),
        ("seven as Own", "as a library"),
        ("seven as Specs", "as a module"),
        ("◌≈◌ as ◌+◌", "import its module"),
        (1, "Prelude", PRELUDE),
        (2, "Specs", SPECS),
        (3, "Levels", LEVELS),
        (4, "Terms", TERMS),
        ["from Levels {1} use Has", "from Levels use Has"],
        ["from Levels {1} use Has", "from Levels {2} use Has"],
        ["from Levels {1} use Has", "use Specs as Has"],
        ["from Levels {1} use red", "from Specs use red"],
        ["from Levels {1} use ◌≈◌", "from Specs use ◌≈◌"],
        ["use Levels {1} as it", "use Levels {2} as it"],
        assert!(with_lines(&[line], text).is_err(), "{line}");
        assert_eq!(antt_facade::names_in_import(text).count(), 0, "{text}");
        assert_refused(check(text, |_| {}), SNIPPET, "rename this variable");
        assert_refused(result, IMPORT, "already has a meaning");
        assert_refused(result, IMPORT, "already has a meaning");
        assert_refused(result, IMPORT, "already has a meaning");
        assert_refused(with_items(items, "Fits one"), SNIPPET, "two instances");
        assert_refused(with_items(items, "Unit"), IMPORT, "already has a meaning");
        assert_refused(with_items(items, "Unit"), IMPORT, words);
        body = Term::lambda(name, body);
        files.add("Lib.antt", text, 1);
        files.add("Lib.antt", text, id);
        for (location_id, line) in (IMPORT..).zip(lines) {
        for lines in [lines, [lines[1], lines[0]]] {
        if name == "Low" {
        let body = Term::apply(Term::global(path("Own"), "It"), body);
        let body = Term::snippet("Specs.Fits one", 4, OTHER_SNIPPET, "");
        let mut files = Files::default();
        let mut files = Files::default();
        let result = with_items(&format!("seven as {name}"), "Unit");
        let result = with_module("Prelude", name, "Unit");
        let result = with_module("Specs", name, "Unit");
        module.define("Later", Term::Universe(0), body, false, 0);
        module.import_line(SNIPPET, "from Specs use Fits, small", "", IMPORT);
        project.add_files(&path(name), files);
        project.add_files(&path(name), files);
        return Ok(());
        ty = Term::pi(name, Term::Universe(0), ty);
        }
        }
        }
    // The snippet has a variable `x`, and `later` is withheld from it.
    // These don't use it.
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    antt_facade::check(project, cache.to_str().unwrap(), 2).is_accepted()
    assert!(!accepts_above_indirect("from Low use Light\n", "Middle"));
    assert!(!accepts_above_indirect("from Middle use Light\n", "Low"));
    assert!(accepts_above_indirect("from Middle use Light\n", "Middle"));
    assert!(message.contains(words), "{message}");
    assert_eq!((names.count(), names.get(0), names.get(2)), (3, "A.b", "m"));
    assert_eq!(location_id, at, "{message}");
    assert_refused(result, IMPORT, "takes no terms");
    assert_refused(result, OTHER_SNIPPET, "no instance");
    assert_refused(result, SNIPPET, "not in scope");
    assert_refused(result, SNIPPET, "rename it");
    assert_refused(with_generics("T.2", &holds, "Given"), SNIPPET, "isn't in scope");
    assert_refused(with_items("eight", "Unit"), IMPORT, "doesn't export");
    assert_refused(with_items("Fits", "Fits one"), SNIPPET, "no instance");
    assert_refused(with_items("red as stop", "Unit"), IMPORT, "declared name");
    assert_refused(with_items("red as x", "Unit"), IMPORT, "declared name");
    assert_refused(with_items("seven as n-1", "Unit"), IMPORT, "mixes words");
    assert_refused(with_lines(&[proving], "limit ≤ 1"), IMPORT, "`cc`");
    assert_refused(with_lines(&holds, "Given"), IMPORT, "not in scope");
    assert_refused(with_module("Prim", "p", "Unit"), IMPORT, "can't import");
    assert_refused(with_module("Specs.No", "no", "Unit"), IMPORT, "Specs.No");
    check("(Prim : ℕ) → (Own : ℕ × ℕ) → Prim ≤ Own.0", |_| {}).unwrap();
    check(text, |module| {
    Err((error.location_id(), error.message().to_string()))
    for (id, name, text) in [
    for (items, words) in [
    for (name, text) in [("Low", SPECS), ("Own", file)] {
    for items in [
    for items in ["Fits, large, small", "Fits, large, small as x"] {
    for line in [
    for lines in [
    for name in ["Prelude", "Own", "Prim"] {
    for name in ["Specs", "one", "Unit"] {
    for name in ["x", "T", "T.1"] {
    for text in [
    for text in ["(Prim : ℕ × ℕ) → Prim.0 ≤ 1", "(«Prim» : ℕ × ℕ) → Prim.0 ≤ 1"] {
    if report.is_accepted() {
    import(&mut module);
    let (location_id, message) = result.unwrap_err();
    let (mut ty, mut body) = (Term::Universe(0), Term::snippet(text, 4, SNIPPET, ""));
    let (process, thread) = (std::process::id(), std::thread::current().id());
    let body = Term::snippet("Light", 4, SNIPPET, "");
    let cache = std::env::temp_dir().join(format!("antt-imports-{process}-{thread:?}"));
    let cache = std::env::temp_dir().join(format!("antt-indirect-{}", std::process::id()));
    let chain = ["from Terms ℕ 5 use limit", "from Terms ℕ limit use Within"];
    let error = report.error(0);
    let hidden = ["from Specs use seven as x, seven as later", "from Terms ℕ (x + later) use Within"];
    let holds = ["from Terms «T» 0 use Given, Holds"];
    let items = "from Levels {(0 ⊔ 0) + 1} use Has, ◌≈◌";
    let items = "from Terms ℕ (one + 1) use Within, ◌≈◌";
    let line = "\n  -- é\n  from\n    Terms ℕ (do ℕ.suc\n                  3) use Within\n";
    let module = "\n  use Terms {0} T\n    Specs.seven as at_T\n";
    let module = "use Levels {1} as at_one";
    let mut module = Module::default();
    let mut module = Module::default();
    let mut path = Path::default();
    let mut project = Project::default();
    let mut project = Project::default();
    let names = antt_facade::names_in_import("\n  from A.«b» {m + 1, 0} use\n    c, -- d\n");
    let proving = "from Terms ℕ (let it : one ≤ one = cc in 0) use limit";
    let report = antt_facade::check(project, cache.to_str().unwrap(), 2);
    let result = check("(«r#type» : ℕ) → «r#type» ≤ 1", |_| {});
    let result = check("Fits one", |module| {
    let result = with_items("Any, seven as later", "Any later");
    let result = with_lines(&["from Specs 1 use Any"], "Any 1");
    let text = "(n : ℕ) (it : n ≤ 3) → Within n it";
    module.define("It", Term::Universe(0), body, false, 0);
    module.define("It", ty, body, false, 0);
    module.import_line(SNIPPET, &format!("from {imported} use Light"), "", IMPORT);
    module.open(path("Prelude"));
    module.use_module(path("Specs"));
    module.withhold(SNIPPET, "later");
    name.split('.').for_each(|part| path.push(part));
    path
    project.add_module(&path("Own"), module);
    project.add_module(&path("Top"), module);
    with_generics("", lines, text)
    with_generics("T.1", &[module], "(a : at_T.Given) → at_T.Holds a").unwrap();
    with_generics("T.1", &holds, "(a : T) → Holds a").unwrap_err();
    with_generics("T.1", &holds, "let T = ℕ in (a : Given) → Holds a").unwrap();
    with_items("Any as any?", "any? one").unwrap();
    with_items("Any as Fine, red, seven, ◌≈◌, ◌≤◌", "Fine seven × one ≈ 2").unwrap();
    with_items("Any as x◌", "x").unwrap();
    with_items("Fits, at_level, of_pair, small", "Fits one").unwrap();
    with_items("Fits, small", "Fits one").unwrap();
    with_items("seven as x", "x").unwrap();
    with_lines(&["from Terms T 0 use Holds as x"], "x").unwrap();
    with_lines(&[&format!("from Specs use {items}")], text)
    with_lines(&[&format!("use {from} as {name}")], text)
    with_lines(&[items], "(n : ℕ) (it : n ≤ 2) → Within n it × n ≈ n").unwrap();
    with_lines(&[items], "(n : ℕ) (it : n ≤ 3) → Within n it").unwrap_err();
    with_lines(&[items], "Has (Type 0) × Type 0 ≈ Type 0").unwrap();
    with_lines(&[items], "Has (Type 1)").unwrap_err();
    with_lines(&[line], "(n : ℕ) (it : n ≤ 4) → Within n it").unwrap();
    with_lines(&[module, module], "at_one.Has (Type 0)").unwrap();
    with_lines(&[module], "at_one.Has (Type 1)").unwrap_err();
    with_lines(&chain, "(n : ℕ) (it : n ≤ 5) → Within n it").unwrap();
    with_lines(&hidden, "(n : ℕ) (it : n ≤ 14) → Within n it").unwrap();
    with_lines(&holds, "(Holds : ℕ) → Holds ≤ 1 {- Holds -}").unwrap();
    with_module("Prelude", "own", "Specs.Any own.one").unwrap();
    with_module("Prelude", "Prelude", "Unit").unwrap();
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
    })
    });
  green : Light
  pub most : ℕ
  red : Boxed
  red : Light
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
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[track_caller]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What an author's import may do to a snippet.
/// Checks a file and a generated module, above a library that passes on part of an indirect one.
/// Checks that `text` is a type, given `T x : Type 0`, under a generic that is also called `T`. The name `later` is withheld.
abbrev pub Any : ℕ → Type 0
abbrev pub Fits : ⦃limit : Limit ℕ⦄ → ℕ → Type 0
abbrev pub Given : Type ℓ
abbrev pub Has : Type ℓ → Type 0
abbrev pub Holds : A → Type 0
abbrev pub limit : ℕ
abbrev pub one : ℕ
abbrev pub seven : ℕ
abbrev pub Within : (n : ℕ) → n ≤ most → Type 0
abbrev pub ◌≈◌ : A → A → Type 0
abbrev pub ◌≈◌ : Type ℓ → Type ℓ → Type 0
abbrev pub ◌≈◌ : ℕ → ℕ → Type 0
abbrev pub ◌≤◌+◌ : ℕ → ℕ → ℕ → Type 0
Any _ = Unit
at_level = tt
const IMPORT: u32 = 8;
const LEVELS: &str = "mod Levels {ℓ} where
const OTHER_SNIPPET: u32 = 9;
const PRELUDE: &str = "pub from Prim.Native.Nat use ℕ, ◌+◌, ◌≤◌
const SNIPPET: u32 = 7;
const SPECS: &str = "pub from Prim.Native.Nat use ℕ, ◌≤◌
const TERMS: &str = "from Prim.Native.Nat use ℕ, ◌≤◌
Fits ⦃limit⦄ n = n ≈ limit.most
fn a_missing_name_is_reported_at_the_import() {
fn a_name_at_given_levels_has_no_second_meaning() {
fn a_name_of_the_source_hides_it() {
fn a_raw_name_is_refused() {
fn a_refusal_says_what_has_the_name() {
fn a_snippet_does_not_choose_its_terms() {
fn accepts_above_indirect(file: &str, imported: &str) -> bool {
fn an_instance_serves_no_other_snippet() {
fn assert_refused(result: Result<(), (u32, String)>, at: u32, words: &str) {
fn check(text: &str, import: impl FnOnce(&mut Module)) -> Result<(), (u32, String)> {
fn it_brings_an_instance() {
fn it_brings_items_and_modules() {
fn it_changes_no_meaning() {
fn it_gives_levels_to_a_module() {
fn it_gives_terms_to_a_module() {
fn it_hides_no_library() {
fn it_is_one_plain_line() {
fn it_names_no_indirect_library() {
fn it_passes_for_nothing_else() {
fn its_terms_keep_their_columns() {
fn nor_does_a_variable() {
fn nothing_captures_a_name_in_its_terms() {
fn path(name: &str) -> Path {
fn with_generics(generics: &str, lines: &[&str], text: &str) -> Result<(), (u32, String)> {
fn with_items(items: &str, text: &str) -> Result<(), (u32, String)> {
fn with_lines(lines: &[&str], text: &str) -> Result<(), (u32, String)> {
fn with_module(from: &str, name: &str, text: &str) -> Result<(), (u32, String)> {
Given = A
Has _ = Unit
Holds _ = Unit
infix 4 ◌≈◌
infix 4 ◌≈◌
infix 4 ◌≈◌
infix 4 ◌≤◌+◌
instance pub at_level {u} : Unit {u}
instance pub large : Limit ℕ
instance pub of_pair : {A : Type 0} → Limit (A × A)
instance pub small : Limit ℕ
large = record { most = 9 }
limit = most
mod Terms {ℓ} (A : Type ℓ) (most : ℕ) where
of_pair = record { most = 2 }
one = 1
pub data Boxed : Type ℓ where
pub data Light : Type 0 where
pub record Limit (A : Type 0) : Type 0 where
seven = 7
small = record { most = 5 }
use antt_facade::Files;
use antt_facade::Module;
use antt_facade::Path;
use antt_facade::Project;
use antt_facade::Term;
Within _ _ = Unit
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
◌≈◌ _ _ = Unit
◌≈◌ _ _ = Unit
◌≈◌ _ _ = Unit
◌≤◌+◌ _ _ _ = Unit
