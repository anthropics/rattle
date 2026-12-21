// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A generated module that is large enough to be divided, as an author's file sees it.

use antt_facade::Error;
use antt_facade::Fields;
use antt_facade::Files;
use antt_facade::Level;
use antt_facade::Levels;
use antt_facade::Module;
use antt_facade::Path;
use antt_facade::Project;
use antt_facade::Signature;
use antt_facade::Term;

/// How many numbers a large module defines. Each one's index is its location id.
const COUNT: u32 = 64;
const FILE: u32 = 1000;

fn path(names: &[&str]) -> Path {
    let mut path = Path::default();
    names.iter().for_each(|name| path.push(name));
    path
}

fn own(item: &str) -> Term {
    Term::global(path(&["Own"]), item)
}

fn natural() -> Term {
    Term::global(path(&["Prim", "Native", "Nat"]), "ℕ")
}

/// Has `n7 : N7 = 7` and `N7 = ℕ` and so on, but for each body that `other` gives.
fn large(other: impl Fn(u32) -> Option<Term>) -> Module {
    large_above(0, other)
}

/// The same, with a bound on the level.
fn large_above(least: u32, other: impl Fn(u32) -> Option<Term>) -> Module {
    let mut module = Module::default();
    module.take_level();
    module.set_signature(Signature::above(Level::number(least)));
    for index in 0..COUNT {
        let (name, ty) = (format!("n{index}"), format!("N{index}"));
        let body = other(index).unwrap_or(Term::Number(index.into()));
        module.define(&name, own(&ty), body, false, index);
        module.define(&ty, Term::Universe(0), natural(), false, index);
    }
    module
}

fn project_of(module: Module) -> Project {
    let mut project = Project::default();
    project.add_module(&path(&["Own"]), module);
    project
}

fn with_file(mut project: Project, text: &str) -> Project {
    let mut files = Files::default();
    files.add("Lib.antt", &format!("mod User {{𝓁}} where\n{text}\n"), FILE);
    project.add_files(&path(&["User"]), files);
    project
}

/// A test's checks share a cache.
fn check(project: Project, step: &str) -> Result<Vec<u8>, Error> {
    let cache = std::env::temp_dir().join(format!("antt-facade-{}-{step}", std::process::id()));
    let report = antt_facade::check(project, cache.to_str().unwrap(), 4);
    if report.is_accepted() {
        Ok(report.interface().to_vec())
    } else {
        Err(report.error(0))
    }
}

fn names_a_piece(interface: &[u8]) -> bool {
    String::from_utf8_lossy(interface).contains("Own.piece'")
}

#[test]
fn each_item_is_found_in_the_module_itself() {
    let mut generated = Module::default();
    generated.take_level();
    generated.open(path(&["Own"]));
    generated.define("cited", own("N7"), own("n7"), false, 0);
    let named = Term::snippet("n8 {l}", 0, 1, "l");
    generated.define("named", own("N8"), named, false, 1);

    let mut project = project_of(large(|_| None));
    project.add_module(&path(&["Generated"]), generated);
    project.export(&path(&["Generated"]));

    let mut text = "use Own {𝓁} as own\nfrom Prim.Native.Nat use ℕ\n".to_string();
    text += "data Is : ℕ → Type 0 where\n  is : (n : ℕ) → Is n\n";
    for index in 0..COUNT {
        text += &format!("is{index} : Is own.n{index}\nis{index} = is {index}\n");
    }

    let interface = check(with_file(project, &text), "found").unwrap();
    assert!(names_a_piece(&interface));
}

#[test]
fn an_exported_module_stays_whole() {
    let mut project = project_of(large(|_| None));
    project.export(&path(&["Own"]));
    assert!(!names_a_piece(&check(project, "exported").unwrap()));
}

/// Nothing imports the module, and the cache has seen each piece without the mistake. The first 8
/// numbers are spread over all the pieces.
#[test]
fn an_error_or_a_hole_in_any_piece_fails_the_check() {
    check(project_of(large(|_| None)), "mistakes").unwrap();

    for wrong in 0..8 {
        let mistakes: [(&dyn Fn() -> Term, &str); 3] = [
            (&|| Term::Universe(0), "Type"),
            (&|| Term::snippet("?", 0, wrong, ""), "this hole needs"),
            (&|| own("missing"), "`Own` doesn't export `missing`"),
        ];
        for (mistake, expected) in mistakes {
            let module = large(|index| (index == wrong).then(mistake));
            let error = check(project_of(module), "mistakes").unwrap_err();

            assert_eq!(error.location_id(), wrong, "{error:?}");
            assert!(error.message().contains(expected), "{error:?}");
            assert!(!error.message().contains("piece"), "{error:?}");
        }
    }
}

/// The bound 100 and the first piece's 0 have the digits of the bound 1000.
#[test]
fn a_piece_never_takes_the_place_of_another() {
    let with = |wrong: u32| {
        let mut module = large_above(100, |index| (index == wrong).then_some(Term::Universe(0)));
        module.set_signature(Signature::above(Level::number(1000)));
        module.define("higher", natural(), Term::Number(0), false, FILE);
        check(project_of(module), "digits")
    };

    for wrong in 0..8 {
        assert_eq!(with(wrong).unwrap_err().location_id(), wrong);
    }
    with(COUNT).unwrap();
}

#[test]
fn a_module_never_takes_the_place_of_another() {
    for wrong in 0..2 {
        let mut project = Project::default();
        for which in 0..2 {
            let module = large(|_| (which == wrong).then_some(Term::Universe(0)));
            project.add_module(&path(&["Own"]), module);
        }
        check(project, "namesakes").unwrap_err();
    }
}

#[test]
fn a_name_is_defined_only_once() {
    let mut module = large(|_| None);
    module.define("n9", own("N1"), own("n1"), false, 0);
    check(project_of(module), "twice").unwrap_err();
}

#[test]
fn constructors_may_share_a_name() {
    let mut module = large(|_| None);
    for name in ["A", "B", "C"] {
        let mut constructors = Fields::default();
        constructors.push("only", own(name));
        module.define(name, Term::Universe(0), Term::Data(constructors), false, 0);
    }

    let text = "from Own {𝓁} use A, C, only\na : A\na = only\nc : C\nc = only";
    check(with_file(project_of(module), text), "shared").unwrap();
}

#[test]
fn an_author_neither_sees_nor_names_a_piece() {
    let refusal = |text| check(with_file(project_of(large(|_| None)), text), "author").unwrap_err();

    let error = refusal("from Own {𝓁} use n3\nwrong : Type 0\nwrong = n3");
    assert!(error.message().contains("N3"), "{error:?}");
    assert!(!error.message().contains("piece"), "{error:?}");

    assert_eq!(refusal("from Own.piece'0 use Number").location_id(), FILE);
}

#[test]
fn a_bound_on_the_level_reaches_only_what_cites_it() {
    let sort = || Term::UniverseAboveLevel(0);
    let text = |text: &str, id| Term::snippet(text, 0, id, "l");
    let mut lower = Module::default();
    lower.take_level();
    lower.define("Free", sort(), text("Unit {l}", 1), false, 1);
    lower.set_signature(Signature::above(Level::number(1)));
    lower.define("Bound", sort(), text("Type 0 × Unit {l}", 2), false, 2);
    let mut project = project_of(lower);
    project.export(&path(&["Own"]));
    let interface = check(project, "bound").unwrap();
    let has = |name: &str| {
        interface
            .windows(name.len())
            .any(|it| it == name.as_bytes())
    };
    assert!(has("Own.Free") && !has("Own.Bound"));

    let mut upper = Module::default();
    upper.take_level();
    upper.define("AlsoFree", sort(), own("Free"), false, 3);
    upper.define("AlsoBound", sort(), own("Bound"), false, 4);
    let mut project = Project::default();
    project.add_interface(&interface);
    project.add_module(&path(&["Upper"]), upper);
    let file = "from Upper {0} use AlsoBound, AlsoFree\na : Type 0\na = AlsoFree\nb : Type 1\nb = AlsoBound";
    check(with_file(project, file), "above").unwrap();
}

#[test]
fn a_citation_passes_further_levels() {
    let sort = || Term::UniverseAboveLevel(0);
    let above = |key| {
        let mut least = Level::default();
        least.raise_to_further(0, 1);
        let mut signature = Signature::above(least);
        signature.push("m", key, Level::default());
        signature
    };
    let at = |level| {
        let mut levels = Levels::default();
        levels.push(level);
        Term::global_at(path(&["Own"]), "Both", levels)
    };

    let mut module = large(|_| None);
    module.define("Two", sort(), at(Level::number(2)), false, 101);
    module.set_signature(above(7));
    let both = Term::snippet("Type m × Unit {l}", 0, 102, "l");
    module.define("Both", sort(), both, false, 102);
    module.define(
        "Same",
        sort(),
        Term::pi("_", own("N1"), own("Both")),
        false,
        103,
    );

    let file =
        "from Own {0} use Same, Two\na : Type 3\na = Two\nb {m} : Type (m + 1)\nb = Same {m, 0}";
    check(with_file(project_of(module), file), "further").unwrap();
}

/// With `bounded` or `plain` alone, the values are all that their piece or module has.
#[test]
fn a_type_of_values_takes_no_level_wherever_it_ends_up() {
    for others in [
        &[][..],
        &["a", "z"],
        &["bounded"],
        &["plain"],
        &["a", "bounded"],
    ] {
        let mut module = Module::default();
        module.take_level();
        for &name in others {
            let least = Level::number(u32::from(name.len() > 1));
            let (ty, body) = match name {
                "plain" => (natural(), Term::Number(0)),
                _ => (own("Values"), Term::Record(Fields::default())),
            };
            module.set_signature(Signature::above(least));
            module.define(name, ty, body, false, 0);
        }

        let mut signature = Signature::default();
        signature.allow_empty();
        module.set_signature(signature);
        for name in ["Values", "Others"] {
            let record = Term::Declared(Fields::default());
            module.define(name, Term::Universe(0), record, false, 0);
        }

        let mut passing = Module::default();
        passing.take_level();
        passing.define("leveled", natural(), Term::Number(0), false, 0);
        passing.pass_on(path(&["Own"]), "Values");

        let mut project = project_of(module);
        project.export(&path(&["Own"]));
        project.add_module(&path(&["Passing"]), passing);
        let text = "from Passing use Values\nuse Passing {𝓁} as passing\n\
                    same : Values → passing.Values\nsame it = it";
        let outcome = check(with_file(project, text), "values");
        assert!(outcome.is_ok(), "{others:?}: {:?}", outcome.err());
    }
}

#[test]
fn a_function_by_cases_takes_a_level_only_if_its_constructor_may() {
    let only = |term: Term| {
        let mut fields = Fields::default();
        fields.push("End", term);
        fields
    };
    let with = |namesakes: &[&str], file: &str| {
        let mut module = Module::default();
