// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generated data types, recursion and levels, as an author's file sees them.

use antt_facade::Error;
use antt_facade::Fields;
use antt_facade::Files;
use antt_facade::Module;
use antt_facade::Path;
use antt_facade::Preorder;
use antt_facade::Project;
use antt_facade::Term;

fn path(names: &[&str]) -> Path {
    let mut path = Path::default();
    names.iter().for_each(|name| path.push(name));
    path
}

fn own(item: &str) -> Term {
    Term::global(path(&["Own"]), item)
}

fn native(item: &str) -> Term {
    Term::global(path(&["Prim", "Native", "Nat"]), item)
}

fn call<const N: usize>(function: Term, arguments: [Term; N]) -> Term {
    arguments.into_iter().fold(function, Term::apply)
}

fn arrow(domain: Term, codomain: Term) -> Term {
    Term::pi("_", domain, codomain)
}

fn fields<const N: usize>(list: [(&str, Term); N]) -> Fields {
    let mut fields = Fields::default();
    list.into_iter()
        .for_each(|(name, term)| fields.push(name, term));
    fields
}

/// Checks the definitions, each a name, a type and a body, and a file that imports them as `Own`.
fn check(definitions: Vec<(&str, Term, Term)>, file: &str) -> Result<(), Error> {
    check_in(Module::default(), definitions, file)
}

const LOGIC: &str = "mod Logic {𝓁} where

pub record Setting : Type (𝓁 + 1) where
  pub Claim : Type 𝓁

abbrev pub Holds : ⦃S : Setting⦄ → Type 𝓁
Holds ⦃S⦄ = S.Claim

abbrev pub Small : Type 0
Small = Unit
";

fn check_in(
    mut module: Module,
    definitions: Vec<(&str, Term, Term)>,
    file: &str,
) -> Result<(), Error> {
    let mut logic = Files::default();
    logic.add("Lib.antt", LOGIC, 2);

    for (name, ty, body) in definitions {
        module.define(name, ty, body, false, 0);
    }
    let mut files = Files::default();
    files.add(
        "Lib.antt",
        &format!("use Own\nfrom Prim.Native.Nat use ℕ\n{file}\n"),
        1,
    );

    let mut project = Project::default();
    project.add_files(&path(&["Logic"]), logic);
    project.add_module(&path(&["Own"]), module);
    project.add_files(&path(&["User"]), files);

    let cache = format!(
        "antt-facade-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    );
    let cache = std::env::temp_dir().join(cache);
    let report = antt_facade::check(project, cache.to_str().unwrap(), 2);
    if report.is_accepted() {
        Ok(())
    } else {
        Err(report.error(0))
    }
}

#[test]
fn data_types_may_be_mutually_recursive() {
    let of_label = |name| call(own(name), [Term::Local(0)]);
    let data = |name, constructors| {
        (
            name,
            Term::pi("T", Term::Universe(0), Term::Universe(0)),
            Term::lambda("T", Term::Data(constructors)),
        )
    };

    let node = arrow(Term::Local(0), arrow(of_label("Forest"), of_label("Tree")));
    let more = arrow(
        of_label("Tree"),
        arrow(of_label("Forest"), of_label("Forest")),
    );

    // The first cites later ones, and shares a constructor's name with one of them.
    let definitions = vec![
        data(
            "Other",
            fields([("Node", arrow(of_label("Tree"), of_label("Other")))]),
        ),
        data("Tree", fields([("Node", node)])),
        data(
            "Forest",
            fields([("Empty", of_label("Forest")), ("More", more)]),
        ),
    ];
    check(
        definitions,
        "leaves : Own.Forest ℕ\nleaves = Own.More (Own.Tree.Node 7 Own.Empty) Own.Empty",
    )
    .unwrap();
}

#[test]
fn a_snippet_cannot_name_an_unnamed_variable() {
    let body = Term::lambda("_", Term::snippet("unnamed-variable", 4, 0, ""));
    let error = check(vec![("f", arrow(native("ℕ"), native("ℕ")), body)], "").unwrap_err();
    assert!(error.message().contains("not in scope"), "{error:?}");
}

#[test]
fn a_whole_folder_must_be_readable() {
    let mut project = Project::default();
    project.add_folder("Missing", "/missing");
    project.check_whole("Missing");
    assert!(!antt_facade::check(project, "/missing", 1).is_accepted());
}

#[test]
fn recursion_must_end() {
    let falsity = || Term::pi("A", Term::Universe(0), Term::Local(0));

    for definitions in [
        vec![("first", falsity(), own("first"))],
        vec![
            ("first", falsity(), own("second")),
            ("second", falsity(), own("first")),
        ],
    ] {
        let error = check(definitions, "").unwrap_err();
        assert_eq!(error.location_id(), 0, "{error:?}");
    }
}

#[test]
fn a_definition_by_cases_may_recur_on_a_part() {
    let with_call = |argument: Term| {
        let chain = fields([
            ("End", own("Chain")),
            ("More", arrow(own("Chain"), own("Chain"))),
        ]);
        let more = Term::lambda("rest", call(own("last"), [argument]));
        let cases = fields([("End", Term::Number(0)), ("More", more)]);
        let last = Term::cases(path(&["Own"]), cases);

        let definitions = vec![
            ("Chain", Term::Universe(0), Term::Data(chain)),
            ("last", arrow(own("Chain"), native("ℕ")), last),
        ];
        check(definitions, "")
    };

    with_call(Term::Local(0)).unwrap();
    with_call(call(own("More"), [Term::Local(0)])).unwrap_err();
}

#[test]
fn a_data_type_must_be_positive() {
    let bad = fields([("Bad-new", arrow(arrow(own("Bad"), own("Bad")), own("Bad")))]);
    let error = check(vec![("Bad", Term::Universe(0), Term::Data(bad))], "").unwrap_err();
    assert!(error.message().contains("positiv"), "{error:?}");
}

#[test]
fn a_text_writes_the_level_by_its_name() {
    let mut module = Module::default();
    module.take_level();
    module.open(path(&["Logic"]));
    module.use_module(path(&["Logic"]));

    // Nothing in the type of `Small` would determine its level.
    let logic = |item| Term::global(path(&["Logic"]), item);
    let definitions = vec![
        ("Cited", Term::Universe(0), logic("Small")),
        (
            "Written",
            Term::Universe(0),
            Term::snippet("Small {l} → Logic.Small {l}", 4, 0, "l"),
        ),
        (
            "Claim",
            Term::instance_pi("S", logic("Setting"), Term::UniverseAboveLevel(0)),
            arrow(own("Cited"), logic("Holds")),
        ),
    ];

    let file = "use Logic\nlarge : ⦃S : Logic.Setting {3}⦄ → Type 3\nlarge = Own.Claim {3}";
    check_in(module, definitions, file).unwrap();
}

#[test]
fn an_opened_fields_fields_show_through() {
    let declared = |name, list| (name, Term::Universe(0), Term::Declared(list));
    let definitions = vec![
        declared("Before", fields([("count", native("ℕ"))])),
        declared("After", fields([("before", Term::opened(own("Before")))])),
    ];
    check(
        definitions,
        "count : Own.After → ℕ\ncount after = after.count",
    )
    .unwrap();
}

#[test]
fn a_variable_is_the_innermost_of_its_name() {
    let ty = arrow(native("ℕ"), arrow(native("ℕ"), native("ℕ")));
    let body = Term::lambda("x", Term::lambda("x", Term::variable("x")));
    check(
        vec![("second", ty, body)],
        "same : Path ℕ (Own.second 1 2) 2\nsame = λ _. 2",
    )
    .unwrap();
}
