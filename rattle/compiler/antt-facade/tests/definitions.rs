































































                ("It", Term::Universe(0), body),
                ("last", native("ℕ"), last_of(0..nodes - 2)),
                ("Other", Term::Universe(0), other),
                ("second", ty, second),
            "",
            "Claim",
            "Forest",
            "Holder",
            "identity",
            "Other",
            "second",
            "Written",
            ("Chain", Term::Universe(0), Term::Data(chain)),
            ("End", own("Chain")),
            ("first", falsity(), own("second")),
            ("last", arrow(own("Chain"), native("ℕ")), last),
            ("More", arrow(own("Chain"), own("Chain"))),
            ("second", falsity(), own("first")),
            ],
            ];
            arrow(own("Cited"), logic("Holds")),
            arrow(own("Two"), native("ℕ")),
            check(definitions, &file).is_ok()
            fields([("Empty", of_label("Forest")), ("More", more)]),
            fields([("Node", arrow(of_label("Tree"), of_label("Other")))]),
            identity,
            let definitions = vec![
            let file = format!("same : (P : ℕ → Type 0) → P Own.last → P {claimed}\nsame _ it = it");
            let second = Term::lambda("x", Term::lambda("y", Term::Local(1)));
            let ty = arrow(native("ℕ"), arrow(native("ℕ"), native("ℕ")));
            module,
            name,
            native("ℕ"),
            return Term::Number(middle);
            sort,
            Term::cases(path(&["Own"]), cases),
            Term::instance_pi("S", logic("Setting"), Term::UniverseAboveLevel(0)),
            Term::lambda("A", Term::Declared(fields([("it", Term::Local(0))]))),
            Term::lambda("A", Term::lambda("x", Term::Local(1))),
            Term::lambda("T", Term::Data(constructors)),
            Term::let_in("x", Term::Missing, Term::Missing),
            Term::Number(0),
            Term::Number(2),
            Term::pi("T", Term::Universe(0), Term::Universe(0)),
            Term::Record(fields([("a", Term::Missing), ("b", Term::Missing)])),
            Term::snippet("Small {l} → Logic.Small {l}", 4, 0, "l"),
            Term::Universe(0),
            vec![
        "A",
        "antt-facade-{}-{:?}",
        "count : Own.After → ℕ\ncount after = after.count",
        "leaves : Own.Forest ℕ\nleaves = Own.More (Own.Tree.Node 7 Own.Empty) Own.Empty",
        "Lib.antt",
        "same : Path ℕ (Own.second 1 2) 2\nsame = λ _. 2",
        "Small".to_string(),
        &format!("use Own\nfrom Prim.Native.Nat use ℕ\n{file}\n"),
        (
        (
        (
        (
        (
        (
        ("Cited", Term::Universe(0), logic("Small")),
        ("Two", Term::Universe(0), two),
        )
        )
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        .for_each(|(name, term)| fields.push(name, term));
        1,
        [0, 1, 2, 3].map(|index| module.fingerprint().word(index))
        ]
        ]);
        ],
        ];
        arrow(of_label("Forest"), of_label("Forest")),
        arrow(Term::Local(0), Term::Local(0)),
        assert!(error.message().contains("may not be called here"), "{error:?}");
        assert!(error.message().contains("may only pass on"), "{error:?}");
        assert!(is_accepted(nodes - 3) && !is_accepted(0), "{nodes}");
        assert_eq!(error.location_id(), 0, "{error:?}");
        assert_ne!(one, two);
        call(own("second"), halves)
        check(definitions, "")
        check(vec![("holds", claim, proof)], "")
        check(vec![("it", ty, preorder.finish())], file)
        check_in(
        check_in(module, definitions, "").unwrap_err()
        data(
        data(
        data("Tree", fields([("Node", node)])),
        declared("After", fields([("before", Term::opened(own("Before")))])),
        declared("Before", fields([("count", native("ℕ"))])),
        definitions,
        definitions,
        Err(report.error(0))
        files
        files.add("Lib.antt", text, 1);
        if middle == numbers.start {
        let body = Term::lambda("i", Term::snippet(text, 4, 0, ""));
        let cases = fields([("End", Term::Number(0)), ("More", more)]);
        let chain = fields([
        let claim = call(native("◌≤◌"), [Term::Number(low), Term::Number(high)]);
        let definitions = vec![
        let error = check(definitions, "").unwrap_err();
        let error = check(vec![("f", arrow(native("ℕ"), native("ℕ")), body)], "").unwrap_err();
        let file = "same : Path ℕ Own.it.b 2\nsame = λ _. 2";
        let first = Term::tactic(tactic, Fields::default());
        let halves = [last_of(numbers.start..middle), last_of(middle..numbers.end)];
        let is_accepted = |claimed| {
        let last = Term::cases(path(&["Own"]), cases);
        let middle = numbers.start.midpoint(numbers.end);
        let more = Term::lambda("rest", call(own("last"), [argument]));
        let mut files = Files::default();
        let mut module = Module::default();
        let mut module = Module::default();
        let mut module = Module::default();
        let mut preorder = Preorder::default();
        let other = Term::snippet("Small {l}", 4, 8, "l");
        let proof = Term::tactic("first_of", fields([("", first), ("", second)]));
        let second = Term::tactic("grind_qf", Fields::default());
        let ty = Term::RecordType(fields([("a", native("ℕ")), ("b", native("ℕ"))]));
        module.define("it", native("ℕ"), Term::Number(number), false, 0);
        module.define(name, ty, body, false, 0);
        module.open(path(&["Logic"]));
        module.pass_on(path(&["Logic"]), item);
        module.take_level();
        module.withhold(7, "Small");
        native("ℕ").into(),
        nodes.into_iter().for_each(|node| preorder.push(node));
        of_label("Tree"),
        Ok(())
        passing("Holds", impostor),
        passing("Setting.Claim", Vec::new()),
        small().into(),
        std::process::id(),
        std::thread::current().id()
        Term::let_in("x", native("ℕ"), body)
        Term::Universe(0),
        vec![
        vec![
        vec![("first", falsity(), own("first"))],
        vec![("second", ty, body)],
        }
        };
    )
    )
    )
    ))
    ));
    );
    );
    );
    .unwrap();
    .unwrap();
    .unwrap();
    .unwrap();
    // An application and `second` come before the numbers.
    // Nothing in the type of `Small` would determine its level.
    // The first cites later ones, and shares a constructor's name with one of them.
    // This is the SHA-256 of eight zero bytes.
    ] {
    ] {
    ];
    ];
    ];
    ];
    ];
    arguments.into_iter().fold(function, Term::apply)
    assert!(!antt_facade::check(project, "/missing", 1).is_accepted());
    assert!(!antt_facade::has_hash(&[0; 8], hash));
    assert!(antt_facade::check(project, cache.to_str().unwrap(), 1).is_accepted());
    assert!(antt_facade::has_hash(b"", hash));
    assert!(error.message().contains("deep"), "{error:?}");
    assert!(error.message().contains("lacks"), "{error:?}");
    assert!(error.message().contains("not in scope"), "{error:?}");
    assert!(error.message().contains("not in scope"), "{error:?}");
    assert!(error.message().contains("not in scope"), "{error:?}");
    assert!(error.message().contains("positiv"), "{error:?}");
    assert!(prove("assume", 1, 2).unwrap_err().is_undefined());
    assert_eq!(fingerprint(1), fingerprint(1));
    check(
    check(
    check(
    check(definitions, file).unwrap();
    check_in(module, definitions, "").unwrap();
    check_in(module, definitions, file).unwrap();
    check_in(Module::default(), definitions, file)
    definitions: Vec<(&str, Term, Term)>,
    fields
    file: &str,
    files.add(
    fn last_of(numbers: std::ops::Range<u128>) -> Term {
    for (name, ty, body) in definitions {
    for (one, two) in fingerprint(1).into_iter().zip(fingerprint(2)) {
    for definitions in [
    for error in [
    for nodes in [256, 257, 259, 65_536, 65_537, 65_539] {
    for text in ["Prim.search", "package.Prim.search", "«Prim».«search»"] {
    if report.is_accepted() {
    let bad = fields([("Bad-new", arrow(arrow(own("Bad"), own("Bad")), own("Bad")))]);
    let body = Term::lambda("_", Term::snippet("unnamed-variable", 4, 0, ""));
    let body = Term::lambda("B", Term::Declared(fields([("it", Term::Local(0))])));
    let body = Term::lambda("i", Term::snippet("search i", 4, 0, ""));
    let body = Term::lambda("x", Term::lambda("x", Term::variable("x")));
    let both = arrow(native("ℕ"), arrow(native("ℕ"), own("Two")));
    let cache = format!(
    let cache = std::env::temp_dir().join(cache);
    let cache = std::env::temp_dir().join(format!("antt-facade-{}-fixed", std::process::id()));
    let cases = fields([("Neither", Term::Number(0)), ("Both", second)]);
    let data = |name, constructors| {
    let declared = |name, list| (name, Term::Universe(0), Term::Declared(list));
    let deep = (0..400_000).fold(Term::Number(0), |body, _| {
    let definitions = vec![
    let definitions = vec![
    let definitions = vec![
    let definitions = vec![
    let definitions = vec![
    let error = check(vec![("Bad", Term::Universe(0), Term::Data(bad))], "").unwrap_err();
    let error = check(vec![("f", arrow(native("ℕ"), native("ℕ")), body)], "").unwrap_err();
    let error = check(vec![("f", arrow(native("ℕ"), native("ℕ")), body)], "").unwrap_err();
    let error = check(vec![("Holder", sort, body)], "").unwrap_err();
    let error = check(vec![("it", native("ℕ"), deep)], "").unwrap_err();
    let error = with(small()).unwrap_err();
    let falsity = || Term::pi("A", Term::Universe(0), Term::Local(0));
    let file = "same : (P : ℕ → Type 0) → P (Own.second (Own.Both 1 2)) → P 2\nsame _ it = it";
    let file = "use Logic\nlarge : ⦃S : Logic.Setting {3}⦄ → Type 3\nlarge = Own.Claim {3}";
    let fingerprint = |number| {
    let given = |ty| Term::InstancePi(String::new(), setting().into(), Box::new(ty));
    let hash = "af5570f5a1810b7af78caf4bc70a660f0df51e42baf91d4de5b2328de0e83dfc";
    let identity = given(Term::pi(
    let impostor = vec![("Holds", Term::Universe(0), native("ℕ"))];
    let library = |text| {
    let logic = |item| Term::global(path(&["Logic"]), item);
    let more = arrow(
    let mut fields = Fields::default();
    let mut files = Files::default();
    let mut logic = Files::default();
    let mut module = Module::default();
    let mut module = Module::default();
    let mut module = Module::default();
    let mut path = Path::default();
    let mut project = Project::default();
    let mut project = Project::default();
    let mut project = Project::default();
    let node = arrow(Term::Local(0), arrow(of_label("Forest"), of_label("Tree")));
    let nodes = || {
    let of_label = |name| call(own(name), [Term::Local(0)]);
    let own = |name| Term::global(path(&["Own"]), name);
    let passing = |item, definitions| {
    let prove = |tactic, low: u128, high: u128| {
    let report = antt_facade::check(project, cache.to_str().unwrap(), 2);
    let second = Term::lambda("x", Term::lambda("y", Term::Local(1)));
    let sent = |nodes: Vec<Term>| {
    let setting = Term::global(path(&["Fixed"]), "Setting");
    let setting = || Term::global(path(&["Logic"]), "Setting");
    let small = || Term::snippet("Small", 4, 7, "");
    let sort = given(Term::pi("A", Term::Universe(0), Term::Universe(0)));
    let sort = Term::pi("A", Term::Universe(0), Term::Universe(0));
    let two = Term::Data(fields([("Neither", own("Two")), ("Both", both)]));
    let ty = arrow(native("ℕ"), arrow(native("ℕ"), native("ℕ")));
    let with = |body| {
    let with_call = |argument: Term| {
    list.into_iter()
    logic.add("Lib.antt", LOGIC, 2);
    module.define("It", Term::Universe(4), setting, false, 0);
    module.open(path(&["Logic"]));
    module.take_level();
    module.take_level();
    module.take_level();
    module.use_module(path(&["Logic"]));
    mut module: Module,
    names.iter().for_each(|name| path.push(name));
    path
    project.add_files(&path(&["Fixed"]), library("pub from Logic {3} use Setting"));
    project.add_files(&path(&["Logic"]), library(LOGIC));
    project.add_files(&path(&["Logic"]), logic);
    project.add_files(&path(&["User"]), files);
    project.add_folder("Missing", "/missing");
    project.add_module(&path(&["Own"]), module);
    project.add_module(&path(&["Own"]), module);
    project.check_whole("Missing");
    prove("omega", 1, 2).unwrap();
    prove("omega", 2, 1).unwrap_err();
    sent(nodes()).unwrap();
    sent(nodes().into_iter().chain(nodes()).collect()).unwrap_err();
    sent(nodes().into_iter().take(4).collect()).unwrap_err();
    Term::global(path(&["Own"]), item)
    Term::global(path(&["Prim", "Native", "Nat"]), item)
    Term::pi("_", domain, codomain)
    with(Term::Let(
    with_call(call(own("More"), [Term::Local(0)])).unwrap_err();
    with_call(Term::Local(0)).unwrap();
    }
    }
    }
    }
    }
    }
    }
    }
    } else {
    });
    };
    };
    };
    };
    };
    };
    };
    };
    };
  pub Claim : Type 𝓁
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
#[test]
#[test]
#[test]
#[test]
) -> Result<(), Error> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Generated data types, recursion and levels, as an author's file sees them.
/// Checks the definitions, each a name, a type and a body, and a file that imports them as `Own`.
abbrev pub Holds : ⦃S : Setting⦄ → Type 𝓁
abbrev pub Small : Type 0
const LOGIC: &str = "mod Logic {𝓁} where
fn a_case_binds_its_constructors_arguments() {
fn a_data_type_must_be_positive() {
fn a_declarations_parameters_have_one_name_each() {
fn a_definition_by_cases_may_recur_on_a_part() {
fn a_fingerprint_tells_modules_apart() {
fn a_global_keeps_the_level_that_it_was_exported_at() {
fn a_hash_covers_the_length() {
fn a_snippet_cannot_call_a_search_by_mistake() {
fn a_snippet_cannot_name_an_unnamed_variable() {
fn a_tactic_proves_only_what_is_true() {
fn a_term_keeps_its_last_node_however_many_it_has() {
fn a_term_that_is_too_deep_is_refused() {
fn a_text_writes_the_level_by_its_name() {
fn a_variable_is_the_innermost_of_its_name() {
fn a_whole_folder_must_be_readable() {
fn a_withheld_name_means_only_a_variable() {
fn an_opened_fields_fields_show_through() {
fn an_unnamed_instance_binds_no_variable() {
fn arrow(domain: Term, codomain: Term) -> Term {
fn call<const N: usize>(function: Term, arguments: [Term; N]) -> Term {
fn check(definitions: Vec<(&str, Term, Term)>, file: &str) -> Result<(), Error> {
fn check_in(
fn data_types_may_be_mutually_recursive() {
fn fields<const N: usize>(list: [(&str, Term); N]) -> Fields {
fn native(item: &str) -> Term {
fn nodes_in_preorder_make_a_term() {
fn nor_reach_one_by_a_path() {
fn only_names_are_passed_on() {
fn own(item: &str) -> Term {
fn path(names: &[&str]) -> Path {
fn recursion_must_end() {
Holds ⦃S⦄ = S.Claim
pub record Setting : Type (𝓁 + 1) where
Small = Unit
use antt_facade::Error;
use antt_facade::Fields;
use antt_facade::Files;
use antt_facade::Module;
use antt_facade::Path;
use antt_facade::Preorder;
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
}
