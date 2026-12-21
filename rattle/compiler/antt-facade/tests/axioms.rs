


























            "Added.it",
            "declares no axiom",
            "pub it : Type 1\nit = Type 0\n",
            assert!(error.contains("as the logic step checked it"), "{error}");
        (
        ("axiom pub it : ⊥\n", "Missing.it", "declares no axiom"),
        ("axiom pub it : ⊥\n", "Prim.Axiom.Lem", "declares no axiom"),
        ("axiom pub it : ⊥\nother : (\n", "Added.it", "in `Added`"),
        ("axiom pub lem : ⊥\n", "Own.lem", "declares no axiom"),
        ("axiom pub lem : ⊥\n", LEM, "rests on the axiom `Own.lem`"),
        ("pub it : ⊥\nit = ?\n", LEM, "this hole"),
        (project, cache)
        ),
        assert!(error.contains(expected), "{error}");
        assert!(error.contains(expected), "{error}");
        assert!(error.contains(LEM), "{error}");
        checked.iter().for_each(|it| project.add_cache(it));
        errors_over("bare", None),
        errors_over("bare", Some(&checked("bare"))),
        errors_over("unchecked", empty.to_str()),
        errors_over(test, Some(&folder))
        for error in errors.map(Option::unwrap) {
        let (mut project, cache) = with_library(test, &LAYERED, "Added.Above.it");
        let error = check("Last", last, Some(&interface), others).unwrap_err();
        let error = check("Own", text, None, &[axiom]).unwrap_err();
        let error = statement(&test, text, axiom).unwrap_err();
        let folder = checked(test);
        let test = format!("missing-{}-{axiom}", text.len());
        None => project.export(&path),
        project.add_cache(&checked);
        r#"axiom "Added.it" : "Added.◌<◌" (\nat 1) (\nat 2)"#
        r#"axiom "Added.it" : (Unit : Type 0) → Unit"#
        return Err(report.error(0).message().to_string());
        return Ok(report.interface().to_vec());
        Some(interface) => project.add_interface(interface),
        spoil(format!("{folder}/{file}")).unwrap();
        spoiled("cut", "Added.Above.oantt", |it| std::fs::write(it, "cut")),
        spoiled("removed", "Added.Above.oantt", std::fs::remove_file),
        spoiled("removed-below", "Added.Below.oantt", std::fs::remove_file),
        spoiled("unlisted", "filed-modules", std::fs::remove_file),
        statement("operator", text, "Added.it").unwrap(),
        statement("parameters", text, "Added.it").unwrap(),
        std::fs::write(folder.join(name), text).unwrap();
        }
    ("Above.antt", "from Added.Below use T\naxiom pub it : T\n"),
    ("Below.antt", "abbrev pub T : Type 0\nT = Unit {0}\n"),
    ("Lib.antt", "pub mod Below\npub mod Above\n"),
    (project, format!("{}.cache", folder.display()))
    );
    );
    // A library with an error has no such folder.
    [used, described].map(|it| (!it.is_accepted()).then(|| it.error(0).message().to_string()))
    ] {
    ] {
    ] {
    _ = antt_facade::check(project, &checked, 2);
    assert!(error.message().starts_with("in `Added`"), "{error:?}");
    assert!(heading.starts_with(&format!("axiom {axiom}, in ")));
    assert_eq!(
    assert_eq!(
    assert_eq!(errors_over("kept", Some(&checked("kept"))), [None, None]);
    axioms.iter().for_each(|it| project.accept_axiom(it));
    axioms.iter().for_each(|it| project.accept_axiom(it));
    check("Last", last, Some(&interface), &[LEM]).unwrap();
    checked
    Err(report.error(0).message().to_string())
    files.add("Lib.antt", "from Added.Above use it\nfrom Added.Below use T\npub again : T\nagain = it\n", 0);
    files.add("Lib.antt", text, 0);
    for (name, text) in files {
    for (text, axiom, expected) in [
    for (text, axiom, expected) in [
    for errors in [
    for others in [&[][..], &["Prim.Axiom.ac"]] {
    if !report.is_accepted() {
    if report.is_accepted() {
    if std::fs::exists(format!("{checked}/link-records")).unwrap() {
    let ((mut using, cache), (describing, _)) = (project(), project());
    let (heading, statement) = descriptions.get(0).split_once('\n').unwrap();
    let (mut path, mut files) = <(Path, Files)>::default();
    let (mut project, cache) = with_library("syntax", &files, "Added.it");
    let (mut project, cache) = with_library(test, &files, axiom);
    let (mut project, cache) = with_library(test, files, LEM);
    let (mut project, mut path, mut files) = <(Project, Path, Files)>::default();
    let cache = std::env::temp_dir().join(format!("antt-axioms-{}-{name}", std::process::id()));
    let checked = check_whole(test, &files, &["Added.it", "Added.other"]);
    let checked = format!("{cache}.checked");
    let checked = |test| check_whole(test, &LAYERED, &["Added.Above.it"]);
    let described = describing.describe_axioms(&format!("{cache}.describing"), 2);
    let descriptions = report.axioms();
    let empty = std::env::temp_dir().join(format!("antt-axioms-{}-empty", std::process::id()));
    let error = antt_facade::check(project, &cache, 2).error(0);
    let files = [("Lib.antt", "axiom pub it : ⊥\nother : (\n")];
    let files = [("Lib.antt", text)];
    let first = "pub from Prim.Axiom use Lem\nfrom Prim.Axiom use lem\npub it : Lem {0}\nit = lem\n";
    let folder = std::env::temp_dir().join(format!("antt-axioms-{}-{test}", std::process::id()));
    let interface = check("First", first, None, &[LEM]).unwrap();
    let last = "from First use Lem, it\npub again : Lem {0}\nagain = it\n";
    let mut project = Project::default();
    let project = || {
    let report = antt_facade::check(project, cache.to_str().unwrap(), 2);
    let report = project.describe_axioms(&cache, 2);
    let spoiled = |test, file, spoil: fn(String) -> std::io::Result<()>| {
    let text = "from Prim.Native.Nat use ℕ
    let text = "mod _ {Unit : Type 0} where\n  axiom pub it : Unit\n";
    let used = antt_facade::check(using, &format!("{cache}.using"), 2);
    match below {
    Ok(statement.trim().to_string())
    path.push("User");
    path.push(name);
    project.accept_axiom(axiom);
    project.add_files(&path, files);
    project.add_folder("Added", folder.to_str().unwrap());
    project.check_whole("Added");
    project.check_whole("Added");
    std::fs::create_dir_all(&empty).unwrap();
    std::fs::create_dir_all(&folder).unwrap();
    using.add_files(&path, files);
    using.export(&path);
    }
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
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! antt finds an axiom behind an interface, though that leaves out the proof that uses it. A description
//! says what the axiom states, however it is spelled.
/// A project that accepts the axiom, with a library `Added` of these files.
/// Checks a library of one file. With no interface below it, it gives its own.
/// Checks all of `Added`, as the logic step does, and gives that check's folder.
/// The errors of a check that uses `Added.Above.it`, and of its description.
];
a < b = ⊥
abbrev ◌<◌ : ℕ → ℕ → Type 0
axiom pub it : 1 < 2
axiom pub other : ⊥
const LAYERED: [(&str, &str); 3] = [
const LEM: &str = "Prim.Axiom.lem";
fn a_check_reports_a_syntax_error_beside_an_axiom() {
fn a_statement_has_its_modules_parameters() {
fn a_statement_shows_whose_operator_it_has() {
fn an_accepted_axiom_admits_nothing_else() {
fn an_axiom_is_taken_only_as_the_whole_check_left_it() {
fn check(name: &str, text: &str, below: Option<&[u8]>, axioms: &[&str]) -> Result<Vec<u8>, String> {
fn check_whole(test: &str, files: &[(&str, &str)], axioms: &[&str]) -> String {
fn errors_over(test: &str, checked: Option<&str>) -> [Option<String>; 2] {
fn says_why_an_axiom_has_no_statement() {
fn statement(test: &str, text: &str, axiom: &str) -> Result<String, String> {
fn the_last_check_has_to_accept_an_opaque_proofs_axiom() {
fn with_library(test: &str, files: &[(&str, &str)], axiom: &str) -> (Project, String) {
infix 4 ◌<◌
use antt_facade::Files;
use antt_facade::Path;
use antt_facade::Project;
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
