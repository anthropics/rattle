// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt finds an axiom behind an interface, though that leaves out the proof that uses it. A description
//! says what the axiom states, however it is spelled.

use antt_facade::Files;
use antt_facade::Path;
use antt_facade::Project;

const LEM: &str = "Prim.Axiom.lem";

/// Checks a library of one file. With no interface below it, it gives its own.
fn check(name: &str, text: &str, below: Option<&[u8]>, axioms: &[&str]) -> Result<Vec<u8>, String> {
    let (mut project, mut path, mut files) = <(Project, Path, Files)>::default();
    path.push(name);
    files.add("Lib.antt", text, 0);

    match below {
        Some(interface) => project.add_interface(interface),
        None => project.export(&path),
    }
    project.add_files(&path, files);
    axioms.iter().for_each(|it| project.accept_axiom(it));

    let cache = std::env::temp_dir().join(format!("antt-axioms-{}-{name}", std::process::id()));
    let report = antt_facade::check(project, cache.to_str().unwrap(), 2);
    if report.is_accepted() {
        return Ok(report.interface().to_vec());
    }
    Err(report.error(0).message().to_string())
}

#[test]
fn the_last_check_has_to_accept_an_opaque_proofs_axiom() {
    let first = "pub from Prim.Axiom use Lem\nfrom Prim.Axiom use lem\npub it : Lem {0}\nit = lem\n";
    let interface = check("First", first, None, &[LEM]).unwrap();

    let last = "from First use Lem, it\npub again : Lem {0}\nagain = it\n";
    check("Last", last, Some(&interface), &[LEM]).unwrap();
    for others in [&[][..], &["Prim.Axiom.ac"]] {
        let error = check("Last", last, Some(&interface), others).unwrap_err();
        assert!(error.contains(LEM), "{error}");
    }
}

#[test]
fn an_accepted_axiom_admits_nothing_else() {
    for (text, axiom, expected) in [
        ("pub it : ⊥\nit = ?\n", LEM, "this hole"),
        ("axiom pub lem : ⊥\n", LEM, "rests on the axiom `Own.lem`"),
        ("axiom pub lem : ⊥\n", "Own.lem", "declares no axiom"),
    ] {
        let error = check("Own", text, None, &[axiom]).unwrap_err();
        assert!(error.contains(expected), "{error}");
    }
}

/// A project that accepts the axiom, with a library `Added` of these files.
fn with_library(test: &str, files: &[(&str, &str)], axiom: &str) -> (Project, String) {
    let folder = std::env::temp_dir().join(format!("antt-axioms-{}-{test}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    for (name, text) in files {
        std::fs::write(folder.join(name), text).unwrap();
    }

    let mut project = Project::default();
    project.add_folder("Added", folder.to_str().unwrap());
    project.accept_axiom(axiom);
    (project, format!("{}.cache", folder.display()))
}

/// Checks all of `Added`, as the logic step does, and gives that check's folder.
fn check_whole(test: &str, files: &[(&str, &str)], axioms: &[&str]) -> String {
    let (mut project, cache) = with_library(test, files, LEM);
    axioms.iter().for_each(|it| project.accept_axiom(it));
    project.check_whole("Added");

    let checked = format!("{cache}.checked");
    _ = antt_facade::check(project, &checked, 2);
    checked
}

fn statement(test: &str, text: &str, axiom: &str) -> Result<String, String> {
    let files = [("Lib.antt", text)];
    let checked = check_whole(test, &files, &["Added.it", "Added.other"]);
    let (mut project, cache) = with_library(test, &files, axiom);

    // A library with an error has no such folder.
    if std::fs::exists(format!("{checked}/link-records")).unwrap() {
        project.add_cache(&checked);
    }
    let report = project.describe_axioms(&cache, 2);
    if !report.is_accepted() {
        return Err(report.error(0).message().to_string());
    }

    let descriptions = report.axioms();
    let (heading, statement) = descriptions.get(0).split_once('\n').unwrap();
    assert!(heading.starts_with(&format!("axiom {axiom}, in ")));
    Ok(statement.trim().to_string())
}

#[test]
