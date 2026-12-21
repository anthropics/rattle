// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a project names its libraries, which of them see which, and what a check covers.

use std::path::PathBuf;

use antt_facade::Error;
use antt_facade::Files;
use antt_facade::Module;
use antt_facade::Path;
use antt_facade::Project;
use antt_facade::Report;
use antt_facade::Term;

const FIRST_FILE: u32 = 10;

fn path(name: &str) -> Path {
    let mut path = Path::default();
    name.split('.').for_each(|part| path.push(part));
    path
}

fn natural() -> Term {
    Term::global(path("Prim.Native.Nat"), "ℕ")
}

/// Each is a name and a text. Their location ids count from `FIRST_FILE`.
fn files(list: &[(&str, &str)]) -> Files {
    let mut files = Files::default();
    for ((name, text), location_id) in list.iter().zip(FIRST_FILE..) {
        files.add(name, text, location_id);
    }
    files
}

fn library(text: &str) -> Files {
    files(&[("Lib.antt", text)])
}

fn number(name: &str, value: u32) -> String {
    format!("from Prim.Native.Nat use ℕ\nabbrev pub {name} : ℕ\n{name} = {value}\n")
}

/// A path that belongs to this test.
fn own_folder(name: &str) -> PathBuf {
    let (process, thread) = (std::process::id(), std::thread::current().id());
    let test = format!("antt-libraries-{process}-{thread:?}");
    std::env::temp_dir().join(test).join(name)
}

/// Writes a library of one file, and adds it as a folder.
fn add_folder(project: &mut Project, name: &str, text: &str) {
    let folder = own_folder(name);
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join("Lib.antt"), text).unwrap();
    project.add_folder(name, folder.to_str().unwrap());
}

fn report(project: Project) -> Report {
    antt_facade::check(project, own_folder("cache").to_str().unwrap(), 2)
}

fn check(project: Project) -> Result<(), Error> {
    let report = report(project);
    if report.is_accepted() {
        return Ok(());
    }
    Err(report.error(0))
}

#[track_caller]
fn assert_refused(project: Project, words: &str) {
    let error = check(project).unwrap_err();
    assert!(error.message().contains(words), "{error:?}");
}

#[test]
fn a_path_has_no_dash() {
    let mut project = Project::default();
    project.add_files(&path("A-B"), library(""));
    assert_refused(project, "may not contain");
}

#[test]
fn a_folder_hides_no_library() {
    for folder in ["A", "Prim", "A-B"] {
        let mut project = Project::default();
        add_folder(&mut project, folder, "");
        project.add_files(&path("A.B"), library(""));
        assert_refused(project, "can't be named");
    }
}

#[test]
fn the_library_with_the_longest_path_has_the_module() {
    let mut module = Module::default();
    let cited = Term::global(path("A.B"), "inner");
    module.define("it", natural(), cited, false, 0);

    let mut project = Project::default();
    project.add_files(&path("A"), library(""));
    project.add_files(&path("A.B"), library(&number("inner", 0)));
    project.add_module(&path("Own"), module);
    check(project).unwrap();
}

#[test]
fn a_folder_imports_only_earlier_ones() {
    let with_order = |names: [&str; 2]| {
        let mut project = Project::default();
        for name in names {
            match name {
                "Low" => add_folder(&mut project, name, &number("low", 0)),
                _ => add_folder(&mut project, name, "pub from Low use low\n"),
