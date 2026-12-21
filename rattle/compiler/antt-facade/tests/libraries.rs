





































                "Low" => add_folder(&mut project, name, &number("low", 0)),
                _ => add_folder(&mut project, name, "pub from Low use low\n"),
            match name {
            }
        add_folder(&mut project, "Low", &number("low", 0));
        add_folder(&mut project, folder, "");
        assert!(computed(text).is_empty(), "{text}");
        assert!(report.is_accepted(), "{:?}", report.error(0));
        assert_refused(project, "can't be named");
        check(project)
        check(project).is_ok()
        files.add(name, text, location_id);
        for name in names {
        let [ty, body] = [ty, body].map(|module| Term::global(path(module), "it"));
        let file = "from Own use it\nfrom Prim.Native.Nat use ℕ\nholds : Id ℕ it 0\nholds = refl\n";
        let list = [("Lib.antt", "mod Inner\n"), ("Inner.antt", &text)];
        let mut module = Module::default();
        let mut module = Module::default();
        let mut module = Module::default();
        let mut project = Project::default();
        let mut project = Project::default();
        let mut project = Project::default();
        let mut project = Project::default();
        let mut project = Project::default();
        let mut project = Project::default();
        let report = report(project);
        let text = format!("same : Type 0 → Type 0\nsame it = {body}\n");
        let ty = Term::snippet("Option (List ℕ)", 0, 0, "");
        module.define("it", natural(), Term::Number(0), opaque, 0);
        module.define("it", ty, Term::snippet(text, 0, 1, ""), false, 2);
        module.define("own", ty, body, false, 0);
        module.fingerprint().word(0)
        module.open(path("Lists"));
        project
        project
        project.add_files(&path("A"), files(&list));
        project.add_files(&path("A.B"), library(""));
        project.add_files(&path("Lists"), library(LISTS));
        project.add_files(&path("User"), library("pub from High use low\n"));
        project.add_files(&path("User"), library(file));
        project.add_module(&path("Own"), module);
        project.add_module(&path("Own"), module);
        project.compute(&path("Own"), "it");
        report.computed(0).to_vec()
        return Ok(());
        }
    antt_facade::check(project, own_folder("cache").to_str().unwrap(), 2)
    assert!(!is_seen(true));
    assert!(antt_facade::check(whole, &cache("whole"), 2).is_accepted());
    assert!(error.message().contains(words), "{error:?}");
    assert!(is_seen(false));
    assert_eq!(computed(bytes), [0, 255, 7, 1]);
    assert_eq!(error.location_id(), FIRST_FILE + 1, "{error:?}");
    assert_ne!(fingerprint("A", "B"), fingerprint("B", "A"));
    assert_refused(project, "may not contain");
    assert_refused(with_order(["High", "Low"]), "cannot import");
    check(last).unwrap();
    check(project).unwrap();
    check(with_order(["Low", "High"])).unwrap();
    Err(report.error(0))
    exporting.add_cache(&cache("whole"));
    exporting.add_files(&path("Middle"), library("pub from Low use low\n"));
    exporting.export(&path("Middle"));
    files
    files(&[("Lib.antt", text)])
    for ((name, text), location_id) in list.iter().zip(FIRST_FILE..) {
    for folder in ["A", "Prim", "A-B"] {
    for text in ["none", "some (more 1 (more 256 end))", "some (more (suc 255) end)"] {
    format!("from Prim.Native.Nat use ℕ\nabbrev pub {name} : ℕ\n{name} = {value}\n")
    if report.is_accepted() {
    last.add_cache(&cache("whole"));
    last.add_files(&path("User"), library("pub from Middle use low\n"));
    last.add_interface(exported.interface());
    let (process, thread) = (std::process::id(), std::thread::current().id());
    let bytes = "some (more 0 (more 255 (more (suc 6) (more (suc zero) end))))";
    let cache = |step| own_folder(step).to_str().unwrap().to_string();
    let cited = Term::global(path("A.B"), "inner");
    let computed = |text| {
    let error = check(project).unwrap_err();
    let error = with_body("?").unwrap_err();
    let exported = antt_facade::check(exporting, &cache("exporting"), 2);
    let fingerprint = |ty, body| {
    let folder = own_folder(name);
    let is_seen = |opaque| {
    let mut exporting = with_folder();
    let mut files = Files::default();
    let mut last = with_folder();
    let mut module = Module::default();
    let mut path = Path::default();
    let mut project = Project::default();
    let mut project = Project::default();
    let mut whole = with_folder();
    let report = report(project);
    let test = format!("antt-libraries-{process}-{thread:?}");
    let with_body = |body| {
    let with_folder = || {
    let with_order = |names: [&str; 2]| {
    module.define("it", natural(), cited, false, 0);
    name.split('.').for_each(|part| path.push(part));
    path
    project.add_files(&path("A"), library(""));
    project.add_files(&path("A-B"), library(""));
    project.add_files(&path("A.B"), library(&number("inner", 0)));
    project.add_folder(name, folder.to_str().unwrap());
    project.add_module(&path("Own"), module);
    std::env::temp_dir().join(test).join(name)
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join("Lib.antt"), text).unwrap();
    Term::global(path("Prim.Native.Nat"), "ℕ")
    whole.check_whole("Low");
    with_body("it").unwrap();
    }
    }
    }
    }
    };
    };
    };
    };
    };
    };
  end : List A
  more : A → List A → List A
  none : Option A
  some : A → Option A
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
#[track_caller]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! How a project names its libraries, which of them see which, and what a check covers.
/// A path that belongs to this test.
/// Each is a name and a text. Their location ids count from `FIRST_FILE`.
/// Writes a library of one file, and adds it as a folder.
const FIRST_FILE: u32 = 10;
const LISTS: &str = "pub from Prim.Native.Nat use ℕ, suc, zero
fn a_file_that_nothing_imports_is_checked() {
fn a_fingerprint_covers_the_module_of_an_item() {
fn a_folder_hides_no_library() {
fn a_folder_imports_only_earlier_ones() {
fn a_path_has_no_dash() {
fn add_folder(project: &mut Project, name: &str, text: &str) {
fn an_opaque_body_is_hidden() {
fn assert_refused(project: Project, words: &str) {
fn check(project: Project) -> Result<(), Error> {
fn files(list: &[(&str, &str)]) -> Files {
fn library(text: &str) -> Files {
fn natural() -> Term {
fn number(name: &str, value: u32) -> String {
fn only_bytes_are_computed() {
fn own_folder(name: &str) -> PathBuf {
fn path(name: &str) -> Path {
fn report(project: Project) -> Report {
fn the_last_check_gets_a_folders_records_from_its_cache() {
fn the_library_with_the_longest_path_has_the_module() {
pub data List (A : Type 0) : Type 0 where
pub data Option (A : Type 0) : Type 0 where
use antt_facade::Error;
use antt_facade::Files;
use antt_facade::Module;
use antt_facade::Path;
use antt_facade::Project;
use antt_facade::Report;
use antt_facade::Term;
use std::path::PathBuf;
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
