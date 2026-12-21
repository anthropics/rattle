






































        add_stored(&mut project, interface, *is_passed_on);
        assert_eq!(error.message(), "an interface is damaged");
        damaged[at] ^= 1;
        let error = step_over_stored("B", &[(&damaged, false)], &lemma_from("A")).unwrap_err();
        let mut damaged = a.clone();
        let text = format!("pub k : ℕ\nk = {value}\npub law : {law}\nunfolding k\nlaw = omega");
        let text = format!("pub k : ℕ\nk = {value}\npub law : {law}\nunfolding k\nlaw = omega");
        let text = format!("pub {it} : ℕ\n{it} = 0");
        project.export(&path);
        return Ok(report.interface().to_vec());
        step("A", &[], &text).unwrap()
        step("A", &[], &text).unwrap()
        step("A", &[], &text).unwrap()
    &interface[records_length(interface)..]
    // Only the link refuses it: a step that exports assumes one build.
    assert!(error.message().contains("twice"), "{error:?}");
    assert!(error.message().contains(reason), "{error:?}");
    assert!(first == second);
    assert!(interface.len() > 1 << 18);
    assert_eq!(error.message(), "an interface is damaged");
    assert_eq!(error.message(), "an interface is damaged");
    assert_eq!(error.message(), "an interface is damaged");
    below.iter().for_each(|it| project.add_interface(it));
    damaged
    damaged[at] ^= 1;
    Err(report.error(0))
    files.add("Lib.antt", &text, NO_LOCATION);
    for (interface, is_passed_on) in below {
    for at in (first + 16..a.len()).step_by(97) {
    format!("from {library} use lemma as other\n{}", lemma("other"))
    format!("pub lemma : 1 ≤ 2\nlemma = {proof}")
    if library != "Last" {
    if report.is_accepted() {
    interface
    let (mut path, mut files) = (Path::default(), Files::default());
    let (mut project, length) = (Project::default(), without_records(&other).len() as u64);
    let (path, expected) = (file.to_str().unwrap(), &without_records(&a)[..16]);
    let (path, length) = (file.to_str().unwrap(), rest.len() as u64);
    let (records, rest) = interface.split_at(records_length(interface));
    let (zero, one) = (number(0, "k ≤ 0"), number(1, "1 ≤ k"));
    let (zero, one) = (number(0, "k ≤ 0"), number(1, "1 ≤ k"));
    let [a, other] = ["first", "other"].map(|it| {
    let a = large_library();
    let a = step("A", &[], "pub k : ℕ\nk = 0").unwrap();
    let a = step("A", &[], &lemma("omega")).unwrap();
    let a = step("A", &[], &lemma("omega")).unwrap();
    let a = step("A", &[], &lemma("omega")).unwrap();
    let a = step("A", &[], &lemma("omega")).unwrap();
    let a_by_b = step("A", &[without_records(&b)], &lemma_from("B")).unwrap();
    let above = step("B", &[&first], &lemma_from("A")).unwrap();
    let alone = step("B", &[without_records(&zero)], text).unwrap();
    let at = (from..interface.len()).find(|at| is_at(text, at)).unwrap();
    let b = step("B", &[], &lemma("omega")).unwrap();
    let b = step("B", &[without_records(&a)], &lemma_from("A")).unwrap();
    let b_by_a = step("B", &[without_records(&a)], &lemma_from("A")).unwrap();
    let cache = std::env::temp_dir().join(format!("antt-facade-{test:?}-{library}"));
    let damaged = damaged_after(&a, "--@ body", "n1000_wanted");
    let damaged = damaged_after(&large_library(), "--@ body", "n1000_wanted");
    let error = step("Last", below, text).unwrap_err();
    let error = step_over("B", project, &lemma("omega")).unwrap_err();
    let error = step_over_stored("B", &[(&a, true), (&a, true)], &lemma_from("A")).unwrap_err();
    let error = step_over_stored("B", &[(&damaged, false)], text).unwrap_err();
    let error = step_over_stored("B", &[(&damaged, true)], &lemma("omega")).unwrap_err();
    let file = (std::process::id(), FILES.fetch_add(1, Ordering::Relaxed));
    let file = std::env::temp_dir().join(format!("antt-facade-{file:?}.stored"));
    let file = std::env::temp_dir().join(format!("antt-facade-{}.other", std::process::id()));
    let first = records_length(&a);
    let first = step("A", &[], &lemma("omega")).unwrap();
    let from = (0..interface.len()).rfind(|at| is_at(marker, at)).unwrap();
    let interface = step("A", &[], &text).unwrap();
    let is_at = |text: &str, at: &usize| interface[*at..].starts_with(text.as_bytes());
    let mut damaged = interface.to_vec();
    let mut project = Project::default();
    let mut project = Project::default();
    let number = |name: String| format!("abbrev pub {name} : ℕ\n{name} = 7\n");
    let number = |value, law| {
    let number = |value, law| {
    let others = (0..2000).map(|index| number(format!("n{index}")));
    let passing = step_over_stored("C", &[(&a, true)], &lemma("omega")).unwrap();
    let passing = step_over_stored("C", &[(&one, true)], &lemma("omega")).unwrap();
    let report = antt_facade::check(project, cache.to_str().unwrap(), 2);
    let second = step("A", &[], &lemma("let h : 1 ≤ 2 = omega in h")).unwrap();
    let sharing = step_over_stored("B", &[(&a, false)], text).unwrap();
    let sharing = step_over_stored("B", &[(without_records(&zero), false)], text).unwrap();
    let test = (std::process::id(), std::thread::current().id());
    let text = "from A use k, law\npub small : k ≤ 0\nsmall = law";
    let text = "from A use k, law\npub small : k ≤ 0\nsmall = law";
    let text = "from A use k\nfrom B use lemma\npub again : k ≤ k\nagain = lemma";
    let text = "from A use k\npub lemma : k ≤ k\nlemma = omega";
    let text = "from A use law\nfrom B use small\npub no : 1 ≤ 0\nno = omega (law, small)";
    let text = "from A use law\nfrom B use small\npub no : 1 ≤ 0\nno = omega only law small";
    let text = "from A use n1000_wanted\npub small : n1000_wanted ≤ 7\nsmall = omega";
    let text = format!("from Prim.Native.Nat use ℕ, ◌≤◌\n{text}\npub unused : ℕ\nunused = 0\n");
    let text = lemma_from("B");
    let text = String::from_iter(others.chain([number("n1000_wanted".to_string())]));
    let with_records = step("B", &[&zero], text).unwrap();
    path.push(library);
    project.add_files(&path, files);
    project.add_stored_interface(&[], path, 0, length, expected, true, false);
    project.add_stored_interface(records, path, 6, length, &rest[..16], true, is_passed_on);
    refused(&[&a, without_records(&b)], &text, "no step wrote");
    refused(&[&a_by_b, &b_by_a], &lemma_from("B"), "one build");
    refused(&[&b], &text, "no step wrote");
    refused(&[&one, &alone], text, "one build");
    refused(&[&one, &with_records], text, "one build");
    refused(&[&passing, &sharing], text, "one build");
    static FILES: AtomicUsize = AtomicUsize::new(0);
    std::fs::write(&file, [b"before", rest, b"after"].concat()).unwrap();
    std::fs::write(&file, without_records(&other)).unwrap();
    step("C", &[&one, &alone], text).unwrap();
    step("Last", &[&a, &b], &text).unwrap();
    step("Last", &[&second, &above], &lemma_from("B")).unwrap();
    step("Last", &[&sharing, &passing], text).unwrap();
    step("Last", &[&sharing], text).unwrap_err();
    step_over(library, project, text)
    step_over(library, project, text)
    step_over_stored("B", &[(&a, false)], text).unwrap();
    }
    }
    }
    }
    });
    };
    };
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
//! Editing an opaque body changes no interface, and the last check refuses a mix of two builds.
/// Adds the interface from the middle of a file.
/// Checks a library of one file, and exports it unless it is `Last`.
/// Flips a bit where the text first comes after the last `marker`.
/// It is too large to be read at once.
/// Together they would say that one number is at most 0 and at least 1.
fn a_new_proof_changes_no_interface() {
fn a_shared_library_has_to_come_from_elsewhere() {
fn add_stored(project: &mut Project, interface: &[u8], is_passed_on: bool) {
fn an_interface_has_each_module_once() {
fn damaged_after(interface: &[u8], marker: &str, text: &str) -> Vec<u8> {
fn large_library() -> Vec<u8> {
fn lemma(proof: &str) -> String {
fn lemma_from(library: &str) -> String {
fn refused(below: &[&[u8]], text: &str, reason: &str) {
fn rejects_a_file_with_another_interface() {
fn rejects_a_shared_library_of_another_build() {
fn rejects_damage_to_a_stored_interface() {
fn rejects_damage_to_an_item_that_is_read_late() {
fn rejects_damage_to_what_is_only_passed_on() {
fn rejects_two_lemmas_that_rest_on_each_other() {
fn rejects_two_states_of_an_opaque_definition() {
fn step(library: &str, below: &[&[u8]], text: &str) -> Result<Vec<u8>, Error> {
fn step_over(library: &str, mut project: Project, text: &str) -> Result<Vec<u8>, Error> {
fn step_over_stored(library: &str, below: &[(&[u8], bool)], text: &str) -> Result<Vec<u8>, Error> {
fn the_link_needs_every_record() {
fn without_records(interface: &[u8]) -> &[u8] {
use antt_facade::Error;
use antt_facade::Files;
use antt_facade::NO_LOCATION;
use antt_facade::Path;
use antt_facade::Project;
use antt_facade::records_length;
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering;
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
