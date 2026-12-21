// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Editing an opaque body changes no interface, and the last check refuses a mix of two builds.

use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering;

use antt_facade::Error;
use antt_facade::Files;
use antt_facade::NO_LOCATION;
use antt_facade::Path;
use antt_facade::Project;
use antt_facade::records_length;

/// Checks a library of one file, and exports it unless it is `Last`.
fn step(library: &str, below: &[&[u8]], text: &str) -> Result<Vec<u8>, Error> {
    let mut project = Project::default();
    below.iter().for_each(|it| project.add_interface(it));
    step_over(library, project, text)
}

fn step_over(library: &str, mut project: Project, text: &str) -> Result<Vec<u8>, Error> {
    let (mut path, mut files) = (Path::default(), Files::default());
    path.push(library);
    let text = format!("from Prim.Native.Nat use ℕ, ◌≤◌\n{text}\npub unused : ℕ\nunused = 0\n");
    files.add("Lib.antt", &text, NO_LOCATION);
    project.add_files(&path, files);
    if library != "Last" {
        project.export(&path);
    }

    let test = (std::process::id(), std::thread::current().id());
    let cache = std::env::temp_dir().join(format!("antt-facade-{test:?}-{library}"));
    let report = antt_facade::check(project, cache.to_str().unwrap(), 2);
    if report.is_accepted() {
        return Ok(report.interface().to_vec());
    }
    Err(report.error(0))
}

fn without_records(interface: &[u8]) -> &[u8] {
    &interface[records_length(interface)..]
}

#[track_caller]
fn refused(below: &[&[u8]], text: &str, reason: &str) {
    let error = step("Last", below, text).unwrap_err();
    assert!(error.message().contains(reason), "{error:?}");
}

fn lemma(proof: &str) -> String {
    format!("pub lemma : 1 ≤ 2\nlemma = {proof}")
}

fn lemma_from(library: &str) -> String {
    format!("from {library} use lemma as other\n{}", lemma("other"))
}

#[test]
fn a_new_proof_changes_no_interface() {
    let first = step("A", &[], &lemma("omega")).unwrap();
    let above = step("B", &[&first], &lemma_from("A")).unwrap();

    let second = step("A", &[], &lemma("let h : 1 ≤ 2 = omega in h")).unwrap();
    assert!(first == second);
    step("Last", &[&second, &above], &lemma_from("B")).unwrap();
}

#[test]
fn the_link_needs_every_record() {
    let a = step("A", &[], &lemma("omega")).unwrap();
    let b = step("B", &[without_records(&a)], &lemma_from("A")).unwrap();

    let text = lemma_from("B");
    refused(&[&b], &text, "no step wrote");
    refused(&[&a, without_records(&b)], &text, "no step wrote");
    step("Last", &[&a, &b], &text).unwrap();
}

#[test]
fn rejects_two_lemmas_that_rest_on_each_other() {
    let a = step("A", &[], &lemma("omega")).unwrap();
    let b_by_a = step("B", &[without_records(&a)], &lemma_from("A")).unwrap();

    let b = step("B", &[], &lemma("omega")).unwrap();
    let a_by_b = step("A", &[without_records(&b)], &lemma_from("B")).unwrap();

    refused(&[&a_by_b, &b_by_a], &lemma_from("B"), "one build");
}

/// Together they would say that one number is at most 0 and at least 1.
#[test]
fn rejects_two_states_of_an_opaque_definition() {
    let number = |value, law| {
        let text = format!("pub k : ℕ\nk = {value}\npub law : {law}\nunfolding k\nlaw = omega");
        step("A", &[], &text).unwrap()
    };
    let (zero, one) = (number(0, "k ≤ 0"), number(1, "1 ≤ k"));

    let text = "from A use k, law\npub small : k ≤ 0\nsmall = law";
    let with_records = step("B", &[&zero], text).unwrap();
    let alone = step("B", &[without_records(&zero)], text).unwrap();

    let text = "from A use law\nfrom B use small\npub no : 1 ≤ 0\nno = omega (law, small)";
    refused(&[&one, &with_records], text, "one build");
    refused(&[&one, &alone], text, "one build");

    // Only the link refuses it: a step that exports assumes one build.
    step("C", &[&one, &alone], text).unwrap();
}

/// Adds the interface from the middle of a file.
fn add_stored(project: &mut Project, interface: &[u8], is_passed_on: bool) {
    static FILES: AtomicUsize = AtomicUsize::new(0);
    let file = (std::process::id(), FILES.fetch_add(1, Ordering::Relaxed));
    let file = std::env::temp_dir().join(format!("antt-facade-{file:?}.stored"));
