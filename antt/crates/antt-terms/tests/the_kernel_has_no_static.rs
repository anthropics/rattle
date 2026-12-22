






                    !code[..at].ends_with(|c: char| c == '\'' || c == '_' || c.is_alphanumeric())
                    found.push(n + 1);
                if code.match_indices("static ").any(|it| begins_a_word(it.0)) {
                let begins_a_word = |at: usize| {
                }
                };
            continue;
            found.extend(lines.map(|n| format!("{}:{n}", path.display())));
            let lines = statics(&text).into_iter();
            let text = fs::read_to_string(&path).expect("a source file");
            look_below(&path, found);
            None => {
            None if FOR_TESTS.contains(&code.trim_start()) => passing_over = Some(indent),
            Some(_) => {}
            Some(at) if indent < at && !code.is_empty() => passing_over = None,
            Some(at) if indent == at && code.ends_with(['}', ';', ',']) => passing_over = None,
            }
        "the kernel keeps no global state, and these lines declare a `static`: {found:?}. Pass the state as an argument."
        &mut found,
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("src"),
        found.is_empty(),
        if path.file_stem().is_some_and(|it| it == "tests") {
        if path.is_dir() {
        let code = line.split("//").next().unwrap_or("").trim_end();
        let indent = code.len() - code.trim_start().len();
        let path = entry.expect("an entry of that folder").path();
        match passing_over {
        }
        }
        }
        } else if path.extension().is_some_and(|it| it == "rs") {
    #[cfg(test)]
    #[cfg(test)]
    );
    );
    assert!(
    assert_eq!(statics(text), [1, 3, 6, 14]);
    for (n, line) in text.lines().enumerate() {
    for entry in fs::read_dir(folder).expect("a folder of the kernel's sources") {
    found
    g();
    h()
    let mut found = Vec::new();
    let mut found = Vec::new();
    let mut passing_over = None;
    let text = "static A: u8 = 0;
    look_below(
    static E: u8 = 0;
    static mut B: u8 = 0; // static C
    thread_local! { static D: u8 = 0; }
    }
    }
";
#[cfg(test)]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The kernel keeps no global state: outside what is compiled for tests alone, it declares no `static`.
/// The numbers of the lines that declare a `static`. An item under an attribute of [`FOR_TESTS`] is passed over; rustfmt's layout tells where it ends.
const FOR_TESTS: [&str; 2] = ["#[cfg(test)]", "#[cfg(any(test, antt_plain_way))]"];
fn a_static_is_seen_wherever_it_stands() {
fn f(s: &'static str) {
fn look_below(folder: &Path, found: &mut Vec<String>) {
fn no_source_declares_a_static() {
fn statics(text: &str) -> Vec<usize> {
pub(crate) static F: u8 = 0;
thread_local! {
use std::fs;
use std::path::Path;
}
}
}
}
}
}
