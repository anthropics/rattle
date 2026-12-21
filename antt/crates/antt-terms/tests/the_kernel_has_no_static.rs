// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The kernel keeps no global state: outside what is compiled for tests alone, it declares no `static`.

use std::fs;
use std::path::Path;

const FOR_TESTS: [&str; 2] = ["#[cfg(test)]", "#[cfg(any(test, antt_plain_way))]"];

/// The numbers of the lines that declare a `static`. An item under an attribute of [`FOR_TESTS`] is passed over; rustfmt's layout tells where it ends.
fn statics(text: &str) -> Vec<usize> {
    let mut passing_over = None;
    let mut found = Vec::new();
    for (n, line) in text.lines().enumerate() {
        let code = line.split("//").next().unwrap_or("").trim_end();
        let indent = code.len() - code.trim_start().len();
        match passing_over {
            Some(at) if indent == at && code.ends_with(['}', ';', ',']) => passing_over = None,
            Some(at) if indent < at && !code.is_empty() => passing_over = None,
            Some(_) => {}
            None if FOR_TESTS.contains(&code.trim_start()) => passing_over = Some(indent),
            None => {
                let begins_a_word = |at: usize| {
                    !code[..at].ends_with(|c: char| c == '\'' || c == '_' || c.is_alphanumeric())
                };
                if code.match_indices("static ").any(|it| begins_a_word(it.0)) {
                    found.push(n + 1);
                }
            }
        }
    }
    found
}

fn look_below(folder: &Path, found: &mut Vec<String>) {
    for entry in fs::read_dir(folder).expect("a folder of the kernel's sources") {
        let path = entry.expect("an entry of that folder").path();
        if path.file_stem().is_some_and(|it| it == "tests") {
            continue;
        }
        if path.is_dir() {
