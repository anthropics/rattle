// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! String literals, wherever one may stand.

use std::ffi::CStr;

const ONE: &str = "a";
const LIST: &[&str] = &["d", "dd"];
const FOR_C: &CStr = c"e";
const LENGTH: usize = len("four");
static TWO: &str = "bb";
static PAIR: [&str; 2] = ["c", ""];

struct Sized([u8; len("xy")]);

thread_local! {
    static OWN: &'static str = "t";
}

const fn len(text: &str) -> usize {
    text.len()
}

fn promoted() -> (&'static [&'static str], &'static Option<&'static str>, &'static &'static str) {
    (&["p", "q"], &Some("o"), &"r")
}

fn matched(text: &str) -> u8 {
    match text {
        "" => 1,
