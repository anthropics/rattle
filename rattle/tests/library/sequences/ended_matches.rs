



        calls += 1;
        calls == 5
    let mut calls = 0;
    move |_| {
    println!("{} {}", found.next().is_some(), found.next().is_some());
    twice("a".matches("").skip(2));
    twice("a".rmatches("").skip(2));
    twice("abc".match_indices(fifth_call()));
    twice("abc".match_indices(fifth_call()).rev());
    twice("abc".matches(fifth_call()));
    twice("abc".matches(fifth_call()).rev());
    twice("abc".rmatch_indices(fifth_call()));
    twice("abc".rmatches(fifth_call()));
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An iterator over matches stays ended, though its closure would now match.
fn fifth_call() -> impl FnMut(char) -> bool {
fn main() {
fn twice<I: Iterator>(mut found: I) {
}
}
}
