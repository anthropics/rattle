// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An iterator over matches stays ended, though its closure would now match.

fn fifth_call() -> impl FnMut(char) -> bool {
    let mut calls = 0;
    move |_| {
        calls += 1;
        calls == 5
    }
}

fn twice<I: Iterator>(mut found: I) {
