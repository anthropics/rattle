// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A string literal is a borrowed `str`, and nothing else.

fn as_a_number() -> u8 {
    "a"
}

fn as_other_text() {
    let _owned: String = "c";
    let _bytes: &[u8] = "d";
}

