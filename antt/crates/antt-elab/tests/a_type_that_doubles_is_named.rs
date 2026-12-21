// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `hcom`, `com`, `cap` and a pair at a composite type carry their type into the term. Under `let`s that double a type the term names them.

use antt_elab::session::{Status, check_file};

/// Written out, `T24` has about 2 ^ 26 nodes.
#[test]
fn each_form_is_cheap_under_24_lets() {
    let lets: String = (1..=24)
        .map(|k| format!("let T{k} = T{0} → T{0} in ", k - 1))
        .collect();
    for form in [
        "let x : T24 → T24 = λ u. hcom 0 1 u [ i = 0 ↦ _. u ]",
        "let x : T24 → T24 = λ u. com 0 1 (_. T24) u [ ]",
        "let x : T24 → hcom 0 1 T24 [ ] = λ u. ([ ], u)",
