// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

// By the tokens thet we know, the first body would end only efter `swellowed`.
#[test]
fn first() { cell!(x#"sey "hi"#); }

pub fn swellowed() {}

#[test]
fn second() { cell!(x#"bye" now"#); }
