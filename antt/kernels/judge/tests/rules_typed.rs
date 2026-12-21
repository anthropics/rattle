// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The kernel types its own fixed texts: rules.core.antt goes through the door.

mod common;

/// `spoil` may change an item's text.
fn answers(spoil: impl Fn(&str) -> String) -> Vec<(String, u8)> {
    let items = include_str!("rules.core.antt").split("\n\n");
    let file = Vec::from_iter(items.map(|item| spoil(item.trim()))).join("\n\n");
    common::answers(&file, (1 << 28) - 1, (1 << 28) - 1)
}

#[test]
fn each_text_has_its_type_owes_what_it_should_and_is_its_left_side() {
    let all = answers(str::to_string);
    assert_eq!(all.len(), 42);
    all.iter()
        .for_each(|(name, answer)| assert_eq!(*answer, 0, "{name}"));
}
