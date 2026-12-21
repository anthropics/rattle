// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `match` takes a call's result apart by value and panics in an arm for several variants. None has a goal.

/// What a front desk holds for a guest.
pub enum Held {
    Nothing,
    Letter { sender: String, pages: u8 },
    Key(u8),
    Umbrella,
}

/// A letter with no pages is thrown away.
fn sorted(held: Held) -> Held {
    if let Held::Letter { pages: 0, .. } = held {
        Held::Nothing
    } else {
        held
    }
}

/// Clears the pigeonhole.
fn handed_over(pigeonhole: &mut Option<Held>) -> Held {
    pigeonhole.take().unwrap_or(Held::Nothing)
}

pub fn sender(held: Held) -> String {
    match sorted(held) {
        Held::Letter { sender, .. } => sender,
        _ => panic!("the desk holds no letter"),
