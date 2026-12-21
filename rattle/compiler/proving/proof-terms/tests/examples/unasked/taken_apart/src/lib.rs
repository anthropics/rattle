







            _ => panic!("the letter is gone"),
            Held::Letter { sender, .. } => Some((pages, sender)),
        _ => panic!("no receipt is written for this"),
        _ => panic!("the desk holds no letter"),
        _ => panic!("the desk holds something else"),
        held
        Held::Key(0) => String::new(),
        Held::Letter { sender, .. } => sender,
        Held::Letter { sender, .. } => sender,
        Held::Letter { sender, .. } => Some(sender),
        Held::Nothing
        Held::Nothing => None,
        match handed_over(pigeonhole) {
        None
        }
    if let Held::Letter { pages: 0, .. } = held {
    if let Some(Held::Letter { pages, .. }) = *pigeonhole {
    Key(u8),
    Letter { sender: String, pages: u8 },
    match handed_over(pigeonhole) {
    match sorted(held) {
    match sorted(held) {
    Nothing,
    pigeonhole.take().unwrap_or(Held::Nothing)
    Umbrella,
    }
    }
    }
    }
    }
    } else {
    } else {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A `match` takes a call's result apart by value and panics in an arm for several variants. None has a goal.
/// A letter with no pages is thrown away.
/// Clears the pigeonhole.
/// The count of pages is copied while the letter still lies in the pigeonhole.
/// The last arm also stands for each key but the one to room 0, the lobby.
/// What a front desk holds for a guest.
fn handed_over(pigeonhole: &mut Option<Held>) -> Held {
fn sorted(held: Held) -> Held {
pub enum Held {
pub fn collected(pigeonhole: &mut Option<Held>) -> Option<(u8, String)> {
pub fn receipt(pigeonhole: &mut Option<Held>) -> String {
pub fn sender(held: Held) -> String {
pub fn sender_if_any(held: Held) -> Option<String> {
}
}
}
}
}
}
}
