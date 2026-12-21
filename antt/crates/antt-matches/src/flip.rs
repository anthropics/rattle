// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Switches for a build that tests antt (`tools/cfg/second-reading.toml`). Each turns the other way
//! something on which no meaning may depend. The variable `ANTT_FLIP` names those that are on, with commas between.
//!
//! They stand here because antt-elab can name this crate, and this crate names no other. No program for users has this file, so its
//! state is global, as the kernel's switch for the plain way is.

use crate::deriv::Split;
use crate::sem::{At, Declared, ElimHead, Rule, Sem, Tm};
use crate::split::{Case, case};
use crate::state::State;
use crate::text::{Function, Unserved};
use crate::tree::Alive;
use crate::why::Made;
use std::cell::Cell;
use std::rc::Rc;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU32, Ordering};
use std::thread::LocalKey;

/// What is turned. `tools/second-reading/README.md` says what each does.
#[derive(Clone, Copy)]
#[allow(missing_docs)]
pub enum Flip {
    Nodes,
    Share,
    Fresh,
    Cases,
    Faces,
    Waits,
    Leave,
    Alone,
    Lists,
}

const NAMES: [&str; 9] = [
    "nodes", "share", "fresh", "cases", "faces", "waits", "leave", "alone", "lists",
];

/// From `Cases` on, a flip acts inside a declaration's run, so the run can be made again [`without`] it.
const IN_A_RUN: u32 = !0 << Flip::Cases as u32;

static ACTED: [AtomicU32; NAMES.len()] = [const { AtomicU32::new(0) }; NAMES.len()];

thread_local! {
    static OFF: Cell<bool> = const { Cell::new(false) };
}

/// The flips as bits, and the number after `nodes=`.
fn asked() -> (u32, u32) {
    static ASKED: OnceLock<(u32, u32)> = OnceLock::new();
    *ASKED.get_or_init(|| {
        let all = std::env::var("ANTT_FLIP").unwrap_or_default();
        let (mut bits, mut seed) = (0, 1);
        for word in all.split(',').filter(|it| !it.is_empty()) {
            let (name, number) = word.split_once('=').unwrap_or((word, ""));
            let known = NAMES.iter().position(|it| *it == name);
            bits |= 1 << known.unwrap_or_else(|| panic!("ANTT_FLIP: no flip is called {name}"));
            seed = number.parse().unwrap_or(seed);
        }
        (bits, seed)
    })
}

fn on_now() -> u32 {
    asked().0 & if OFF.get() { !IN_A_RUN } else { !0 }
}

/// Whether `flip` is on.
pub fn on(flip: Flip) -> bool {
    on_now() & 1 << flip as u32 != 0
}

/// [`on`], and a yes is counted.
pub fn acts(flip: Flip) -> bool {
    let on = on(flip);
    ACTED[flip as usize].fetch_add(on.into(), Ordering::Relaxed);
    on
}

/// Whether a flip is on that a run can be made [`without`].
pub fn some_act_in_a_run() -> bool {
    on_now() & IN_A_RUN != 0
}

