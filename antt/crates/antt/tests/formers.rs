// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `std.Former`, `Mu` and `Sorted`, and what `std` lets a client unfold, seen from another library: through the built binary, over the real `lib`. The texts are the
//! files of `tests/formers/`.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

/// A module of the scratch library, and what `antt report` is to say of it.
struct Module {
    name: &'static str,
    text: &'static str,
    declarations: usize,
    /// each error: its declaration, and the first word of the clause or record field in which it stands
    errors: &'static [(&'static str, &'static str)],
}

const MODULES: [Module; 6] = [
    Module {
        name: "Uses",
        text: include_str!("formers/Uses.antt"),
        declarations: 41,
        errors: &[],
    },
    Module {
        name: "Controls",
        text: include_str!("formers/Controls.antt"),
        declarations: 7,
        errors: &[
            ("at-an-option", "at-an-option"),
            ("at-a-list", "at-a-list"),
            ("loses", "get-put"),
            ("loses", "put-get"),
            ("doubles", "put-get"),
            ("forgets", "get-put"),
            ("swaps", "get-map"),
        ],
    },
    Module {
        name: "MuUses",
        text: include_str!("formers/MuUses.antt"),
        declarations: 31,
        errors: &[("at-a-variable", "at-a-variable")],
    },
    Module {
        name: "Sealed",
        text: include_str!("formers/Sealed.antt"),
        declarations: 12,
        errors: &[],
    },
    Module {
        name: "SortedUses",
        text: include_str!("formers/SortedUses.antt"),
        declarations: 34,
        errors: &[],
    },
    Module {
        name: "Opens",
        text: include_str!("formers/Opens.antt"),
        declarations: 11,
