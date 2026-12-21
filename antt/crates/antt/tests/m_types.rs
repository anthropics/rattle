// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `std.M`, the M-type of a container, seen from another library: through the built binary, over the real
//! `lib`. A client has its operations and lemmas, and cannot unfold the construction. The texts are the files of
//! `tests/m_types/`. (They are no fixture library: the oracles that run over `fixtures/surface/libraries/` copy each tree by itself.)

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

/// A module of the scratch library, and what `antt report` is to say of it.
struct Module {
    name: &'static str,
    text: &'static str,
    /// the kind of the refusal that ends the file before any declaration is read, if one does
    stopped: Option<&'static str>,
    declarations: usize,
    /// each declaration that is not admitted, with its first error's kind
    not_admitted: &'static [(&'static str, &'static str)],
}

/// Three clients that are admitted by the interface alone, then seven texts that are refused; each file's first lines say what it shows.
const MODULES: [Module; 10] = [
    Module {
        name: "Stream",
        text: include_str!("m_types/Stream.antt"),
        stopped: None,
        declarations: 19,
        not_admitted: &[],
    },
    Module {
        name: "Held",
        text: include_str!("m_types/Held.antt"),
        stopped: None,
        declarations: 39,
        not_admitted: &[],
    },
    Module {
        name: "Indexed",
        text: include_str!("m_types/Indexed.antt"),
        stopped: None,
        declarations: 15,
        not_admitted: &[],
    },
    Module {
        name: "OutHoldIsNoRefl",
        text: include_str!("m_types/OutHoldIsNoRefl.antt"),
        stopped: None,
        declarations: 1,
        not_admitted: &[("out-hold-refl", "TypeMismatch")],
    },
    Module {
        name: "LooksInside",
        text: include_str!("m_types/LooksInside.antt"),
        stopped: None,
        declarations: 2,
        not_admitted: &[("unfolds", "Scope"), ("reads", "ExpectedRecord")],
    },
    Module {
        name: "NamesTheConstruction",
        text: include_str!("m_types/NamesTheConstruction.antt"),
        stopped: Some("Scope"),
        declarations: 0,
        not_admitted: &[],
    },
    Module {
        name: "WrongStop",
        text: include_str!("m_types/WrongStop.antt"),
        stopped: None,
        declarations: 2,
        not_admitted: &[("wrong", "TypeMismatch")],
    },
    Module {
        name: "WrongSystem",
