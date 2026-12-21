// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt's own tactics use nothing of `antt-elab` that a plug-in's tactic could not use. This test target is a
//! crate of its own, and it compiles the very files of `src/elab/forms/`: so rustc holds that they name only public items.
//! It then runs what it compiled, handed in by a plug-in as any plug-in's tactics are. (`antt-tactics/tests/calls.rs` holds the same of their code.)

use std::sync::Arc;

use antt_elab::hash::Map;
use antt_elab::plugin::{Bracket, NamedTactic, Plugin, PluginModule, Plugins, Scope, WithPlugins};
use antt_elab::session::{CheckOptions, MemoryModules, Status, check_with};

#[path = "../src/elab/forms/mod.rs"]
#[allow(
    dead_code,
    unused_imports,
    reason = "the elaborator's crate makes the findings that these files declare"
)]
mod forms;

/// Its module `Ours.Tactics` exports the tactics as this crate compiled them, some under other names than in `Prim`: nothing may go by a name.
struct Ours;

const RENAMED: [(&str, &str); 6] = [
    ("rw", "turn"),
    ("rw⁻¹", "rw"),
    ("simp", "cc"),
    ("cc", "simp"),
    ("search", "first_of"),
    ("first_of", "search"),
];

impl Plugin for Ours {
    fn root(&self) -> &str {
        "Ours"
    }
    fn describe(&self) -> String {
        "antt's own tactics, compiled outside antt-elab".into()
    }
    fn children(&self, name: &str) -> Option<Vec<antt_elab::session::Child>> {
        Some(antt_elab::session::Child::among(["Ours.Tactics"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        match name {
            "Ours.Tactics" => Ok(PluginModule {
                built: None,
                syntax: Vec::new(),
                identity: String::new(),
                keeps_its_imports: false,
            }),
            _ => Err(format!("no module {name}")),
        }
    }
    fn tactics(&self, name: &str) -> Vec<NamedTactic> {
        match name {
            "Ours.Tactics" => (forms::prim().into_iter())
                .map(|(name, code)| NamedTactic {
                    name: (RENAMED.iter().find(|it| it.0 == name))
                        .map_or(name, |it| it.1)
                        .into(),
                    code,
                })
                .collect(),
            _ => Vec::new(),
        }
    }
    fn build(
        &self,
        _: &Bracket<'_>,
        _: &mut Scope<'_, '_, '_>,
    ) -> Result<antt_elab::build::Node, antt_elab::plugin::Refusal> {
        unreachable!("it exports no syntax")
    }
    fn format(
        &self,
        _: &Bracket<'_>,
        _: &mut antt_elab::fmt::FmtScope<'_>,
    ) -> Result<String, antt_elab::plugin::Refusal> {
        unreachable!("it exports no syntax")
    }
}

const PRE: &str = "\
from Ours.Tactics use turn as rw', rw as rw⁻¹', cc as simp', first_of as search', search as first_of'

data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

