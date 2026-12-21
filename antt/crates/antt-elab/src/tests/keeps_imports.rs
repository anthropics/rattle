// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A plug-in's text that keeps its imports ([`PluginModule::keeps_its_imports`]) stands in the unfolding order as it does with its unused line off, over the cache too. Of a module that the plug-in builds the mark is ignored.

use crate::build::Node;
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::plugin::{
    Bracket, BuiltModule, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
};
use crate::session::{Cache, CheckOptions, Child, MemoryModules, Modules as _, check_modules};
use std::path::PathBuf;
use std::sync::Arc;

struct Keeps(bool);

impl Plugin for Keeps {
    fn root(&self) -> &str {
        "Kp"
    }
    fn describe(&self) -> String {
        "a plug-in with one text and one module that it builds".into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        Some(Child::among(["Kp.F", "Kp.Built"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        match name {
            "Kp.F" | "Kp.Built" => Ok(PluginModule {
                keeps_its_imports: self.0,
                ..PluginModule::new((name != "Kp.F").then(BuiltModule::default), Vec::new(), "")
            }),
            _ => Err("no such module".into()),
        }
    }
    fn build<'t>(&self, at: &Bracket<'_>, _: &mut Scope<'_, '_, 't>) -> Result<Node, Refusal> {
        Err(Refusal::new(at.whole, "it has no syntax"))
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Ok(at.text().into())
    }
}

const IDLE: &str = "from Mid use mid\n";

/// Which of `f` and `q` unfolds first decides how many steps it takes to solve `m`. The idle line would raise `Kp.F` over `Q`.
const TEXTS: [(&str, &str); 6] = [
    (
        "N",
        "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n",
    ),
    (
        "Low",
        "from N use ℕ, zero\n\nabbrev pub low : ℕ\nlow = zero\n",
    ),
    (
        "Mid",
        "from N use ℕ\nfrom Low use low\n\nabbrev pub mid : ℕ\nmid = low\n",
    ),
    (
        "Kp.F",
