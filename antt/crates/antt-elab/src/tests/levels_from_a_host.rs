// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Levels that a host passes over a `mod … where` line, and levels that a `use` line gives to a module's syntax.

use super::nm;
use crate::ast::Passes;
use crate::build::{Lhs, Node};
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::names::NameTable;
use crate::plugin::{
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, Stretch,
    WithPlugins,
};
use crate::report::library_kernel_views;
use crate::session::entry::{GuestScope, UseLine};
use crate::session::{
    BuiltAsTexts, Cache, CheckOptions, Child, MemoryModules, check_modules, print_modules,
};
use crate::span::Handle;
use antt_terms::level::{Level, LevelParam};
use std::sync::Arc;

const LIBRARY: [(&str, &str); 4] = [
    ("L", "pub mod Own\npub mod Face\npub mod Far\n"),
    (
        "L.Own",
        "mod Own {l} where\n\npub Holds : Type 0\nHolds = Unit {0}\n",
    ),
    (
        "L.Face",
        "mod Face {l} where\npub from L.Own {l + 1} use Holds as Up\npub from L.Far {l} use Far\n",
    ),
    (
        "L.Far",
        "mod Far {l} where\n\npub Far : Type 0\nFar = Unit {0}\n",
    ),
];

/// Whether the line of `H.Goal` has a bound, and how far above its level it passes `Holds` on.
struct Host(bool, u32);

fn above_the_first(by: u32) -> Passes {
    Passes::new(vec![Some(Level::param(LevelParam(0), by))])
}

impl Plugin for Host {
    fn root(&self) -> &str {
        "H"
    }
    fn describe(&self) -> String {
        "a host that passes levels".into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        Some(Child::among(["H.Goal"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let line = UseLine {
            applied: Some((2, above_the_first(self.1))),
            ..UseLine::new("L.Own.Holds", None, true, false, Default::default())
        };
        let built = BuiltModule {
            stretches: vec![Stretch::at_the_margin("Holds → Holds", Handle(0))],
            uses: vec![super::stated_use(line)],
            reads: super::leaves(&["L.Own.{Holds}", "L.Face.{Far}"]),
            ..BuiltModule::default()
        };
        match name {
            "H.Goal" => Ok(PluginModule::new(Some(built), vec!["⟦◌⟧".into()], "")),
            _ => Err("a node".into()),
        }
    }
    /// `H.Goal` names `Holds` by a leaf, by its id and at another level, and `Far`, which it has through another module.
    fn fill<'t>(
        &self,
        _: &str,
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let (at, mut builder) = (m.stretch(0), m.builder());
        let level = names.given(&nm("w"), "the host", at)?;
        let mut line = builder.module_line(&[level]);
        if self.0 {
            line.level_at_least(0, crate::build::Level::num(2), at);
        }
        let line = line.module_header(Vec::new(), at).expect("closes");
        let holds = m.named("L.Own", &nm("Holds"))[0].global;
        let far = m.named("L.Face", &nm("Far"))[0].global;
        let mut uses = super::leaves(&["L.Own.{Holds}"]);
        uses[0].applied = Some((2, above_the_first(1)));
        let scope = GuestScope {
            uses,
            ..GuestScope::default()
        };
        let seven = Passes::new(vec![Some(Level::constant(7))]);
        for goal in ["read", "cited", "other", "far"] {
            let mut g = builder.group(&[level], &[&line]);
            let body = match goal {
