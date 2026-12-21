// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A built group's refusal by a tactic, recorded by a run under the flag with a hole in the session, and taken by a run without it.
use super::*;
use crate::build::{Lhs, Node};
use crate::fmt::FmtScope;
use crate::plugin::{
    Bracket, BuiltImport, BuiltModule, Filling, NamedTactic, Plugin, PluginModule, Plugins,
    Refusal, Scope, WithPlugins,
};
use crate::session::{Child, RecordUse};
use crate::span::Span;
use std::sync::Arc;

struct Gen;

impl Plugin for Gen {
    fn root(&self) -> &str {
        "Ov"
    }
    fn describe(&self) -> String {
        "this test".into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        Some(Child::among(["Ov.T", "Ov.Gen"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let built = (name != "Ov.T").then(|| BuiltModule {
            stretches: vec![crate::plugin::Stretch::at_the_margin(
                "t",
                crate::span::Handle(0),
            )],
            imports: vec![BuiltImport {
                module: "Ov.T".to_string(),
                at: crate::span::Handle(0).into(),
            }],
            ..BuiltModule::default()
        });
        Ok(PluginModule {
            built,
            syntax: Vec::new(),
            identity: String::new(),
            keeps_its_imports: false,
        })
    }
    fn tactics(&self, _: &str) -> Vec<NamedTactic> {
        Vec::new()
    }
    fn build(&self, at: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        Err(Refusal::new(at.whole, "it has no syntax"))
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Err(Refusal::new(at.whole, "it has no syntax"))
    }
    fn fill<'t>(
        &self,
        _: &str,
        mut m: Filling<'_, 't>,
        mut names: crate::names::NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let t = std::sync::Arc::clone(m.import("Ov.T").expect("stated").as_ref().expect("loaded"));
        let id = |name: &str| t.named(name)[0].global;
        let search = m.prelude().named("search")[0].global;
        let at = Span::new(0, 1);
        let mut g = m.builder().group(&[], &[]);
        g.no_unfolding_help();
        let ty = g.global(id("G"), at);
        let no = g.global(id("no"), at);
        let call = g.tactic(search, 0, at, vec![no], at);
