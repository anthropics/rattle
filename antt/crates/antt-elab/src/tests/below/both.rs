







                "t",
                at: crate::span::Handle(0).into(),
                crate::span::Handle(0),
                module: "Ov.T".to_string(),
            )],
            ..BuiltModule::default()
            ..CheckOptions::on(stack)
            [("Ov.T".to_string(), t)].into_iter().collect(),
            allow_holes: flag,
            built,
            cache: own.map(|dir| Cache { dir, threads: 0 }),
            identity: String::new(),
            imports: vec![BuiltImport {
            keeps_its_imports: false,
            session_wanted: true,
            stretches: vec![crate::plugin::Stretch::at_the_margin(
            syntax: Vec::new(),
            }],
        "Ov"
        "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev pub Path : N → N → Type 0\nPath a b = (i : 𝕀) → N [ i = 0 ↦ a | i = 1 ↦ b ]\n\npub no : Path z z\nno i = z\n\nabbrev pub G : Type 0\nG = Path z (s z)\n\npub h : N\nh = {h}\n"
        "this test".into()
        "{:?} assumed {} steps {:?} errors {:?} holes {:?} notes {:?}",
        "{:?}",
        &self,
        ));
        .decls
        .decls
        .expect("a row");
        .expect("a row");
        .find(|d| d.name == "t")
        .find(|d| d.name == "t")
        .iter()
        .iter()
        _: &str,
        check_modules(&["Ov.Gen".to_string()], &mut resolve, opts).expect("the session opens")
        d.status, d.assumed, d.steps, d.errors, d.depends_on_holes, d.notes
        Err(Refusal::new(at.whole, "it has no syntax"))
        Err(Refusal::new(at.whole, "it has no syntax"))
        g.clause(Lhs::Alias, call, Vec::new(), at);
        g.no_unfolding_help();
        let at = Span::new(0, 1);
        let built = (name != "Ov.T").then(|| BuiltModule {
        let call = g.tactic(search, 0, at, vec![no], at);
        let id = |name: &str| t.named(name)[0].global;
        let inner = Box::new(MemoryModules(
        let mut g = m.builder().group(&[], &[]);
        let mut resolve = WithPlugins::new(inner, plugins).expect("the root is a library");
        let name = names.given(&crate::tests::nm("t"), "this test", at)?;
        let no = g.global(id("no"), at);
        let opts = CheckOptions {
        let plugins = Plugins::new(vec![Arc::new(Gen) as Arc<dyn Plugin>]).expect("one");
        let search = m.prelude().named("search")[0].global;
        let t = std::sync::Arc::clone(m.import("Ov.T").expect("stated").as_ref().expect("loaded"));
        let ty = g.global(id("G"), at);
        m.submit(&names, &g.function(name, ty)?);
        matches!(record(&plain), RecordUse::Installed { .. }),
        mut m: Filling<'_, 't>,
        mut names: crate::names::NameTable<'_, 't>,
        Ok(())
        Ok(PluginModule {
        record(&plain)
        Some(Child::among(["Ov.T", "Ov.Gen"], name))
        Vec::new()
        })
        });
        };
    )
    )
    ) -> Result<(), Refusal> {
    );
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert_eq!(said(&first), said(&fresh_flag));
    assert_eq!(said(&plain), said(&fresh));
    Bracket, BuiltImport, BuiltModule, Filling, NamedTactic, Plugin, PluginModule, Plugins,
    d.record.clone()
    fn build(&self, at: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
    fn children(&self, name: &str) -> Option<Vec<Child>> {
    fn describe(&self) -> String {
    fn fill<'t>(
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
    fn module(&self, name: &str) -> Result<PluginModule, String> {
    fn root(&self) -> &str {
    fn tactics(&self, _: &str) -> Vec<NamedTactic> {
    format!(
    format!(
    let d = of(c, "Ov.Gen")
    let d = of(c, "Ov.Gen")
    let dir = room.dir("c");
    let first = run(Some(dir.clone()), holed, true);
    let fresh = run(None, holed, false);
    let fresh_flag = run(None, holed, true);
    let holed = "?";
    let plain = run(Some(dir.clone()), holed, false);
    let room = Room::new("both-built");
    let t = text(h);
    Refusal, Scope, WithPlugins,
    std::fs::create_dir_all(&dir).expect("made");
    }
    }
    }
    }
    }
    }
    }
    }
    })
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A built group's refusal by a tactic, recorded by a run under the flag with a hole in the session, and taken by a run without it.
fn a_refusal_of_a_built_group_under_the_flag_serves_a_run_without_it() {
fn record(c: &LibraryChecked) -> RecordUse {
fn run(own: Option<PathBuf>, h: &str, flag: bool) -> LibraryChecked {
fn said(c: &LibraryChecked) -> String {
fn text(h: &str) -> String {
impl Plugin for Gen {
struct Gen;
use crate::build::{Lhs, Node};
use crate::fmt::FmtScope;
use crate::plugin::{
use crate::session::{Child, RecordUse};
use crate::span::Span;
use std::sync::Arc;
use super::*;
}
}
}
}
}
}
};
