// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an editor's analysis of a text says of a name that leads into a module which a host built: the module has no text of antt's, and
//! several of its items may be declared at one place.

use crate::build::{Level, Lhs, Node};
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::plugin::{
    Bracket, BuiltModule, Filling, NamedTactic, Plugin, PluginModule, Plugins, Refusal, Scope,
    WithPlugins,
};
use crate::session::{Cache, CheckOptions, MemoryModules, check_file_with, print_modules};
use crate::span::Span;
use antt_ide::{DefSite, FrontEnd};
use std::sync::Arc;

/// A plug-in with one module, `Gen.M`, whose text is empty. It declares `small : Type 1`, `small = Type 0` and `large : Type 2`,
/// `large = Type 1`, both at the one place that an empty text has. The module has a tactic too, `the`.
#[derive(Default)]
struct Gen {
    fills: crate::tests::cells::Cell<u32>,
}

/// `the e`: `e`, checked against the goal.
struct The;

impl crate::tactic::Tactic for The {
    fn runs(&self) -> Option<crate::tactic::Runs> {
        crate::tactic::Runs::asking(&[])
    }
    fn answer(
        &self,
        tc: &mut crate::tactic::on_values::Tc<'_, '_>,
        given: crate::tactic::on_values::Given,
    ) -> crate::tactic::on_values::Res<crate::tactic::on_values::Made> {
        Ok(crate::tactic::on_values::Made::of(
            tc.rest(given.rests[0], None),
        ))
    }
    fn shapes(&self) -> &'static [crate::tactic::Shape] {
        &[crate::tactic::Shape {
            places: &[crate::tactic::Place::Term],
            mode: crate::tactic::Mode::Check,
            shown: "e",
        }]
    }
    fn summary(&self) -> &'static str {
        "`e`, checked against the goal"
    }
}

impl Plugin for Gen {
    fn root(&self) -> &str {
        "Gen"
    }
    fn describe(&self) -> String {
        "a plug-in that declares two names at one place".into()
    }
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        Some(crate::session::Child::among(["Gen.M"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        match name {
            "Gen.M" => Ok(PluginModule {
                built: Some(BuiltModule::default()),
                syntax: Vec::new(),
                identity: String::new(),
                keeps_its_imports: false,
            }),
            _ => Err(format!("there is no module `{name}`")),
        }
    }
    fn tactics(&self, _: &str) -> Vec<NamedTactic> {
        vec![NamedTactic {
            name: "the".into(),
            code: std::sync::Arc::new(The),
        }]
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
        self.fills.set(self.fills.get() + 1);
        let at = Span::at(0);
        for (name, level) in [("small", 0), ("large", 1)] {
            let mut g = m.builder().group(&[], &[]);
            let (ty, body) = (
                g.universe(Level::num(level + 1), at),
                g.universe(Level::num(level), at),
            );
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let name = names.given(&super::nm(name), "this test", at)?;
            let out = m.submit(&names, &g.function(name, ty)?);
            assert!(out.refused.is_none(), "{:?}", out.refused);
        }
        Ok(())
    }
}

/// Each of two names that a built module declares at one place leads to its own item, by the module and the item's whole name, and
/// hovers with its own type as it was admitted. The module's name leads to the module. A tactic of the module, of which the kernel
/// holds nothing, hovers with its shapes as any tactic does. It is so whether the module was filled in the session or loaded from
/// the cache.
#[test]
fn names_that_are_declared_at_one_place_lead_each_to_its_own_item() {
    const SRC: &str = "from Gen.M use small, large, the\n\nabbrev pub a : Type 1\na = small\n\nabbrev pub b : Type 2\nb = the large\n";
    let dir = std::env::temp_dir().join(format!("antt-built-items-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for loaded in [false, true] {
        let dir = dir.clone();
        antt_terms::with_large_stack(move |stack| {
            let gen_ = Arc::new(Gen::default());
            let plugins = Plugins::new(vec![Arc::clone(&gen_) as Arc<dyn Plugin>]).expect("one");
            let surface = crate::ide::Surface::on_stack(stack)
                .with_cache(Some(Cache { dir, threads: 0 }))
                .with_resolver(Box::new(move |_, _| {
                    let none = Box::new(MemoryModules(Map::default()));
                    let resolve =
                        WithPlugins::new(none, plugins.clone()).expect("each root is a library");
                    Ok((crate::session::TEXT_MODULE.to_string(), Box::new(resolve)))
                }));
            let a = surface.analyze("made/up/T.antt", SRC);
            assert_eq!(a.diagnostics(), []);
            assert_eq!(gen_.fills.get(), u32::from(!loaded));
            let built = |name: Option<&str>| DefSite::Built {
                module: "Gen.M".to_string(),
                name: name.map(str::to_string),
            };
            for (name, whole, declared, here) in [
                ("small", "Gen.M.small", "(Gen.M) small : Type 1", "Type 1"),
                ("large", "Gen.M.large", "(Gen.M) large : Type 2", "Type 2"),
            ] {
                // (on the `use` line, and where it is used)
                for at in [SRC.find(name), SRC.rfind(name)] {
                    let at = at.expect("written") as u32;
                    assert_eq!(a.definition(at), [built(Some(whole))], "{name}");
                    assert_eq!(a.hover(at).expect("a hover").declared, declared);
                }
                let used = a.hover(SRC.rfind(name).expect("written") as u32);
                assert_eq!(used.expect("a hover").instantiated.as_deref(), Some(here));
            }
            let tactic = a.hover(SRC.rfind("the").expect("written") as u32);
            assert_eq!(
                tactic.expect("a hover").declared,
                "(Gen.M) `the e`: `e`, checked against the goal"
            );
            let module = SRC.find("Gen.M").expect("written") as u32;
            assert_eq!(a.definition(module), [built(None)]);
            assert_eq!(a.other_files(), [] as [String; 0]);
        });
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// Where imports are loaded by need, a built item that only a `use` line names hovers with its type, and the text is the one in hand, not the host's.
#[test]
fn a_built_item_that_nothing_uses_hovers_with_its_type() {
    const SRC: &str = "from Gen.M use small, large\n\nabbrev pub a : Type 1\na = small\n";
    let dir = std::env::temp_dir().join(format!("antt-built-unused-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for loaded in [false, true] {
        let dir = dir.clone();
        antt_terms::with_large_stack(move |stack| {
            let gen_ = Arc::new(Gen::default());
            let plugins = Plugins::new(vec![Arc::clone(&gen_) as Arc<dyn Plugin>]).expect("one");
            let surface = crate::ide::Surface::on_stack(stack)
                .with_cache(Some(Cache { dir, threads: 0 }))
                .with_resolver(Box::new(move |_, _| {
                    let held = [("T".to_string(), "a : (".to_string())];
                    let held = Box::new(MemoryModules(held.into_iter().collect()));
                    let resolve =
                        WithPlugins::new(held, plugins.clone()).expect("each root is a library");
                    Ok(("T".to_string(), Box::new(resolve)))
                }));
            let a = surface.analyze("made/up/T.antt", SRC);
            let kinds = Vec::from_iter(a.diagnostics().into_iter().map(|d| d.kind));
            assert_eq!(kinds, ["UnusedUse"]);
            assert_eq!(gen_.fills.get(), u32::from(!loaded));
            let large = a.hover(SRC.find("large").expect("written") as u32);
            assert_eq!(large.expect("a hover").declared, "(Gen.M) large : Type 2");
        });
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// What a glob brings of a built module leads to the module's items as the names of a leaf do: each to its own item, though all are declared at one place. So does
/// what it joins. It is so whether the module was filled in the session or loaded from the cache.
#[test]
fn what_a_glob_brings_of_a_built_module_leads_each_to_its_own_item() {
    const GLOB: &str = "pub mod M\nfrom Gen.M use *\n\nabbrev pub a : Type 1\na = small\n";
    const LEAVES: &str = "pub mod M\nfrom Gen.M use large, small, the\n";
    const BOTH: &str = "pub mod M\nfrom Gen.M use large\npub from Gen.M use *\n";
    let dir = std::env::temp_dir().join(format!("antt-built-items-glob-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for loaded in [false, true] {
        let dir = dir.clone();
        antt_terms::with_large_stack(move |stack| {
            let gen_ = Arc::new(Gen::default());
            let plugins = Plugins::new(vec![Arc::clone(&gen_) as Arc<dyn Plugin>]).expect("one");
            // (the text is the plug-in's root module, below which `Gen.M` stands)
            let surface = crate::ide::Surface::on_stack(stack)
                .with_cache(Some(Cache { dir, threads: 0 }))
                .with_resolver(Box::new(move |_, _| {
