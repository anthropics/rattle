









                ..CheckOptions::on(stack)
                ..PluginModule::new((name != "Kp.F").then(BuiltModule::default), Vec::new(), "")
                cache: dir.map(|dir| Cache { dir, threads: 0 }),
                keeps_its_imports: self.0,
            "Kp.F" | "Kp.Built" => Ok(PluginModule {
            &["User".to_string(), "Mid".to_string()],
            &mut resolver(keeps, line),
            _ => Err("no such module".into()),
            CheckOptions {
            }),
            },
        "a plug-in with one text and one module that it builds".into()
        "from N use ℕ, zero\n\nabbrev pub low : ℕ\nlow = zero\n",
        "from N use ℕ, zero\nfrom Kp.F use f\nfrom Q use q\n\nabbrev pick : {m : ℕ} → Id ℕ (f m) (q zero) → ℕ\npick p = zero\n\nabbrev pub uses : ℕ\nuses = pick refl\n",
        "from N use ℕ\nfrom Low use low\n\nabbrev pub mid : ℕ\nmid = low\n",
        "from N use ℕ\nfrom Low use low\n\nabbrev pub q : ℕ → ℕ\nq n = n\n\nabbrev leans : ℕ\nleans = low\n",
        "from N use ℕ\nfrom Mid use mid\n\nabbrev pub f : ℕ → ℕ\nf n = n\n",
        "Kp"
        "Kp.F",
        "Low",
        "Mid",
        "N",
        "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n",
        "Q",
        "User",
        )
        .expect("the session opens");
        assert!(c.accepted());
        assert_eq!(over_the_cache, uses(!first, IDLE, None));
        Err(Refusal::new(at.whole, "it has no syntax"))
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let c = check_modules(
        let dir = std::env::temp_dir().join(format!("antt-keeps-{first}-{}", std::process::id()));
        let over_the_cache = uses(!first, IDLE, Some(dir.clone()));
        let text = resolver(true, IDLE).read(name).expect("it is supplied");
        let user = &c.module("User").expect("reported").decls;
        let uses = user.iter().find(|d| d.name == "uses");
        match name {
        Ok(at.text().into())
        Some(Child::among(["Kp.F", "Kp.Built"], name))
        text.plugin.expect("by the plug-in").keeps_its_imports
        uses(first, IDLE, Some(dir.clone()));
        uses.map(|d| (d.steps.elaboration, d.steps.kernel))
        }
    (
    (
    (
    (
    (
    (
    ),
    ),
    ),
    ),
    ),
    ),
    antt_terms::with_large_stack(move |stack| {
    assert!(!keeps("Kp.Built"));
    assert!(keeps("Kp.F"), "PREMISE");
    assert_eq!(uses(true, IDLE, None), uses(true, "", None));
    assert_ne!(uses(true, IDLE, None), uses(false, IDLE, None), "PREMISE");
    Bracket, BuiltModule, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
    fn build<'t>(&self, at: &Bracket<'_>, _: &mut Scope<'_, '_, 't>) -> Result<Node, Refusal> {
    fn children(&self, name: &str) -> Option<Vec<Child>> {
    fn describe(&self) -> String {
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
    fn module(&self, name: &str) -> Result<PluginModule, String> {
    fn root(&self) -> &str {
    for first in [false, true] {
    let inner = Box::new(MemoryModules(Map::from_iter(texts)));
    let keeps = |name| {
    let plugins = Plugins::new(vec![Arc::new(Keeps(keeps))]).expect("one root");
    let texts = TEXTS.map(|(name, text)| (name.to_string(), text.replace(IDLE, line)));
    WithPlugins::new(inner, plugins).expect("its root is a library")
    }
    }
    }
    }
    }
    }
    }
    })
    };
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A plug-in's text that keeps its imports ([`PluginModule::keeps_its_imports`]) stands in the unfolding order as it does with its unused line off, over the cache too. Of a module that the plug-in builds the mark is ignored.
/// The steps of `User.uses`, if `User` is elaborated.
/// Which of `f` and `q` unfolds first decides how many steps it takes to solve `m`. The idle line would raise `Kp.F` over `Q`.
];
const IDLE: &str = "from Mid use mid\n";
const TEXTS: [(&str, &str); 6] = [
fn a_module_that_the_plugin_builds_does_not_keep_its_imports() {
fn an_idle_line_of_a_text_that_keeps_its_imports_raises_nothing() {
fn resolver(keeps: bool, line: &str) -> WithPlugins<'static> {
fn uses(keeps: bool, line: &'static str, dir: Option<PathBuf>) -> Option<(u64, u64)> {
impl Plugin for Keeps {
struct Keeps(bool);
use crate::build::Node;
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::plugin::{
use crate::session::{Cache, CheckOptions, Child, MemoryModules, Modules as _, check_modules};
use std::path::PathBuf;
use std::sync::Arc;
}
}
}
}
}
};
