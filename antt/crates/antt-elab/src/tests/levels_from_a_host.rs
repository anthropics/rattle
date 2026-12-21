











                "cited = Holds\n",
                "cited" => g.global_at(holds, above_the_first(1), at),
                "other" => g.global_at(holds, seven.clone(), at),
                "read = Holds → Holds\n",
                "read" => m.term(&mut names, &mut g, at, &scope)?,
                &format!("pub from L.Own {{{level}}} use Holds\n"),
                _ => g.global_at(far, seven.clone(), at),
                assert!(all.contains(part), "{part}: {all}");
                print_modules(&roots, &mut resolver(Host(bound, 1), ""), opts()).expect("opens");
            "H.Goal" => Ok(PluginModule::new(Some(built), vec!["⟦◌⟧".into()], "")),
            "mod User {{v}} where\nfrom H.Goal {{{given}}} use syntax ⟦◌⟧\n\nt {{a}} : ⟦x⟧ → H.Goal.cited {{{meant}}}\nt x = x\n"
            ..BuiltModule::default()
            ..CheckOptions::on(stack)
            ..GuestScope::default()
            ..UseLine::new("L.Own.Holds", None, true, false, Default::default())
            ] {
            _ => Err("a node".into()),
            applied: Some((2, above_the_first(self.1))),
            assert!(!all.contains("does not read back"), "{all}");
            assert!(again.accepted(), "{all}");
            assert_eq!(views(&again), views(&c.checked));
            cache: Some(Cache { dir, threads: 0 }),
            for part in [
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let (roots, opts) = (["H.Goal".to_string()], || CheckOptions::on(stack));
            let again = check_modules(&roots, &mut texts, opts()).expect("opens");
            let all = String::from_iter(prints.iter().map(|it| &*it.1));
            let body = match goal {
            let c =
            let f = names.given(&nm(goal), "the host", at)?;
            let mut g = builder.group(&[level], &[&line]);
            let mut texts = BuiltAsTexts::new(Box::new(resolver(Host(bound, 1), "")), prints);
            let prints = Vec::from_iter(c.prints.into_iter().map(|it| (it.0, it.1.text)));
            let ty = g.universe(crate::build::Level::num(0), at);
            let views = |it| format!("{:?}", library_kernel_views(it));
            line.level_at_least(0, crate::build::Level::num(2), at);
            m.submit(&names, &g.function(f, ty).expect("closes"));
            reads: super::leaves(&["L.Own.{Holds}", "L.Face.{Far}"]),
            stretches: vec![Stretch::at_the_margin("Holds → Holds", Handle(0))],
            uses,
            uses: vec![super::stated_use(line)],
            }
            };
        "a host that passes levels".into()
        "H"
        "L.Face",
        "L.Far",
        "L.Own",
        "mod Face {l} where\npub from L.Own {l + 1} use Holds as Up\npub from L.Far {l} use Far\n",
        "mod Far {l} where\n\npub Far : Type 0\nFar = Unit {0}\n",
        "mod Own {l} where\n\npub Holds : Type 0\nHolds = Unit {0}\n",
        &self,
        );
        _: &str,
        antt_terms::with_large_stack(move |stack| {
        assert!(c.module("User").expect("reported").stopped.is_none() && !c.accepted());
        assert_eq!(accepted, given == meant, "{given}, {meant}");
        assert_eq!(accepted_over(&room, Host(false, up), user.into()), up == 1);
        c.expect("opens").accepted()
        for goal in ["read", "cited", "other", "far"] {
        if self.0 {
        let (at, mut builder) = (m.stretch(0), m.builder());
        let (roots, opts) = (["User".to_string()], CheckOptions::on(stack));
        let accepted = accepted_over(&room, Host(false, 1), user);
        let built = BuiltModule {
        let c = check_modules(&["User".to_string()], &mut resolver(host, &user), opts);
        let c = check_modules(&roots, &mut resolver(Host(false, 1), user), opts).expect("opens");
        let cited = cx.export(at.module, &nm("cited"))[0];
        let far = m.named("L.Face", &nm("Far"))[0].global;
        let holds = m.named("L.Own", &nm("Holds"))[0].global;
        let level = names.given(&nm("w"), "the host", at)?;
        let line = line.module_header(Vec::new(), at).expect("closes");
        let line = UseLine {
        let mut line = builder.module_line(&[level]);
        let mut uses = super::leaves(&["L.Own.{Holds}"]);
        let opts = CheckOptions {
        let passes = cx.exports(at.module).expect("its own").taken_at.clone();
        let scope = GuestScope {
        let seven = Passes::new(vec![Some(Level::constant(7))]);
        let user = format!(
        match name {
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
        Ok(())
        Ok(at.text().into())
        Ok(cx.group().global_at(cited, passes, at.whole))
        Some(Child::among(["H.Goal"], name))
        uses[0].applied = Some((2, above_the_first(1)));
        }
        }
        }
        });
        };
        };
        };
        };
    (
    (
    (
    ("L", "pub mod Own\npub mod Face\npub mod Far\n"),
    ) -> Result<(), Refusal> {
    ),
    ),
    ),
    /// `H.Goal` names `Holds` by a leaf, by its id and at another level, and `Far`, which it has through another module.
    /// A use stands for `cited`, at the levels that the line which brings the syntax gives.
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, Stretch,
    BuiltAsTexts, Cache, CheckOptions, Child, MemoryModules, check_modules, print_modules,
    fn build<'t>(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, 't>) -> Result<Node, Refusal> {
    fn children(&self, name: &str) -> Option<Vec<Child>> {
    fn describe(&self) -> String {
    fn fill<'t>(
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
    fn module(&self, name: &str) -> Result<PluginModule, String> {
    fn root(&self) -> &str {
    for (bound, level) in [(false, "w + 1"), (true, "3 ⊔ w + 1")] {
    for (given, meant) in [("v + 2", "v + 2"), ("7", "v + 2"), ("7", "7"), ("v", "a")] {
    for up in [1, 2, 1] {
    let dir = cache.0.clone();
    let plugins = Plugins::new(vec![Arc::new(host)]).expect("one root");
    let room = super::axioms::Room::new("stated-levels");
    let room = super::axioms::Room::new("syntax-levels");
    let texts = LIBRARY.into_iter().chain([("User", user)]);
    let texts = texts.map(|(name, text)| (name.to_string(), text.to_string()));
    let user = "from H.Goal {0} use Holds\n\nu : Holds → L.Own.Holds {1}\nu x = x\n";
    let user = "from L.Face {16777216} use Up\n\nt {h ≥ 1} : Up → L.Own.Holds {3}\nt x = x\n";
    Passes::new(vec![Some(Level::param(LevelParam(0), by))])
    WithPlugins,
    WithPlugins::new(Box::new(MemoryModules(Map::from_iter(texts))), plugins).expect("a library")
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    })
    });
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Levels that a host passes over a `mod … where` line, and levels that a `use` line gives to a module's syntax.
/// Whether the line of `H.Goal` has a bound, and how far above its level it passes `Holds` on.
];
const LIBRARY: [(&str, &str); 4] = [
fn a_level_that_is_too_large_is_refused_beside_a_bound() {
fn a_plugin_learns_the_levels_at_which_its_syntax_was_brought() {
fn above_the_first(by: u32) -> Passes {
fn accepted_over(cache: &super::axioms::Room, host: Host, user: String) -> bool {
fn resolver(host: Host, user: &str) -> WithPlugins<'static> {
fn the_cache_follows_the_levels_of_a_stated_line() {
fn the_print_of_a_built_module_writes_the_levels() {
impl Plugin for Host {
struct Host(bool, u32);
use antt_terms::level::{Level, LevelParam};
use crate::ast::Passes;
use crate::build::{Lhs, Node};
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::names::NameTable;
use crate::plugin::{
use crate::report::library_kernel_views;
use crate::session::entry::{GuestScope, UseLine};
use crate::session::{
use crate::span::Handle;
use std::sync::Arc;
use super::nm;
}
}
}
}
}
}
}
}
};
};
