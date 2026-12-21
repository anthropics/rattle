// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a plug-in looks at in other modules is recorded, so that no stale cached file is taken: the rows of the session's
//! table of globals that it asks for, what it asks about the inside of an item, what antt looked at on the way to a refusal that the
//! plug-in then drops, and the tables that it reaches through rows that denote modules.
//!
//! Each case runs four checks, with a made-up plug-in that builds `z` or `s z` by what it sees: the first texts over an empty cache; the same
//! again (the control: the watched module is loaded from its file); the edited texts over that cache; the edited texts over an empty cache.
//! The last two must tell the same. (That the edit moves the answer at all is asserted too: else the case would see nothing.)
//!
//! And no more than it looks at is recorded. A second made-up plug-in asks the tables by name. After an edit to what it did
//! not ask for, the watched module's file is taken, and a check from scratch writes that file again byte for byte ([`kept`]).

use super::nm;
use crate::build::{Argument, Group, Level, Lhs, Node, mutual_with};
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::names::NameTable;
use crate::plugin::{
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
};
use crate::scope::{GlobalKind, Sealing};
use crate::session::entry::GuestScope;
use crate::session::{Cache, CheckOptions, MemoryModules, ModuleOrigin, check_modules};
use crate::span::Span;
use std::sync::Arc;

const NAT: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\n";
const DROP: &str = "x = R.b r | z";

fn place(src: &str, what: &str) -> Span {
    let at = src.find(what).expect("in the text");
    Span::new(at, at + what.len())
}

struct Looker;

impl Plugin for Looker {
    fn root(&self) -> &str {
        "Sample"
    }
    fn describe(&self) -> String {
        "a plug-in that looks".into()
    }
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        Some(crate::session::Child::among(
            [
                "Sample.Field",
                "Sample.Pub",
                "Sample.Site",
                "Sample.Has",
                "Sample.Sort",
                "Sample.NoRow",
                "Sample.Words",
                "Sample.Order",
                "Sample.Drop",
                "Sample.Syn",
                "Sample.Syn2",
            ],
            name,
        ))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let built = |text: &str| {
            Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    text,
                    crate::span::Handle(0),
                )],
                uses: Vec::new(),
                imports: vec![crate::plugin::BuiltImport {
                    module: "M".into(),
                    at: crate::span::Handle(1).into(),
                }],
                ..BuiltModule::default()
            })
        };
        let (built, syntax) = match name {
            "Sample.Field" | "Sample.Pub" | "Sample.Site" | "Sample.Has" | "Sample.Sort"
            | "Sample.NoRow" | "Sample.Words" | "Sample.Order" => (built("x"), Vec::new()),
            "Sample.Drop" => (built(DROP), Vec::new()),
            "Sample.Syn" => (None, vec!["⟦◌⟧".into()]),
            "Sample.Syn2" => (None, vec!["⟦◌⟧".into()]),
            _ => return Err("no such module".into()),
        };
        Ok(PluginModule {
            built,
            syntax,
            identity: String::new(),
            keeps_its_imports: false,
        })
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        let text = at.text();
        let number = |cx: &mut Scope<'_, '_, '_>, yes: bool| {
            let (z, s) = (cx.export("M", &nm("z")), cx.export("M", &nm("s")));
            let g = cx.group();
            let mut n = g.constructor_ref(z, at.whole);
            if yes {
                let s = g.constructor_ref(s, at.whole);
                n = g.app(s, Argument::Explicit(n), at.whole);
            }
            n
        };
        match text.trim() {
            // through a row that denotes a module, of a table that the exporter's text, or the text in hand, imports
            "sub" => {
                let lib = cx.exports("Lib").expect("the exporter's text imports it");
                let yes = (lib.module_named(&antt_text::atoms::Unmarked::of("Deep")))
                    .is_some_and(|row| !row.table.named("foo").is_empty());
                Ok(number(cx, yes))
            }
            // the control for it: the reach set itself
            "lib" => {
                let yes = !cx.export("Lib", &nm("foo")).is_empty();
                Ok(number(cx, yes))
            }
            // a look that the whole view holds
            "whole" => {
                let m = cx.exports("M").expect("the text imports it");
                let yes = !m.named("foo").is_empty();
                Ok(number(cx, yes))
            }
            // a row's site
            "site" => {
                let r = cx.export("M", &nm("R"))[0];
                let yes = cx.global(r).expect("a row").site.span.start as usize
                    != NAT.len() + "pub record ".len();
                Ok(number(cx, yes))
            }
            // a constructor's own data type
            "sort" => {
                let c = cx.export("M", &nm("c"))[0];
                let Some(GlobalKind::Con { sort }) = cx.global(c).map(|e| e.kind) else {
                    panic!("a constructor")
                };
                let yes = cx.global(sort).expect("a row").name == "B";
                Ok(number(cx, yes))
            }
            // two terms: the second if the first is refused
            _ => {
                let bar = text.find('|').expect("two terms");
                let from = at.body.start as usize;
                let first = Span::new(from, from + bar);
                let second = Span::new(from + bar + 1, at.body.end as usize);
                match cx.term(first) {
                    Ok(n) => Ok(n),
                    Err(_) => cx.term(second),
                }
            }
        }
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Ok(at.text().into())
    }
    fn fill<'t>(
        &self,
        name: &str,
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let table = std::sync::Arc::clone(m.import("M").expect("stated").as_ref().expect("loaded"));
        let id = |n: &str| table.named(n)[0].global;
        let at = Span::new(0, 1);
        let mut g = m.builder().group(&[], &[]);
        let ty = g.global(id("N"), at);
        let body = if name == "Sample.Drop" {
            let scope = GuestScope {
                uses: super::leaves(&["M.{R, r, z}"]),
                ..Default::default()
            };
            match m.term(&mut names, &mut g, place(DROP, "R.b r"), &scope) {
                Ok(n) => n,
                Err(_) => m.term(&mut names, &mut g, place(DROP, "z"), &scope)?,
            }
        } else {
            let yes = match name {
                "Sample.Field" => m.field(id("R"), &nm("b")).is_some(),
                "Sample.Pub" => matches!(
                    m.field(id("R"), &nm("a"))
                        .and_then(|f| m.global(f))
                        .map(|e| e.kind),
                    Some(GlobalKind::Field { public: true, .. })
                ),
                "Sample.Site" => {
                    m.global(id("R")).expect("a row").site.span.start as usize
                        != NAT.len() + "pub record ".len()
                }
                "Sample.Sort" => {
                    let Some(GlobalKind::Con { sort }) = m.global(id("c")).map(|e| e.kind) else {
                        panic!("a constructor")
                    };
                    m.global(sort).expect("a row").name == "B"
                }
                // an id that is no row: nothing is inside it
                "Sample.NoRow" => {
                    let none = crate::ast::GlobalId(u32::MAX - 7);
                    m.field(none, &nm("a")).is_some()
                        || m.global(none).is_some()
                        || !table.named("foo").is_empty()
                }
                // the control: a look that the whole view holds
                "Sample.Has" => !table.named("foo").is_empty(),
                // the order of two ids
                "Sample.Order" => id("a").0 < id("b").0,
                // the words of a refusal that the plug-in drops
                "Sample.Words" => {
                    let scope = GuestScope {
                        uses: super::leaves(&["M.{foo}"]),
                        ..Default::default()
                    };
                    match m.term(&mut names, &mut g, place("x", "x"), &scope) {
                        Ok(_) => false,
                        Err(r) => format!("{:?}", r.message).contains("private"),
                    }
                }
                _ => unreachable!(),
            };
            let mut n = g.constructor_ref(vec![id("z")], at);
            if yes {
                let s = g.constructor_ref(vec![id("s")], at);
                n = g.app(s, Argument::Explicit(n), at);
            }
            n
        };
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let x = names.name(&nm("x"), at)?;
        m.submit(&names, &g.function(x, ty)?);
        Ok(())
    }
}

/// A plug-in that learns of other modules' tables only what it asks for by name ([`Filling::named`], [`Scope::export`]) and what the terms tell that
/// antt reads for it, but for `Ask.Own`. `edited`: its own sources are the edited ones, as in the third check of a case and the fourth.
struct Asker {
    edited: bool,
}

const FOO_OR_Z: &str = "x foo z";
const OWN: &str = "x ⟦foo⟧";
const INFIX: &str = "x z ⊕ z ⊕ z";
const BASE: &str = "b c d e";
/// Each of these: the name that is declared, its type, and in the last word its body.
const PROVES: &str = "x Id N c z refl";
const TOP: &str = "x Id N m z refl";
const LEMMA: &str = "q Id N c z refl";
const BY_LEMMA: &str = "x Id N c z q";
const CON: &str = "x U.u";
const BY_PATH: &str = "x M.K.U M.K.k";
const PROJECTS: &str = "x M.N M.r.b";

impl Plugin for Asker {
    fn root(&self) -> &str {
        "Ask"
    }
    fn describe(&self) -> String {
        "a plug-in that asks by name".into()
    }
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        Some(crate::session::Child::among(
            [
                "Ask.Name",
                "Ask.Mark",
                "Ask.Implicit",
                "Ask.Levels",
                "Ask.Instance",
                "Ask.Term",
                "Ask.Hint",
                "Ask.Handed",
                "Ask.Shared",
                "Ask.Idle",
                "Ask.Infix",
                "Ask.Own",
                "Ask.Syn",
                "Ask.Walk",
                "Ask.Uses",
                "Ask.All",
                "Ask.Base",
                "Ask.Over",
                "Ask.Proves",
                "Ask.Calls",
                "Ask.CallsE",
                "Ask.Top",
                "Ask.Lemma",
                "Ask.ByLemma",
                "Ask.Mid",
                "Ask.Cites",
                "Ask.Kept",
                "Ask.CitesKept",
                "Ask.Unasked",
                "Ask.Shut",
                "Ask.Leaves",
                "Ask.Hidden",
                "Ask.Block",
                "Ask.Far",
                "Ask.Field",
                "Ask.Con",
                "Ask.Outer",
                "Ask.Inner",
                "Ask.Bottom",
                "Ask.FarOwn",
                "Ask.Keeps",
                "Ask.Keeps.Below",
                "Ask.ByPath",
                "Ask.BothWays",
                "Ask.Projects",
                "Ask.Holds",
                "Ask.Holds.Below",
                "Ask.Home",
                "Ask.Home.Below",
                "Ask.Home.Syn",
                "Ask.Beside",
                "Ask.NthU",
                "Ask.Nthu",
                "Ask.NthR",
                "Ask.NthP",
                "Ask.Unfh",
                "Ask.Unfk",
                "Ask.UnfPast",
                "Ask.UnfNowhere",
                "Ask.Home.Unfolds",
                "Ask.BesideUnfolds",
                "Ask.BesideBlock",
            ],
            name,
        ))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let built = |text: &str, imports: &[&str]| {
            Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    text,
                    crate::span::Handle(0),
                )],
                uses: Vec::new(),
                imports: (imports.iter())
                    .map(|module| crate::plugin::BuiltImport {
                        module: module.to_string(),
                        at: crate::span::Handle(1).into(),
                    })
                    .collect(),
                ..BuiltModule::default()
            })
        };
        let module = match name {
            "Ask.Name" | "Ask.Mark" | "Ask.Implicit" | "Ask.Levels" | "Ask.Instance" => {
                built("x", &["M"])
            }
            "Ask.Term" => built(FOO_OR_Z, &["M"]),
            "Ask.Handed" => built(FOO_OR_Z, &["M", "D", "K1", "K2"]),
            "Ask.Shared" | "Ask.Idle" => built("x z", &["M"]),
            "Ask.Infix" => built(INFIX, &["M"]),
            "Ask.Own" => built(OWN, &["M"]),
            "Ask.Syn" | "Ask.Walk" => built("", &[]),
            "Ask.Uses" => built(OWN, &["M", "Ask.Walk"]),
            "Ask.All" => built("x", &["M"]),
            "Ask.Base" => built(BASE, &["M"]),
            "Ask.Over" => built("x", &["M", "Ask.Base"]),
            "Ask.Proves" => built(PROVES, &["M", "Ask.Base"]),
            "Ask.Calls" | "Ask.CallsE" => built("m", &["M", "Ask.Base"]),
            "Ask.Top" => built(TOP, &["M", "Ask.Calls"]),
            "Ask.Lemma" => built(LEMMA, &["M", "Ask.Base"]),
            "Ask.ByLemma" => built(BY_LEMMA, &["M", "Ask.Base", "Ask.Lemma"]),
            // (a text: [`texts`])
            "Ask.Mid" => None,
            "Ask.Cites" => built("x", &["M", "Ask.Mid"]),
            "Ask.Kept" => None,
            "Ask.CitesKept" => built("x", &["M", "Ask.Kept"]),
            "Ask.Unasked" | "Ask.Far" | "Ask.Field" | "Ask.Hint" => built("x", &["M"]),
            "Ask.Shut" | "Ask.Leaves" | "Ask.Hidden" | "Ask.Block" => built("x", &["D", "M"]),
            "Ask.Con" => built(CON, &["M"]),
            "Ask.ByPath" => built(BY_PATH, &["M"]),
            "Ask.BothWays" => built(BY_PATH, &["M", "Ask.Mid"]),
            "Ask.Projects" => built(PROJECTS, &["M"]),
            // (the module that it brings is for itself and the modules below it)
            "Ask.Holds" => None,
            "Ask.Holds.Below" => built("x", &["M", "Ask.Holds"]),
            // (three modules of the plug-in's own: the first passes on what the second passes on, which the third declares)
            "Ask.Outer" => None,
            "Ask.Inner" => None,
            "Ask.Bottom" => None,
            "Ask.FarOwn" => built("x", &["M", "Ask.Outer"]),
            // (what it brings is for itself and the modules below it, and is declared in no module that its own text imports)
            "Ask.Keeps" => None,
            "Ask.Keeps.Below" => built("x", &["M", "Ask.Keeps"]),
            // (a text with a private definition `p`. A module below it and one beside it cite that by number, and a module below it exports syntax)
            "Ask.Home" => None,
            "Ask.Home.Below" | "Ask.Beside" => built("x", &["M", "Ask.Home"]),
            "Ask.Home.Syn" => built("", &[]),
            // (each cites, by number, the item that its name ends in)
            "Ask.NthU" | "Ask.Nthu" | "Ask.NthR" | "Ask.NthP" => built("x", &["M"]),
            // (each has on its `unfolding` list a definition that it finds by number: [`unfolded`])
            "Ask.Unfh" | "Ask.Unfk" | "Ask.UnfPast" | "Ask.UnfNowhere" => built("x", &["M"]),
            "Ask.Home.Unfolds" | "Ask.BesideUnfolds" | "Ask.BesideBlock" => {
                built("x", &["M", "Ask.Home"])
            }
            _ => return Err("no such module".into()),
        };
        Ok(PluginModule {
            built: module,
            syntax: match name {
                "Ask.Own" | "Ask.Syn" | "Ask.Walk" | "Ask.Home.Syn" => vec!["⟦◌⟧".into()],
                _ => Vec::new(),
            },
            // (of what is generated, only these of `Ask.Base` move with the edit: `c`'s body, that of the helper which `d` calls, `e`'s type)
            identity: match (name, self.edited) {
                ("Ask.Base", true) => "edited".into(),
                _ => "first".into(),
            },
            keeps_its_imports: self.edited && name == "Ask.Kept",
        })
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        // (`⟦cite-p⟧`: the last global that is named `p`, found by going through the numbers)
        if let Some(name) = at.text().strip_prefix("cite-") {
            let rows = (0..1 << 16)
                .chain(
                    (0..16u32)
                        .flat_map(|lane| (0..1 << 12).map(move |n| (1 << 31) + (lane << 23) + n)),
                )
                .map(crate::ast::GlobalId);
            let rows = rows.filter_map(|g| Some((g, cx.global(g)?.name == name)));
            let (g, _) = Vec::from_iter(rows.filter(|(_, named)| *named))
                .pop()
                .expect("declared");
            return Ok(cx.group().global(g, at.whole));
        }
        let yes = match at.module {
            // it goes through a table that it is handed: that of an import that is stated for the module whose own syntax this is, or of a
            // module that the text in hand imports
            "Ask.Own" | "Ask.Walk" => {
                let m = cx.exports("M").expect("stated, or imported");
                m.names.iter().any(|row| row.spelling == at.text())
            }
            // by name, of a module that the text in hand imports and the exporter does not
            // (what stands in the bracket need be no name: then `M` exports nothing under it)
            _ => crate::names::Name::read(at.text())
                .is_ok_and(|name| !cx.export("M", &name).is_empty()),
        };
        let (z, s) = (cx.export("M", &nm("z")), cx.export("M", &nm("s")));
        Ok(number(cx.group(), (z, s), yes, at.whole))
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Ok(at.text().into())
    }
    fn fill<'t>(
        &self,
        name: &str,
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        if ["Ask.Syn", "Ask.Walk", "Ask.Home.Syn"].contains(&name) {
            return Ok(());
        }
        let id = |m: &mut Filling<'_, 't>, module: &str, n: &str| m.named(module, &nm(n))[0].global;
        let numerals = (vec![id(&mut m, "M", "z")], vec![id(&mut m, "M", "s")]);
        let at = Span::new(0, 1);
        // `x : Type 0`, `x = U`; or `x : U`, `x = u`, the constructor's node made first
        if let Some(cited) = name.strip_prefix("Ask.Nth") {
            let mut g = m.builder().group(&[], &[]);
            let (body, ty) = match cited {
                "u" => (
                    g.constructor_ref(vec![by_number(&m, cited)], at),
                    g.global(by_number(&m, "U"), at),
                ),
                _ => (
                    g.global(by_number(&m, cited), at),
                    g.universe(Level::num(0), at),
                ),
            };
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let x = names.name(&nm("x"), at)?;
            m.submit(&names, &g.function(x, ty)?);
            return Ok(());
        }
        // `x : N`, `x = z`, under the line `unfolding d`, which is the function's own or that of a `mutual` block around it
        if let Some(d) = unfolded(name) {
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(id(&mut m, "M", "N"), at);
            let body = g.constructor_ref(numerals.0, at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let listed = match name {
                // (a number that the session has no global for; a place past the end of the module's text)
                "Ask.UnfPast" => (at, crate::ast::GlobalId(u32::MAX)),
                "Ask.UnfNowhere" => (Span::new(7, 9), by_number(&m, d)),
                _ => (at, by_number(&m, d)),
            };
            let x = names.name(&nm("x"), at)?;
            if name == "Ask.BesideBlock" {
                let sealing = Sealing {
                    unfolding: vec![listed],
                    ..Default::default()
                };
                let block = mutual_with(&[], vec![g.function(x, ty)?], false, sealing)?;
                m.submit(&names, &block);
            } else {
                g.unfold(listed.1, listed.0);
                m.submit(&names, &g.function(x, ty)?);
            }
            return Ok(());
        }
        let brings = |trees: &[&str]| GuestScope {
            uses: super::leaves(trees),
            ..Default::default()
        };
        // of a module that holds a proof: where its text has the statement and the proof, and the trees under which antt reads them
        let trees: &[&str] = match name {
            "Ask.Proves" | "Ask.Lemma" => &["Ask.Base.{c}", "M.{N, z}"],
            "Ask.Top" => &["Ask.Calls.{m}", "M.{N, z}"],
            "Ask.ByLemma" => &["Ask.Base.{c}", "Ask.Lemma.{q}", "M.{N, z}"],
            "Ask.ByPath" | "Ask.BothWays" | "Ask.Projects" => &["M"],
            _ => &[],
        };
        let proof = (!trees.is_empty()).then(|| {
            let last = m.written(0).rfind(' ').expect("words");
            let scope = brings(trees);
            let (stated, proved) = (Span::new(2, last), Span::new(last + 1, m.written(0).len()));
            (stated, proved, scope)
        });
        let mut g = m.builder().group(&[], &[]);
        let ty = match (&proof, name) {
            (Some((stated, _, scope)), _) => m.term(&mut names, &mut g, *stated, scope)?,
            (
                None,
                "Ask.Cites" | "Ask.CitesKept" | "Ask.Unasked" | "Ask.Shut" | "Ask.Holds.Below",
            ) => g.global(by_number(&m, "U"), at),
            (None, "Ask.Far" | "Ask.Leaves" | "Ask.Con" | "Ask.Field") => {
                g.global(id(&mut m, "M", "U"), at)
            }
            (None, "Ask.FarOwn") => g.global(id(&mut m, "Ask.Outer", "U"), at),
            (None, "Ask.Keeps.Below") => g.global(id(&mut m, "Ask.Keeps", "U"), at),
            (None, _) => g.global(id(&mut m, "M", "N"), at),
        };
        let body = match name {
            _ if proof.is_some() => {
                let (_, proved, scope) = proof.as_ref().expect("just asked");
                m.term(&mut names, &mut g, *proved, scope)?
            }
            "Ask.Name" => {
                let yes = !m.named("M", &nm("foo")).is_empty();
                number(&mut g, numerals.clone(), yes, at)
            }
            "Ask.Hidden" | "Ask.Block" => {
                let of = if name == "Ask.Block" { "D.B" } else { "D" };
                let yes = !m.named(of, &nm("foo")).is_empty();
                number(&mut g, numerals.clone(), yes, at)
            }
            "Ask.All" => {
                let mut tables = m.imports().iter().filter_map(|(_, t)| t.as_ref().ok());
                let yes = tables.any(|t| t.names.iter().any(|row| row.spelling == "foo"));
                number(&mut g, numerals.clone(), yes, at)
            }
            "Ask.Mark" => {
                let yes = m.named("M", &nm("foo"))[0].unfold;
                number(&mut g, numerals.clone(), yes, at)
            }
            "Ask.Implicit" => {
                let f = id(&mut m, "M", "f");
                let told = m.implicit_arguments(f);
                let yes = told == Some(&[Some(crate::ast::ImplicitBinder::in_braces("n"))]);
                number(&mut g, numerals.clone(), yes, at)
            }
            "Ask.Levels" => {
                let f = id(&mut m, "M", "f");
                let yes = m.level_names(f) == Some(&["a".to_string()]);
                number(&mut g, numerals.clone(), yes, at)
            }
            "Ask.Instance" => {
                let f = id(&mut m, "M", "f");
                let yes = m.is_an_instance(f);
                number(&mut g, numerals.clone(), yes, at)
            }
            // by the advice of a refusal that it drops
            "Ask.Hint" => {
                let read = m.term(&mut names, &mut g, at, &brings(&["M.{K-foo}"]));
                let yes = read.is_err_and(|it| it.message.to_string().contains("K.foo"));
                number(&mut g, numerals.clone(), yes, at)
            }
            // `foo` under a line that brings it; if antt refuses that, `z`
            "Ask.Term" | "Ask.Handed" => {
                let foo = brings(&["M.{foo}"]);
                match m.term(&mut names, &mut g, place(FOO_OR_Z, "foo"), &foo) {
                    Ok(n) => n,
                    Err(_) => {
                        let z = brings(&["M.{z}"]);
                        m.term(&mut names, &mut g, place(FOO_OR_Z, "z"), &z)?
                    }
                }
            }
            "Ask.Shared" => {
                let z = brings(&["M.{z}"]);
                m.term(&mut names, &mut g, place("x z", "z"), &z)?
            }
            // `z` under a line that also brings `foo`, which nothing uses
            "Ask.Idle" => {
                let scope = brings(&["M.{z, foo}"]);
                m.term(&mut names, &mut g, place("x z", "z"), &scope)?
            }
            "Ask.Infix" => {
                let scope = brings(&["M.{z, ◌⊕◌}"]);
                m.term(&mut names, &mut g, place(INFIX, "z ⊕ z ⊕ z"), &scope)?
            }
            "Ask.Own" => {
                let own = brings(&["Ask.Own.{syntax ⟦◌⟧}"]);
                m.term(&mut names, &mut g, place(OWN, "⟦foo⟧"), &own)?
            }
            // (the syntax is another module's, and the leaf for `M` brings no item: it lets the use be handed `M`'s table)
            "Ask.Uses" => {
                let scope = brings(&["Ask.Walk.{syntax ⟦◌⟧}", "M"]);
                m.term(&mut names, &mut g, place(OWN, "⟦foo⟧"), &scope)?
            }
            "Ask.Base" => number(&mut g, numerals.clone(), false, at),
            "Ask.Over" => g.global(id(&mut m, "Ask.Base", "b"), at),
            "Ask.Calls" => g.global(id(&mut m, "Ask.Base", "c"), at),
            "Ask.CallsE" => g.global(id(&mut m, "Ask.Base", "e"), at),
            // (`K` declares `k`: no import that is stated)
            "Ask.Cites" | "Ask.CitesKept" | "Ask.Unasked" | "Ask.Shut" | "Ask.Holds.Below" => {
                g.global(by_number(&m, "k"), at)
            }
            "Ask.Far" | "Ask.Leaves" => g.global(id(&mut m, "M", "k"), at),
            "Ask.FarOwn" => g.global(id(&mut m, "Ask.Outer", "k"), at),
            "Ask.Keeps.Below" => g.global(id(&mut m, "Ask.Keeps", "k"), at),
            "Ask.Home.Below" | "Ask.Beside" => g.global(by_number(&m, "p"), at),
            // (a constructor and a field have no rows in the table of a module that passes their type on)
            "Ask.Con" => {
                let u = brings(&["M.{U}"]);
                m.term(&mut names, &mut g, place(CON, "U.u"), &u)?
            }
            "Ask.Field" => {
                let record = id(&mut m, "M", "R");
                let a = m.field(record, &nm("a")).expect("a field");
                let (a, r) = (g.global(a, at), g.global(id(&mut m, "M", "r"), at));
                g.app(a, Argument::Explicit(r), at)
            }
            _ => unreachable!(),
        };
        g.clause(Lhs::Alias, body, Vec::new(), at);
        if name == "Ask.Lemma" {
            g.set_abstract();
        }
        let x = names.name(&nm(&m.written(0)[..1]), at)?;
        m.submit(&names, &g.function(x, ty)?);
        if name == "Ask.Base" {
            let at = place(BASE, "c");
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(id(&mut m, "M", "N"), at);
            let body = number(&mut g, numerals.clone(), self.edited, at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let c = names.name(&nm("c"), at)?;
            m.submit(&names, &g.function(c, ty)?);
            // `d` calls a helper that no table shows
            let at = place(BASE, "d");
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(id(&mut m, "M", "N"), at);
            let body = number(&mut g, numerals, self.edited, at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let helper = names.generated(&nm("h"), &self.describe(), at)?;
            let helper = m.submit(&names, &g.function(helper, ty)?).generated[0].1;
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(id(&mut m, "M", "N"), at);
            let body = g.global(helper, at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let d = names.name(&nm("d"), at)?;
            m.submit(&names, &g.function(d, ty)?);
            // `e : N`, and after the edit `e : R`
            let at = place(BASE, "e");
            let mut g = m.builder().group(&[], &[]);
            let (ty, body) = match self.edited {
                false => (
                    id(&mut m, "M", "N"),
                    g.constructor_ref(vec![id(&mut m, "M", "z")], at),
                ),
                true => (id(&mut m, "M", "R"), g.global(id(&mut m, "M", "r"), at)),
            };
            let ty = g.global(ty, at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let e = names.name(&nm("e"), at)?;
            m.submit(&names, &g.function(e, ty)?);
        }
        Ok(())
    }
}

/// What stands on the `unfolding` list of the filled module `module`, if it is one of those that have such a list.
fn unfolded(module: &str) -> Option<&'static str> {
    match module {
        "Ask.Unfh" => Some("h"),
        "Ask.Unfk" => Some("k"),
        "Ask.UnfPast" | "Ask.UnfNowhere" => Some("N"),
        "Ask.Home.Unfolds" | "Ask.BesideUnfolds" | "Ask.BesideBlock" => Some("p"),
        _ => None,
    }
}

/// The id of the last row of the session's table of globals that is named `name`, found by going through the numbers: how a plug-in comes by the
/// id of an item that no table has shown it.
fn by_number(m: &Filling<'_, '_>, name: &str) -> crate::ast::GlobalId {
    let rows = (0..1 << 16)
        .chain((0..16u32).flat_map(|lane| (0..1 << 12).map(move |n| (1 << 31) + (lane << 23) + n)))
        .map(crate::ast::GlobalId);
    let rows = rows.filter_map(|g| Some((g, m.global(g)?)));
    let named = Vec::from_iter(rows.filter(|(_, row)| row.name == name)).pop();
    named.expect("a module below declares it").0
}

/// `s z` if `yes`, else `z`.
fn number(
    g: &mut Group<'_>,
    (z, s): (Vec<crate::ast::GlobalId>, Vec<crate::ast::GlobalId>),
    yes: bool,
    at: Span,
) -> Node {
    let mut n = g.constructor_ref(z, at);
    if yes {
        let s = g.constructor_ref(s, at);
        n = g.app(s, Argument::Explicit(n), at);
    }
    n
}

type Seen = (bool, bool, String);

/// The texts of the modules that the two plug-ins have and do not build, which the resolver behind them has. `edited`: `Ask.Mid` no
/// longer imports `K`, of which it hands nothing on, and the `p` of `Ask.Home` is `pub`.
fn texts(edited: bool) -> impl Iterator<Item = (String, String)> {
    [
        ("Sample.Syn", "from M use N\nuse Lib\n"),
        ("Sample.Syn2", "from M use N\n"),
        (
            "Ask.Mid",
            match edited {
                false => "from M use N\nuse K\n",
                true => "from M use N\n",
            },
        ),
        ("Ask.Kept", "from M use N\nuse K\n\npub T : Type 0\nT = N\n"),
        ("Ask.Outer", "pub from Ask.Inner use U, k\n"),
        ("Ask.Inner", "pub from Ask.Bottom use U, k\n"),
        ("Ask.Bottom", K),
        ("Ask.Keeps", "from Ask.Outer use U, k\n"),
        ("Ask.Holds", "use Ask.Bottom\n"),
        (
            "Ask.Home",
            match edited {
                false => "from M use N, z\n\nabbrev p : N\np = z\n",
                true => "from M use N, z\n\nabbrev pub p : N\np = z\n",
            },
        ),
    ]
    .into_iter()
    .map(|(name, text)| (name.to_string(), text.to_string()))
}

/// One check of `User` over the cache `dir`: whether all was accepted, whether `watched` was taken from its cached file, and the value of `User`'s `y`.
/// `session_wanted`: as [`CheckOptions::session_wanted`]. Without it, which is how `antt check` runs, a cached file is judged by the files of
/// the modules that it looked at, with those modules unopened, and there is no value to be had. Where not all was accepted, the words of the
/// first refusal in `watched` stand in the value's place.
/// `edited`: [`Asker::edited`].
fn over(
    dir: &std::path::Path,
    files: &[(&str, String)],
    watched: &str,
    session_wanted: bool,
    edited: bool,
) -> Seen {
    let dir = dir.to_path_buf();
    let files: Vec<(String, String)> =
        (files.iter().map(|(n, s)| (n.to_string(), s.clone()))).collect();
    let watched = watched.to_string();
    let (opened, a, b, c) = antt_terms::with_large_stack(move |stack| {
        let plugins: Vec<Arc<dyn Plugin>> = vec![Arc::new(Looker), Arc::new(Asker { edited })];
        let plugins = Plugins::new(plugins).expect("a root each");
        let inner = Box::new(MemoryModules(Map::from_iter(
            files.into_iter().chain(texts(edited)),
        )));
        let opts = CheckOptions {
            cache: Some(Cache { dir, threads: 0 }),
            session_wanted,
            ..CheckOptions::on(stack)
        };
        let c = check_modules(
            &["User".to_string()],
            &mut WithPlugins::new(inner, plugins).expect("each root is a library"),
            opts,
        )
        .expect("the session opens");
        let w = c.module(&watched).expect("the watched module");
        let opened =
            !matches!(w.checked_file, crate::session::CheckedFile::Held(it) if it.unopened());
        (
            opened.then(|| watched.clone()),
            c.accepted(),
            matches!(w.origin, ModuleOrigin::Artifact { .. }),
            match (c.accepted(), session_wanted) {
                (true, true) => super::computes_to(&c, "User", "y").expect("a value"),
                (true, false) => String::new(),
                (false, _) => (w.decls.iter().flat_map(|d| &d.errors).next())
                    .map_or(String::new(), |e| e.message.finding().to_string()),
            },
        )
    });
    OPENED.with_borrow_mut(|all| all.extend(opened));
    (a, b, c)
}

thread_local! {
    /// the modules that [`over`] watched and that were not left unopened
    static OPENED: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// What the four checks of a case told and left behind.
struct Ran {
    cold: Seen,
    over_the_cache: Seen,
    from_scratch: Seen,
    /// for each module that was asked about, its cached file after the second check, after the third, and after the fourth, whose cache is
    /// another
    files: Vec<[Vec<u8>; 3]>,
}

/// The four checks of a case. `watched`: the module whose cached file is at stake. `more`: further modules, each with its first and its edited text.
/// `files_of`: the modules whose cached files are read ([`Ran::files`]).
fn run(
    tag: &str,
    watched: &str,
    user: &str,
    (m1, m2): (&str, &str),
    more: &[(&str, &str, &str)],
    session_wanted: bool,
    files_of: &[&str],
) -> Ran {
    let base = std::env::temp_dir().join(format!(
        "antt-looks-{tag}-{session_wanted}-{}",
        std::process::id()
    ));
    let (warm, fresh) = (base.join("warm"), base.join("fresh"));
    let _ = std::fs::remove_dir_all(&base);
    let texts = |edited: bool| {
        let mut f = vec![
            ("User", user.to_string()),
            ("M", (if edited { m2 } else { m1 }).to_string()),
        ];
        f.extend((more.iter()).map(|(n, a, b)| (*n, (if edited { *b } else { *a }).to_string())));
        f
    };
    let files_in = |dir: &std::path::Path| -> Vec<Vec<u8>> {
        let (dir, threads) = (dir.to_path_buf(), 0);
        let cache = Cache { dir, threads };
        let read = |module: &&str| std::fs::read(cache.path_of(module)).expect("its cached file");
        files_of.iter().map(read).collect()
    };
    let cold = over(&warm, &texts(false), watched, session_wanted, false);
    // (The control: with nothing changed the file holds. Without the record of what was judged, by which the root's file would not be looked at. The check after the edit goes by the
    // record that this one leaves.)
    super::without_the_record(&warm);
    let again = over(&warm, &texts(false), watched, session_wanted, false);
    let before = files_in(&warm);
    // (Twice, and the two held to each other: over `warm` with the record of what was judged, if the run `again` has left one there, and over a copy of `warm` without it, where each
    // root's file is judged whether or not the edit reaches it. With `session_wanted` no record is kept, and the two are one road.)
    let over_the_cache = super::on_both_roads(&warm, |dir| {
        over(&dir, &texts(true), watched, session_wanted, true)
    });
    let after = files_in(&warm);
    let from_scratch = over(&fresh, &texts(true), watched, session_wanted, true);
    let anew = files_in(&fresh);
    let _ = std::fs::remove_dir_all(&base);
    assert!(
        cold.0 && !cold.1,
        "{tag}: the first check, over an empty cache, is to accept all and to take nothing from the cache: {cold:?}"
    );
    assert_eq!(
        again,
        (true, true, cold.2.clone()),
        "{tag}: with nothing changed the module is loaded"
    );
    Ran {
        cold,
        over_the_cache,
        from_scratch,
        files: (before.into_iter().zip(after).zip(anew))
            .map(|((before, after), anew)| [before, after, anew])
            .collect(),
    }
}

/// [`run`], of an edit that moves the answer. It answers with the third check and the fourth.
fn case(
    tag: &str,
    watched: &str,
    user: &str,
    m: (&str, &str),
    more: &[(&str, &str, &str)],
    session_wanted: bool,
) -> [Seen; 2] {
    let ran = run(tag, watched, user, m, more, session_wanted, &[]);
    assert!(
        ran.from_scratch.0 && (ran.from_scratch.2 != ran.cold.2 || !session_wanted),
        "{tag}: the edit moves the answer: {:?}",
        ran.from_scratch
    );
    [ran.over_the_cache, ran.from_scratch]
}

/// The case holds, on both roads by which a cached file is judged: after the edit the watched module is read again, and the check over the
/// cache tells what a check from scratch tells.
#[track_caller]
fn held(tag: &str, watched: &str, user: &str, m: (&str, &str), more: &[(&str, &str, &str)]) {
    for session_wanted in [true, false] {
        let [over_the_cache, from_scratch] = case(tag, watched, user, m, more, session_wanted);
        assert_eq!(
            over_the_cache, from_scratch,
            "{tag}: a check over the cache differs from one from scratch (session wanted: {session_wanted})"
        );
    }
}

/// [`held`], of an edit that need not move `y`, or after which not all is accepted: on both roads the watched module is read again, and the check
/// over the cache tells what a check from scratch tells. It answers whether that accepts all.
#[track_caller]
fn read_again(
    tag: &str,
    watched: &str,
    user: &str,
    m: (&str, &str),
    more: &[(&str, &str, &str)],
) -> bool {
    let accepted = [true, false].map(|session_wanted| {
        let ran = run(tag, watched, user, m, more, session_wanted, &[]);
        assert_eq!(
            ran.over_the_cache, ran.from_scratch,
            "{tag}: a check over the cache differs from one from scratch (session wanted: {session_wanted})"
        );
        ran.from_scratch.0
    });
    accepted[0] && accepted[1]
}

/// The edit moves the file of the module `lower`, and nothing that the watched module's check looked at. So, on both roads, the watched module is
/// taken from its cached file, and a check from scratch tells the same and writes that file again byte for byte.
#[track_caller]
fn kept(
    tag: &str,
    (watched, lower): (&str, &str),
    user: &str,
    m: (&str, &str),
    more: &[(&str, &str, &str)],
) {
    for session_wanted in [true, false] {
        let ran = run(
            tag,
            watched,
            user,
            m,
            more,
            session_wanted,
            &[watched, lower],
        );
        let [[first, taken, anew], [lower_first, lower_edited, _]] = &ran.files[..] else {
            unreachable!("two modules' files")
        };
        assert!(
            lower_first != lower_edited,
            "{tag}: the edit moves the file of `{lower}`"
        );
        assert_eq!(
            ran.over_the_cache,
            (true, true, ran.from_scratch.2.clone()),
            "{tag}: the module is taken from its cached file, and the check tells what one from scratch tells (session wanted: {session_wanted})"
        );
        assert!(ran.from_scratch.0, "{tag}: {:?}", ran.from_scratch);
        assert!(
            first == taken && taken == anew,
            "{tag}: the file of `{watched}` keeps its bytes (session wanted: {session_wanted})"
        );
    }
}

fn filled(m: &str) -> String {
    format!("from Sample.{m} use x\nfrom M use N\n\nabbrev pub y : N\ny = x\n")
}

fn asking(m: &str) -> String {
    format!("from Ask.{m} use x\nfrom M use N\n\nabbrev pub y : N\ny = x\n")
}

fn syntax(names: &str, body: &str) -> String {
    format!(
        "from Sample.Syn use syntax ⟦◌⟧\nfrom M use {names}\n\nabbrev pub y : N\ny = ⟦{body}⟧\n"
    )
}

/// `M` with a record `R` of these fields and a value `r` of it.
fn record(fields: &str, value: &str) -> String {
    format!(
        "{NAT}pub record R : Type 0 where\n{fields}\nabbrev pub r : R\nr = record {{ {value} }}\n"
    )
}

fn one_field() -> String {
    record("  pub a : N\n", "a = z")
}

fn two_fields() -> String {
    record("  pub a : N\n  pub b : N\n", "a = z; b = s z")
}

/// `M` with a `mutual` block of two data types, the constructor `c` under the first or the second.
fn mutual(under_b: bool) -> String {
    format!(
        "{NAT}mutual\n  pub data A : Type 0 where\n    a0 : A\n{}  pub data B : Type 0 where\n    b0 : B\n{}",
        if under_b { "" } else { "    c : A\n" },
        if under_b { "    c : B\n" } else { "" }
    )
}

const E: &str = "pub data E : Type 0 where\n  e : E\n";
const E_AND_FOO: &str =
    "pub data E : Type 0 where\n  e : E\n\npub data F : Type 0 where\n  foo : F\n";
/// `Lib` hands `Deep` on, and neither moves.
const LIB: [(&str, &str, &str); 2] = [("Lib", "pub use Deep\n", "pub use Deep\n"), ("Deep", E, E)];

/// The controls: looks that the hash of a whole view holds, with no need of marks.
#[test]
fn a_plugin_is_held_to_the_tables_that_it_is_handed() {
    let (m, has) = (
        one_field(),
        format!("{}\nabbrev pub foo : N\nfoo = z\n", one_field()),
    );
    held("fill-has", "Sample.Has", &filled("Has"), (&m, &has), &[]);
    // (`Filling::imports`)
    held("fill-all", "Ask.All", &asking("All"), (&m, &has), &[]);
    let own = [
        (
            "Lib",
            "pub use Deep\n",
            "pub use Deep\npub data F : Type 0 where\n  foo : F\n",
        ),
        ("Deep", E, E),
    ];
    held("build-lib", "User", &syntax("N", "lib"), (&m, &m), &own);
    // (a row that denotes a module, of a table that the text in hand imports itself)
    let user =
        "from Sample.Syn2 use syntax ⟦◌⟧\nuse Lib\nfrom M use N\n\nabbrev pub y : N\ny = ⟦sub⟧\n";
    let deep = [
        ("Lib", "pub use Deep\n", "pub use Deep\n"),
        ("Deep", E, E_AND_FOO),
    ];
    held("build-row", "User", user, (&m, &m), &deep);
}

/// `Filling::field`: whether an item has something inside it, found or not. And `Filling::global`: a row's kind, of a row that the
/// plug-in does not go on to cite.
#[test]
fn a_filled_module_is_held_to_what_its_plugin_asked_of_an_item() {
    held(
        "fill-field",
        "Sample.Field",
        &filled("Field"),
        (&one_field(), &two_fields()),
        &[],
    );
    let private = record("  a : N\n", "a = z");
    held(
        "fill-pub",
        "Sample.Pub",
        &filled("Pub"),
        (&one_field(), &private),
        &[],
    );
    held(
        "fill-sort",
        "Sample.Sort",
        &filled("Sort"),
        (&mutual(false), &mutual(true)),
        &[],
    );
}

/// A question about an id that is no row is answered "nothing", as it was before the looks were recorded, and leaves nothing behind.
#[test]
fn a_question_that_can_have_no_answer_costs_the_filled_module_nothing() {
    let has = format!("{}\nabbrev pub foo : N\nfoo = z\n", one_field());
    held(
        "fill-no-row",
        "Sample.NoRow",
        &filled("NoRow"),
        (&one_field(), &has),
        &[],
    );
}

/// `Scope::global`: a row's kind, of a row that the plug-in does not go on to cite.
#[test]
fn a_use_of_syntax_is_held_to_the_rows_that_its_plugin_asked_for() {
    held(
        "build-sort",
        "User",
        &syntax("N", "sort"),
        (&mutual(false), &mutual(true)),
        &LIB,
    );
}

/// A refusal is the plug-in's to drop (`Scope::term`, `Filling::term`). What antt looked at on the way to it stands in no tree, and is held all the same:
/// here, that `R` has no field `b`.
#[test]
fn what_was_looked_at_on_the_way_to_a_refusal_that_a_plugin_drops_is_held() {
    held(
        "fill-drop",
        "Sample.Drop",
        &filled("Drop"),
        (&one_field(), &two_fields()),
        &[],
    );
    held(
        "build-drop",
        "User",
        &syntax("N, R, r, z", "R.b r | z"),
        (&one_field(), &two_fields()),
        &LIB,
    );
}

/// From a table that the exporting module's text imports, a plug-in can step on through a row that denotes a module
/// (`ModuleExports::module_named`, `ModuleRow::table`). The file that uses the syntax is held to that table too (`artifact::led_into`).
#[test]
fn a_use_of_syntax_is_held_to_the_tables_behind_the_rows_of_what_its_plugin_reaches() {
    let deep = [
        ("Lib", "pub use Deep\n", "pub use Deep\n"),
        ("Deep", E, E_AND_FOO),
    ];
    held(
        "build-sub",
        "User",
        &syntax("N", "sub"),
        (&one_field(), &one_field()),
        &deep,
    );
}

/// What the cache does not hold, a plug-in may not go by ([`Plugin`]'s list). One that does is served what it made before: a row's `site`, which moves
/// with a comment line; the order of two ids, which is the order of two declarations.
#[test]
fn a_plugin_that_goes_by_what_the_cache_does_not_hold_is_served_what_it_made_before() {
    let commented = one_field().replacen("pub record", "-- a comment\npub record", 1);
    let (a, b) = ("\nabbrev pub a : N\na = z\n", "\nabbrev pub b : N\nb = z\n");
    let in_order = |x: &str, y: &str| format!("{}{x}{y}", one_field());
    for (tag, watched, user, m1, m2) in [
        (
            "fill-site",
            "Sample.Site",
            filled("Site"),
            one_field(),
            commented.clone(),
        ),
        (
            "build-site",
            "User",
            syntax("N", "site"),
            one_field(),
            commented,
        ),
        (
            "fill-order",
            "Sample.Order",
            filled("Order"),
            in_order(a, b),
            in_order(b, a),
        ),
    ] {
        let [over_the_cache, from_scratch] = case(tag, watched, &user, (&m1, &m2), &LIB, true);
        assert!(
            over_the_cache.1,
            "{tag}: the module was to be taken from its cached file"
        );
        assert_ne!(
            over_the_cache.2, from_scratch.2,
            "{tag}: the check over the cache tells what a check from scratch tells. If this look is recorded now, move the case to those that hold"
        );
    }
}

/// A plug-in that is handed a view of a table cannot read which spellings the view leaves out ([`crate::scope::LeftOut`]). So a private name comes and goes, and the file of a module that
/// holds the whole view stays. But antt may tell the plug-in of one such spelling, in a refusal ("it is private to …") that the plug-in drops: then the file is held to that spelling.
#[test]
fn a_private_name_moves_only_the_files_that_asked_for_it() {
    let m = one_field();
    let with_a_private_name = format!("{m}\nabbrev foo : N\nfoo = z\n");
    for (tag, edit) in [
        ("comes", (&*m, &*with_a_private_name)),
        ("goes", (&*with_a_private_name, &*m)),
    ] {
        let tagged = |what: &str| format!("{what}-{tag}");
        let (has, whole, words) = (filled("Has"), syntax("N", "whole"), filled("Words"));
        kept(&tagged("fill"), ("Sample.Has", "M"), &has, edit, &[]);
        kept(&tagged("build"), ("User", "M"), &whole, edit, &LIB);
        // (this plug-in has taken the whole view of `M` too)
        held(&tagged("words"), "Sample.Words", &words, edit, &[]);
    }
    // (a private row that denotes a module, under another name)
    let [before, after] = ["B", "D"].map(|name| format!("use Deep as {name}\n\n{m}"));
    let (edit, deep) = ((&*before, &*after), [("Deep", E, E)]);
    kept("module", ("Sample.Has", "M"), &filled("Has"), edit, &deep);
}

/// `M` with one more definition at its end.
fn with(m: &str, name: &str, value: &str) -> String {
    format!("{m}\nabbrev pub {name} : N\n{name} = {value}\n")
}

/// `Filling::named`: the filled module is held to what the table says of the spelling that was asked for, found or not. It is read again when
/// the name appears, goes, or is said something else of (here, whether it can be unfolded from outside).
#[test]
fn a_filled_module_is_held_to_the_names_that_its_plugin_asked_for() {
    let (m, foo) = (one_field(), with(&one_field(), "foo", "z"));
    let name = asking("Name");
    held("ask-appears", "Ask.Name", &name, (&m, &foo), &[]);
    held("ask-goes", "Ask.Name", &name, (&foo, &m), &[]);
    let sealed = foo.replace("abbrev pub foo", "pub foo");
    held(
        "ask-mark",
        "Ask.Mark",
        &asking("Mark"),
        (&sealed, &foo),
        &[],
    );
}

/// A term of the filled module reads `M.r.b` as a field. When `M` gains a child `r` the term is refused, over the cache too.
#[test]
fn a_filled_module_is_held_to_whether_a_definition_stands_beside_a_child() {
    let (alone, user) = (two_fields(), asking("Projects"));
    for line in ["mod r", "pub mod r"] {
        let beside = format!("{line}\n\n{alone}");
        let child = [("M.r", "", "")];
        let run = |tag, m| read_again(tag, "Ask.Projects", &user, m, &child);
        assert!(!run("ask-beside", (&alone, &beside)), "{line}");
        // (the module is filled over an `M` that is taken from its file)
        let later = [child[0], ("X", "use M\n", "use M\nuse Ask.Projects\n")];
        let m = (&*beside, &*beside);
        let user = "use X\nfrom M use N, z\n\nabbrev pub y : N\ny = z\n";
        assert!(!read_again("ask-later", "X", user, m, &later), "{line}");
    }
}

/// `Filling::implicit_arguments` holds the filled module by itself: the plug-in found the row by name.
#[test]
fn a_filled_module_is_held_to_the_implicit_arguments_that_it_asked_for() {
    let m = |signature: &str, clause: &str| {
        format!("{NAT}pub data At (n : N) : Type 0 where\n\npub f : {signature}\n{clause} = z\n")
    };
    let first = m("{n : N} → At n → N", "f x");
    for (tag, edited) in [
        ("ask-shown", m("(n : N) → At n → N", "f n x")),
        ("ask-named", m("{k : N} → At k → N", "f x")),
    ] {
        let texts = (&*first, &*edited);
        held(tag, "Ask.Implicit", &asking("Implicit"), texts, &[]);
    }
}

/// So does `Filling::level_names`.
#[test]
fn a_filled_module_is_held_to_the_level_names_that_it_asked_for() {
    let m = |levels: &str| format!("{NAT}pub f {levels}: N\nf = z\n");
    for (tag, edited) in [("ask-no-level", m("")), ("ask-level-named", m("{b} "))] {
        let texts = (&*m("{a} "), &*edited);
        held(tag, "Ask.Levels", &asking("Levels"), texts, &[]);
    }
}

/// `Filling::is_an_instance` holds the filled module too, either way round.
#[test]
fn a_filled_module_is_held_to_whether_a_row_is_an_instance() {
    let m = |mark: &str| format!("{NAT}{mark}pub f : N\nf = z\n");
    let (plain, marked) = (m(""), m("instance "));
    for (tag, texts) in [
        ("ask-instance-comes", (&*plain, &*marked)),
        ("ask-instance-goes", (&*marked, &*plain)),
    ] {
        held(tag, "Ask.Instance", &asking("Instance"), texts, &[]);
    }
}
