// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What antt shows of a module that a host builds, a goal, its context, a refusal's terms, is written as a text with the module's stated `use` lines would have it written.

use super::nm;
use crate::ast::BinderKind;
use crate::build::{Argument, Bind, Group, LamBind, Lhs, Node, Var};
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::names::NameTable;
use crate::plugin::{
    Bracket, BuiltImport, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope,
    WithPlugins,
};
use crate::session::entry::UseLine;
use crate::session::{
    BuiltAsTexts, Cache, CheckOptions, Child, LibraryChecked, MemoryModules, ModuleOrigin,
    check_modules, print_modules,
};
use crate::span::Span;
use std::sync::Arc;

const AT: Span = Span { start: 0, end: 0 };
const BY: &str = "this test";

const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
const LTS: &str = "pub data Start : Type 0 where\n  start : Start\n";

/// The plug-in of the root `S`. `S.Nat` and `S.Lts` are texts. `S.Built` is filled, and states `use S.Nat.ℕ` and `use S.Lts as lts`.
#[derive(Clone, Copy, Default)]
struct Shows {
    /// it leaves out the declaration that antt refuses, so that the module can have a checked file
    sound: bool,
    /// it submits `open lts.bx use open-it as lts`, and `below`, which is `plain` again
    opens: bool,
    /// it submits `open-need : ℕ`, `open-need = search starts`, which finds nothing; `starts` is a set of `S.Lts`
    lists_a_set: bool,
}

impl Plugin for Shows {
    fn root(&self) -> &str {
        "S"
    }
    fn describe(&self) -> String {
        BY.into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        match name {
            "S" => Some(Child::among(["S.Nat", "S.Lts", "S.Built"], name)),
            "S.Built" => Some(Vec::new()),
            _ => None,
        }
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let line = |path: &str, rename: Option<&str>| {
            super::stated_use(UseLine {
                applied: Default::default(),
                path: path.to_string(),
                rename: rename.map(nm),
                public: false,
                unfoldable: false,
                at: AT,
                form: None,
            })
        };
        Ok(PluginModule {
            built: match name {
                "S.Built" => Some(BuiltModule {
                    stretches: Vec::new(),
                    uses: vec![line("S.Nat.ℕ", None), line("S.Lts", Some("lts"))],
                    imports: ["S.Nat", "S.Lts"]
                        .map(|module| BuiltImport {
                            module: module.to_string(),
                            at: crate::span::Handle(1).into(),
                        })
                        .to_vec(),
                    ..BuiltModule::default()
                }),
                "S.Nat" | "S.Lts" => None,
                _ => return Err(format!("no module `{name}`")),
            },
            syntax: Vec::new(),
            identity: format!("{} {} {}", self.sound, self.opens, self.lists_a_set),
            keeps_its_imports: false,
        })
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
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let mut b = m.builder();
        let one = |m: &mut Filling<'_, 't>, module: &str, name: &str| {
            m.named(module, &nm(name))[0].global
        };
        let (nat, state) = (one(&mut m, "S.Nat", "ℕ"), one(&mut m, "S.Lts", "Start"));
        // (of two constructors of that name `Start`'s, which is declared first)
        let start = one(&mut m, "S.Lts", "start");
        let search = m.prelude().named("search")[0].global;
        let (unit, id) = (
            m.prelude().named("Unit")[0].global,
            m.prelude().named("Id")[0].global,
        );
        type Parts<'p, 't> =
            &'p dyn Fn(&mut NameTable<'_, 't>, &mut Group<'t>) -> Result<(Node, Node), Refusal>;
        let mut define = |m: &mut Filling<'_, 't>,
                          names: &mut NameTable<'_, 't>,
                          name: &str,
                          parts: Parts<'_, 't>|
         -> Result<(), Refusal> {
            let mut g = b.group(&[], &[]);
            let (ty, body) = parts(names, &mut g)?;
            g.clause(Lhs::Alias, body, Vec::new(), AT);
            let name = names.given(&nm(name), BY, AT)?;
            let out = m.submit(names, &g.function(name, ty).expect("closes"));
            assert!(out.refused.is_none(), "{:?}", out.refused);
            Ok(())
        };
        // `under x : (x : Start) → Id Start start x`, `under x = λ x. ?`
        let under = |spelled: &'static str| {
            move |names: &mut NameTable<'_, 't>, g: &mut Group<'t>| {
                let x = Var::given(names, &nm(spelled), BY, AT)?;
                let y = Var::given(names, &nm(spelled), BY, AT)?;
                let mut cod = g.global(id, AT);
                for arg in [
                    g.global(state, AT),
                    g.constructor_ref(vec![start], AT),
                    g.local(x, AT),
                ] {
                    cod = g.app(cod, Argument::Explicit(arg), AT);
                }
                let dom = Bind::Named {
                    name: x,
                    kind: BinderKind::Explicit,
                    ty: g.global(state, AT),
                };
                let hole = g.hole(None, None, AT);
                Ok((
                    g.pi(vec![dom], cod, AT),
                    g.lam(vec![LamBind::Name(y)], hole, AT),
                ))
            }
        };
        define(&mut m, &mut names, "plain", &under("s"))?;
        // (a given variable `lts` hides the qualifier)
        define(&mut m, &mut names, "hidden", &under("lts"))?;
        define(&mut m, &mut names, "of-the-prelude", &|_, g| {
            let unit = g.global(unit, AT);
            let levels = Argument::Levels(vec![crate::build::Level::num(0)]);
            Ok((g.app(unit, levels, AT), g.hole(None, None, AT)))
        })?;
        // (admitted, with a note that shows the proof that was found)
        define(&mut m, &mut names, "found", &|_, g| {
            let listed = g.constructor_ref(vec![start], AT);
            Ok((
                g.global(state, AT),
                g.tactic(search, 0, AT, vec![listed], AT),
            ))
        })?;
        if self.opens {
            let (record, value) = (one(&mut m, "S.Lts", "Box"), one(&mut m, "S.Lts", "bx"));
            let mut g = m.builder().group(&[], &[]);
            let openee = g.global(value, AT);
            let opened = crate::build::Opened {
                field: names.given(&nm("open-it"), BY, AT)?,
                name: names.given(&nm("lts"), BY, AT)?,
            };
            let line = g.open_record(record, openee, &[opened]).expect("closes");
            assert!(m.submit(&names, &line).refused.is_none());
            define(&mut m, &mut names, "below", &under("s"))?;
        }
        if self.lists_a_set {
            let starts = one(&mut m, "S.Lts", "starts");
            define(&mut m, &mut names, "open-need", &|_, g| {
                let listed = g.global(starts, AT);
                Ok((g.global(nat, AT), g.tactic(search, 0, AT, vec![listed], AT)))
            })?;
        }
        if !self.sound {
            define(&mut m, &mut names, "bad", &|_, g| {
                Ok((g.global(nat, AT), g.constructor_ref(vec![start], AT)))
            })?;
        }
        Ok(())
    }
}

impl Shows {
    /// `lts`: the text of `S.Lts`.
    fn resolver(self, lts: &str) -> WithPlugins<'static> {
        // (`lts.X` is a module of no plug-in's, whose name begins as the qualifier is spelled)
        let texts = [
            ("S.Nat", NAT),
            ("S.Lts", lts),
            ("lts.X", "abbrev pub x : Type 1\nx = Type 0\n"),
        ];
        let texts = texts.map(|(name, text)| (name.to_string(), text.to_string()));
        let plugins = Plugins::new(vec![Arc::new(self)]).expect("one");
        let inner = Box::new(MemoryModules(Map::from_iter(texts)));
        WithPlugins::new(inner, plugins).expect("each root is a library")
    }
}

const BUILT: [&str; 1] = ["S.Built"];

/// What a check shows of `S.Built`: for each declaration its name and status, each goal as the text report writes it, each error's words and each note.
fn shown(checked: &LibraryChecked) -> Vec<String> {
    let m = checked.module("S.Built").expect("reported");
    assert!(m.stopped.is_none(), "{:?}", m.stopped);
    shown_of(&m.decls)
}

fn shown_of(decls: &[crate::session::DeclReport]) -> Vec<String> {
    (decls.iter())
        .map(|d| {
            let goals: Vec<_> = d.goals.iter().map(crate::report::goal_text).collect();
            let errors: Vec<_> = d.errors.iter().map(|e| e.message.finding()).collect();
            let notes: Vec<_> = d.notes.iter().map(|(_, note)| note.as_str()).collect();
            let said = [goals.join("\n"), errors.join("\n"), notes.join("\n")];
            format!("{} {:?}\n{}", d.name, d.status, said.join("\n"))
        })
        .collect()
}

/// The notes on `S.Built`'s declarations, whether the module was elaborated or loaded from its checked file, which keeps them as they were printed.
fn notes(checked: &LibraryChecked) -> Vec<String> {
    let m = checked.module("S.Built").expect("reported");
    match &m.origin {
        ModuleOrigin::Artifact { notes, .. } => (notes.iter())
            .flat_map(|d| d.notes.iter().map(|(_, note)| note.clone()))
            .collect(),
        _ => (m.decls.iter())
            .flat_map(|d| d.notes.iter().map(|(_, note)| note.clone()))
            .collect(),
    }
}

/// An item that a stated line brings is written by that line's name, and one behind a stated qualifier behind the qualifier: in a goal, its context, a refusal and a note. Under a
/// given variable that is spelled like the qualifier the whole path is written. What the prelude brings is written bare, as it is in what antt shows of a text.
#[test]
fn what_is_shown_is_written_by_the_stated_lines() {
    antt_terms::with_large_stack(|stack| {
        let roots = BUILT.map(str::to_string);
        let mut resolve = Shows::default().resolver(LTS);
        let checked =
            check_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("it opens");
        let [plain, hidden, prelude, found, bad] = &shown(&checked)[..] else {
            panic!("five declarations: {:?}", shown(&checked));
        };
        assert!(
            plain.contains("    s : lts.Start\n  ⊢ Id lts.Start lts.start s\n"),
            "{plain}"
        );
        assert!(
            hidden.contains("    lts : S.Lts.Start\n  ⊢ Id S.Lts.Start S.Lts.start lts\n"),
            "{hidden}"
        );
        assert!(prelude.contains("  ⊢ Unit {0}\n"), "{prelude}");
        assert!(found.contains("what others read: `lts.start`"), "{found}");
        assert!(bad.contains("it is a constructor of `lts.Start`"), "{bad}");
    });
}

/// A refusal at a set's name in a call's list is about a member, and ends with a remark on what the set stands for. A host places what it builds as it likes: here the call, its list and
/// the set's name have one place, as in the proofs that Rattle makes. So the place of `search`'s "no proof was found", which is the call's, is the name's too; the remark was added,
/// and called the set by whatever text stood at that place. A text has no remark there, and now a built call has none.
#[test]
fn a_refusal_at_a_built_call_is_not_taken_for_one_at_the_set_that_it_lists() {
    antt_terms::with_large_stack(|stack| {
        let roots = BUILT.map(str::to_string);
        let shows = Shows {
            sound: true,
            lists_a_set: true,
            ..Shows::default()
        };
        let mut resolve = shows.resolver(&format!("{LTS}\npub ruleset starts = (start)\n"));
        let checked =
            check_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("it opens");
        let shown = shown(&checked);
        let open = (shown.iter().find(|d| d.starts_with("open-need "))).expect("it is reported");
