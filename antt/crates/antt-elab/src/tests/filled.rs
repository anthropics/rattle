// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The incremental oracle's edits, made under a plug-in that FILLS the fixture's modules.
//!
//! `tests/edits.rs` makes those edits under a host that drives an entry, and holds a check from the groups' records to one from none. It
//! says what it leaves out: a built module's CHECKED FILE. That is held here. A plug-in serves the modules of the oracle's `incr`
//! fixture as built modules ([`crate::plugin::BuiltModule`]): its `fill` has antt's own scope checker read the module's text, and builds
//! each group that the surface builder can express again through it, at tickets. The tree is checked by [`check_modules`].
//!
//! For each edit the tree is checked COLD, over an empty cache folder, and WARM, over a copy of the folder as it was before the edit. The
//! two must agree in each module's verdict, what stopped it, the reports of what is not admitted, the handles of its tickets, the
//! kernel's items, and the bytes of the checked files that they leave. One difference is allowed: the warm folder may keep the old
//! file of a module that the edit broke. Then come:
//! - a run whose caller wants nothing of the session, which leaves unopened what it can: other code judges those files;
//! - a run over what the warm run left, which must take every file that can be taken;
//! - a run with the edit undone, which must take the old files again;
//! - a run over the warm run's record packs alone, with the checked files removed.
//!
//! With no edit every file is taken. No warm run fills a module only to write the file that was there. No run may meet a fault of antt's
//! own. Eight controls plant a fault each and see it found ([`Plant`]).
//!
//! **The plug-in asks for its imports' tables in two ways.** In the one it takes the table of every stated import
//! ([`Filling::imports`]). In the other it takes a table only of a module that the text cites ([`Filling::import`]), does not read the `use`
//! lines of which the text uses nothing, and states, beside the imports that its lines name, what it reaches through them
//! ([`ONLY_WHERE_CITED`]). Of an import for which a module has only such a line, no hash of the table then stands in the module's file:
//! of that import the file is held to what antt itself read for the line. One module is given such lines with plain names, as data, so
//! that reads by name are all that its file is held to ([`BY_A_PLAIN_NAME`]).
//!
//! **The gate runs a sample:** of each kind of edit the first, and every twentieth after it, in both ways; and every edit of a module that
//! another holds by a `use` line alone. No gate runs the whole set. It is for a run by hand after a change to the cache, the loader or
//! what a checked file holds: `cargo test -p antt-elab --lib -- --ignored tests::filled`. (Three of its four tests took 11 minutes together
//! on a quiet box, and 24 on a busy one.) That command also runs the two samples that a landing's gate leaves out.
//!
//! # What it does not hold
//! - **The edited module's own file.** A built module's text is here the module's whole source, so that file always falls to the hash of
//!   the text. What is judged by its reads is the files of the modules that IMPORT the edited one.
//! - **A plug-in's own reads by name.** What this plug-in itself takes of an import is the whole table, to hand it to the scope checker. A
//!   plug-in that asks by name ([`Filling::named`]) has its files held to the rows that it read, which is finer, and where a look that
//!   goes unrecorded would be a stale yes. Only `tests/plugin_looks.rs` holds that. (The reads by name that are
//!   held here are antt's own, for a `use` line.)
//! - A change of [`crate::plugin::PluginModule::identity`] with no change of the text; a plug-in's syntax and tactics. `tests/identity.rs` holds
//!   those over a small tree of its own. No edit is made there, and none of the three is met here.
//! - No control spoils a pack as it is written out. The one for the packs puts old ones in their place.
//! - The three modules that name a module by a whole path alone ([`BY_PATH_ALONE`]); a project file; any tree but the fixture.

use super::build::AtTickets;
use crate::ast::GlobalId;
use crate::fmt::FmtScope;
use crate::names::NameTable;
use crate::plugin::{
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
};
use crate::scope::{
    Admit, FileId, GlobalKind, GlobalTable, ScopeError, Scoped, ScopedKind, Scoper, Toks,
};
use crate::session::entry::{Built, ImportLine, UseLine};
use crate::session::{
    Cache, CheckOptions, Child, LibraryChecked, MemoryModules, check_modules, print_modules,
};
use crate::span::Span;
use crate::token::TokIx;
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Arc;

/// The fixture's library.
const ROOT: &str = "incr";

/// A module of the tree as the plug-in serves it.
#[derive(Clone)]
struct Served {
    text: String,
    /// what is stated of it as data, if the plug-in fills it; `None`: it is served as a text
    built: Option<(Vec<ImportLine>, Vec<UseLine>)>,
    /// what its `mod` lines say
    children: Vec<Child>,
    /// The lines of the text on which a `use` line stands of which the text uses nothing, as ranges of bytes; and the stated imports, as
    /// written, that the text cites: some line that begins with one brings a name that is used ([`ONLY_WHERE_CITED`]).
    idle: Vec<std::ops::Range<usize>>,
    cited: Vec<String>,
}

/// Serves the modules of a tree. It fills a module by having antt's own scope checker read the module's text, and building each
/// group that the surface builder can express again through it, placed as `how` says.
struct Fills {
    modules: BTreeMap<String, Served>,
    how: AtTickets,
    /// the handle under which it asks for its first ticket
    first_handle: u32,
    /// [`ONLY_WHERE_CITED`]
    only_where_cited: bool,
    /// whether it states a mark for each module that it fills
    marks: bool,
    stands_below: bool,
}

/// antt's scope checker as the front end of a filling: `tests/entry.rs`'s `Driver`, over a [`Filling`].
struct Filler<'a, 'e, 't, 's> {
    m: &'a mut Filling<'e, 't>,
    /// The text's tokens as a table, twice: under the brand that `tests/build.rs` builds by, and under the filling's. The two are
    /// asked for the same tickets in the same order.
    names: &'a NameTable<'s, 'static>,
    lent: &'a NameTable<'s, 't>,
    builder: crate::build::Builder<'static>,
    blocks: super::build::Blocks,
    fields_opened: Option<crate::scope::FieldsOpened>,
}

impl Admit for Filler<'_, '_, '_, '_> {
    fn admit(
        &mut self,
        tk: Toks<'_>,
        globals: &mut GlobalTable,
        group: &Scoped,
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        // (a token that the scope checker has made since is copied into both tables, and gets the same number there)
        for own in [self.names.toks().tokens(), self.lent.toks().tokens()] {
            own.grow_as(tk.tokens());
        }
        // (a host can declare a name again: `f-again` goes in as `f`)
        let mut renamed = group.clone();
        let mut again = None;
        if let ScopedKind::Function { name, .. } = &mut renamed.kind
            && let Some(first) = tk.text(*name).strip_suffix("-again")
        {
            let first = (0..name.0).map(TokIx).find(|t| tk.text(*t) == first);
            again = Some((*name, first.expect("it is declared above")));
            *name = again.expect("just set").1;
        }
        let group = &renamed;
        let built: Built<'static> = match super::build::expressible(group) {
            false => Built::from_scoper(group.clone(), self.m.entry().identity()),
            true => {
                super::build::rebuild(&mut self.builder, &mut self.blocks, self.names, group, None)
                    .unwrap_or_else(|m| panic!("the builder refused a group: {m}"))
            }
        };
        let built = match MENTIONS_AND_DROPS.get() {
            None => built,
            Some((module, name)) => {
                let found = self.m.named(module, &super::nm(name));
                let dropped = found.first().expect("the import has the name").global;
                let mut group = built.scoped().clone();
                let at = group.ast.span(crate::ast::TmRef(0));
                let head = crate::ast::Tm::Head(crate::ast::Head::global(dropped));
                group.ast.push(at, head);
                Built::from_builder(group, Some(self.m.entry().identity().clone()))
            }
        };
        let built = built.of_any_table();
        let out = match (&group.kind, AHEAD.get()) {
            (ScopedKind::Function { .. }, but @ 1..) if !group.ast.len().is_multiple_of(but) => {
                self.m.submit_ahead(self.lent, &built)
            }
            _ => {
                let out = self.m.submit(self.lent, &built);
                self.fields_opened = out.fields_opened;
                crate::session::entry::Minted {
                    minted: out.minted,
                    generated: out.generated,
                    refused: out.refused,
                }
            }
        };
        assert!(out.refused.is_none(), "{:?}", out.refused);
        *globals = self.m.entry().scope_table().clone();
        let generated = out.generated.into_iter().map(|(n, g)| (n.tok(), g));
        let written = |tok| again.filter(|it| it.1 == tok).map_or(tok, |it| it.0);
        Ok((out.minted.into_iter().map(|(n, g)| (written(n.tok()), g)))
            .chain(generated)
            .collect())
    }

    fn fields_of_the_open(&mut self) -> Option<crate::scope::FieldsOpened> {
        self.fields_opened.take()
    }

    fn unscoped(
        &mut self,
        _tk: Toks<'_>,
        globals: &mut GlobalTable,
        _file: FileId,
        _group: Option<TokIx>,
        names: &[(TokIx, GlobalKind, Option<Span>)],
        err: &ScopeError,
    ) -> Vec<(TokIx, GlobalId)> {
        use crate::session::entry::{Declared, DeclaredKind};
        let declared: Vec<Declared<'_>> = (names.iter())
            .map(|(t, kind, _)| Declared {
                name: self.lent.of_token(*t),
                kind: match kind {
                    GlobalKind::Sort => DeclaredKind::Sort,
                    GlobalKind::Record => DeclaredKind::Record,
                    GlobalKind::Con { .. } => DeclaredKind::Con,
                    _ => DeclaredKind::Def,
                },
                private: false,
                fixity: None,
            })
            .collect();
        let out = self.m.submit_refused(self.lent, &declared, err.clone());
        *globals = self.m.entry().scope_table().clone();
        out.minted.into_iter().map(|(n, g)| (n.tok(), g)).collect()
    }
}

impl Plugin for Fills {
    fn mark(&self, name: &str) -> Option<String> {
        let served = (self.modules.get(name)).filter(|m| self.marks && m.built.is_some())?;
        Some(crate::artifact::sha256(served.text.as_bytes()))
    }
    fn stands_below(&self) -> bool {
        self.stands_below
    }
    fn root(&self) -> &str {
        ROOT
    }
    fn describe(&self) -> String {
        "this test".into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        Some(self.modules.get(name)?.children.clone())
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let served = self.modules.get(name).ok_or(format!("no module {name}"))?;
        let written = |at: Span| crate::plugin::StatedAt::Written {
            stretch: 0,
            bytes: at.start..at.end,
        };
        Ok(PluginModule {
            built: served.built.clone().map(|(imports, uses)| BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    served.text.clone(),
                    crate::span::Handle(0),
                )],
                // (each line stands where the text has it)
                imports: (imports.into_iter())
                    .map(|line| crate::plugin::BuiltImport {
                        module: line.module,
                        at: written(line.at),
                    })
                    .collect(),
                uses: (uses.into_iter())
                    .map(|line| crate::plugin::BuiltUse {
                        applied: Default::default(),
                        path: line.path,
                        rename: line.rename,
                        public: line.public,
                        unfoldable: line.unfoldable,
                        at: written(line.at),
                        form: line.form,
                    })
                    .collect(),
                ..BuiltModule::default()
            }),
            syntax: Vec::new(),
            identity: self.mark(name).unwrap_or_default(),
            keeps_its_imports: false,
        })
    }
    fn build<'t>(
        &self,
        at: &Bracket<'_>,
        _: &mut Scope<'_, '_, 't>,
    ) -> Result<crate::build::Node, Refusal> {
        Err(Refusal::new(at.whole, "no syntax"))
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Err(Refusal::new(at.whole, "no syntax"))
    }
    fn fill<'t>(
        &self,
        module: &str,
        mut m: Filling<'_, 't>,
        _: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        // (Where it takes a table only of a module that it cites, it does not read the `use` lines of which the text uses nothing: they
        // are blanked, so that every place stays where it is. antt has them all the same, as data: [`BuiltModule::uses`].)
        let served = &self.modules[module];
        if let Some(file) = REMOVES_AT_A_FILL.take() {
            std::fs::remove_file(file).expect("it is there");
        }
        let mut blanked = m.written(0).to_string();
        for line in served.idle.iter().filter(|_| self.only_where_cited) {
            blanked.replace_range(line.clone(), &" ".repeat(line.len()));
        }
        let src = &*blanked;
        let raw = crate::token::lex(src).expect("it lexed when it was served");
        let toks = crate::layout::layout(src, raw).expect("and was laid out");
        let cst = crate::parse::parse(src, &toks, m.stack()).expect("and parsed");
        let mut names: NameTable<'_, 'static> = NameTable::from_toks(Toks::new(src, &toks));
        let mut lent: NameTable<'_, 't> = NameTable::from_toks(Toks::new(src, &toks));
        lent.gives_back_to(&Default::default());
        // (tickets enough for every place of the text, the least last)
        let most = 8 * toks.toks.len() as u32 + 8;
        let mut free: Vec<Span> = (0..most)
            .map(|k| {
                let (a, b) = (
                    names.place(crate::span::Handle(self.first_handle + k)),
                    lent.place(crate::span::Handle(self.first_handle + k)),
                );
                assert_eq!(a, b);
                a
            })
            .collect();
        free.reverse();
        let one = free.pop().expect("there are eight");
        super::build::TICKETS.set(Some(super::build::Pool {
            how: self.how,
            free,
            one,
            given: Default::default(),
            kept: 0,
            in_a_block: false,
            moved: 0,
        }));
        let prelude = std::sync::Arc::new(m.prelude().clone());
        let tables: Vec<_> = match self.only_where_cited {
            false => (m.imports().iter())
                .map(|(line, found)| (line.module.clone(), found.clone()))
                .collect(),
            true => (served.cited.iter())
                .map(|module| (module.clone(), m.import(module).expect("stated").clone()))
                .collect(),
        };
        let available: crate::scope::Available = (tables.into_iter())
            .chain([(
                crate::session::PRIM_MODULE_NAME.to_string(),
                Ok(std::sync::Arc::clone(&prelude)),
            )])
            .collect();
        let mut table = m.entry().scope_table().clone();
        let builder = crate::build::Builder::nth(m.stack(), 0, m.entry().identity().clone());
        let mut filler = Filler {
            m: &mut m,
            names: &names,
            lent: &lent,
            builder,
            blocks: Default::default(),
            fields_opened: None,
        };
        let unlimited = antt_terms::StackBudget::UNLIMITED;
        let mut scoper = Scoper::new(src, &toks, &cst, FileId(0), &mut table, unlimited)
            .with_modules(std::sync::Arc::new(available))
            .named(module);
        for i in &prelude.names {
            scoper.import(i.clone());
        }
        scoper.qualify("Prim", std::sync::Arc::clone(&prelude));
        let read = scoper.file(&cst.file, &mut filler);
        super::build::TICKETS.take();
        let (is_asked, seen) = (crate::session::ahead::HELPERS.get().is_some(), &m);
        let rows = || {
            (0..)
                .map(GlobalId)
                .take_while(|g| is_asked && m.global(*g).is_some())
        };
        let asks = |g: GlobalId| std::panic::AssertUnwindSafe(move || seen.is_admitted(g));
        let untold = rows().filter(|g| std::panic::catch_unwind(asks(*g)).is_err());
        ASKED_TOO_EARLY.set(ASKED_TOO_EARLY.get() + untold.count());
        m.settle(&lent);
        // By hand, as a host declares: nothing of it stands in the text.
        if BY_HAND_IN.get() == Some(module) {
            use crate::build::Lhs;
            let rows: Vec<(crate::ast::GlobalId, String)> = (0..1 << 16)
                .chain(
                    (0..16u32)
                        .flat_map(|lane| (0..1 << 12).map(move |n| (1 << 31) + (lane << 23) + n)),
                )
                .map(crate::ast::GlobalId)
                .filter_map(|g| Some((g, m.global(g)?.name.to_string())))
                .collect();
            let id = |n: &str| rows.iter().rfind(|(_, row)| row == n).expect(n).0;
            let (n_id, hole) = (id("N"), id("hN"));
            let t1 = lent.place(crate::span::Handle(self.first_handle + most + 1));
            let t2 = lent.place(crate::span::Handle(self.first_handle + most + 2));
            let t3 = lent.place(crate::span::Handle(self.first_handle + most + 3));
            let t4 = lent.place(crate::span::Handle(self.first_handle + most + 4));
            // a helper by a generated name, at a ticket
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(n_id, t1);
            let body = g.global(hole, t1);
            g.clause(Lhs::Alias, body, Vec::new(), t1);
            let helper = lent
                .generated(&super::nm("h"), "this test", t1)
                .expect("generated");
            let built = g.function(helper, ty).expect("built");
            let out = m.submit(&lent, &built);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            let helper = out.generated[0].1;
            // the hint itself as a given name beside it, which rests on no hole
            let t0 = lent.place(crate::span::Handle(self.first_handle + most + 11));
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(n_id, t0);
            let body = g.global(id("idle"), t0);
            g.clause(Lhs::Alias, body, Vec::new(), t0);
            let beside = lent.given(&super::nm("h"), "this test", t0).expect("given");
            let built = g.function(beside, ty).expect("built");
            let out = m.submit(&lent, &built);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            // a plain name over it, given, at a ticket
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(n_id, t2);
            let body = g.global(helper, t2);
            g.clause(Lhs::Alias, body, Vec::new(), t2);
            let top = lent
                .given(&super::nm("top"), "this test", t2)
                .expect("given");
            let built = g.function(top, ty).expect("built");
            let out = m.submit(&lent, &built);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            // a given name at a range of no width, in the text
            let z = Span::new(3, 3);
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(n_id, z);
            let body = g.global(hole, z);
            g.clause(Lhs::Alias, body, Vec::new(), z);
            let gz = lent.given(&super::nm("gz"), "this test", z).expect("given");
            let built = g.function(gz, ty).expect("built");
            let out = m.submit(&lent, &built);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            // a generated name at a range with a width
            let w = Span::new(0, 3);
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(n_id, w);
            let body = g.global(hole, w);
            g.clause(Lhs::Alias, body, Vec::new(), w);
            let gw = lent
                .generated(&super::nm("gw"), "this test", w)
                .expect("generated");
            let built = g.function(gw, ty).expect("built");
            let out = m.submit(&lent, &built);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            // a second helper, at a ticket, whose row rests on a hole of the module's own: a hole in a generated declaration
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(n_id, t3);
            let body = g.hole(None, None, t4);
            g.clause(Lhs::Alias, body, Vec::new(), t3);
            let gh = lent
                .generated(&super::nm("gh"), "this test", t3)
                .expect("generated");
            let built = g.function(gh, ty).expect("built");
            let out = m.submit(&lent, &built);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            // two declarations at one ticket: what rests on a hole, then what has one
            let t5 = lent.place(crate::span::Handle(self.first_handle + most + 5));
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(n_id, t5);
            let body = g.global(hole, t5);
            g.clause(Lhs::Alias, body, Vec::new(), t5);
            let s1 = lent
                .given(&super::nm("s1"), "this test", t5)
                .expect("given");
            let built = g.function(s1, ty).expect("built");
            let out = m.submit(&lent, &built);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(n_id, t5);
            let body = g.hole(None, None, t5);
            g.clause(Lhs::Alias, body, Vec::new(), t5);
            let s2 = lent
                .given(&super::nm("s2"), "this test", t5)
                .expect("given");
            let built = g.function(s2, ty).expect("built");
            let out = m.submit(&lent, &built);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            // The other way round: what is the given name's own stands behind the generated name too. A given function on no hole whose `where` function, which it does
            // not call, rests on one; beside it a generated function of that hint on none.
            let [u1, u2, u3, u4, u5] = [12, 13, 14, 15, 16]
                .map(|k| lent.place(crate::span::Handle(self.first_handle + most + k)));
            let mut w = m.builder().group(&[], &[]);
            let ty = w.global(n_id, u2);
            let body = w.global(hole, u2);
            w.clause(Lhs::Alias, body, Vec::new(), u2);
            let g2 = lent
                .given(&super::nm("g2"), "this test", u2)
                .expect("given");
            let uncalled = w.where_function(g2, ty).expect("where");
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(n_id, u1);
            let body = g.global(id("idle"), u1);
            g.clause(Lhs::Alias, body, vec![uncalled], u1);
            let name = lent
                .given(&super::nm("h2"), "this test", u1)
                .expect("given");
            let built = g.function(name, ty).expect("built");
            let out = m.submit(&lent, &built);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            // And a given abstract function on a hole; beside it a generated one on none.
            let mut g = m.builder().group(&[], &[]);
            g.set_abstract();
            let ty = g.global(n_id, u4);
            let body = g.global(hole, u4);
            g.clause(Lhs::Alias, body, Vec::new(), u4);
            let name = lent
                .given(&super::nm("h3"), "this test", u4)
                .expect("given");
            let built = g.function(name, ty).expect("built");
            let out = m.submit(&lent, &built);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            for (hint, at) in [("h2", u3), ("h3", u5)] {
                let mut g = m.builder().group(&[], &[]);
                let ty = g.global(n_id, at);
                let body = g.global(id("idle"), at);
                g.clause(Lhs::Alias, body, Vec::new(), at);
                let name = lent
                    .generated(&super::nm(hint), "this test", at)
                    .expect("generated");
                let built = g.function(name, ty).expect("built");
                let out = m.submit(&lent, &built);
                assert!(out.refused.is_none(), "{:?}", out.refused);
            }
            // a data type, each name at a ticket of its own
            {
                let [a, b, c] = [6, 7, 8]
                    .map(|k| lent.place(crate::span::Handle(self.first_handle + most + k)));
                let mut g = m.builder().group(&[], &[]);
                let wd = lent.given(&super::nm("Wd"), "this test", a).expect("given");
                let wc = lent.given(&super::nm("wc"), "this test", b).expect("given");
                let dom = g.global(id("hT"), c);
                let cod = g.sibling(wd, c);
                let arrow = g.pi(
                    vec![crate::build::Bind::Domain {
                        kind: crate::ast::BinderKind::Explicit,
                        ty: dom,
                        marker: c,
                    }],
                    cod,
                    c,
                );
                g.constructor_decl(&[wc], arrow);
                let t0 = g.universe(crate::build::Level::num(0), a);
                let built = g.data(wd, Vec::new(), t0).expect("built");
                let out = m.submit(&lent, &built);
                assert!(out.refused.is_none(), "{:?}", out.refused);
            }
        }
        (read.map(|_| ())).map_err(|e| Refusal::new(e.span, e.message.finding()))
    }
}

/// The texts of the tree that the plug-in does not fill. A path begins with the library's name. A root of the session may be plain, as a project's resolver has it
/// ([`crate::session::Modules::resolve`]).
struct OfTheLibrary(MemoryModules);

impl crate::session::Modules for OfTheLibrary {
    fn resolve(&mut self, from: Option<&str>, import: &str) -> Result<String, String> {
        crate::project::check_module_name(import)?;
        let whole = import == ROOT || import.starts_with(&format!("{ROOT}."));
        match whole || crate::session::is_builtin_module(import) {
            true => Ok(import.to_string()),
            false if from.is_none() => Ok(format!("{ROOT}.{import}")),
            false => Err(format!(
                "not found: `{import}` begins with no library's name"
            )),
        }
    }
    fn names_are_fixed(&self) -> bool {
        true
    }
    fn read(&mut self, name: &str) -> Result<crate::session::ModuleText, String> {
        self.0.read(name)
    }
    fn children_given(&mut self, name: &str) -> Option<Vec<Child>> {
        self.0.children_given(name)
    }
}

/// The whole name of the module at `path` of the fixture.
fn name_of(path: &Path) -> String {
    let src = super::edits::fixture().join("src");
    let below = path
        .strip_prefix(src)
        .expect("under src")
        .with_extension("");
    let below: Vec<_> = below.iter().map(|p| p.to_str().expect("a name")).collect();
    match below[..] {
        ["Lib"] => ROOT.to_string(),
        _ => format!("{ROOT}.{}", below.join(".")),
    }
}

/// The module `name`, whose file in the fixture is `path`, with the text `text`, as the plug-in is to serve it. A text that does not
/// parse is served as a text: a host builds nothing from such a one.
fn served(
    name: &str,
    path: &Path,
    text: String,
    as_text: bool,
    stack: antt_terms::StackBudget,
) -> Served {
    let parsed = (crate::token::lex(&text).ok())
        .and_then(|raw| crate::layout::layout(&text, raw).ok())
        .and_then(|toks| Some((crate::parse::parse(&text, &toks, stack).ok()?, toks)));
    let Some((cst, toks)) = parsed else {
        let (built, children) = (None, Vec::new());
        return Served {
            text,
            built,
            children,
            idle: Vec::new(),
            cited: Vec::new(),
        };
    };
    let word = |t: TokIx| toks.text(&text, t).to_string();
    let children = (cst.mods().into_iter())
        .map(|(name, public)| Child {
            name: word(name),
            public,
        })
        .collect();
    let built = (!as_text).then(|| {
        let (_, mut modules) =
            crate::session::resolver_for(path, stack).expect("a module of the tree");
        let named =
            crate::session::named_by_the_use_lines(&text, &toks, &cst, name, &mut *modules, stack);
        let mut imports: Vec<ImportLine> = (named.into_iter())
            .map(|line| ImportLine {
                module: line.written,
                at: line.at,
            })
            .filter(|l| l.module != crate::session::PRIM_MODULE_NAME)
            .collect();
        let mut uses: Vec<UseLine> = (cst.uses().iter())
            .map(|leaf| UseLine {
                applied: Default::default(),
                path: leaf.whole(&text, &toks),
                rename: leaf.alias.map(|alias| super::nm(&word(alias))),
                public: leaf.public,
                unfoldable: leaf.unfoldable,
                at: toks.span(leaf.path),
                form: None,
            })
            .collect();
        // ([`BY_A_PLAIN_NAME`]: lines that stand in no text)
        let (holder, held, names) = BY_A_PLAIN_NAME;
        if name == holder {
            let at = Span::new(0, 1);
            imports.push(ImportLine {
                module: held.to_string(),
                at,
            });
            uses.extend(names.map(|brought| UseLine {
                applied: Default::default(),
                path: format!("{held}.{brought}"),
                rename: Some(super::nm(&format!("Idle{brought}"))),
                public: false,
                unfoldable: false,
                at,
                form: None,
            }));
        }
        (imports, uses)
    });
    // What the text uses of its `use` lines, by its words alone. A leaf is used if, on a line with no leaf, some token is the name that the
    // leaf brings, or a part of it if it is an operator's, or begins with the name and a dot. (Should this take a used leaf for an unused
    // one, a name of the text is not in scope, and the check with no edit fails.)
    let line_of = |at: usize| {
        let from = text[..at].rfind('\n').map_or(0, |n| n + 1);
        from..text[at..].find('\n').map_or(text.len(), |n| at + n)
    };
    let leaves = cst.uses();
    let on_a_use_line = |at: usize| {
        (leaves.iter()).any(|leaf| line_of(toks.span(leaf.path).start as usize).contains(&at))
    };
    let words: Vec<&str> = (0..toks.toks.len() as u32)
        .map(TokIx)
        .filter(|t| !on_a_use_line(toks.span(*t).start as usize))
        .map(|t| toks.text(&text, t))
        .collect();
    let used = |leaf: &crate::cst::UseLeaf| {
        let brought = word(leaf.alias.unwrap_or(leaf.path));
        let brought = brought.rsplit('.').next().unwrap_or_default().to_string();
        let parts: Vec<&str> = brought
            .split(antt_text::atoms::HOLE)
            .filter(|p| !p.is_empty())
            .collect();
        let behind = format!("{brought}.");
        (words.iter()).any(|w| *w == brought || parts.contains(w) || w.starts_with(&behind))
    };
    let mut idle: Vec<std::ops::Range<usize>> = (leaves.iter())
        .map(|leaf| line_of(toks.span(leaf.path).start as usize))
        .collect();
    idle.dedup();
    idle.retain(|line| {
        let here =
            |leaf: &&crate::cst::UseLeaf| line.contains(&(toks.span(leaf.path).start as usize));
        !leaves.iter().filter(here).any(used)
    });
    let stated = built
        .iter()
        .flat_map(|(imports, _): &(Vec<ImportLine>, _)| imports);
    let cited = (stated.map(|line| line.module.clone()))
        .filter(|module| {
            let begins = |leaf: &&crate::cst::UseLeaf| {
                let whole = leaf.whole(&text, &toks);
                whole == *module || whole.starts_with(&format!("{module}."))
            };
            leaves.iter().filter(begins).any(used)
        })
        .collect();
    Served {
        text,
        built,
        children,
        idle,
        cited,
    }
}

/// A module of the fixture that is given, as data, `use` lines for another, of which it uses nothing: the module, the other as a line
/// writes it, and the names that the lines bring. Neither has an import in its text. The names are plain ones, of no member, so all that
/// antt reads for the lines is what the other's table says of a spelling. Where the plug-in takes a table only of what it cites, the
/// module's file is held, as to the other, to those reads, and to the other's having a file. [`a_share_of_the_edits`] reads the file to
/// see that. (The fixture's own idle line that matters names a member, for which antt reads a row too.)
const BY_A_PLAIN_NAME: (&str, &str, [&str; 2]) = ("incr.DerivA", "incr.Twins", ["L", "R"]);

/// `modules`, where each module that is filled states, beside the imports that its `use` lines name, the modules that it reaches through
/// them. It cites none of those, and has no line for them. (Only children of the library's root: whether a module further down may be
/// named hangs on the `pub` of `mod` lines.)
fn stating_all_that_they_reach(modules: &BTreeMap<String, Served>) -> BTreeMap<String, Served> {
    let stated = |name: &str| -> Vec<String> {
        let built = modules.get(name).and_then(|m| m.built.as_ref());
        built.map_or(Vec::new(), |(imports, _)| {
            imports.iter().map(|l| l.module.clone()).collect()
        })
    };
    let mut out = modules.clone();
    for (name, m) in &mut out {
        let Some((imports, _)) = &mut m.built else {
            continue;
        };
        let (mut reached, mut to_do) = (Vec::<String>::new(), stated(name));
        while let Some(written) = to_do.pop() {
            if !reached.contains(&written) {
                to_do.extend(stated(&written));
                reached.push(written);
            }
        }
        reached.sort();
        for module in reached {
            let below_the_root = module.strip_prefix(ROOT).and_then(|m| m.strip_prefix('.'));
            let top =
                below_the_root.is_some_and(|m| !m.contains('.')) && modules.contains_key(&module);
            if top && !imports.iter().any(|l| l.module == module) {
                let at = Span::new(0, 1);
                imports.push(ImportLine { module, at });
            }
        }
    }
    out
}

fn check(
    modules: &BTreeMap<String, Served>,
    how: AtTickets,
    cache: Option<&Path>,
    session_wanted: bool,
    stack: antt_terms::StackBudget,
) -> LibraryChecked {
    let (mut resolve, roots, opts) = session_over(modules, how, cache, session_wanted, stack);
    check_modules(&roots, &mut resolve, opts).expect("the session opens")
}

/// A check of each third module, over `below`, from which the others' files are taken. `stand`: [`Plugin::stands_below`].
fn check_a_third(
    modules: &BTreeMap<String, Served>,
    how: AtTickets,
    (cache, below): (&Path, &Path),
    stand: bool,
    stack: antt_terms::StackBudget,
) -> LibraryChecked {
    STANDS_BELOW.set(stand);
    let (mut resolve, all, mut opts) = session_over(modules, how, Some(cache), false, stack);
    STANDS_BELOW.set(false);
    let roots: Vec<String> = all.iter().step_by(3).cloned().collect();
    opts.cache_below = vec![crate::session::Below {
        dir: below.to_path_buf(),
        modules: all.into_iter().filter(|m| !roots.contains(m)).collect(),
        under: Vec::new(),
        archive: None,
    }];
    check_modules(&roots, &mut resolve, opts).expect("the session opens")
}

/// What a session over the tree `modules` is opened on: the resolver with the plug-in, every module but the library's root, and the options.
fn session_over(
    modules: &BTreeMap<String, Served>,
    how: AtTickets,
    cache: Option<&Path>,
    session_wanted: bool,
    stack: antt_terms::StackBudget,
) -> (WithPlugins<'static>, Vec<String>, CheckOptions) {
    let mut modules = match ONLY_WHERE_CITED.get() {
        true => stating_all_that_they_reach(modules),
        false => modules.clone(),
    };
    // (only antt's read for the line holds this one to the field that it names)
    let others = (modules.iter_mut()).filter(|(name, _)| *name != "incr.HeaderNames");
    for (_, uses) in others.filter_map(|(_, m)| m.built.as_mut()) {
        uses.retain(|line| line.public || !ONLY_PUB_LINES.get());
    }
    let modules = &modules;
    let texts = (modules.iter().filter(|(_, s)| s.built.is_none()))
        .map(|(name, s)| (name.clone(), s.text.clone()));
    let inner = Box::new(OfTheLibrary(MemoryModules(texts.collect())));
    let fills = Fills {
        modules: modules.clone(),
        how,
        first_handle: FIRST_HANDLE.get(),
        only_where_cited: ONLY_WHERE_CITED.get(),
        marks: ONLY_PUB_LINES.get(),
        stands_below: STANDS_BELOW.get(),
    };
    let plugins = Plugins::new(vec![Arc::new(fills) as Arc<dyn Plugin>]).expect("one");
    let resolve = WithPlugins::new(inner, plugins).expect("the root is a library");
    let roots: Vec<String> = modules.keys().filter(|n| *n != ROOT).cloned().collect();
    let opts = CheckOptions {
        cache: cache.map(|dir| Cache {
            dir: dir.to_path_buf(),
            threads: 0,
        }),
        session_wanted,
        ..CheckOptions::on(stack)
    };
    (resolve, roots, opts)
}

/// The modules of the fixture that name a module by a whole path alone, with no `use` line for it. A built module states its imports
/// before it is filled, and this plug-in reads them off the `use` lines. (As texts they fare no better here: the resolver of these
/// tests holds its texts in memory, and finds no module for a path in a term.) They are left out, and so are the edits of their files.
const BY_PATH_ALONE: [&str; 3] = [
    "incr.NamesByPath",
    "incr.PathsNamed",
    "incr.PathsNamedBeside",
];

const STANDS: crate::session::CheckedFile =
    crate::session::CheckedFile::Held(crate::artifact::Validity::StandsAsJudged);

/// What a run says, as far as a run that takes a module from its checked file says the same as one that fills it.
pub(super) fn said(c: &LibraryChecked) -> Vec<String> {
    (c.modules.iter())
        .map(|m| {
            let of = |e: &crate::elab::error::ElabError| {
                format!(
                    "{:?} {:?} {} {:?}",
                    e.kind,
                    e.span,
                    e.message.finding(),
                    e.related
                )
            };
            let unadmitted: Vec<String> = (m.decls.iter())
                .filter(|d| d.status != crate::session::Status::Admitted)
                .map(|d| {
                    let errors: Vec<String> = d.errors.iter().map(of).collect();
                    format!("{} {:?} {:?} {errors:?}", d.name, d.status, d.span)
                })
                .collect();
            format!(
                "{} {:?} stopped {:?} handles {:?} {unadmitted:?}",
                m.name,
                m.verdict(),
                m.stopped.as_ref().map(of),
                m.handles
            )
        })
        .collect()
}

/// Everything that the kernel holds after a run: each item's name and hashes, sorted.
pub(super) fn kernel_items(c: &LibraryChecked) -> Vec<(String, String, String)> {
    use antt_text::digest::HashedAsStored as _;
    let g = &c.globals;
    let defs = (g.defs().iter().flatten()).map(|d| {
        let id = g.lookup(&d.name).expect("held");
        (
            d.name.to_string(),
            g.iface_hash(id).expect("held").to_hex(),
            g.body_hash(id).expect("held").to_hex(),
        )
    });
    let datas = (g.datas().iter().flatten()).map(|d| {
        let hash = g.data_hash(d.id).expect("held").to_hex();
        (d.sorts[0].name.to_string(), hash, String::new())
    });
    let records = (g.records().iter().flatten()).map(|r| {
        let hash = g.record_hash(r.id).expect("held").to_hex();
        (r.name.to_string(), hash, String::new())
    });
    let mut all: Vec<_> = defs.chain(datas).chain(records).collect();
    all.sort();
    all
}

/// The checked files under `dir`, each by its place there, with its bytes. The record packs, in the folder `records`, are left out: a
/// pack counts how often it was written, and keeps a record that nobody uses any more for some rewrites
/// ([`crate::records::KEEP_GENERATIONS`]), so a warm run's differs from a cold one's by design. What a pack is good for is held by a run
/// that must read it ([`a_share_of_the_edits`], the last pair of runs). The records of what was judged (`crate::judged`; [`super::records_in`]) are left out too: only a run that may leave modules unopened
/// makes one, so of two roads that are compared here one often has none, and a warm run's keeps lines that a cold run has no cause to make. `tests/standing.rs` holds the records.
pub(super) fn files(dir: &Path) -> BTreeMap<std::path::PathBuf, Vec<u8>> {
    let (mut out, mut folders) = (BTreeMap::new(), vec![dir.to_path_buf()]);
    while let Some(folder) = folders.pop() {
        for entry in std::fs::read_dir(&folder).into_iter().flatten().flatten() {
            match entry.path() {
                path if path.is_dir() && path.ends_with("records") => {}
                path if super::records_in(dir).contains(&path) => {}
                path if path.is_dir() => folders.push(path),
                path => {
                    let at = path.strip_prefix(dir).expect("under it").to_path_buf();
                    out.insert(at, std::fs::read(&path).expect("read"));
                }
            }
        }
    }
    out
}

pub(super) fn taken(c: &LibraryChecked) -> usize {
    let from_a_file = |m: &&crate::session::ModuleReport| {
        matches!(m.origin, crate::session::ModuleOrigin::Artifact { .. })
    };
    c.modules.iter().filter(from_a_file).count()
}

/// How many declarations a run installed from records.
pub(super) fn installed(c: &LibraryChecked) -> usize {
    let from_a_record = |d: &&crate::session::DeclReport| {
        matches!(d.record, crate::session::RecordUse::Installed { .. })
    };
    (c.modules.iter().flat_map(|m| &m.decls))
        .filter(from_a_record)
        .count()
}

/// Groups that are submitted ahead fare as those whose verdicts the plug-in waits for: all of them ahead, or every second; on this thread alone, or with helpers.
#[test]
fn groups_that_are_submitted_ahead_fare_as_those_that_are_waited_for() {
    let base = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nunfoldable pub up : N → N\nup z = z\nup (s n) = s (up n)\n";
    let a = "from incr.Base use N, up\n\nunfoldable pub twice : N → N\ntwice q = up (up q)\n";
    let m = "from incr.Base use N, z, s, up\nfrom incr.A use twice\n\nhelped : (q : N) → Id N (twice q) q\nhelped q = refl\n\nv : N\nv = up z\n\ncites : (q : N) → Id N (twice q) q\ncites q = go\n  where\n    go : Id N (twice q) q\n    go = helped q\n\nf : N\nf = z z\n\nabbrev f-again : N\nf-again = z\n\nopens : Id N v z\nunfolding v up\nopens = refl\n\nlast : N\nlast = s v\n";
    super::with_large_stack(move |stack| {
        let root = std::env::temp_dir().join(format!("antt-ahead-{}", std::process::id()));
        let (src, cache) = (root.join("src"), root.join("cache"));
        std::fs::create_dir_all(&src).expect("a folder");
        let project = r#"{ "name": "incr" }"#;
        std::fs::write(root.join(crate::project::PROJECT_FILE), project).expect("written");
        let lib = "pub mod Base\npub mod A\npub mod M\n";
        let tree = |more: &str| -> BTreeMap<String, Served> {
            let texts = [
                ("Lib", lib),
                ("Base", base),
                ("A", a),
                ("M", &format!("{m}{more}")),
            ];
            let paths = texts.map(|(name, text)| {
                let path = src.join(format!("{name}.antt"));
                std::fs::write(&path, text).expect("written");
                (
                    format!("{ROOT}.{name}").replace(".Lib", ""),
                    path,
                    text.to_string(),
                )
            });
            let serve = |(name, path, text): (String, std::path::PathBuf, String)| {
                let module = served(&name, &path, text, name == ROOT, stack);
                (name, module)
            };
            paths.map(serve).into()
        };
        // (cold, and then with the modules below in the cache, from which items come by need)
        let told = |ahead: usize, helpers: usize, allow_holes: bool| {
            let _ = std::fs::remove_dir_all(&cache);
            ["", "-- edited\n"].map(|more| {
                let _ = std::fs::remove_dir_all(cache.join("records"));
                let (mut resolve, roots, mut opts) =
                    session_over(&tree(more), AtTickets::One, Some(&cache), false, stack);
                opts.allow_holes = allow_holes;
                AHEAD.set(ahead);
                crate::session::ahead::HELPERS.set(Some(helpers));
                let c = check_modules(&roots, &mut resolve, opts).expect("the session opens");
                crate::session::ahead::HELPERS.set(None);
                AHEAD.set(0);
                let each = |d: &crate::session::DeclReport| {
                    let steps = (d.steps.elaboration, d.steps.kernel);
                    format!(
                        "{} {steps:?} {:?} {:?}",
                        d.name, d.notes, d.depends_on_holes
                    )
                };
                let reports = Vec::from_iter(c.modules.iter().flat_map(|m| &m.decls).map(each));
                let pack = std::fs::read(cache.join("records/incr.M.decls.oantt")).ok();
                (said(&c), reports, files(&cache), pack)
            })
        };
        for allow_holes in [false, true] {
            let waited = told(0, 0, allow_holes);
            assert_eq!(ASKED_TOO_EARLY.take(), 0);
            for (ahead, helpers) in [(usize::MAX, 0), (usize::MAX, 3), (2, 1)] {
                let there = told(ahead, helpers, allow_holes);
                for (a, b) in waited.iter().zip(&there) {
                    assert_eq!(
                        (&a.0, &a.1),
                        (&b.0, &b.1),
                        "{ahead} {helpers} {allow_holes}"
                    );
                    assert!(a == b, "other files: {ahead} {helpers} {allow_holes}");
                }
                assert!(ASKED_TOO_EARLY.take() > 0 || ahead == 2);
            }
        }
        let _ = std::fs::remove_dir_all(&root);
    })
}

thread_local! {
    /// Functions are submitted ahead, but for one in so many; 0: none is.
    static AHEAD: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Of how many rows [`Filling::is_admitted`] would not tell before [`Filling::settle`].
    static ASKED_TOO_EARLY: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// [`Fills::first_handle`] in the checks that this thread runs from now on.
    static FIRST_HANDLE: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    /// In the checks that this thread runs from now on, the plug-in takes the table of an import only if the module's text cites it
    /// ([`Filling::import`]), and not of every stated import ([`Filling::imports`]). The module's file then has no hash of the table of an
    /// import for which the text has only a `use` line of which it uses nothing: of that import it is held to what antt read for the line.
    static ONLY_WHERE_CITED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// In the checks that this thread runs from now on, the plug-in states only the `pub use` lines of a module. So to open one opens few others. And it states marks.
    static ONLY_PUB_LINES: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// [`Plugin::stands_below`] of the plug-in
    static STANDS_BELOW: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// A file that the plug-in removes when it next fills a module.
    static REMOVES_AT_A_FILL: std::cell::Cell<Option<std::path::PathBuf>> = const { std::cell::Cell::new(None) };
    /// In the checks that this thread runs from now on, the plug-in goes on, at the end of this module's filling, to declare some things by hand as a host does, with nothing of
    /// them in the text (the end of this plug-in's `fill`).
    static BY_HAND_IN: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
    /// In the checks that this thread runs from now on, the plug-in makes, in each group that it submits, a node for this name of this stated import, at the place of the group's
    /// first node, and uses it nowhere: as a host's builder does that makes several nodes at once and keeps one.
    static MENTIONS_AND_DROPS: std::cell::Cell<Option<(&'static str, &'static str)>> = const { std::cell::Cell::new(None) };
}

/// A fault that a control plants, to see whether these tests would notice it. Each is aimed at one of the comparisons.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Plant {
    /// the record's lines are believed whatever the marks say
    EveryLineHolds,
    Nothing,
    /// In the warm run no read is found stale, of a checked file or of a record ([`crate::incr::NO_READ_IS_ASKED`]). What else a file is
    /// held to, such as its imports' tables, is still asked.
    NoReadIsAsked,
    /// The same, in the run that leaves files unopened, and in no other.
    NoReadIsAskedUnopened,
    /// The same, in the warm run, over the edits of a module for which another has a `use` line of which it uses nothing. Only a difference
    /// in what is said of that other module counts: of the edited one its file is held to what antt read for the line.
    NoReadIsAskedOfWhatIsNotCited,
    /// The same, where only the module counts that holds the edited one by plain names ([`BY_A_PLAIN_NAME`]). Its file has no read of the
    /// edited module but reads by name, so for that file the plant is the loss of those and of nothing else.
    NoReadIsAskedOfWhatAPlainNameHolds,
    /// The files from before the edit were written by a plug-in that asked for its tickets under other handles, and whose
    /// [`crate::plugin::PluginModule::identity`] does not say so: a file that is taken brings handles that a fill would not.
    OtherHandles,
    /// The same, of the files that the run which leaves files unopened finds, and of no other run's: what it says of a module that it
    /// leaves unopened, it reads off the head of the file.
    OtherHandlesUnopened,
    /// The warm run finds no checked file, only the packs: it fills every module anew, and writes the files that were there.
    NoFileIsThere,
    /// The warm run leaves the record packs as they were before the edit, and the run over the packs asks about no read: a record is
    /// installed whatever has become of what it read.
    OldPacks,
}

/// What a thread has to say of its share of the edits.
#[derive(Default)]
struct Tally {
    /// modules that stood in the graph unread
    unread: usize,
    unread_under_the_flag: usize,
    /// modules that were no roots and stood
    stood_below: usize,
    /// each difference: the kind of edit, which comparison shows it, and the rest
    wrong: Vec<(String, &'static str, String)>,
    kinds: std::collections::BTreeSet<String>,
    made: usize,
    /// modules that the warm runs took from their checked files, of all that they reported
    taken: usize,
    reported: usize,
    /// declarations that were installed from the packs that the warm runs left
    installed: usize,
    /// old files of broken modules that were taken again once the edit was undone
    taken_again: usize,
    /// files that the runs which want nothing of the session left unopened
    unopened: usize,
    /// kernel items of the files that those runs opened which they left out
    left_out: usize,
    /// how often an edit moved what is said of a module that has a `use` line for the edited one and uses nothing of it
    moved_by_a_line: usize,
    /// and of those, how often it was the module that holds the edited one by plain names ([`BY_A_PLAIN_NAME`])
    moved_by_a_name: usize,
}

/// Of each kind of edit the first, and each `one_in`th after it. (The list is sorted by kind, so a plain stride would pass whole kinds by.)
fn a_sample(one_in: usize) -> Vec<super::edits::Edit> {
    let mut met: BTreeMap<String, usize> = BTreeMap::new();
    let nth_of_its_kind = |edit: &super::edits::Edit| {
        let n = met.entry(edit.kind.clone()).or_default();
        *n += 1;
        *n - 1
    };
    let mut nth_of_its_kind = nth_of_its_kind;
    (super::edits::edits().into_iter())
        .filter(|edit| nth_of_its_kind(edit) % one_in == 0)
        .collect()
}

/// Which edits are gone through.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Which {
    /// [`a_sample`]
    OneIn(usize),
    /// the same, under [`ONLY_PUB_LINES`]
    OneInWithPubLinesAlone(usize),
    /// every edit of a module for which another has a `use` line of which it uses nothing ([`have_an_idle_line_for`]). A sample has few
    /// of them, or none.
    OfWhatALineAloneHolds,
}

/// The modules of `modules` that have a `use` line for the module `import`, and use nothing of what their lines for it bring.
fn have_an_idle_line_for(modules: &BTreeMap<String, Served>, import: &str) -> Vec<String> {
    (modules.iter())
        .filter(|(_, m)| {
            let stated = m.built.iter().flat_map(|(imports, _)| imports);
            (stated.map(|line| &line.module)).any(|w| w == import && !m.cited.contains(w))
        })
        .map(|(name, _)| name.clone())
        .collect()
}

/// With no record pack a group's rows come from the entry's walk, unless the group was rewritten ([`crate::incr::key::is_as_hashed`]), as those of `incr.UsesSets` are.
#[test]
fn a_filled_modules_file_is_the_same_with_packs_and_without() {
    super::with_large_stack(|stack| {
        let scratch =
            std::env::temp_dir().join(format!("antt-filled-packs-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&scratch);
        let modules = the_fixture(stack);
        assert!(modules["incr.UsesSets"].built.is_some(), "PREMISE");
        let [with, without] = [true, false].map(|packs| {
            let dir = scratch.join(format!("{packs}"));
            let (mut resolve, roots, mut opts) =
                session_over(&modules, AtTickets::Each, Some(&dir), true, stack);
            opts.keeps_records = if packs { |_, _| true } else { |_, _| false };
            let checked = check_modules(&roots, &mut resolve, opts).expect("the session opens");
            assert!(checked.accepted(), "{:#?}", said(&checked));
            let groups = checked.modules.iter().flat_map(|m| &m.group_records);
            assert!(groups.clone().all(|g| g.key.is_some() == packs));
            let reads = Vec::from_iter(groups.map(|g| (g.name.clone(), g.reads.clone())));
            (said(&checked), files(&dir), reads)
        });
        assert!(with.1.len() > 50 && with == without);
        let _ = std::fs::remove_dir_all(&scratch);
    });
}

/// The fixture's modules as the plug-in serves them, by name.
fn the_fixture(stack: antt_terms::StackBudget) -> BTreeMap<String, Served> {
    let mut paths = Vec::new();
    super::edits::texts_under(&super::edits::fixture().join("src"), &mut paths);
    let modules: BTreeMap<String, Served> = (paths.iter())
        .map(|path| (name_of(path), path))
        .filter(|(name, _)| !BY_PATH_ALONE.contains(&&**name))
        .map(|(name, path)| {
            let text = std::fs::read_to_string(path).expect("read");
            // (the library's root has `mod` lines and nothing else)
            let module = served(&name, path, text, name == ROOT, stack);
            (name, module)
        })
        .collect();
    let filled = modules.values().filter(|m| m.built.is_some()).count();
    assert!(filled > 50, "{filled} modules are filled");
    modules
}

/// Of the edits `which`, the one number `first` and each `step`th after it. `cited`: [`ONLY_WHERE_CITED`]. With a fault planted it ends at
/// the first edit at which a difference shows.
fn a_share_of_the_edits(
    (how, cited): (AtTickets, bool),
    which: Which,
    (first, step): (usize, usize),
    plant: Plant,
) -> Tally {
    super::with_large_stack(move |stack| {
        ONLY_WHERE_CITED.set(cited);
        ONLY_PUB_LINES.set(matches!(which, Which::OneInWithPubLinesAlone(_)));
        let own = format!(
            "antt-filled-{}-{how:?}-{cited}-{which:?}-{first}-{plant:?}",
            std::process::id()
        );
        let scratch = std::env::temp_dir().join(own);
        let _ = std::fs::remove_dir_all(&scratch);
        let before = the_fixture(stack);
        // (no run meets a fault of antt's own: two runs that are compared can meet the same one, and agree)
        let sound = |c: LibraryChecked| {
            if plant == Plant::Nothing {
                super::internal::none(super::internal::in_library(&c));
            }
            c
        };
        // with no edit all is accepted, and a second run takes every file
        let kept = scratch.join("before");
        FIRST_HANDLE.set(if plant == Plant::OtherHandles {
            1000
        } else {
            0
        });
        let base = sound(check(&before, how, Some(&kept), true, stack));
        assert!(base.accepted(), "{:#?}", said(&base));
        let again = sound(check(&before, how, Some(&kept), true, stack));
        assert_eq!(taken(&again), again.modules.len(), "with no edit");
        assert_eq!(
            (said(&again), kernel_items(&again)),
            (said(&base), kernel_items(&base))
        );
        let judged = scratch.join("before-judged");
        super::edits::copy_dir(&kept, &judged);
        sound(check(&before, how, Some(&judged), false, stack));
        let above = scratch.join("before-above");
        sound(check_a_third(&before, how, (&above, &kept), true, stack));
        let kept_otherwise = scratch.join("before-otherwise");
        if plant == Plant::OtherHandlesUnopened {
            FIRST_HANDLE.set(1000);
            check(&before, how, Some(&kept_otherwise), true, stack);
        }
        FIRST_HANDLE.set(0);
        let as_before = files(&kept);
        // The files themselves show of which imports a table was taken, or was led into from another: an import's line has a hash of the
        // table only then ([`crate::artifact::SeenLine::tables`]). A module that has only an idle line for an import has taken none of it,
        // where tables are taken only of what is cited, and has taken one otherwise.
        for (name, m) in &before {
            let stated = m.built.iter().flat_map(|(imports, _)| imports);
            for import in stated.filter(|line| !m.cited.contains(&line.module)) {
                let file = &as_before[Path::new(&format!("{name}.oantt"))];
                let header = crate::artifact::Header::parse(file).expect("a checked file");
                let whole = &import.module;
                let line = header.imports.iter().find(|l| l.module == *whole);
                let taken = line.is_some_and(|l| l.tables.iter().any(Option::is_some));
                assert_eq!(taken, !cited, "{name}: the table of {whole}: {line:?}");
            }
        }
        // And of the module that it holds by plain names, the file of [`BY_A_PLAIN_NAME`]'s first has reads by name, and no other.
        if cited {
            let (holder, held, _) = BY_A_PLAIN_NAME;
            let file = &as_before[Path::new(&format!("{holder}.oantt"))];
            let header = crate::artifact::Header::parse(file).expect("a checked file");
            let reads = header
                .parsed_reads(file)
                .expect("well formed")
                .expect("all there");
            let kinds: Vec<_> = (reads.iter())
                .filter(|r| r.owner.as_deref() == Some(held))
                .map(|r| r.read.kind)
                .collect();
            let named = crate::records::ReadKind::Named;
            assert!(
                !kinds.is_empty() && kinds.iter().all(|k| *k == named),
                "{holder}: {kinds:?}"
            );
        }
        let edits = match which {
            Which::OneIn(one_in) | Which::OneInWithPubLinesAlone(one_in) => a_sample(one_in),
            Which::OfWhatALineAloneHolds => (super::edits::edits().into_iter())
                .filter(|edit| {
                    let edited = name_of(&super::edits::fixture().join(&edit.file));
                    !have_an_idle_line_for(&before, &edited).is_empty()
                })
                .collect(),
        };
        let mut t = Tally::default();
        for edit in edits.into_iter().skip(first).step_by(step) {
            if plant != Plant::Nothing && !t.wrong.is_empty() {
                break;
            }
            let path = super::edits::fixture().join(&edit.file);
            let name = name_of(&path);
            let Some(of) = before.get(&name) else {
                continue;
            };
            let by_name = plant == Plant::NoReadIsAskedOfWhatAPlainNameHolds;
            let aimed = plant == Plant::NoReadIsAskedOfWhatIsNotCited || by_name;
            let mut text = of.text.clone();
            text.replace_range(edit.range.clone(), &edit.text);
            let mut after = before.clone();
            after.insert(
                name.clone(),
                served(&name, &path, text, name == ROOT, stack),
            );
            t.made += 1;
            t.kinds.insert(edit.kind.clone());
            let (cold_in, warm_in) = (scratch.join("cold"), scratch.join("warm"));
            for dir in [&cold_in, &warm_in] {
                let _ = std::fs::remove_dir_all(dir);
            }
            super::edits::copy_dir(&kept, &warm_in);
            if plant == Plant::NoFileIsThere {
                for at in files(&warm_in).keys() {
                    std::fs::remove_file(warm_in.join(at)).expect("removed");
