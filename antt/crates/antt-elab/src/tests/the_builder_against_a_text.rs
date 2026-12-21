// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The surface builder held against a text: what comes back when a front end hands the builder
//! (`antt_elab::build`) and the session entry (`antt_elab::session::entry`) something that antt's own
//! scope checker would never make of a text. It uses what is public, and the tests' rig for records.
//!
//! One test a claim, named for it. Each case prints one line,
//! `VERDICT <test> | <case> | <what came back> | <the first words of the first message>`,
//! and is held to the KIND of what came back, never to a message or a line number:
//!
//! - `misuse:<kind>`: a former or a closer of the builder refused (`build::Misuse`);
//! - `name-refused`: the name table refused the name (`names::NameRefused`);
//! - `malformed`: `Entry::submit` refused the group before anything of it was admitted
//!   (`Submitted::refused` is `Some`);
//! - `admitted`, `rejected:<error kinds>`, `skipped:<error kinds>`, `has-holes`, `unsolved`: the status of
//!   each declaration that the group reports, in order;
//! - `panic`: the call unwound.
//!
//! Where what comes back is a refusal whose words are untrue or odd, the case is printed and held
//! only to be no admission and no panic, so that nothing wrong is pinned.

#![allow(clippy::too_many_lines, clippy::type_complexity)]

use super::internal;
use antt_elab::ast::{BinderKind, Derived, GlobalId};
use antt_elab::build::{
    ArgPat, Argument, Bind, Blank, Builder, Cof, Dim, Face, Group, LamBind, Level, Lhs, Misuse,
    MisuseKind, Node, OpHead, Opened, Pat, PatHead, TuplePattern, Var, mutual,
};
use antt_elab::names::{Brand, NameRef, NameTable, branded};
use antt_elab::scope::{FileId, GlobalEntry, GlobalKind, Import, ScopeError, ScopeErrorKind};
use antt_elab::session::entry::testing::RecordingSession;
use antt_elab::session::entry::{
    Built, Declared, DeclaredKind, Entry, Finished, GuestScope, ImportLine, Records, Session,
    Submitted,
};
use antt_elab::session::{CheckOptions, MemoryModules};
use antt_elab::span::Span;
use antt_text::digest::Hashed as _;

/// The name that `text` spells in antt's own notation, or else the atom of those characters.
fn nm(text: &str) -> antt_elab::names::Name {
    use antt_elab::names::Name;
    (Name::read(text).or_else(|_| Name::atom(text))).unwrap_or_else(|e| panic!("{e}"))
}

// ------------------------------------------------------------------------------ the harness

/// What came back.
enum Came<'t> {
    Misuse(Misuse),
    Panic(String),
    Back(Submitted<'t>),
}

/// The kernel's name for the item `name` of a text that `session::check_file_with` checks.
fn own_item(name: &str) -> String {
    format!("{}.{name}", antt_elab::session::TEXT_MODULE)
}

fn verdict(c: &Came<'_>) -> String {
    match c {
        Came::Misuse(m) => format!(
            "misuse:{}",
            match m.kind {
                MisuseKind::OtherGroup => "OtherGroup",
                MisuseKind::OtherEntry => "OtherEntry",
                MisuseKind::TooDeep { .. } => "TooDeep",
                MisuseKind::WrongShape(_) => "WrongShape",
                _ => "another",
            }
        ),
        Came::Panic(_) => "panic".into(),
        Came::Back(s) if s.refused.is_some() => "malformed".into(),
        Came::Back(s) => (s.reports.iter())
            .map(|r| {
                let mut kinds: Vec<String> = r.errors.iter().map(|e| e.kind.name()).collect();
                kinds.dedup();
                match kinds.is_empty() {
                    true => r.status.name().to_string(),
                    false => format!("{}:{}", r.status.name(), kinds.join("+")),
                }
            })
            .collect::<Vec<_>>()
            .join(" "),
    }
}

/// Whether nothing of the group was admitted and the call came back.
fn turned_away(c: &Came<'_>) -> String {
    let v = verdict(c);
    (v != "panic" && !v.split(' ').any(|d| d == "admitted")).to_string()
}

fn words(c: &Came<'_>) -> String {
    let all = match c {
        Came::Misuse(m) => m.to_string(),
        Came::Panic(p) => p.clone(),
        Came::Back(s) => match &s.refused {
            Some(e) => e.message.finding(),
            None => (s.reports.iter().flat_map(|r| r.errors.iter()))
                .map(|e| e.message.finding())
                .next()
                .unwrap_or_default(),
        },
    };
    all.chars().take(330).collect::<String>().replace('\n', " ")
}

/// The cases of one test: each is printed, and those that came back otherwise than expected are
/// kept, so that one run shows them all.
struct Held {
    test: &'static str,
    wrong: Vec<String>,
}

impl Held {
    fn case(&mut self, what: &str, came: &Came<'_>, expected: &str) {
        self.said(what, &verdict(came), &words(came), expected);
    }

    fn said(&mut self, what: &str, got: &str, words: &str, expected: &str) {
        println!("VERDICT {} | {what} | {got} | {words}", self.test);
        if got != expected {
            self.wrong
                .push(format!("{what}: expected {expected}, got {got} ({words})"));
        }
    }
}

/// Run `body` on a thread with the kernel's large stack, under the default limits and that stack's
/// budget, as a front end does, and a [`Brand`] for one name table.
fn held(
    test: &'static str,
    body: impl for<'t> FnOnce(&mut Held, CheckOptions, Brand<'t>) + Send + 'static,
) {
    held_with_four(test, |h, opts, (brand, ..)| body(h, opts, brand));
}

/// [`held`] for a test of several name tables: with four [`Brand`]s.
fn held_with_four(
    test: &'static str,
    body: impl for<'a, 'b, 'c, 'd> FnOnce(
        &mut Held,
        CheckOptions,
        (Brand<'a>, Brand<'b>, Brand<'c>, Brand<'d>),
    ) + Send
    + 'static,
) {
    let wrong = antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions::on(stack);
        let mut h = Held {
            test,
            wrong: Vec::new(),
        };
        branded(|a| branded(|b| branded(|c| branded(|d| body(&mut h, opts, (a, b, c, d))))));
        h.wrong
    });
    assert!(wrong.is_empty(), "{test}:\n{}", wrong.join("\n"));
}

/// The place of the `nth` (from 0) word `word` of `src`, a text of words between white space.
fn place(src: &str, word: &str, nth: usize) -> Span {
    (src.split_whitespace())
        .filter(|w| *w == word)
        .nth(nth)
        .map(|w| {
            let start = w.as_ptr() as usize - src.as_ptr() as usize;
            Span::new(start, start + w.len())
        })
        .unwrap_or_else(|| panic!("the text has no {nth}th word {word}"))
}

/// A front end: its text, its names, the entry and the module's one builder.
struct World<'s, 't> {
    src: &'s str,
    names: NameTable<'s, 't>,
    entry: Entry<'t>,
    b: Builder<'t>,
}

/// The ids of `World::base`.
#[derive(Clone, Copy)]
struct Base {
    bool_: GlobalId,
    tru: GlobalId,
    fls: GlobalId,
    nat: GlobalId,
    zero: GlobalId,
    suc: GlobalId,
}

/// The words `World::base` declares: every test's text begins with them.
const BASE: &str = "Bool true false Nat zero suc ";

impl<'s, 't> World<'s, 't> {
    fn open(src: &'s str, opts: CheckOptions, brand: Brand<'t>) -> World<'s, 't> {
        World::open_with(src, opts, &[], &[], brand)
    }

    fn open_with(
        src: &'s str,
        opts: CheckOptions,
        imports: &[&str],
        modules: &[(&str, &str)],
        brand: Brand<'t>,
    ) -> World<'s, 't> {
        let mut lib = MemoryModules(
            (modules.iter())
                .map(|(m, t)| (m.to_string(), t.to_string()))
                .collect(),
        );
        let lines: Vec<ImportLine> = (imports.iter())
            .map(|m| ImportLine {
                module: m.to_string(),
                at: Span::new(0, 0),
            })
            .collect();
        let entry = Entry::open("M", &lines, &mut lib, opts).expect("the entry opens");
        World::over(src, entry, brand)
    }

    fn over(src: &'s str, entry: Entry<'t>, brand: Brand<'t>) -> World<'s, 't> {
        let b = entry.builder();
        World {
            src,
            names: NameTable::new(src, brand),
            entry,
            b,
        }
    }

    fn at(&self, word: &str, nth: usize) -> Span {
        place(self.src, word, nth)
    }

    fn name(&mut self, word: &str, nth: usize) -> NameRef<'t> {
        let at = self.at(word, nth);
        self.names
            .name(&nm(word), at)
            .unwrap_or_else(|e| panic!("{e}"))
    }

    fn var(&mut self, word: &str, nth: usize) -> Var<'t> {
        let at = self.at(word, nth);
        Var::named(&mut self.names, &nm(word), at).unwrap_or_else(|e| panic!("{e}"))
    }

    fn submit(&mut self, built: &Built<'t>) -> Came<'t> {
        let (entry, names) = (&mut self.entry, &self.names);
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| entry.submit(names, built)))
        {
            Ok(s) => Came::Back(s),
            Err(p) => Came::Panic(
                (p.downcast_ref::<String>().cloned())
                    .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
                    .unwrap_or_else(|| "(a panic that is no text)".into()),
            ),
        }
    }

    fn close(&mut self, built: Result<Built<'t>, Misuse>) -> Came<'t> {
        match built {
            Err(m) => Came::Misuse(m),
            Ok(b) => self.submit(&b),
        }
    }

    /// `name : ty ; name = body`, every node at the place of the name.
    fn define(
        &mut self,
        name: (&str, usize),
        make: impl FnOnce(&mut World<'s, 't>, &mut Group<'t>, Span) -> (Node, Node),
    ) -> Came<'t> {
        let mut g = self.b.group(&[], &[]);
        let at = self.at(name.0, name.1);
        let n = self.name(name.0, name.1);
        let (ty, body) = make(self, &mut g, at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        self.close(g.function(n, ty))
    }

    /// The id minted for the first name of a group that came back.
    fn first_id(came: &Came<'t>) -> GlobalId {
        match came {
            Came::Back(s) => s.minted.first().expect("a name was minted").1,
            _ => panic!("nothing came back: {}", words(came)),
        }
    }

    fn admitted(came: Came<'t>) -> Vec<GlobalId> {
        assert_eq!(verdict(&came), "admitted", "{}", words(&came));
        match came {
            Came::Back(s) => s.minted.iter().map(|(_, g)| *g).collect(),
            _ => unreachable!(),
        }
    }

    /// `data Bool : Type 0 where true false : Bool` and `data Nat : Type 0 where zero : Nat; suc : Nat → Nat`.
    fn base(&mut self) -> Base {
        let mut g = self.b.group(&[], &[]);
        let (at, d) = (self.at("Bool", 0), self.name("Bool", 0));
        let (t, f) = (self.name("true", 0), self.name("false", 0));
        let ty = g.sibling(d, at);
        g.constructor_decl(&[t, f], ty);
        let ty = g.universe(Level::num(0), at);
        let built = g.data(d, Vec::new(), ty);
        let b = World::admitted(self.close(built));
        let mut g = self.b.group(&[], &[]);
        let (at, d) = (self.at("Nat", 0), self.name("Nat", 0));
        let (z, s) = (self.name("zero", 0), self.name("suc", 0));
        let ty = g.sibling(d, at);
        g.constructor_decl(&[z], ty);
        let (dom, cod) = (g.sibling(d, at), g.sibling(d, at));
        let ty = arrow(&mut g, dom, cod, at);
        g.constructor_decl(&[s], ty);
        let ty = g.universe(Level::num(0), at);
        let built = g.data(d, Vec::new(), ty);
        let n = World::admitted(self.close(built));
        Base {
            bool_: b[0],
            tru: b[1],
            fls: b[2],
            nat: n[0],
            zero: n[1],
            suc: n[2],
        }
    }

    /// How many rows the session's table has, found as any caller can: `Entry::global` answers for
    /// every number.
    fn rows(&self) -> u32 {
        (0u32..)
            .find(|k| self.entry.global(GlobalId(*k)).is_none())
            .expect("the table ends")
    }

    /// A row by its name and whatever else, by going through the numbers: an id WRITTEN BY HAND,
    /// taken from no export set.
    fn row(&self, name: &str, pick: impl Fn(&GlobalEntry) -> bool) -> GlobalId {
        (0..self.rows())
            .map(GlobalId)
            .find(|g| {
                let e = self.entry.global(*g).expect("a row");
                e.name == name && pick(e)
            })
            .unwrap_or_else(|| panic!("no row {name}"))
    }

    fn finish(self) -> Finished {
        self.entry.finish(&self.names)
    }
}

fn arrow(g: &mut Group<'_>, dom: Node, cod: Node, at: Span) -> Node {
    g.pi(
        vec![Bind::Domain {
            kind: BinderKind::Explicit,
            ty: dom,
            marker: at,
        }],
        cod,
        at,
    )
}

fn named<'t>(name: Var<'t>, ty: Node) -> Bind<'t> {
    Bind::Named {
        name,
        kind: BinderKind::Explicit,
        ty,
    }
}

/// A kernel definition as the plain printer writes it: `type = body`.
fn kernel_def(fin: &Finished, name: &str) -> String {
    let print = antt_text::print::Printer::of(&fin.globals, antt_terms::StackBudget::UNLIMITED);
    (fin.globals.defs().iter().flatten())
        .find(|d| &*d.name == name)
        .map(|d| {
            ([d.ty].into_iter().chain(d.body.term()))
                .map(|t| print.term(&[], t))
                .collect::<Vec<_>>()
                .join(" = ")
        })
        .unwrap_or_else(|| format!("(the kernel holds no {name})"))
}

/// The file ids that the built-in texts' rows carry (AXIOM_FILE in `session.rs`, DERIVE_LIB_FILE in `session/texts.rs`; they are
/// private constants there, and a row's site is public).
const AXIOM_FILE: FileId = FileId(u32::MAX - 3);
const DERIVE_FILE: FileId = FileId(u32::MAX - 2);

// ------------------------------------------------------------------------------ Group::global

const LIB: &str = "abbrev secret : Type 1\nsecret = Type 0\n\nabbrev pub shown : Type 1\nshown = secret\n\nabbrev pub outer : Type 1 → Type 1\nouter A = inner\n  where\n    inner : Type 1\n    inner = A\n";

#[test]
fn global_takes_a_private_row_and_types_it_as_what_it_is() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} a b c d");
        let mut w = World::open_with(&src, opts, &["Lib"], &[("Lib", LIB)], brand);
        let exported = w.entry.import("Lib").unwrap().clone().unwrap();
        h.said(
            "the import's export set lists the private name",
            &(!exported.named("secret").is_empty()).to_string(),
            "",
            "false",
        );
        let secret = w.row("secret", |e| e.kind == GlobalKind::Def);
        let came = w.define(("a", 0), |_, g, at| {
            (g.universe(Level::num(1), at), g.global(secret, at))
        });
        h.case(
            "an imported module's private definition, at its type",
            &came,
            "admitted",
        );
        let came = w.define(("b", 0), |_, g, at| {
            (g.universe(Level::num(0), at), g.global(secret, at))
        });
        h.case("the same, at another type", &came, "rejected:TypeMismatch");
        // Prim.Axiom's private Empty {ℓ} : Type ℓ, with no import line for Prim.Axiom
        let empty = w.row("Empty", |e| e.site.file == AXIOM_FILE);
        let came = w.define(("c", 0), |_, g, at| {
            (g.universe(Level::num(0), at), g.global(empty, at))
        });
        h.case(
            "Prim.Axiom's private Empty, its level inferred",
            &came,
            "admitted",
        );
        let fin = w.finish();
        h.said(
            "what the kernel holds for it",
            &kernel_def(&fin, "M.a"),
            "",
            "Type 1 = Lib.secret",
        );
        println!(
            "VERDICT global_private | M.c in the kernel | {} |",
            kernel_def(&fin, "M.c")
        );
    }
    held("global_private", test);
}

#[test]
fn no_row_is_a_lifted_one_so_global_cannot_name_a_where_function() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} outer x helper");
        let mut w = World::open_with(&src, opts, &["Lib"], &[("Lib", LIB)], brand);
        let base = w.base();
        // outer : Bool → Bool ; outer x = helper where helper : Bool ; helper = x
        let before = w.rows();
        let at = w.at("outer", 0);
        let (own, helper, x) = (w.name("outer", 0), w.name("helper", 0), w.var("x", 0));
        let mut wg = w.b.group(&[], &[]);
        let (ty, body) = (wg.global(base.bool_, at), wg.local(x, at));
        wg.clause(Lhs::Alias, body, Vec::new(), at);
        let wf = wg.where_function(helper, ty).unwrap();
        let mut g = w.b.group(&[], &[]);
        let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
        let ty = arrow(&mut g, d, c, at);
        let body = g.where_ref(helper, at);
        g.clause(
            Lhs::Patterns {
                pats: vec![ArgPat::explicit(Pat::var(x))],
                head_parts: vec![at],
            },
            body,
            vec![wf],
            at,
        );
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case(
            "(a function with a where-function, through the builder)",
            &came,
            "admitted",
        );
        h.said(
            "the rows that it added",
            &(w.rows() - before).to_string(),
            "",
            "1",
        );
        let all: Vec<&GlobalEntry> = (0..w.rows())
            .map(|k| w.entry.global(GlobalId(k)).unwrap())
            .collect();
        h.said(
            "rows of the kind Lifted, after the prelude, Prim.Derive, Prim.Axiom (by_cases), an import (inner) and helper",
            &(all.iter().filter(|e| e.kind == GlobalKind::Lifted).count()).to_string(),
            "",
            "0",
        );
        h.said(
            "rows whose name holds by_cases, inner or helper",
            &(all.iter())
                .filter(|e| {
                    ["by_cases", "inner", "helper"]
                        .iter()
                        .any(|n| e.name.contains(n))
                })
                .count()
                .to_string(),
            "",
            "0",
        );
        let fin = w.finish();
        let lifted: Vec<String> = (fin.globals.defs().iter().flatten())
            .map(|d| d.name.to_string())
            .filter(|n| {
                ["by_cases", "inner", "helper"]
                    .iter()
                    .any(|w| n.contains(w))
            })
            .collect();
        println!("VERDICT global_lifted | the kernel's definitions of those names | {lifted:?} |");
    }
    held("global_lifted", test);
}

/// What is reported of `use : Type 1 ; use = Lem {0}` by three roads: a text that imports Prim.Axiom, a
/// builder's caller that gives the import line and takes the id from the export set, and one that
/// gives no line and writes the id by hand.
#[test]
fn prim_axiom_named_without_an_import_is_reported_as_with_one() {
    held("axiom_unimported", |h, opts, brand| {
        /// what could tell the roads apart
        fn told(
            decls: &[antt_elab::session::DeclReport],
            globals: &antt_terms::Globals,
            kernel_name: &str,
            modules: Vec<String>,
        ) -> String {
            let d = decls
                .iter()
                .find(|d| d.name == "use")
                .expect("use is reported");
            let k = (globals.defs().iter().flatten())
                .find(|k| &*k.name == kernel_name)
                .expect("the kernel holds it");
            let t = antt_elab::session::trust_but_for_idle_axioms(globals);
            format!(
                "status={} notes={} aux={} unadmitted={:?} holes={:?} assumed={} reused={} steps={}/{} iface={} body={} admission={:?} trust=({:?},{:?},{:?}) modules={modules:?}",
                d.status.name(),
                d.notes.len(),
                d.auxiliary.len(),
                d.depends_on_unadmitted,
                d.depends_on_holes,
                d.assumed,
                d.reused,
                d.steps.elaboration,
                d.steps.kernel,
                (globals
                    .lookup(kernel_name)
                    .and_then(|k| globals.iface_hash(k)))
                .expect("the kernel holds it")
                .to_hex(),
                (globals
                    .lookup(kernel_name)
                    .and_then(|k| globals.body_hash(k)))
                .expect("the kernel holds it")
                .to_hex(),
                k.admission,
                t.assumed,
                t.on_trust,
                t.native_extensions,
            )
        }
        let text = "from Prim.Axiom use Lem\n\nabbrev «use» : Type 1\n«use» = Lem {0}\n";
        let checked = antt_elab::session::check_file_with(text, opts.clone());
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let by_text = told(
            &checked.decls,
            &checked.globals,
            &checked.kernel_name("use"),
            checked.modules.iter().map(|m| m.name.clone()).collect(),
        );
        let build =
            |imported: bool, opts: CheckOptions, brand: Brand<'_>| -> (String, Vec<String>) {
                let src = "use";
                let lines: &[&str] = if imported { &["Prim.Axiom"] } else { &[] };
                let mut w = World::open_with(src, opts, lines, &[], brand);
                let lem = match imported {
                    true => {
                        w.entry
                            .import("Prim.Axiom")
                            .unwrap()
                            .clone()
                            .unwrap()
                            .named("Lem")[0]
                            .global
                    }
                    false => w.row("Lem", |e| e.site.file == AXIOM_FILE),
                };
                let came = w.define(("use", 0), |_, g, at| {
                    let f = g.global(lem, at);
                    (
                        g.universe(Level::num(1), at),
                        g.app(f, Argument::Levels(vec![Level::num(0)]), at),
                    )
                });
                assert_eq!(verdict(&came), "admitted", "{}", words(&came));
                let fin = w.finish();
                let exports = fin
                    .exports
                    .names
                    .iter()
                    .map(|i| i.spelling.clone())
                    .collect();
                (
                    told(
                        &fin.report.decls,
                        &fin.globals,
                        "M.use",
                        fin.imported.iter().map(|m| m.name.clone()).collect(),
                    ),
                    exports,
                )
            };
        let (with_line, exports_with) = branded(|brand| build(true, opts.clone(), brand));
        let (by_hand, exports_by_hand) = build(false, opts, brand);
        println!("VERDICT axiom_unimported | the text | {by_text} |");
        println!("VERDICT axiom_unimported | the builder, with the line | {with_line} |");
        println!("VERDICT axiom_unimported | the builder, by hand | {by_hand} |");
        h.said(
            "by hand as with the line",
            &(by_hand == with_line).to_string(),
            "",
            "true",
        );
        h.said(
            "by hand as the text",
            &(by_hand == by_text).to_string(),
            "",
            "true",
        );
        h.said(
            "the export sets alike",
            &(exports_with == exports_by_hand).to_string(),
            "",
            "true",
        );
    });
}

#[test]
fn global_takes_a_row_of_prim_derive_and_types_it_as_what_it_is() {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
        let src = format!("{BASE} a b c d");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        h.said(
            "the prelude's export set lists a row of the derivation library",
            &(w.entry.prelude().names.iter())
                .any(|i| w.entry.global(i.global).unwrap().site.file == DERIVE_FILE)
                .to_string(),
            "",
            "false",
        );
        let path = w.row("Path", |e| e.site.file != DERIVE_FILE);
        let subst = w.row("subst", |e| e.site.file == DERIVE_FILE);
        // a : Type 0 ; a = Path Bool true true
        let came = w.define(("a", 0), |_, g, at| {
            let mut t = g.global(path, at);
            let b = g.global(base.bool_, at);
            t = g.app(t, Argument::Explicit(b), at);
            for _ in 0..2 {
                let c = g.constructor_ref(vec![base.tru], at);
                t = g.app(t, Argument::Explicit(c), at);
            }
            (g.universe(Level::num(0), at), t)
        });
        h.case("Path Bool true true : Type 0", &came, "admitted");
        let came = w.define(("b", 0), |_, g, at| {
            (g.global(base.bool_, at), g.global(subst, at))
        });
        h.case(
            "Derive.subst (its body holds a coe) where a Bool is expected",
            &came,
            "rejected:TypeMismatch",
        );
        // c : Path Bool true true → Path Bool true true ; c = λ d. Derive.sym d
        let sym = w.row("sym", |e| e.site.file == DERIVE_FILE);
        let came = w.define(("c", 0), |w, g, at| {
            let loop_at_true = |g: &mut Group<'t>| {
                let mut t = g.global(path, at);
                let b = g.global(base.bool_, at);
                t = g.app(t, Argument::Explicit(b), at);
                for _ in 0..2 {
                    let c = g.constructor_ref(vec![base.tru], at);
                    t = g.app(t, Argument::Explicit(c), at);
                }
                t
            };
            let (dom, cod) = (loop_at_true(g), loop_at_true(g));
            let x = w.var("d", 0);
            let (f, a) = (g.global(sym, at), g.local(x, at));
            let body = g.app(f, Argument::Explicit(a), at);
            (
                arrow(g, dom, cod, at),
                g.lam(vec![LamBind::Name(x)], body, at),
            )
        });
        h.case(
            "λ d. Derive.sym d, whose unfolding holds an hcom",
            &came,
            "admitted",
        );
        let fin = w.finish();
        println!(
            "VERDICT global_derive | M.a in the kernel | {} |",
            kernel_def(&fin, "M.a")
        );
        println!(
            "VERDICT global_derive | M.c in the kernel | {} |",
            kernel_def(&fin, "M.c")
        );
    }
    held("global_derive", test);
}

#[test]
fn global_refuses_a_constructors_row() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} a b");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let came = w.define(("a", 0), |_, g, at| {
            (g.global(base.bool_, at), g.global(base.tru, at))
        });
        h.case("a constructor named as a definition is", &came, "malformed");
        let yes = w.entry.prelude().named("yes")[0].global;
        let came = w.define(("b", 0), |_, g, at| {
            let op = g.op_app(OpHead::Global(yes), vec![at], Vec::new(), at);
            (g.global(base.bool_, at), op)
        });
        h.case("the prelude's, as an operator's head", &came, "malformed");
    }
    held("global_constructor", test);
}

#[test]
fn global_of_an_unadmitted_row_is_a_dependency_on_it() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} bad worse gone a b c d R f");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        // rejected by the elaborator: bad : Bool ; bad = zero
        let came = w.define(("bad", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.constructor_ref(vec![base.zero], at),
            )
        });
        h.case(
            "(the group that the elaborator rejects)",
            &came,
            "rejected:ConstructorOfWrongType",
        );
        let bad = World::first_id(&came);
        let came = w.define(("a", 0), |_, g, at| {
            (g.global(base.bool_, at), g.global(bad, at))
        });
        h.case(
            "a row of a group that the elaborator rejected",
            &came,
            "skipped:DependsOnUnadmitted",
        );
        // refused by the session's checks
        let past = GlobalId(w.rows() + 100);
        let came = w.define(("worse", 0), |_, g, at| {
            (g.global(base.bool_, at), g.global(past, at))
        });
        h.case("(the group that the session refuses)", &came, "malformed");
        let worse = World::first_id(&came);
        let came = w.define(("b", 0), |_, g, at| {
            (g.global(base.bool_, at), g.global(worse, at))
        });
        h.case(
            "a row of a group that the session refused",
            &came,
            "skipped:DependsOnUnadmitted",
        );
        // refused by the front end itself
        let gone = w.name("gone", 0);
        let err = ScopeError {
            span: w.at("gone", 0),
            message: "the front end's own refusal".into(),
            kind: ScopeErrorKind::Scope,
        };
        let declared = [Declared {
            name: gone,
            kind: DeclaredKind::Def,
            private: false,
            fixity: None,
        }];
        let s = w.entry.submit_refused(&w.names, &declared, err);
        let gone = s.minted[0].1;
        let came = w.define(("c", 0), |_, g, at| {
            (g.global(base.bool_, at), g.global(gone, at))
        });
        h.case(
            "a row of a group that the front end refused",
            &came,
            "skipped:DependsOnUnadmitted",
        );
        // in a type, and as the record of an open
        let came = w.define(("d", 0), |_, g, at| {
            (g.global(bad, at), g.constructor_ref(vec![base.tru], at))
        });
        h.case(
            "an unadmitted row as the type",
            &came,
            "skipped:DependsOnUnadmitted",
        );
    }
    held("global_unadmitted", test);
}

#[test]
fn global_refuses_a_number_past_the_tables_end() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} a b c d e");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        for (k, (what, word)) in [
            ("the first number past the end", "a"),
            ("the one after", "b"),
        ]
        .into_iter()
        .enumerate()
        {
            // (counted afresh: a refused group's name takes a row)
            let id = GlobalId(w.rows() + k as u32);
            let came = w.define((word, 0), |_, g, at| {
                (g.global(base.bool_, at), g.global(id, at))
            });
            h.case(what, &came, "malformed");
        }
        let came = w.define(("c", 0), |_, g, at| {
            (g.global(base.bool_, at), g.global(GlobalId(u32::MAX), at))
        });
        h.case("u32::MAX", &came, "malformed");
        // the id that the group's own name is about to get
        let own = GlobalId(w.rows());
        let came = w.define(("d", 0), |_, g, at| {
            (g.global(base.bool_, at), g.global(own, at))
        });
        h.case(
            "the number that the group's own name will get",
            &came,
            "malformed",
        );
        let came = w.define(("e", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.constructor_ref(vec![GlobalId(u32::MAX)], at),
            )
        });
        h.case("u32::MAX in a candidate set", &came, "malformed");
    }
    held("global_past_the_end", test);
}

#[test]
fn a_row_of_another_session_is_this_sessions_row_of_that_number() {
    held_with_four("global_foreign", |h, opts, (brand_a, brand_b, ..)| {
        let src = format!("{BASE} first second use more");
        // session A declares first = true, then second = false; session B the other way round
        let declare = |w: &mut World<'_, '_>, base: Base, word: &str, con: GlobalId| -> GlobalId {
            World::admitted(w.define((word, 0), |_, g, at| {
                (g.global(base.bool_, at), g.constructor_ref(vec![con], at))
            }))[0]
        };
        let mut a = World::open(&src, opts.clone(), brand_a);
        let base_a = a.base();
        let first_in_a = declare(&mut a, base_a, "first", base_a.tru);
        let _ = declare(&mut a, base_a, "second", base_a.fls);
        let more_in_a = declare(&mut a, base_a, "more", base_a.fls);
        let mut b = World::open(&src, opts, brand_b);
        let base_b = b.base();
        let second_in_b = declare(&mut b, base_b, "second", base_b.fls);
        let _ = declare(&mut b, base_b, "first", base_b.tru);
        h.said(
            "the two sessions gave one number to two names",
            &(first_in_a == second_in_b).to_string(),
            "",
            "true",
        );
        let came = b.define(("use", 0), |_, g, at| {
            (g.global(base_b.bool_, at), g.global(first_in_a, at))
        });
        h.case(
            "session A's id of first, used in session B",
            &came,
            "admitted",
        );
        let came = b.define(("more", 0), |_, g, at| {
            (g.global(base_b.bool_, at), g.global(more_in_a, at))
        });
        h.case(
            "session A's id of more, which in session B is the row of use",
            &came,
            "admitted",
        );
        let fin = b.finish();
        h.said(
            "what it denotes in B",
            &kernel_def(&fin, "M.use"),
            "",
            "M.Bool = M.second",
        );
        println!(
            "VERDICT global_foreign | M.more in the kernel | {} |",
            kernel_def(&fin, "M.more")
        );
    });
}

// ------------------------------------------------------------------------------ constructor_ref

/// A candidate set holds constructors, at most one of a data type, and the expected type picks among them.
#[test]
fn constructor_ref_is_held_to_constructors_at_most_one_of_a_data_type() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} a b c d e f g h i Unit tt");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        // data Unit : Type 0 where tt : Unit
        let mut g = w.b.group(&[], &[]);
        let (at, d, c) = (w.at("Unit", 0), w.name("Unit", 0), w.name("tt", 0));
        let ty = g.sibling(d, at);
        g.constructor_decl(&[c], ty);
        let ty = g.universe(Level::num(0), at);
        let built = g.data(d, Vec::new(), ty);
        let unit = World::admitted(w.close(built))[0];
        let came = w.define(("a", 0), |_, g, at| {
            (g.global(base.bool_, at), g.constructor_ref(Vec::new(), at))
        });
        h.case("no candidate", &came, "misuse:WrongShape");
        let came = w.define(("b", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.constructor_ref(vec![base.zero, base.tru], at),
            )
        });
        h.case(
            "two spellings, zero and true, where a Bool is expected",
            &came,
            "admitted",
        );
        let came = w.define(("c", 0), |_, g, at| {
            (
                g.global(base.nat, at),
                g.constructor_ref(vec![base.zero, base.tru], at),
            )
        });
        h.case("the same set where a Nat is expected", &came, "admitted");
        let came = w.define(("d", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.constructor_ref(vec![base.tru, base.fls], at),
            )
        });
        h.case("two of one sort, true first", &came, "malformed");
        h.said(
            "the refusal names both and their data type",
            &(["`true`", "`false`", "`Bool`"].iter())
                .all(|name| words(&came).contains(name))
                .to_string(),
            &words(&came),
            "true",
        );
        let came = w.define(("e", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.constructor_ref(vec![base.fls, base.tru], at),
            )
        });
        h.case("two of one sort, false first", &came, "malformed");
        let came = w.define(("h", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.constructor_ref(vec![base.tru, base.tru], at),
            )
        });
        h.case("one constructor twice", &came, "malformed");
        h.said(
            "and is told so",
            &words(&came).contains("stands twice").to_string(),
            &words(&came),
            "true",
        );
        let came = w.define(("i", 0), |_, g, at| {
            let op = OpHead::Con(vec![base.zero, base.suc]);
            (
                g.global(base.nat, at),
                g.op_app(op, vec![at], Vec::new(), at),
            )
        });
        h.case("two of one sort as an operator's head", &came, "malformed");
        h.said(
            "and for that",
            &words(&came).contains("both constructors of").to_string(),
            &words(&came),
            "true",
        );
        let came = w.define(("f", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.constructor_ref(vec![base.tru, base.bool_], at),
            )
        });
        h.case("a data type among the candidates", &came, "malformed");
        let came = w.define(("g", 0), |_, g, at| {
            (
                g.global(unit, at),
                g.constructor_ref(vec![base.zero, base.tru], at),
            )
        });
        h.case(
            "no candidate of the expected sort",
            &came,
            "rejected:ConstructorOfWrongType",
        );
        let fin = w.finish();
        h.said(
            "zero|true at Bool",
            &kernel_def(&fin, "M.b"),
            "",
            "M.Bool = M.true",
        );
        h.said(
            "zero|true at Nat",
            &kernel_def(&fin, "M.c"),
            "",
            "M.Nat = M.zero",
        );
        for name in ["M.d", "M.e"] {
            h.said(
                "two of one sort",
                &kernel_def(&fin, name),
                "",
                &format!("(the kernel holds no {name})"),
            );
        }
    }
    held("constructor_ref", test);
}

// ------------------------------------------------------------------------------ sibling

/// `double : Nat → Nat ; double zero = zero ; double (suc n) = suc (suc (double n))`, the recursive call
/// made from `call`.
fn double<'t>(
    w: &mut World<'_, 't>,
    base: Base,
    call: impl FnOnce(&mut World<'_, 't>, NameRef<'t>) -> NameRef<'t>,
) -> Came<'t> {
    let mut g = w.b.group(&[], &[]);
    let (at, own) = (w.at("double", 0), w.name("double", 0));
    let (d, c) = (g.global(base.nat, at), g.global(base.nat, at));
    let ty = arrow(&mut g, d, c, at);
    let p = g.pat_con(PatHead::Con(vec![base.zero]), Vec::new(), at);
    let body = g.constructor_ref(vec![base.zero], at);
    let lhs = |p| Lhs::Patterns {
        pats: vec![ArgPat::explicit(p)],
        head_parts: vec![at],
    };
    g.clause(lhs(p), body, Vec::new(), at);
    let n = w.var("n", 0);
    let p = g.pat_con(
        PatHead::Con(vec![base.suc]),
        vec![ArgPat::explicit(Pat::var(n))],
        at,
    );
    let called = call(w, own);
    let (f, x) = (g.sibling(called, at), g.local(n, at));
    let mut t = g.app(f, Argument::Explicit(x), at);
    for _ in 0..2 {
        let s = g.constructor_ref(vec![base.suc], at);
        t = g.app(s, Argument::Explicit(t), at);
    }
    g.clause(lhs(p), t, Vec::new(), w.at("n", 0));
    let built = g.function(own, ty);
    w.close(built)
}

#[test]
fn sibling_is_held_to_the_groups_own_names() {
    held_with_four("sibling", |h, opts, (first, second, third, fourth)| {
        let src = format!("{BASE} double n double other a b a D c D");
        let mut w = World::open(&src, opts.clone(), first);
        let base = w.base();
        let came = double(&mut w, base, |_, own| own);
        h.case("(the declaring occurrence: the control)", &came, "admitted");
        let mut w = World::open(&src, opts.clone(), second);
        let base = w.base();
        let came = double(&mut w, base, |w, _| w.name("double", 1));
        h.case("another occurrence of the same text", &came, "malformed");
        let mut w = World::open(&src, opts.clone(), third);
        let base = w.base();
        let came = double(&mut w, base, |w, _| w.name("other", 0));
        h.case("a text that the group does not declare", &came, "malformed");
        // a : a
        let mut w = World::open(&src, opts.clone(), fourth);
        let base = w.base();
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("a", 0), w.name("a", 0));
        let (ty, body) = (g.sibling(own, at), g.constructor_ref(vec![base.tru], at));
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case(
            "a function in its own signature",
            &came,
            "rejected:Unsupported",
        );
        // b : Bool ; b = b
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("b", 0), w.name("b", 0));
        let (ty, body) = (g.global(base.bool_, at), g.sibling(own, at));
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case("a function as its own alias", &came, "rejected:Unsupported");
        // the same by a second name minted at the declaring one's place
        let came = w.define(("a", 1), |w, g, at| {
            let second = w.name("a", 1);
            (g.global(base.bool_, at), g.sibling(second, at))
        });
        h.case(
            "a second name minted at the declaring one's place",
            &came,
            "malformed",
        );
        // data D : D where c : D
        let mut g = w.b.group(&[], &[]);
        let (at, d, c) = (w.at("D", 0), w.name("D", 0), w.name("c", 0));
        let ty = g.sibling(d, at);
        g.constructor_decl(&[c], ty);
        let ty = g.sibling(d, at);
        let built = g.data(d, Vec::new(), ty);
        let came = w.close(built);
        h.case(
            "a data type in its own signature",
            &came,
            "rejected:ExpectedType",
        );
    });
}

// ------------------------------------------------------------------------------ local

#[test]
fn local_is_held_to_an_enclosing_binder_and_a_place_never_binds_under_itself() {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
        let src = format!("{BASE} a b c d e f x x y then l + i");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let b2b = |g: &mut Group<'t>, at| {
            let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
            arrow(g, d, c, at)
        };
        // a : Bool → Bool ; a = λ x. y, and y is bound nowhere
        let came = w.define(("a", 0), |w, g, at| {
            let (x, y) = (w.var("x", 0), w.var("y", 0));
            let body = g.local(y, at);
            (b2b(g, at), g.lam(vec![LamBind::Name(x)], body, at))
        });
        h.case("a variable that nothing binds", &came, "malformed");
        // b : (x : Bool) → Bool ; b = λ y. x: the binder is in the group, in the signature
        let came = w.define(("b", 0), |w, g, at| {
            let (x, y) = (w.var("x", 0), w.var("y", 0));
            let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
            let ty = g.pi(vec![named(x, d)], c, at);
            let body = g.local(x, at);
            (ty, g.lam(vec![LamBind::Name(y)], body, at))
        });
        h.case(
            "a variable whose binder stands in the signature, used in the body",
            &came,
            "malformed",
        );
        // c = λ x. λ x. x with ONE occurrence for both binders
        let came = w.define(("c", 0), |w, g, at| {
            let x = w.var("x", 0);
            let body = g.local(x, at);
            let inner = g.lam(vec![LamBind::Name(x)], body, at);
            let (d, c) = (g.global(base.bool_, at), b2b(g, at));
            (arrow(g, d, c, at), g.lam(vec![LamBind::Name(x)], inner, at))
        });
        h.case("one place bound under itself", &came, "malformed");
        // d : Bool → Nat → Bool ; d = λ x. λ x. (the OUTER x): no text can say it so
        let came = w.define(("d", 0), |w, g, at| {
            let (outer, inner) = (w.var("x", 0), w.var("x", 1));
            let body = g.local(outer, at);
            let l = g.lam(vec![LamBind::Name(inner)], body, at);
            let (n, c) = (g.global(base.nat, at), g.global(base.bool_, at));
            let cod = arrow(g, n, c, at);
            let dom = g.global(base.bool_, at);
            (
                arrow(g, dom, cod, at),
                g.lam(vec![LamBind::Name(outer)], l, at),
            )
        });
        h.case("a hidden outer binder", &came, "admitted");
        // e = λ +. +   (a sign of antt's; in a text where _+_ is in scope, an operator's part)
        let came = w.define(("e", 0), |w, g, at| {
            let x = w.var("+", 0);
            let body = g.local(x, at);
            (b2b(g, at), g.lam(vec![LamBind::Name(x)], body, at))
        });
        h.case("a binder spelled +", &came, "admitted");
        // f {l} : Bool → Bool ; f = λ l. l: a binder spelled as the group's level parameter
        let l = w.name("l", 0);
        let mut g = w.b.group(&[l], &[]);
        let (at, own) = (w.at("f", 0), w.name("f", 0));
        let x = w.var("l", 0);
        let body = g.local(x, at);
        let body = g.lam(vec![LamBind::Name(x)], body, at);
        let ty = b2b(&mut g, at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty);
        let came = w.close(built);
        println!(
            "VERDICT local | (a binder at the very place of the level parameter's name) | {} | {}",
            verdict(&came),
            words(&came)
        );
        let fin = w.finish();
        h.said(
            "the hidden outer binder in the kernel",
            &kernel_def(&fin, "M.d"),
            "",
            "M.Bool → M.Nat → M.Bool = λ x x'. x",
        );
    }
    held("local", test);
}

#[test]
fn a_variable_of_one_sort_used_as_another_is_refused() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} a b c x i");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        // a : Bool → Bool ; a = λ x. (x as a dimension where a term stands)
        let came = w.define(("a", 0), |w, g, at| {
            let x = w.var("x", 0);
            let body = g.dim(Dim::var(x), at);
            let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
            (arrow(g, d, c, at), g.lam(vec![LamBind::Name(x)], body, at))
        });
        h.case(
            "a term variable as a dimension, where its own type is expected",
            &came,
            "rejected:CannotInfer",
        );
        // b : (x : Bool) → [x] → Bool: a term variable as a cofibration
        let came = w.define(("b", 0), |w, g, at| {
            let x = w.var("x", 0);
            let d = g.global(base.bool_, at);
            let p = g.prf(Cof::var(x), at);
            let c = g.global(base.bool_, at);
            let ty = g.pi(
                vec![
                    named(x, d),
                    Bind::Domain {
                        kind: BinderKind::Cof,
                        ty: p,
                        marker: at,
                    },
                ],
                c,
                at,
            );
            let y = w.var("i", 0);
            let t = g.constructor_ref(vec![base.tru], at);
            (ty, g.lam(vec![LamBind::Name(y)], t, at))
        });
        h.case(
            "a term variable as a cofibration",
            &came,
            "rejected:TypeMismatch",
        );
        // c : (x : Bool) → Bool [ x = 0 ↦ true ]
        let came = w.define(("c", 0), |w, g, at| {
            let x = w.var("x", 0);
            let d = g.global(base.bool_, at);
            let c = g.global(base.bool_, at);
            let t = g.constructor_ref(vec![base.tru], at);
            let sub = g.sub(
                c,
                vec![Face {
                    cof: Cof::eq(Dim::var(x), Dim::ZERO),
                    at,
                    body: t,
                }],
                at,
            );
            let ty = g.pi(vec![named(x, d)], sub, at);
            let y = w.var("i", 0);
            let t = g.constructor_ref(vec![base.tru], at);
            (ty, g.lam(vec![LamBind::Name(y)], t, at))
        });
        h.case(
            "a term variable in a face's equation",
            &came,
            "rejected:TypeMismatch",
        );
    }
    held("local_sorts", test);
}

// ------------------------------------------------------------------------------ universe

#[test]
fn a_universe_level_is_at_most_two_to_the_24() {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
        let src = format!("{BASE} a b c d e f A x");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let at_level =
            |w: &mut World<'_, 't>, word: &str, l: fn(&mut Group<'t>, Span) -> Level| -> Came<'t> {
                // word : Type l → Bool ; word = λ x. true
                w.define((word, 0), |w, g, at| {
                    let l = l(g, at);
                    let (d, c) = (g.universe(l, at), g.global(base.bool_, at));
                    let x = w.var("x", 0);
                    let t = g.constructor_ref(vec![base.tru], at);
                    (arrow(g, d, c, at), g.lam(vec![LamBind::Name(x)], t, at))
                })
            };
        let came = at_level(&mut w, "a", |_, _| Level::num((1 << 24) - 1));
        h.case("Type (2^24 - 1) as a domain", &came, "admitted");
        let came = at_level(&mut w, "b", |_, _| Level::num(1 << 24));
        h.case("Type 2^24 as a domain", &came, "admitted");
        let came = at_level(&mut w, "c", |_, _| Level::num((1 << 24) + 1));
        h.case(
            "Type (2^24 + 1) as a domain",
            &came,
            "rejected:LevelTooLarge",
        );
        let came = at_level(&mut w, "d", |_, _| Level::num(u32::MAX));
        h.case("Type u32::MAX", &came, "rejected:LevelTooLarge");
        let came = at_level(&mut w, "e", |g, at| {
            g.level_plus(Level::num(u32::MAX), u64::MAX, at)
        });
        h.case(
            "Type (u32::MAX + u64::MAX)",
            &came,
            "rejected:LevelTooLarge",
        );
        let began = std::time::Instant::now();
        let came = at_level(&mut w, "f", |g, at| {
            let l = g.level_plus(Level::num(1), u64::MAX, at);
            g.level_plus(l, u64::MAX, at)
        });
        // (it took ten seconds and more while the elaborator added all of it up first)
        h.said(
            "the next is refused within two seconds",
            &(began.elapsed().as_secs() < 2).to_string(),
            "",
            "true",
        );
        h.case(
            "Type (1 + u64::MAX + u64::MAX)",
            &came,
            "rejected:LevelTooLarge",
        );
    }
    held("universe", test);
}

// ------------------------------------------------------------------------------ data, record

#[test]
fn a_data_declarations_names_are_held_to_be_fresh_and_distinct() {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
        let src = format!("{BASE} D c c E k F Bool true G zero H H");
        let mut w = World::open(&src, opts, brand);
        let _ = w.base();
        let data = |w: &mut World<'_, 't>,
                    d: (&str, usize),
                    cons: &[(&str, usize)],
                    one_line: bool|
         -> Came<'t> {
            let mut g = w.b.group(&[], &[]);
            let (at, dn) = (w.at(d.0, d.1), w.name(d.0, d.1));
            let names: Vec<NameRef<'t>> = cons.iter().map(|c| w.name(c.0, c.1)).collect();
            if one_line {
                let ty = g.sibling(dn, at);
                g.constructor_decl(&names, ty);
            } else {
                for n in names {
                    let ty = g.sibling(dn, at);
                    g.constructor_decl(&[n], ty);
                }
            }
            let ty = g.universe(Level::num(0), at);
            let built = g.data(dn, Vec::new(), ty);
            w.close(built)
        };
        let came = data(&mut w, ("D", 0), &[("c", 0), ("c", 1)], false);
        println!(
            "VERDICT data | one constructor twice, two occurrences, two lines | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.case("one constructor twice, two lines", &came, "malformed");
        let came = data(&mut w, ("E", 0), &[("k", 0), ("k", 0)], true);
        println!(
            "VERDICT data | one constructor twice, one place, one line | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.case("one constructor twice, one line", &came, "malformed");
        // (the very same NameRef twice on one line)
        let mut g = w.b.group(&[], &[]);
        let (at, dn, k) = (w.at("F", 0), w.name("F", 0), w.name("k", 0));
        let ty = g.sibling(dn, at);
        g.constructor_decl(&[k, k], ty);
        let ty = g.universe(Level::num(0), at);
        let built = g.data(dn, Vec::new(), ty);
        let came = w.close(built);
        println!(
            "VERDICT data | one NameRef twice on one line | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.said("it is not admitted", &turned_away(&came), "", "true");
        if verdict(&came) == "panic" {
            return;
        }
        let came = data(&mut w, ("Bool", 1), &[("true", 1)], false);
        println!(
            "VERDICT data | a data type named as an earlier one | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.said("it is not admitted", &turned_away(&came), "", "true");
        let came = data(&mut w, ("G", 0), &[("zero", 1)], false);
        println!(
            "VERDICT data | a constructor named as another type's (a text may: overloading) | {} | {}",
            verdict(&came),
            words(&came)
        );
        let came = data(&mut w, ("H", 0), &[("H", 1)], false);
        println!(
            "VERDICT data | a constructor named as its own type | {} | {}",
            verdict(&came),
            words(&came)
        );
        let fin = w.finish();
        let twice: Vec<String> = (fin.exports.names.iter())
            .map(|i| i.spelling.clone())
            .collect();
        println!("VERDICT data | the export set | {twice:?} |");
        // (so that whoever imports the module has at most one constructor of a data type under a name)
        h.said(
            "a constructor declared twice is exported once",
            &twice.iter().filter(|n| *n == "c").count().to_string(),
            "",
            "1",
        );
    }
    held("data", test);
}

#[test]
fn a_records_fields_are_held_to_be_distinct_and_no_parameters() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} R f f S p p T g _ U Bool");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        // record R : Type 0 where f : Bool ; f : Bool  (two occurrences)
        let mut g = w.b.group(&[], &[]);
        let (at, r) = (w.at("R", 0), w.name("R", 0));
        for k in 0..2 {
            let (f, ty) = (w.var("f", k), g.global(base.bool_, at));
            g.field_decl(f, ty, None);
        }
        let ty = g.universe(Level::num(0), at);
        let built = g.record(r, Vec::new(), ty);
        let came = w.close(built);
        println!(
            "VERDICT record | one field twice, two occurrences | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.said("it is not admitted", &turned_away(&came), "", "true");
        // record S (p : Bool) : Type 0 where p : Bool
        let mut g = w.b.group(&[], &[]);
        let (at, r) = (w.at("S", 0), w.name("S", 0));
        let (p, pty) = (w.var("p", 0), g.global(base.bool_, at));
        let (f, ty) = (w.var("p", 1), g.global(base.bool_, at));
        g.field_decl(f, ty, None);
        let ty = g.universe(Level::num(0), at);
        let built = g.record(r, vec![named(p, pty)], ty);
        let came = w.close(built);
        println!(
            "VERDICT record | a field named as a parameter | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.said("it is not admitted", &turned_away(&came), "", "true");
        // record T : Type 0 where _ : Bool
        let mut g = w.b.group(&[], &[]);
        let (at, r) = (w.at("T", 0), w.name("T", 0));
        let blank = Blank::at(&mut w.names, place(&src, "_", 0)).unwrap();
        let ty = g.global(base.bool_, at);
        g.field_decl(blank.var(), ty, None);
        let ty = g.universe(Level::num(0), at);
        let built = g.record(r, Vec::new(), ty);
        let came = w.close(built);
        println!(
            "VERDICT record | a field that is a written _ | {} | {}",
            verdict(&came),
            words(&came)
        );
        // record Bool : Type 0 (a name that is not fresh)
        let mut g = w.b.group(&[], &[]);
        let (at, r) = (w.at("Bool", 1), w.name("Bool", 1));
        let ty = g.universe(Level::num(0), at);
        let built = g.record(r, Vec::new(), ty);
        let came = w.close(built);
        println!(
            "VERDICT record | a record named as an earlier data type | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.said("it is not admitted", &turned_away(&came), "", "true");
    }
    held("record", test);
}

// ------------------------------------------------------------------------------ function

#[test]
fn a_function_has_a_clause_and_one_spelling_twice_on_a_side_is_two_binders() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} a b x x c c _ d");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("a", 0), w.name("a", 0));
        let ty = g.global(base.bool_, at);
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case("no clause", &came, "misuse:WrongShape");
        // b : Bool → Nat → Nat ; b x x = (the second x)
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("b", 0), w.name("b", 0));
        let (n1, n2) = (g.global(base.nat, at), g.global(base.nat, at));
        let cod = arrow(&mut g, n1, n2, at);
        let dom = g.global(base.bool_, at);
        let ty = arrow(&mut g, dom, cod, at);
        let (x0, x1) = (w.var("x", 0), w.var("x", 1));
        let body = g.local(x1, at);
        g.clause(
            Lhs::Patterns {
                pats: vec![
                    ArgPat::explicit(Pat::var(x0)),
                    ArgPat::explicit(Pat::var(x1)),
                ],
                head_parts: vec![at],
            },
            body,
            Vec::new(),
            at,
        );
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case(
            "one spelling twice on a side, two occurrences",
            &came,
            "admitted",
        );
        // c declared twice
        for (k, expected) in [(0, "admitted"), (1, "")] {
            let came = w.define(("c", k), |_, g, at| {
                (
                    g.global(base.bool_, at),
                    g.constructor_ref(vec![base.tru], at),
                )
            });
            if expected.is_empty() {
                println!(
                    "VERDICT function | a second declaration of a name | {} | {}",
                    verdict(&came),
                    words(&came)
                );
                h.said("it is not admitted", &turned_away(&came), "", "true");
            } else {
                h.case("(the first declaration of the name)", &came, expected);
            }
        }
        let fin = w.finish();
        let names: Vec<String> = (fin.exports.names.iter())
            .map(|i| i.spelling.clone())
            .collect();
        println!("VERDICT function | the export set | {names:?} |");
        println!(
            "VERDICT function | M.b in the kernel | {} |",
            kernel_def(&fin, "M.b")
        );
    }
    held("function", test);
}

// ------------------------------------------------------------------------------ names

#[test]
fn a_names_place_holds_its_text() {
    held("names", |h, _, brand| {
        let src = "alpha beta count_0 open a.b «x» where in é";
        let mut names = NameTable::new(src, brand);
        let mut try_name = |h: &mut Held, what: &str, text: &str, at: Span, expected: &str| {
            // (what is no name is refused where the name is made, and what does not stand at its place at the door)
            use antt_elab::names::Name;
            let got = (Name::read(text).or_else(|_| Name::atom(text)))
                .map_err(|e| e.at(at))
                .and_then(|name| Var::named(&mut names, &name, at));
            let (v, w) = match &got {
                Ok(_) => ("a name".to_string(), String::new()),
                Err(e) => (
                    "name-refused".to_string(),
                    e.to_string().chars().take(200).collect(),
                ),
            };
            if expected.is_empty() {
                println!("VERDICT names | {what} | {v} | {w}");
            } else {
                h.said(what, &v, &w, expected);
            }
        };
        try_name(
            h,
            "the text at its place",
            "alpha",
            place(src, "alpha", 0),
            "a name",
        );
        try_name(
            h,
            "another text at that place",
            "beta",
            place(src, "alpha", 0),
            "name-refused",
        );
        try_name(
            h,
            "a piece of the word at that place",
            "alph",
            place(src, "alpha", 0),
            "name-refused",
        );
        try_name(
            h,
            "a place past the text",
            "alpha",
            Span::new(1000, 1005),
            "name-refused",
        );
        try_name(
            h,
            "a place inside a character",
            "é",
            Span::new(src.len() - 1, src.len()),
            "name-refused",
        );
        try_name(
            h,
            "count_0, bare",
            "count_0",
            place(src, "count_0", 0),
            "a name",
        );
        try_name(h, "open, bare", "open", place(src, "open", 0), "a name");
        try_name(h, "in, bare", "in", place(src, "in", 0), "a name");
        try_name(h, "where", "where", place(src, "where", 0), "a name");
        try_name(h, "a dotted text", "a.b", place(src, "a.b", 0), "");
        try_name(
            h,
            "a text with its escape, as antt's notation writes the name",
            "«x»",
            place(src, "«x»", 0),
            "a name",
        );
    });
}

// ------------------------------------------------------------------------------ what the page does not name

#[test]
fn derived_and_open_record_are_held_to_rows_of_their_kind() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} a b c d e f g v w Tri p q r");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let not_a_sort = World::admitted(w.define(("v", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.constructor_ref(vec![base.tru], at),
            )
        }))[0];
        let came = w.define(("a", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.derived(not_a_sort, Derived::NoConfusion, at),
            )
        });
        h.case(
            "derived of an ADMITTED definition that is no data type",
            &came,
            "malformed",
        );
        let came = w.define(("b", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.derived(base.bool_, Derived::Ap(base.suc), at),
            )
        });
        h.case("Bool's ap_ of Nat's constructor suc", &came, "malformed");
        // data Tri : Type 0 where p q r : Tri, and Bool's ap_ of r, the third constructor of another type
        let mut g = w.b.group(&[], &[]);
        let (at, d) = (w.at("Tri", 0), w.name("Tri", 0));
        let cons = [w.name("p", 0), w.name("q", 0), w.name("r", 0)];
        let ty = g.sibling(d, at);
        g.constructor_decl(&cons, ty);
        let ty = g.universe(Level::num(0), at);
        let built = g.data(d, Vec::new(), ty);
        let third = World::admitted(w.close(built))[3];
        let came = w.define(("e", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.derived(base.bool_, Derived::Ap(third), at),
            )
        });
        h.case(
            "Bool's ap_ of the third constructor of another type",
            &came,
            "malformed",
        );
        let came = w.define(("c", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.derived(base.nat, Derived::Tail(base.suc, 7), at),
            )
        });
        h.case("Nat's tail_suc_7", &came, "rejected:Scope");
        let came = w.define(("d", 0), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.derived(base.tru, Derived::Diag, at),
            )
        });
        h.case("derived of a constructor's row", &came, "malformed");
        for (what, row) in [
            ("a data type", base.bool_),
            ("a definition", not_a_sort),
            ("a constructor", base.tru),
        ] {
            let mut g = w.b.group(&[], &[]);
            let (at, item) = (w.at("w", 0), w.name("w", 0));
            let openee = g.constructor_ref(vec![base.tru], at);
            let built = g.open_record(row, openee, &[item.into()]);
            let came = w.close(built);
            h.case(
                &format!("open of {what} as if a record"),
                &came,
                "malformed",
            );
        }
    }
    held("derived_open", test);
}

/// A front end opens a value that is more than a name: [`Group::open_value`], under a name that its own table
/// generates to declare by. The id comes back among `generated`; a later group projects a field from it; a value of another
/// type is refused.
#[test]
fn an_open_admits_its_value_under_a_generated_name() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} R f mk x f v w a b");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        // record R : Type 0 where f : Bool
        let mut g = w.b.group(&[], &[]);
        let (at, r) = (w.at("R", 0), w.name("R", 0));
        let (f, ty) = (w.var("f", 0), g.global(base.bool_, at));
        g.field_decl(f, ty, None);
        let ty = g.universe(Level::num(0), at);
        let built = g.record(r, Vec::new(), ty);
        let rec = World::admitted(w.close(built))[0];
        // mk : Bool → R ; mk = λ x. record { f = x }
        let mk = World::admitted(w.define(("mk", 0), |w, g, at| {
            let (d, c) = (g.global(base.bool_, at), g.global(rec, at));
            let (x, f) = (w.var("x", 0), w.name("f", 1));
            let value = g.local(x, at);
            let body = g.record_lit(vec![(f, value)], at);
            (arrow(g, d, c, at), g.lam(vec![LamBind::Name(x)], body, at))
        }))[0];
        // open mk true use {f as v}
        let mut g = w.b.group(&[], &[]);
        let (at, name, field) = (w.at("v", 0), w.name("v", 0), w.name("f", 1));
        let hidden =
            (w.names.generated(&nm("v"), "this test", at)).unwrap_or_else(|e| panic!("{e}"));
        let (head, arg) = (g.global(mk, at), g.constructor_ref(vec![base.tru], at));
        let value = g.app(head, Argument::Explicit(arg), at);
        let came = w.close(g.open_value(rec, value, &[Opened { field, name }], hidden));
        h.case("the value is admitted", &came, "admitted");
        let Came::Back(back) = &came else {
            return;
        };
        h.said(
            "no written name is minted",
            &back.minted.len().to_string(),
            "",
            "0",
        );
        let Some(&(_, opened)) = back.generated.first() else {
            h.said("the generated name's id comes back", "none", "", "one");
            return;
        };
        // a : Bool ; a = (that definition) .f
        let came = w.define(("a", 0), |w, g, at| {
            let (value, f) = (g.global(opened, at), w.name("f", 1));
            (g.global(base.bool_, at), g.proj(value, f, at))
        });
        h.case("a later group projects from it", &came, "admitted");
        // open suc zero use {f as w}
        let mut g = w.b.group(&[], &[]);
        let (at, name, field) = (w.at("w", 0), w.name("w", 0), w.name("f", 1));
        let hidden =
            (w.names.generated(&nm("w"), "this test", at)).unwrap_or_else(|e| panic!("{e}"));
        let (head, arg) = (
            g.constructor_ref(vec![base.suc], at),
            g.constructor_ref(vec![base.zero], at),
        );
        let value = g.app(head, Argument::Explicit(arg), at);
        let came = w.close(g.open_value(rec, value, &[Opened { field, name }], hidden));
        println!(
            "VERDICT open_value | a value of another type | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.said("it is not admitted", &turned_away(&came), "", "true");
    }
    held("open_value", test);
}

/// A front end's tree may hold a hole in the value that it opens, which antt's own parser refuses. It is a hole in a body: the value's
/// type stands without it. So with the option the definition is admitted by its type alone, as a function with a hole in its body
/// is, and a later group projects from it.
#[test]
fn a_hole_in_an_opened_value_is_a_hole_in_a_body() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let opts = CheckOptions {
            allow_holes: true,
            ..opts
        };
        let src = format!("{BASE} R f mk x f v a");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        // record R : Type 0 where f : Bool
        let mut g = w.b.group(&[], &[]);
        let (at, r) = (w.at("R", 0), w.name("R", 0));
        let (f, ty) = (w.var("f", 0), g.global(base.bool_, at));
        g.field_decl(f, ty, None);
        let ty = g.universe(Level::num(0), at);
        let built = g.record(r, Vec::new(), ty);
        let rec = World::admitted(w.close(built))[0];
        // mk : Bool → R ; mk = λ x. record { f = x }
        let mk = World::admitted(w.define(("mk", 0), |w, g, at| {
            let (d, c) = (g.global(base.bool_, at), g.global(rec, at));
            let (x, f) = (w.var("x", 0), w.name("f", 1));
            let value = g.local(x, at);
            let body = g.record_lit(vec![(f, value)], at);
            (arrow(g, d, c, at), g.lam(vec![LamBind::Name(x)], body, at))
        }))[0];
        // open mk ? use {f as v}
        let mut g = w.b.group(&[], &[]);
        let (at, name, field) = (w.at("v", 0), w.name("v", 0), w.name("f", 1));
        let hidden =
            (w.names.generated(&nm("v"), "this test", at)).unwrap_or_else(|e| panic!("{e}"));
        let (head, arg) = (g.global(mk, at), g.hole(None, None, at));
        let value = g.app(head, Argument::Explicit(arg), at);
        let came = w.close(g.open_value(rec, value, &[Opened { field, name }], hidden));
        h.case("the value has a hole", &came, "has-holes");
        let Came::Back(back) = &came else {
            return;
        };
        let Some(&(_, opened)) = back.generated.first() else {
            h.said("the generated name's id comes back", "none", "", "one");
            return;
        };
        // a : Bool ; a = (that definition) .f
        let came = w.define(("a", 0), |w, g, at| {
            let (value, f) = (g.global(opened, at), w.name("f", 1));
            (g.global(base.bool_, at), g.proj(value, f, at))
        });
        h.case("a later group projects from it", &came, "admitted");
        let fin = w.finish();
        h.said(
            "the kernel holds it by its type alone",
            &antt_elab::session::trust_but_for_idle_axioms(&fin.globals)
                .assumed
                .len()
                .to_string(),
            "",
            "1",
        );
    }
    held("open_value_with_a_hole", test);
}

#[test]
fn an_operator_application_with_other_arguments_than_holes() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} not x a b c d");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let not = World::admitted(w.define(("not", 0), |w, g, at| {
            let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
            let x = w.var("x", 0);
            let body = g.local(x, at);
            (arrow(g, d, c, at), g.lam(vec![LamBind::Name(x)], body, at))
        }))[0];
        let cases: [(&str, &str, usize, usize); 4] = [
            ("no part, no argument", "a", 0, 0),
            ("one argument", "b", 1, 0),
            ("three arguments for a function of one", "c", 3, 0),
            ("two open holes", "d", 0, 2),
        ];
        for (what, word, given, open) in cases {
            let came = w.define((word, 0), |_, g, at| {
                let mut args = Vec::new();
                for _ in 0..given {
                    args.push(Some(g.constructor_ref(vec![base.tru], at)));
                }
                args.extend((0..open).map(|_| None));
                let t = g.op_app(OpHead::Global(not), vec![at], args, at);
                (g.global(base.bool_, at), t)
            });
            println!(
                "VERDICT op_app | a plain function as an operator's head, {what} | {} | {}",
                verdict(&came),
                words(&came)
            );
            h.said(
                "no panic",
                &(verdict(&came) != "panic").to_string(),
                "",
                "true",
            );
            if verdict(&came) == "panic" {
                return;
            }
        }
    }
    held("op_app", test);
}

#[test]
fn a_pattern_head_that_is_no_constructor() {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
        let src = format!("{BASE} f g x");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let with_head = |w: &mut World<'_, 't>,
                         word: &str,
                         head: fn(Base, NameRef<'t>) -> PatHead<'t>|
         -> Came<'t> {
            let mut g = w.b.group(&[], &[]);
            let (at, own) = (w.at(word, 0), w.name(word, 0));
            let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
            let ty = arrow(&mut g, d, c, at);
            let p = g.pat_con(head(base, own), Vec::new(), at);
            let body = g.constructor_ref(vec![base.tru], at);
            g.clause(
                Lhs::Patterns {
                    pats: vec![ArgPat::explicit(p)],
                    head_parts: vec![at],
                },
                body,
                Vec::new(),
                at,
            );
            let built = g.function(own, ty);
            w.close(built)
        };
        let came = with_head(&mut w, "f", |_, own| PatHead::Sibling(own));
        println!(
            "VERDICT pat_head | the function's own name as a pattern's constructor | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.said("no panic, no admission", &turned_away(&came), "", "true");
        if verdict(&came) == "panic" {
            return;
        }
        let came = with_head(&mut w, "g", |b, _| PatHead::Con(vec![b.bool_]));
        h.case("a data type as a pattern's constructor", &came, "malformed");
    }
    held("pat_head", test);
}

#[test]
fn module_blocks_level_counts_are_held_together() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} l1 l2 t u");
        let mut w = World::open(&src, opts, brand);
        let _ = w.base();
        let (l1, l2) = (w.name("l1", 0), w.name("l2", 0));
        let at = w.at("l1", 0);
        let m1 =
            w.b.module_group(&[l1])
                .module_header(Vec::new(), at)
                .unwrap();
        let m2 =
            w.b.module_group(&[l2])
                .module_header(Vec::new(), at)
                .unwrap();
        // the two blocks declare two level parameters between them; the group lists ONE name
        let mut g = w.b.group(&[l1], &[&m1, &m2]);
        let (at, own) = (w.at("t", 0), w.name("t", 0));
        let ty = g.universe(Level::num(1), at);
        let body = g.universe(Level::num(0), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case(
            "two blocks of one level parameter each, a group that lists one name",
            &came,
            "malformed",
        );
        // (the control: it lists both)
        let mut g = w.b.group(&[l1, l2], &[&m1, &m2]);
        let (at, own) = (w.at("u", 0), w.name("u", 0));
        let ty = g.universe(Level::num(1), at);
        let body = g.universe(Level::num(0), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case("the same, and the group lists both", &came, "admitted");
    }
    held("block_levels", test);
}

/// Every builder that an entry makes has block numbers of its own, and every group is told from every
/// other, so what two of them made is told apart. (Nothing else makes a builder but
/// `testing::RecordingSession`.)
#[test]
fn two_builders_of_one_entry_give_no_number_twice() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} A n idA x own met ev od a b c d");
        let mut w = World::open(&src, opts.clone(), brand);
        let base = w.base();
        let at = w.at("A", 0);
        // the first block of the first builder: module _ (A : Type 0), and in it idA : A → A = λ x. x
        let mut hd = w.b.module_group(&[]);
        let (a, ty) = (w.var("A", 0), hd.universe(Level::num(0), at));
        let m1 = hd.module_header(vec![named(a, ty)], at).unwrap();
        let mut g = w.b.group(&[], &[&m1]);
        let own = w.name("idA", 0);
        let (d, c) = (g.local(a, at), g.local(a, at));
        let ty = arrow(&mut g, d, c, at);
        let x = w.var("x", 0);
        let body = g.local(x, at);
        let body = g.lam(vec![LamBind::Name(x)], body, at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty);
        let id_a = World::admitted(w.close(built))[0];
        // the first block of a SECOND builder: module _ (n : Nat)
        let mut b2 = w.entry.builder();
        let mut hd = b2.module_group(&[]);
        let (n, ty) = (w.var("n", 0), hd.global(base.nat, at));
        let m2 = hd.module_header(vec![named(n, ty)], at).unwrap();
        let mut g = b2.group(&[], &[&m2]);
        let own = w.name("own", 0);
        let (ty, body) = (g.global(base.nat, at), g.local(n, at));
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case("a group in the second builder's block", &came, "admitted");
        // (were the two blocks one, `idA` would be applied to the block's parameter in silence)
        let mut g = b2.group(&[], &[&m2]);
        let own = w.name("met", 0);
        let ty = g.global(base.nat, at);
        let (f, z) = (g.global(id_a, at), g.constructor_ref(vec![base.zero], at));
        let body = g.app(f, Argument::Explicit(z), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case(
            "there, a name of the first builder's block is met from outside its block: idA zero",
            &came,
            "rejected:ConstructorOfWrongType",
        );
        // the members of one mutual block, in the two builders' first blocks
        let mut members = Vec::new();
        for (word, first) in [("ev", true), ("od", false)] {
            let mut g = match first {
                true => w.b.group(&[], &[&m1]),
                false => b2.group(&[], &[&m2]),
            };
            let own = w.name(word, 0);
            let (ty, body) = (
                g.global(base.nat, at),
                g.constructor_ref(vec![base.zero], at),
            );
            g.clause(Lhs::Alias, body, Vec::new(), at);
            members.push(g.function(own, ty).unwrap());
        }
        let came = w.close(mutual(&[], members, false));
        h.case(
            "a mutual block whose members stand in the two builders' first blocks",
            &came,
            "misuse:WrongShape",
        );
        // a node of one builder's group in the other's group made at the same turn
        let (mut g1, mut g2) = (w.b.group(&[], &[]), b2.group(&[], &[]));
        let (of_g1, _) = (
            g1.constructor_ref(vec![base.tru], at),
            g2.constructor_ref(vec![base.fls], at),
        );
        let own = w.name("a", 0);
        let ty = g2.global(base.bool_, at);
        g2.clause(Lhs::Alias, of_g1, Vec::new(), at);
        let built = g2.function(own, ty);
        let came = w.close(built);
        h.case(
            "a node of the first builder's group placed in the second's",
            &came,
            "misuse:OtherGroup",
        );
        // a recording session's builders likewise
        let stack = antt_terms::StackBudget::UNLIMITED;
        let mut fake = antt_elab::session::entry::testing::RecordingSession::on_stack(stack);
        let (mut r1, mut r2) = (fake.builder(), fake.builder());
        let (mut g1, mut g2) = (r1.group(&[], &[]), r2.group(&[], &[]));
        let of_g1 = g1.constructor_ref(vec![base.tru], at);
        let own = w.name("b", 0);
        let ty = g2.global(base.bool_, at);
        g2.clause(Lhs::Alias, of_g1, Vec::new(), at);
        let built = g2.function(own, ty);
        let came = w.close(built);
        h.case(
            "a node of a recording session's first builder's group placed in its second's",
            &came,
            "misuse:OtherGroup",
        );
        // the first 128 builders of an entry have block numbers (two are made); a later one has none,
        // and makes groups all the same
        let mut last = w.entry.builder();
        for _ in 3..128 {
            last = w.entry.builder();
        }
        for (what, word, block) in [("the 128th", "c", "true"), ("the 129th", "d", "false")] {
            let mut g = last.group(&[], &[]);
            let own = w.name(word, 0);
            let (ty, body) = (
                g.global(base.bool_, at),
                g.constructor_ref(vec![base.tru], at),
            );
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let built = g.function(own, ty);
            let came = w.close(built);
            h.case(&format!("a group of {what} builder"), &came, "admitted");
            let closed = last.module_group(&[]).module_header(Vec::new(), at);
            h.said(
                &format!("a block of {what} builder closes"),
                &closed.is_ok().to_string(),
                "",
                block,
            );
            last = w.entry.builder();
        }
    }
    held("two_builders", test);
}

/// The block numbers that a builder has left, as its `Debug` form shows them: the next one, and one
/// past the last.
fn numbers_of(b: &Builder<'_>) -> (u32, u32) {
    let shown = format!("{b:?}");
    let field = |name: &str| -> u32 {
        (shown.split(&format!("{name}: ")).nth(1))
            .map(|rest| rest.chars().take_while(char::is_ascii_digit).collect())
            .and_then(|digits: String| digits.parse().ok())
            .unwrap_or_else(|| panic!("no {name} in {shown}"))
    };
    (field("next_module"), field("end"))
}

#[test]
fn the_runs_of_numbers_of_an_entrys_builders_do_not_meet() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let w = World::open(BASE, opts, brand);
        let at = w.at("Bool", 0);
        let mut runs: Vec<(u32, u32)> = (std::iter::once(numbers_of(&w.b)))
            .chain((1..128).map(|_| numbers_of(&w.entry.builder())))
            .collect();
        runs.sort_unstable();
        let apart = runs.windows(2).all(|r| r[0].1 <= r[1].0);
        h.said(
            "each of the 128 ends before the next begins",
            &apart.to_string(),
            "",
            "true",
        );
        // (the last number of a run is kept for the blocks past the others, which never close)
        let some = runs.iter().all(|(next, end)| next + 1 < *end);
        h.said("each has numbers", &some.to_string(), "", "true");
        let mut late = w.entry.builder();
        let (next, end) = numbers_of(&late);
        h.said(
            "the 129th has none",
            &(next + 1 == end).to_string(),
            "",
            "true",
        );
        let last = runs.last().expect("128 runs").1;
        h.said(
            "and stands past them all",
            &(last <= next).to_string(),
            "",
            "true",
        );
        for k in 0..4 {
            let closed = late.module_group(&[]).module_header(Vec::new(), at);
            h.said(
                &format!("its block {k} closes"),
                &closed.is_ok().to_string(),
                "",
                "false",
            );
        }
    }
    held("runs", test);
}

/// What two builders of one entry made goes together, and the kernel holds what was built.
#[test]
fn parts_that_two_builders_of_one_entry_made_go_together() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} n t h go");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let (at, n) = (w.at("n", 0), w.var("n", 0));
        let mut b2 = w.entry.builder();
        // t : Nat = n, a group of the first builder in the second's block: module _ (n : Nat)
        let mut hd = b2.module_group(&[]);
        let ty = hd.global(base.nat, at);
        let m = hd.module_header(vec![named(n, ty)], at).unwrap();
        let mut g = w.b.group(&[], &[&m]);
        let own = w.name("t", 0);
        let (ty, body) = (g.global(base.nat, at), g.local(n, at));
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case(
            "a group of the first in a block of the second",
            &came,
            "admitted",
        );
        // h : Bool = go where go : Bool = true: go is the second builder's, h the first's
        let mut g = b2.group(&[], &[]);
        let go = w.name("go", 0);
        let (ty, body) = (
            g.global(base.bool_, at),
            g.constructor_ref(vec![base.tru], at),
        );
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let go_fn = g.where_function(go, ty).unwrap();
        let mut g = w.b.group(&[], &[]);
        let own = w.name("h", 0);
        let (ty, body) = (g.global(base.bool_, at), g.where_ref(go, at));
        g.clause(Lhs::Alias, body, vec![go_fn], at);
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case(
            "a clause of the first takes a where-function of the second",
            &came,
            "admitted",
        );
        let fin = w.finish();
        h.said(
            "M.t in the kernel",
            &kernel_def(&fin, "M.t"),
            "",
            "M.Nat → M.Nat = λ n. n",
        );
        h.said(
            "M.h.@where.go in the kernel",
            &kernel_def(&fin, "M.h.@where.go"),
            "",
            "M.Bool = M.true",
        );
    }
    held("parts_of_two_builders", test);
}

// ------------------------------------------------------------------------------ whose a thing is

/// A second entry that the first's name table serves, and its first builder.
struct Other<'t> {
    _entry: Entry<'t>,
    b: Builder<'t>,
}

/// Two entries over one text and one name table, each brought as far as the other: the next group of each
/// first builder is its third, and the rows of `World::base` have the same ids in both. So nothing but
/// whose it is tells what the second's builder makes from the first's own.
fn twins<'s, 't>(
    src: &'s str,
    opts: &CheckOptions,
    brand: Brand<'t>,
) -> (World<'s, 't>, Other<'t>, Base) {
    let mut w = World::open(src, opts.clone(), brand);
    let second = Entry::open(
        "M",
        &[],
        &mut MemoryModules(Default::default()),
        opts.clone(),
    )
    .expect("the entry opens");
    let b = second.builder();
    let first = (
        std::mem::replace(&mut w.entry, second),
        std::mem::replace(&mut w.b, b),
    );
    let _ = w.base();
    let other = Other {
        _entry: std::mem::replace(&mut w.entry, first.0),
        b: std::mem::replace(&mut w.b, first.1),
    };
    let base = w.base();
    (w, other, base)
}

/// `word : Bool ; word = body`, closed in `g`.
fn a_bool<'t>(
    w: &mut World<'_, 't>,
    mut g: Group<'t>,
    base: Base,
    word: &str,
    body: Node,
) -> Result<Built<'t>, Misuse> {
    let (at, own) = (w.at(word, 0), w.name(word, 0));
    let ty = g.global(base.bool_, at);
    g.clause(Lhs::Alias, body, Vec::new(), at);
    g.function(own, ty)
}

/// `word : Bool ; word = true`, by a group of `b`.
fn truth<'t>(
    w: &mut World<'_, 't>,
    b: &mut Builder<'t>,
    base: Base,
    word: &str,
) -> Result<Built<'t>, Misuse> {
    let mut g = b.group(&[], &[]);
    let body = g.constructor_ref(vec![base.tru], w.at(word, 0));
    a_bool(w, g, base, word, body)
}

/// A node is placed in the group that made it and in no other, also where the group in hand has a node
/// at the same place and is its entry's group of the same turn. The handle says `true`, and the node of
/// the group in hand at that place says `false`.
#[test]
fn a_node_of_another_entrys_group_is_refused() {
    held("a_node_of_another_entry", |h, opts, brand| {
        let src = format!("{BASE} a b c");
        let (mut w, mut other, base) = twins(&src, &opts, brand);
        let at = w.at("a", 0);
        let mut theirs = other.b.group(&[], &[]);
        let of_theirs = theirs.constructor_ref(vec![base.tru], at);
        let mut g = w.b.group(&[], &[]);
        let _ = g.constructor_ref(vec![base.fls], at);
        let built = a_bool(&mut w, g, base, "a", of_theirs);
        let came = w.close(built);
        h.case("while the other entry lives", &came, "misuse:OtherGroup");
        // the other entry, its builder and its group are gone, and their memory is free to be given out
        // again: only the handles are left
        let mut theirs = other.b.group(&[], &[]);
        let kept: Vec<Node> = (0..32)
            .map(|_| theirs.constructor_ref(vec![base.tru], at))
            .collect();
        drop((theirs, other));
        for (k, of_theirs) in kept.into_iter().enumerate() {
            let mut g = w.b.group(&[], &[]);
            for _ in 0..32 {
                let _ = g.constructor_ref(vec![base.fls], at);
            }
            let built = a_bool(&mut w, g, base, "b", of_theirs);
            let came = w.close(built);
            h.case(
                &format!("after the other entry is gone, handle {k}"),
                &came,
                "misuse:OtherGroup",
            );
        }
        // (the control: a group's own node)
        let mut second = w.entry.builder();
        let built = truth(&mut w, &mut second, base, "c");
        let came = w.close(built);
        h.case("a group's own node", &came, "admitted");
    });
}

/// What a builder closed is for the entry that made the builder: a group, a `mod _` block and a
/// `where`-function hold global ids, block numbers and a nesting that another entry would read as its own.
#[test]
fn what_another_entrys_builder_closed_is_refused() {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
        let src = format!("{BASE} n a b c d e f g go");
        let (mut w, mut other, base) = twins(&src, &opts, brand);
        let (at, n) = (w.at("n", 0), w.var("n", 0));
        // a closed group
        let built = truth(&mut w, &mut other.b, base, "a").unwrap();
        let came = w.submit(&built);
        h.case("a closed group", &came, "malformed");
        let Came::Back(back) = &came else {
            panic!("it came back")
        };
        h.said(
            "none of its names is entered",
            &back.minted.len().to_string(),
            "",
            "0",
        );
        // module _ (n : Nat), and a group of this entry in it
        let mut hd = other.b.module_group(&[]);
        let ty = hd.global(base.nat, at);
        let block = hd.module_header(vec![named(n, ty)], at).unwrap();
        let mut g = w.b.group(&[], &[&block]);
        let body = g.constructor_ref(vec![base.tru], at);
        let built = a_bool(&mut w, g, base, "b", body);
        let came = w.close(built);
        h.case("a block", &came, "misuse:OtherEntry");
        // c : Bool = go where go : Bool = true
        let go = w.name("go", 0);
        let helper = |b: &mut Builder<'t>| {
            let mut g = b.group(&[], &[]);
            let (ty, body) = (
                g.global(base.bool_, at),
                g.constructor_ref(vec![base.tru], at),
            );
            g.clause(Lhs::Alias, body, Vec::new(), at);
            g.where_function(go, ty).unwrap()
        };
        let mut g = w.b.group(&[], &[]);
        let (own, ty, body) = (
            w.name("c", 0),
            g.global(base.bool_, at),
            g.where_ref(go, at),
        );
        g.clause(Lhs::Alias, body, vec![helper(&mut other.b)], at);
        let built = g.function(own, ty);
        let came = w.close(built);
        h.case("a where-function", &came, "misuse:OtherEntry");
        // the members of one mutual block
        let mut second = w.entry.builder();
        let members = vec![
            truth(&mut w, &mut second, base, "d").unwrap(),
            truth(&mut w, &mut other.b, base, "e").unwrap(),
        ];
        let came = w.close(mutual(&[], members, false));
        h.case(
            "a mutual block of one member of each",
            &came,
            "misuse:OtherEntry",
        );
        let members = vec![truth(&mut w, &mut other.b, base, "e").unwrap()];
        let came = w.close(mutual(&[], members, false));
        h.case("a mutual block of the other's member", &came, "malformed");
        // antt is asked to read a term of the text into the other's group
        let mut g = other.b.group(&[], &[]);
        let scope = GuestScope {
            globals: vec![Import {
                own: Default::default(),
                passes: Default::default(),
                spelling: "Bool".into(),
                global: base.bool_,
                fixity: None,
                public: true,
                unfold: true,
            }],
            ..GuestScope::default()
        };
        let place = w.at("Bool", 0);
        let read = w.entry.term(&mut w.names, &mut g, place, &scope);
        h.said(
            "a term read into the other's group",
            &read.is_ok().to_string(),
            &read.err().map_or(String::new(), |r| r.message.to_string()),
            "false",
        );
        let mut g = w.b.group(&[], &[]);
        let read = w.entry.term(&mut w.names, &mut g, place, &scope);
        h.said(
            "a term read into its own",
            &read.is_ok().to_string(),
            &read.err().map_or(String::new(), |r| r.message.to_string()),
            "true",
        );
        // a closed group, its entry gone
        let built = truth(&mut w, &mut other.b, base, "f").unwrap();
        let helpers: Vec<_> = (0..64).map(|_| helper(&mut other.b)).collect();
        drop(other);
        let came = w.submit(&built);
        h.case("a closed group whose entry is gone", &came, "malformed");
        // Each thing that was kept from that entry is refused by 64 sessions made after the entry is gone.
        // This does not show that what was kept holds a share of the entry's identity and no bare
        // address: with a bare address it passes as well. The unit test `an_identity_is_no_later_owners`
        // (src/tests/build.rs) fails with one, and pins that property.
        let mut refused = [0; 3];
        for kept in helpers {
            let mut later = RecordingSession::on_stack(opts.limits.stack);
            let mut b = later.builder();
            let of_another = |g: &Group<'t>| {
                usize::from(matches!(
                    g.misuse().map(|m| &m.kind),
                    Some(MisuseKind::OtherEntry)
                ))
            };
            let taken = Session::submit(&mut later, &w.names, &built);
            refused[0] += usize::from(taken.refused.is_some());
            refused[1] += of_another(&b.group(&[], &[&block]));
            let mut g = b.group(&[], &[]);
            let body = g.where_ref(go, at);
            g.clause(Lhs::Alias, body, vec![kept], at);
            refused[2] += of_another(&g);
        }
        h.said(
            "the closed group, the block and a where-function, in 64 later recording sessions",
            &format!("{refused:?}"),
            "",
            "[64, 64, 64]",
        );
        // an entry and a recording session that has the entry's rows, either way
        let mut fake = RecordingSession::on_stack(opts.limits.stack);
        for k in 0..w.rows() {
            let row = w.entry.global(GlobalId(k)).expect("a row");
            fake.seed(&row.name, row.kind);
        }
        let mut recording = fake.builder();
        let built = truth(&mut w, &mut recording, base, "g").unwrap();
        let came = w.submit(&built);
        h.case("a recording session's closed group", &came, "malformed");
        let taken = Session::submit(&mut fake, &w.names, &built);
        h.said(
            "the recording session takes its own",
            &taken.refused.is_none().to_string(),
            "",
            "true",
        );
        let built = truth(&mut w, &mut second, base, "g").unwrap();
        let taken = Session::submit(&mut fake, &w.names, &built);
        h.said(
            "and refuses the entry's",
            &taken.refused.is_some().to_string(),
            "",
            "true",
        );
        let came = w.submit(&built);
        h.case("which the entry takes", &came, "admitted");
    }
    held("closed_by_another_entry", test);
}

// ------------------------------------------------------------------------------ hoisting

/// A variable that is left with the group is for whoever takes it to bind. What nobody takes is dropped
/// when the group is closed, and the session refuses the use of a variable that nothing binds.
#[test]
fn a_hoisted_variable_is_bound_by_whoever_takes_it() {
    held("hoisted", |h, opts, brand| {
        let src = format!("{BASE} a b x y z");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let x = w.var("x", 0);
        let came = w.define(("a", 0), |_, g, at| {
            g.hoist(x, at);
            (g.global(base.bool_, at), g.local(x, at))
        });
        h.case("left with the group, bound by nobody", &came, "malformed");
        // b : Bool → Bool → Bool ; b = λ y z. y
        let (y, z) = (w.var("y", 0), w.var("z", 0));
        let came = w.define(("b", 0), |w, g, at| {
            let (at_y, at_z) = (w.at("y", 0), w.at("z", 0));
            let body = g.local(y, at);
            g.hoist(y, at_y);
            g.hoist(z, at_z);
            let left = g.hoisted();
            assert_eq!(left, [(y, at_y), (z, at_z)]);
            assert!(g.hoisted().is_empty());
            let binds = left.into_iter().map(|(x, _)| LamBind::Name(x)).collect();
            let lam = g.lam(binds, body, at);
            let [first, second, cod] = [(); 3].map(|()| g.global(base.bool_, at));
            let cod = arrow(g, second, cod, at);
            (arrow(g, first, cod, at), lam)
        });
        h.case("taken in the order left, and bound", &came, "admitted");
    });
}

// ------------------------------------------------------------------------------ whose a name is

/// `word : Type 1 ; word = Type 0`, its name minted in `names`.
fn a_type<'t>(names: &mut NameTable<'_, 't>, b: &mut Builder<'t>, word: &str) -> Built<'t> {
    let at = place(names.source(), word, 0);
    let own = names.name(&nm(word), at).unwrap();
    let mut g = b.group(&[], &[]);
    let (ty, body) = (g.universe(Level::num(1), at), g.universe(Level::num(0), at));
    g.clause(Lhs::Alias, body, Vec::new(), at);
    g.function(own, ty).unwrap()
}

/// One name table may serve several entries and recording sessions: the names are the table's, and each
/// entry reads them there.
#[test]
fn one_name_table_serves_many_entries() {
    held("one_table", |h, opts, brand| {
        let src = format!("{BASE} a");
        let open = || {
            Entry::open(
                "M",
                &[],
                &mut MemoryModules(Default::default()),
                opts.clone(),
            )
            .expect("the entry opens")
        };
        let mut names = NameTable::new(&src, brand);
        let (mut one, mut two) = (open(), open());
        for (what, entry) in [("one entry", &mut one), ("a second entry", &mut two)] {
            let built = a_type(&mut names, &mut entry.builder(), "a");
            h.case(what, &Came::Back(entry.submit(&names, &built)), "admitted");
        }
        let mut fake = RecordingSession::on_stack(opts.limits.stack);
        let built = a_type(&mut names, &mut fake.builder(), "a");
        h.said(
            "a recording session",
            &(Session::submit(&mut fake, &names, &built).refused.is_none()).to_string(),
            "",
            "true",
        );
    });
}

#[test]
fn a_hole_is_not_admitted_without_the_option() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} a b");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let came = w.define(("a", 0), |_, g, at| {
            (g.global(base.bool_, at), g.hole(None, None, at))
        });
        h.case("a hole as the body", &came, "has-holes");
        let a = World::first_id(&came);
        let came = w.define(("b", 0), |_, g, at| {
            (g.global(base.bool_, at), g.global(a, at))
        });
        h.case("a use of it", &came, "skipped:DependsOnUnadmitted");
        let fin = w.finish();
        h.said(
            "the kernel holds nothing by its type alone",
            &antt_elab::session::trust_but_for_idle_axioms(&fin.globals)
                .assumed
                .len()
                .to_string(),
            "",
            "0",
        );
        h.said(
            "the kernel does not hold it",
            &kernel_def(&fin, "M.a"),
            "",
            "(the kernel holds no M.a)",
        );
    }
    held("hole", test);
}

#[test]
fn one_built_submitted_twice() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} same");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let mut g = w.b.group(&[], &[]);
        let (at, own) = (w.at("same", 0), w.name("same", 0));
        let ty = g.global(base.bool_, at);
        let body = g.constructor_ref(vec![base.tru], at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let built = g.function(own, ty).unwrap();
        let came = w.submit(&built);
        h.case("the first submission", &came, "admitted");
        let came = w.submit(&built);
        h.case(
            "the same Built submitted again",
            &came,
            "rejected:DuplicateDefinition",
        );
    }
    held("twice", test);
}

/// The names of the kernel's definitions that begin with `prefix`, in the order of their ids.
fn kernel_names(fin: &Finished, prefix: &str) -> String {
    (fin.globals.defs().iter().flatten())
        .filter(|d| d.name.starts_with(prefix))
        .map(|d| &*d.name)
        .collect::<Vec<_>>()
        .join(" ")
}

/// `name : Bool ; name = go where go : Bool = true`, or with `go : Bool` as the body of `name : Nat`, which
/// the kernel refuses after it has taken `go`.
fn with_a_helper<'t>(w: &mut World<'_, 't>, base: Base, nth: usize, well_typed: bool) -> Built<'t> {
    let (at, own, go) = (w.at("h", nth), w.name("h", nth), w.name("go", nth));
    let mut g = w.b.group(&[], &[]);
    let (ty, body) = (
        g.global(base.bool_, at),
        g.constructor_ref(vec![base.tru], at),
    );
    g.clause(Lhs::Alias, body, Vec::new(), at);
    let go_fn = g.where_function(go, ty).unwrap();
    let mut g = w.b.group(&[], &[]);
    let ty = g.global(if well_typed { base.bool_ } else { base.nat }, at);
    let body = g.where_ref(go, at);
    g.clause(Lhs::Alias, body, vec![go_fn], at);
    g.function(own, ty).unwrap()
}

/// A group goes into the kernel whole or not at all. Submitted a second time it is
/// rejected for its name, and its helper is not admitted again under another name.
#[test]
fn a_group_submitted_twice_leaves_its_helper_once() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} h go");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let built = with_a_helper(&mut w, base, 0, true);
        let came = w.submit(&built);
        h.case("the first submission", &came, "admitted");
        let came = w.submit(&built);
        h.case("the second", &came, "rejected:DuplicateDefinition");
        let fin = w.finish();
        h.said(
            "what the kernel holds of it",
            &kernel_names(&fin, "M.h"),
            "",
            "M.h.@where.go M.h",
        );
    }
    held("twice_with_a_helper", test);
}

/// A rejected group leaves nothing in the kernel, so the same names can be submitted again, mended.
#[test]
fn a_rejected_group_leaves_nothing_and_can_be_submitted_again() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} h go h go");
        let mut w = World::open(&src, opts, brand);
        let base = w.base();
        let ill = with_a_helper(&mut w, base, 0, false);
        let came = w.submit(&ill);
        h.said(
            "the ill-typed group",
            &turned_away(&came),
            &words(&came),
            "true",
        );
        let mended = with_a_helper(&mut w, base, 1, true);
        let came = w.submit(&mended);
        h.case("the same names, mended", &came, "admitted");
        let fin = w.finish();
        h.said(
            "what the kernel holds of them",
            &kernel_names(&fin, "M.h"),
            "",
            "M.h.@where.go M.h",
        );
    }
    held("rejected_then_mended", test);
}

#[test]
fn a_mutual_block_of_nothing_or_of_a_record() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = format!("{BASE} R");
        let mut w = World::open(&src, opts, brand);
        let _ = w.base();
        let came = w.close(mutual(&[], Vec::new(), false));
        println!(
            "VERDICT mutual | no member | {} | {}",
            verdict(&came),
            words(&came)
        );
        h.said(
            "no panic",
            &(verdict(&came) != "panic").to_string(),
            "",
            "true",
        );
        let mut g = w.b.group(&[], &[]);
        let (at, r) = (w.at("R", 0), w.name("R", 0));
        let ty = g.universe(Level::num(0), at);
        let rec = g.record(r, Vec::new(), ty).unwrap();
        let came = w.close(mutual(&[], vec![rec], false));
        h.case("a record as a member", &came, "malformed");
    }
    held("mutual", test);
}

// ------------------------------------------------------------------------------ records

/// One run that records: Bool, then `f` twice (the second is refused by the kernel, its row unadmitted),
/// a use of a private and of a lifted row of Prim.Axiom's, and `use = f`, by the first or the second id.
fn recorded<'t>(
    brand: Brand<'t>,
    opts: CheckOptions,
    earlier: &[&[u8]],
    second_f: bool,
) -> (Vec<String>, Vec<Vec<u8>>) {
    let src = format!("{BASE} f f private use");
    let mut lib = MemoryModules(Default::default());
    let records = Records { earlier };
    let entry = Entry::open_recording("M", &[], &mut lib, opts, records).expect("the entry opens");
    let mut w = World::over(&src, entry, brand);
    let base = w.base();
    let mut out = Vec::new();
    let mut fs = Vec::new();
    for k in 0..2 {
        let came = w.define(("f", k), |_, g, at| {
            (
                g.global(base.bool_, at),
                g.constructor_ref(vec![base.tru], at),
            )
        });
        fs.push(World::first_id(&came));
        out.push(format!("f#{k}={}", verdict(&came)));
    }
    let empty = w.row("Empty", |e| e.site.file == AXIOM_FILE);
    let came = w.define(("private", 0), |_, g, at| {
        (g.universe(Level::num(0), at), g.global(empty, at))
    });
    let reused = |c: &Came<'t>| match c {
        Came::Back(s) => s.reports.iter().all(|r| r.reused),
        _ => false,
    };
    out.push(format!(
        "private={} reused={}",
        verdict(&came),
        reused(&came)
    ));
    let f = fs[usize::from(second_f)];
    let came = w.define(("use", 0), |_, g, at| {
        (g.global(base.bool_, at), g.global(f, at))
    });
    out.push(format!("use={} reused={}", verdict(&came), reused(&came)));
    let fin = w.finish();
    let packs = (fin.records.into_iter())
        .map(|r| r.bytes.expect("the pack reads back"))
        .collect();
    (out, packs)
}

#[test]
fn a_use_of_an_unadmitted_row_is_skipped_with_and_without_the_records_of_its_admitted_namesake() {
    held("records", |h, opts, _| {
        let (first, packs) = branded(|brand| recorded(brand, opts.clone(), &[], false));
        println!("VERDICT records | run 1, no records, use = the FIRST f | {first:?} |");
        h.said(
            "run 1: the use of the first f",
            &first[3],
            "",
            "use=admitted reused=false",
        );
        let slices: Vec<&[u8]> = packs.iter().map(|p| &p[..]).collect();
        let (again, _) = branded(|brand| recorded(brand, opts.clone(), &slices, false));
        println!("VERDICT records | run 2, run 1's records, the same groups | {again:?} |");
        let (fresh, _) = branded(|brand| recorded(brand, opts.clone(), &[], true));
        println!("VERDICT records | no records, use = the SECOND f (unadmitted) | {fresh:?} |");
        let (other, _) = branded(|brand| recorded(brand, opts, &slices, true));
        println!(
            "VERDICT records | run 1's records, use = the SECOND f (unadmitted) | {other:?} |"
        );
        h.said(
            "a use of a private row is installed from its record",
            &again[2],
            "",
            "private=admitted reused=true",
        );
        for (what, run) in [("without records", &fresh), ("with run 1's", &other)] {
            h.said(
                &format!("the use of the second f, {what}"),
                &run[3],
                "",
                "use=skipped:DependsOnUnadmitted reused=false",
            );
        }
    });
}

/// Declared names are scoped to the module: two modules of one entry each declare `six`, a data type
/// `Inv` and its constructor `mk`, and a third module uses all of them by their ids.
#[test]
fn two_modules_of_one_entry_each_declare_the_same_names() {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
        let src = "six Inv mk six Inv mk a b c d e six";
        let mut lib = MemoryModules(Default::default());
        let entry = Entry::open("F.Facts", &[], &mut lib, opts).expect("the entry opens");
        let mut w = World::over(src, entry, brand);
        let mut ids = Vec::new();
        for (nth, module) in ["F.Facts", "G.Facts"].iter().enumerate() {
            if nth > 0 {
                w.entry.next_module(module).unwrap();
            }
            // six : Type (1 + nth) ; six = Type nth
            let up = nth as u32;
            let came = w.define(("six", nth), |_, g, at| {
                (
                    g.universe(Level::num(1 + up), at),
                    g.universe(Level::num(up), at),
                )
            });
            h.case(&format!("{module}: six"), &came, "admitted");
            if let Came::Back(s) = &came {
                h.said("its report names it", &s.reports[0].name, "", "six");
            }
            let six = World::first_id(&came);
            // data Inv : Type 0 where mk : Inv
            let mut g = w.b.group(&[], &[]);
            let (at, d, c) = (w.at("Inv", nth), w.name("Inv", nth), w.name("mk", nth));
            let ty = g.sibling(d, at);
            g.constructor_decl(&[c], ty);
            let ty = g.universe(Level::num(0), at);
            let built = g.data(d, Vec::new(), ty);
            let came = w.close(built);
            h.case(&format!("{module}: data Inv, mk"), &came, "admitted");
            let made = World::admitted(came);
            ids.push((six, made[0], made[1]));
        }
        // (the control: a second `six` in the module that has one)
        let came = w.define(("six", 2), |_, g, at| {
            (g.universe(Level::num(1), at), g.universe(Level::num(0), at))
        });
        h.case(
            "G.Facts: a second six",
            &came,
            "rejected:DuplicateDefinition",
        );
        h.said(
            "a module begun before cannot be begun again",
            &w.entry.next_module("F.Facts").is_err().to_string(),
            "",
            "true",
        );
        w.entry.next_module("Use").unwrap();
        let ((six_f, inv_f, mk_f), (six_g, inv_g, mk_g)) = (ids[0], ids[1]);
        for (word, ty, body, expected) in [
            ("a", 1, six_f, "admitted"),
            ("b", 2, six_g, "admitted"),
            ("c", 1, six_g, "rejected:TypeMismatch"),
        ] {
            let came = w.define((word, 0), |_, g, at| {
                (g.universe(Level::num(ty), at), g.global(body, at))
            });
