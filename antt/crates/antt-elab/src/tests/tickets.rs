// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a host builds stands at tickets ([`NameTable::place`]): places that antt gives out for the host's own handles, stores
//! and hands back, and never reads.

use crate::ast::{BinderKind, GlobalId};
use crate::build::{
    ArgPat, Argument, Bind, Builder, Case, LamBind, Level, Lhs, Node, Pat, PatHead, Var,
};
use crate::fmt::FmtScope;
use crate::names::NameTable;
use crate::plugin::{
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
};
use crate::session::entry::{Entry, Finished, GuestScope, Records};
use crate::session::{
    Cache, CheckOptions, Child, MemoryModules, ModuleOrigin, NoModules, Placed, Status,
    check_modules,
};
use crate::span::{Handle, Span};
use std::sync::Arc;

const BY: &str = "this test";

/// Where the parts of [`Host::by_an_elim`]'s function stand.
#[derive(Clone, Copy)]
struct Places {
    /// all but the following
    at: Span,
    /// the `elim` itself
    elim: Span,
    /// the name of the first case's constructor
    case: Span,
    /// the arrow of the signature
    marker: Span,
    /// the function's name in its clause
    head: Span,
    /// the inner link, `k m`, of the second case's `k m m`
    inner: Span,
}

impl Places {
    fn all(at: Span) -> Places {
        Places {
            at,
            elim: at,
            case: at,
            marker: at,
            head: at,
            inner: at,
        }
    }
}

/// A test's host over no text: all that it builds stands at tickets.
struct Host {
    entry: Entry<'static>,
    names: NameTable<'static, 'static>,
    b: Builder<'static>,
}

impl Host {
    /// `earlier`: the packs of records that an earlier host finished with.
    fn new(earlier: &[&[u8]]) -> Host {
        Host::over("", earlier)
    }

    /// [`Host::new`] in a run that allows holes.
    fn allowing_holes(earlier: &[&[u8]]) -> Host {
        Host::with("", true, earlier)
    }

    /// [`Host::new`] over `text`, which an author wrote.
    fn over(text: &'static str, earlier: &[&[u8]]) -> Host {
        Host::with(text, false, earlier)
    }

    fn with(text: &'static str, allow_holes: bool, earlier: &[&[u8]]) -> Host {
        let opts = CheckOptions {
            allow_holes,
            ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
        };
        let records = Records { earlier };
        let entry =
            Entry::open_recording("Main", &[], &mut NoModules, opts, records).expect("opens");
        Host {
            b: entry.builder(),
            names: NameTable::unbranded(text),
            entry,
        }
    }

    /// `name : Type of`, `name = Type 0`, all of it at `at`. Says whether it was admitted, and whether from a record.
    fn define(&mut self, name: &str, of: u32, at: Span) -> (bool, bool) {
        let mut g = self.b.group(&[], &[]);
        let (ty, body) = (
            g.universe(Level::num(of), at),
            g.universe(Level::num(0), at),
        );
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let name = self.names.given(&super::nm(name), BY, at).expect("a name");
        let out = (self.entry).submit(&self.names, &g.function(name, ty).expect("closes"));
        assert!(out.refused.is_none(), "{:?}", out.refused);
        let admitted = out.reports.iter().all(|d| d.status == Status::Admitted);
        (admitted, out.installed)
    }

    fn finish(self) -> Finished {
        self.entry.finish(&self.names)
    }

    /// `data N : Type 0 where zero : N; suc : N → N`, and `k : N → N → N`, `k = λ a b. a`, all of it at `at`. Returns the four ids.
    fn numbers(&mut self, at: Span) -> [GlobalId; 4] {
        let mut g = self.b.group(&[], &[]);
        let mut name = |text: &str| self.names.given(&super::nm(text), BY, at).expect("a name");
        let (n, zero, suc) = (name("N"), name("zero"), name("suc"));
        let own = g.sibling(n, at);
        g.constructor_decl(&[zero], own);
        let (ty, cod) = (g.sibling(n, at), g.sibling(n, at));
        let kind = BinderKind::Explicit;
        let marker = at;
        let arrow = g.pi(vec![Bind::Domain { kind, ty, marker }], cod, at);
        g.constructor_decl(&[suc], arrow);
        let ty = g.universe(Level::num(0), at);
        let data = g.data(n, Vec::new(), ty).expect("closes");
        let out = self.entry.submit(&self.names, &data);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        let [n, zero, suc] = [n, zero, suc].map(|name| {
            let minted = out.minted.iter().find(|(m, _)| *m == name);
            minted.expect("declared").1
        });
        let mut g = self.b.group(&[], &[]);
        let arrow = |g: &mut crate::build::Group<'static>, cod: Node| {
            let ty = g.global(n, at);
            g.pi(vec![Bind::Domain { kind, ty, marker }], cod, at)
        };
        let cod = g.global(n, at);
        let cod = arrow(&mut g, cod);
        let ty = arrow(&mut g, cod);
        let mut var =
            |hint: &str| Var::generated(&mut self.names, &super::nm(hint), BY, at).expect("a hint");
        let (a, b) = (var("a"), var("b"));
        let body = g.local(a, at);
        let body = g.lam(vec![LamBind::Name(a), LamBind::Name(b)], body, at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let k = self.names.given(&super::nm("k"), BY, at).expect("a name");
        let out = (self.entry).submit(&self.names, &g.function(k, ty).expect("closes"));
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert!(out.reports.iter().all(|d| d.status == Status::Admitted));
        [n, zero, suc, out.minted[0].1]
    }

    /// `name : N → N`, `name x = elim x [ zero ↦ zero | suc m ↦ k m m ]`, its parts where `places` says. Says whether it was admitted, and
    /// whether from a record.
    fn by_an_elim(
        &mut self,
        name: &str,
        [n, zero, suc, k]: [GlobalId; 4],
        places: Places,
    ) -> (bool, bool) {
        let Places {
            at,
            elim: elim_at,
            case: case_at,
            marker,
            head,
            inner,
        } = places;
        let mut g = self.b.group(&[], &[]);
        let (ty, cod) = (g.global(n, at), g.global(n, at));
        let kind = BinderKind::Explicit;
        let ty = g.pi(vec![Bind::Domain { kind, ty, marker }], cod, at);
        let mut var =
            |hint: &str| Var::generated(&mut self.names, &super::nm(hint), BY, at).expect("a hint");
        let (x, m) = (var("x"), var("m"));
        let cases = vec![
            Case {
                con: PatHead::Con(vec![zero]),
                at: case_at,
                pats: Vec::new(),
                body: g.constructor_ref(vec![zero], at),
            },
            Case {
                con: PatHead::Con(vec![suc]),
                at,
                pats: vec![ArgPat::explicit(Pat::var(m))],
                body: {
                    let (k, first, second) = (g.global(k, at), g.local(m, at), g.local(m, at));
                    let link = g.app(k, Argument::Explicit(first), inner);
                    g.app(link, Argument::Explicit(second), at)
                },
            },
        ];
        let scrutinee = g.local(x, at);
        let body = g.elim(Some(scrutinee), Vec::new(), cases, elim_at);
        let lhs = Lhs::Patterns {
            pats: vec![ArgPat::explicit(Pat::var(x))],
            head_parts: vec![head],
        };
        g.clause(lhs, body, Vec::new(), at);
        let name = self.names.given(&super::nm(name), BY, at).expect("a name");
        let out = (self.entry).submit(&self.names, &g.function(name, ty).expect("closes"));
        assert!(out.refused.is_none(), "{:?}", out.refused);
        let internal = |it: &crate::report::Note| it.kind == crate::report::NoteKind::Internal;
        assert!(
            !out.reports.iter().any(|d| d.noted.iter().any(internal)),
            "{:?}",
            out.reports
        );
        let admitted = out.reports.iter().all(|d| d.status == Status::Admitted);
        (admitted, out.installed)
    }
}

/// No text writes a motive on an `elim` that names no scrutinee, so no host builds one: it is a misuse, with one motive or with two. If it could be written, this one would read
/// `f : N → N`, `f = elim as (λ x. N) [ zero ↦ zero | suc m ↦ m ]`. With no motive it is a text's `elim [ … ]`, and is admitted. (Guards against a known fault, in which one motive was taken, and the
/// function admitted; the print of its whole module did not parse.)
#[test]
fn a_built_elim_that_names_no_scrutinee_takes_no_motive() {
    for motives in [0, 1, 2] {
        let mut h = Host::new(&[]);
        let at = h.names.place(Handle(7));
        let [n, zero, suc, _] = h.numbers(at);
        let mut g = h.b.group(&[], &[]);
        let (ty, cod) = (g.global(n, at), g.global(n, at));
        let (kind, marker) = (BinderKind::Explicit, at);
        let ty = g.pi(vec![Bind::Domain { kind, ty, marker }], cod, at);
        let mut var =
            |hint: &str| Var::generated(&mut h.names, &super::nm(hint), BY, at).expect("a hint");
        let m = var("m");
        let mut written = Vec::new();
        for _ in 0..motives {
            let (x, body) = (var("x"), g.global(n, at));
            written.push(g.lam(vec![LamBind::Name(x)], body, at));
        }
        let cases = vec![
            Case {
                con: PatHead::Con(vec![zero]),
                at,
                pats: Vec::new(),
                body: g.constructor_ref(vec![zero], at),
            },
            Case {
                con: PatHead::Con(vec![suc]),
                at,
                pats: vec![ArgPat::explicit(Pat::var(m))],
                body: g.local(m, at),
            },
        ];
        let body = g.elim(None, written, cases, at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let name = h.names.given(&super::nm("f"), BY, at).expect("a name");
        let built = g.function(name, ty);
        if motives > 0 {
            let said = built.expect_err("a misuse").to_string();
            assert!(
                said.contains("an `elim` with a motive and nothing that it eliminates"),
                "{said}"
            );
            continue;
        }
        let out = (h.entry).submit(&h.names, &built.expect("closes"));
        assert!(out.refused.is_none(), "{:?}", out.refused);
        let errors: Vec<_> = out.reports.iter().flat_map(|d| &d.errors).collect();
        let admitted = out.reports.iter().all(|d| d.status == Status::Admitted);
        assert!(admitted && errors.is_empty(), "{errors:?}");
    }
}

/// What stands at a ticket is checked like anything else, and what is said of it is said at the ticket: the report hands back the host's own
/// handle, as data and in the JSON, and invents no line and column.
#[test]
fn what_is_said_of_what_a_host_built_is_said_at_its_handle() {
    let mut h = Host::new(&[]);
    let (good, bad) = (
        h.names.place(Handle(70)),
        h.names.place(Handle(4_000_000_000)),
    );
    assert_ne!(good, bad);
    assert!(h.names.is_a_place(good) && !h.names.holds(good));
    assert!(h.define("good", 1, good).0);
    // (`Type 0` is no element of `Type 0`)
    assert!(!h.define("bad", 0, bad).0);
    let fin = h.finish();
    let report = &fin.report;
    assert_eq!(report.handles, [Handle(70), Handle(4_000_000_000)]);
    let [first, second] = &report.decls[..] else {
        panic!("two declarations: {:?}", report.decls);
    };
    assert_eq!(
        (first.name.as_str(), report.placed(first.span)),
        ("good", Placed::Host(Handle(70)))
    );
    let error = second.errors.first().expect("it is refused");
    assert_eq!(
        report.placed(error.span),
        Placed::Host(Handle(4_000_000_000))
    );
    let lines = crate::span::LineMap::new(&report.src);
    assert_eq!(
        crate::report::span_json("Main", &report.src, &lines, &report.handles, error.span),
        serde_json::json!({"file": "Main", "handle": 4_000_000_000u32})
    );
    let rendered = error.render(&report.src);
    assert!(rendered.starts_with(&*error.kind.name()), "{rendered}");
    // (a range of the text, and no place at all, are told from it)
    assert_eq!(report.placed(Span::new(2, 5)), Placed::Text(2..5));
    assert_eq!(report.placed(Span::default()), Placed::Nowhere);
}

/// A ticket that the table did not give out is no place: the group is refused as malformed, as one at bytes outside the text is.
#[test]
fn a_ticket_that_was_not_given_out_is_no_place() {
    let mut h = Host::new(&[]);
    let given = h.names.place(Handle(1));
    let not_given = Span::ticket(1).expect("a ticket");
    assert!(!h.names.is_a_place(not_given));
    assert!(h.names.given(&super::nm("x"), BY, not_given).is_err());
    let mut g = h.b.group(&[], &[]);
    let (ty, body) = (
        g.universe(Level::num(1), given),
        g.universe(Level::num(0), not_given),
    );
    g.clause(Lhs::Alias, body, Vec::new(), given);
    let name = h.names.given(&super::nm("x"), BY, given).expect("a name");
    let out = h
        .entry
        .submit(&h.names, &g.function(name, ty).expect("closes"));
    let refused = out.refused.expect("malformed");
    assert!(
        refused
            .message
            .finding()
            .contains("is none that the table has given out"),
        "{refused:?}"
    );
}

/// A record goes by which of a group's nodes stands at which of the group's OWN tickets, and not by the numbers that the table happened to give
/// them, nor by the handles. So a group that is built again after more or fewer tickets, under other handles, is installed from its
/// record; and its report then stands at this run's tickets, with this run's handles.
#[test]
fn a_record_is_installed_at_this_runs_tickets() {
    let mut first = Host::new(&[]);
    let at = first.names.place(Handle(10));
    assert_eq!(first.define("x", 1, at), (true, false));
    let first = first.finish();
    let pack = first.records[0].bytes.as_ref().expect("a pack");
    assert_eq!(first.records[0].made, 1);

    let mut again = Host::new(&[pack]);
    for k in 0..3 {
        again.names.place(Handle(k));
    }
    let at = again.names.place(Handle(99));
    assert_eq!(again.define("x", 1, at), (true, true));
    let again = again.finish();
    assert_eq!(again.report.decls[0].span, at);
    assert_eq!(
        again.report.placed(again.report.decls[0].span),
        Placed::Host(Handle(99))
    );

    // (with its type at a ticket of its own the group is another)
    let mut other = Host::new(&[pack]);
    let (at, ty_at) = (other.names.place(Handle(10)), other.names.place(Handle(11)));
    let mut g = other.b.group(&[], &[]);
    let (ty, body) = (
        g.universe(Level::num(1), ty_at),
        g.universe(Level::num(0), at),
    );
    g.clause(Lhs::Alias, body, Vec::new(), at);
    let name = other.names.given(&super::nm("x"), BY, at).expect("a name");
    let out = other
        .entry
        .submit(&other.names, &g.function(name, ty).expect("closes"));
    assert!(out.refused.is_none() && !out.installed);
}

/// A function by clauses on constructors, and one by an `elim` on a variable, compile at tickets as they do in a text: the clause compiler quotes
/// the source in its hints and messages, and there is none to quote.
#[test]
fn clauses_and_an_elim_at_tickets_are_compiled() {
    let mut h = Host::new(&[]);
    let at = h.names.place(Handle(1));
    let ids @ [n, zero, suc, _] = h.numbers(at);
    // pr : N → N; pr zero = zero; pr (suc m) = m
    let mut g = h.b.group(&[], &[]);
    let (ty, cod) = (g.global(n, at), g.global(n, at));
    let (kind, marker) = (BinderKind::Explicit, at);
    let ty = g.pi(vec![Bind::Domain { kind, ty, marker }], cod, at);
    let on_zero = g.pat_con(PatHead::Con(vec![zero]), Vec::new(), at);
    let body = g.constructor_ref(vec![zero], at);
    let lhs = |pat| Lhs::Patterns {
        pats: vec![ArgPat::explicit(pat)],
        head_parts: vec![at],
    };
    g.clause(lhs(on_zero), body, Vec::new(), at);
    let m = Var::generated(&mut h.names, &super::nm("m"), BY, at).expect("a hint");
    let on_suc = g.pat_con(
        PatHead::Con(vec![suc]),
        vec![ArgPat::explicit(Pat::var(m))],
        at,
    );
    let body = g.local(m, at);
    g.clause(lhs(on_suc), body, Vec::new(), at);
    let pr = h.names.given(&super::nm("pr"), BY, at).expect("a name");
    let out = h
        .entry
        .submit(&h.names, &g.function(pr, ty).expect("closes"));
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let said: Vec<_> = (out.reports.iter())
        .map(|d| (&d.name, d.status, &d.errors))
        .collect();
    assert!(
        out.reports.iter().all(|d| d.status == Status::Admitted),
        "{said:?}"
    );
    // (with a ticket for the `elim` and one for a case's constructor, too)
    let (elim_at, case_at) = (h.names.place(Handle(2)), h.names.place(Handle(3)));
    assert!(h.by_an_elim("one", ids, Places::all(at)).0);
    let three = Places {
        elim: elim_at,
        case: case_at,
        ..Places::all(at)
    };
    assert!(h.by_an_elim("three", ids, three).0);
}

/// Two groups of one tree whose nodes stand at the group's tickets otherwise are two groups to the cache: a report of the one, installed for
/// the other, would hand back the wrong handles. Also where only HOW MANY nodes stand at each ticket differs, and where the one place that
/// differs is one that no key of a text needs, since the text fixes it.
#[test]
fn a_record_goes_by_which_node_stands_at_which_ticket() {
    // (the tickets 0 and 1, and the numbers at ticket 0)
    a_record_goes_by_which_node_stands_where(|earlier| {
        let mut h = Host::new(earlier);
        let (a, b) = (h.names.place(Handle(0)), h.names.place(Handle(1)));
        let ids = h.numbers(a);
        (h, ids, a, b)
    });
}

/// So it is where a host asks for no ticket, and places what it builds at ranges of its text: the text does not say which node stands at which.
#[test]
fn a_record_goes_by_which_node_stands_at_which_range_of_a_hosts_text() {
    a_record_goes_by_which_node_stands_where(|earlier| {
        let mut h = Host::over("ab", earlier);
        let (a, b) = (Span::new(0, 1), Span::new(1, 2));
        let ids = h.numbers(a);
        (h, ids, a, b)
    });
}

/// Under a host's table with no ticket, too, a group that moves as a whole keeps its key: its places are counted from where it begins. And a
/// place that is "nowhere", where only an error would be reported, does not stretch the group's text back to the file's first byte.
#[test]
fn a_hosts_group_that_moves_as_a_whole_keeps_its_record() {
    let run = |text: &'static str, earlier: &[&[u8]]| {
        let mut h = Host::over(text, earlier);
        let from = text.find("ab").expect("there");
        let (a, b) = (Span::new(from, from + 1), Span::new(from + 1, from + 2));
        let ids = h.numbers(a);
        let places = Places {
            elim: b,
            marker: Span::default(),
            head: Span::default(),
            ..Places::all(a)
        };
        let came = h.by_an_elim("f", ids, places);
        (came, h.finish())
    };
    let (came, first) = run("ab", &[]);
    assert_eq!(came, (true, false));
    let pack = first.records[0].bytes.as_ref().expect("a pack");
    assert_eq!(run("-- above\n\nab", &[pack]).0, (true, true));
}

/// A record goes by what the core is told of a node beside its form: whether an author wrote it, and whether a λ goes on in the next.
#[test]
fn a_record_goes_by_who_made_a_node() {
    let run = |(read, one_lambda): (bool, bool), earlier: &[&[u8]]| {
        let (mut h, at) = (Host::over("zero", earlier), Span::new(0, 4));
        let [n, zero, ..] = h.numbers(at);
        let mut g = h.b.group(&[], &[]);
        let mut ty = g.global(n, at);
        for _ in 0..2 {
            let (kind, cod, marker) = (BinderKind::Explicit, ty, at);
            let of = g.global(n, at);
            ty = g.pi(
                vec![Bind::Domain {
                    kind,
                    ty: of,
                    marker,
                }],
                cod,
                at,
            );
        }
        let scope = GuestScope {
            globals: vec![crate::scope::Import::lent(&super::nm("zero"), zero, None)],
            ..Default::default()
        };
        let mut body = match read {
            true => (h.entry.term(&mut h.names, &mut g, at, &scope)).expect("it reads"),
            false => g.constructor_ref(vec![zero], at),
        };
        let [a, b] = ["a", "b"].map(|x| {
            LamBind::Name(Var::generated(&mut h.names, &super::nm(x), BY, at).expect("a hint"))
        });
        if one_lambda {
            body = g.lam(vec![a, b], body, at);
        } else {
            body = g.lam(vec![b], body, at);
            body = g.lam(vec![a], body, at);
        }
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let name = h.names.given(&super::nm("f"), BY, at).expect("a name");
        let out = (h.entry).submit(&h.names, &g.function(name, ty).expect("closes"));
        (out.installed, h.finish())
    };
    let all = [(true, true), (false, true), (true, false), (false, false)];
    for first in all {
        let made = run(first, &[]).1;
        let pack = made.records[0].bytes.as_ref().expect("a pack");
        for then in all {
            assert_eq!(run(then, &[pack]).0, first == then, "{first:?} {then:?}");
        }
    }
}

/// `host`: a host with the packs that it is given, the numbers' ids, and two places.
fn a_record_goes_by_which_node_stands_where(
    host: impl Fn(&[&[u8]]) -> (Host, [GlobalId; 4], Span, Span),
) {
    let as_first = |a: Span, b: Span| Places {
        elim: b,
        ..Places::all(a)
    };
    let (mut first, ids, a, b) = host(&[]);
    assert_eq!(first.by_an_elim("f", ids, as_first(a, b)), (true, false));
    let first = first.finish();
    let pack = first.records[0].bytes.as_ref().expect("a pack");
    // as it was: installed
    let (mut same, ids, a, b) = host(&[pack]);
    assert_eq!(same.by_an_elim("f", ids, as_first(a, b)), (true, true));
    // one place more at the other ticket: the same two tickets, met first in the same order
    type Moves = fn(Places, Span) -> Places;
    let moves: [(&str, Moves); 4] = [
        ("a case's constructor", |p, case| Places { case, ..p }),
        ("an arrow", |p, marker| Places { marker, ..p }),
        ("the clause's head", |p, head| Places { head, ..p }),
        ("an inner application", |p, inner| Places { inner, ..p }),
    ];
    for (what, moved) in moves {
        let (mut other, ids, a, b) = host(&[pack]);
        let places = moved(as_first(a, b), b);
        assert_eq!(other.by_an_elim("f", ids, places), (true, false), "{what}");
    }
}

/// A goal at a ticket goes through a record: installed, it stands at this run's ticket, under this run's handle.
#[test]
fn a_goal_at_a_ticket_comes_back_from_a_record() {
    let run = |spare: u32, earlier: &[&[u8]]| {
        let mut h = Host::allowing_holes(earlier);
        (0..spare).for_each(|k| _ = h.names.place(Handle(k)));
        let (at, hole_at) = (h.names.place(Handle(60)), h.names.place(Handle(61)));
        let mut g = h.b.group(&[], &[]);
        let (ty, body) = (g.universe(Level::num(1), at), g.hole(None, None, hole_at));
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let name = h.names.given(&super::nm("open"), BY, at).expect("a name");
        let out = h
            .entry
            .submit(&h.names, &g.function(name, ty).expect("closes"));
        assert!(out.refused.is_none(), "{:?}", out.refused);
        (out.installed, hole_at, h.finish())
    };
    let (installed, hole_at, first) = run(0, &[]);
    let goals = |fin: &Finished| -> Vec<Span> {
        (fin.report.decls.iter().flat_map(|d| &d.goals))
            .map(|g| g.span)
            .collect()
    };
    assert_eq!((installed, goals(&first)), (false, vec![hole_at]));
    assert_eq!(first.records[0].made, 1, "{:?}", first.report.group_records);
    let pack = first.records[0].bytes.as_ref().expect("a pack");
    let (installed, hole_at, again) = run(5, &[pack]);
    assert_eq!((installed, goals(&again)), (true, vec![hole_at]));
    assert_eq!(again.report.placed(hole_at), Placed::Host(Handle(61)));
}

/// What a host like Rattle builds as a rule: a function whose name and signature stand at tickets, and whose body an author wrote. Ranges of the
/// text and tickets then stand in one tree. It is admitted, it gets a record, and the record is installed where the text has moved and
/// the tickets are others.
#[test]
fn a_written_body_under_a_built_signature() {
    let run = |text: &'static str, spare: u32, earlier: &[&[u8]]| {
        let mut h = Host::over(text, earlier);
        (0..spare).for_each(|k| _ = h.names.place(Handle(k)));
        let at = h.names.place(Handle(50));
        let [n, ..] = h.numbers(at);
        let mut g = h.b.group(&[], &[]);
        let (ty, cod) = (g.global(n, at), g.global(n, at));
        let (kind, marker) = (BinderKind::Explicit, at);
        let ty = g.pi(vec![Bind::Domain { kind, ty, marker }], cod, at);
        let from = text.find('λ').expect("the body");
        let written = Span::new(from, text.trim_end().len());
        let body = (h.entry)
            .term(&mut h.names, &mut g, written, &GuestScope::default())
            .unwrap_or_else(|r| panic!("{}", r.message.finding()));
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let name = h.names.given(&super::nm("same"), BY, at).expect("a name");
        let out = h
            .entry
            .submit(&h.names, &g.function(name, ty).expect("closes"));
        assert!(out.refused.is_none(), "{:?}", out.refused);
        let said: Vec<_> = (out.reports.iter())
            .map(|d| (&d.name, d.status, &d.errors))
            .collect();
        assert!(
            out.reports.iter().all(|d| d.status == Status::Admitted),
            "{said:?}"
        );
        (out.installed, h.finish())
    };
    let (installed, first) = run("λ x. x\n", 0, &[]);
    assert!(!installed);
    // (the data type's, `k`'s and the function's)
    assert_eq!(first.records[0].made, 3, "{:?}", first.report.group_records);
    let pack = first.records[0].bytes.as_ref().expect("a pack");
    let (installed, again) = run("-- moved\n\n  λ x. x\n", 3, &[pack]);
    assert!(installed);
    let same = again
        .report
        .decls
        .iter()
        .find(|d| d.name == "same")
        .expect("there");
    assert_eq!(again.report.placed(same.span), Placed::Host(Handle(50)));
    // (another body is another group)
    assert!(!run("λ y. y\n", 0, &[pack]).0);
}

/// A `mutual` block may stand at tickets, at one ticket even: whose an auxiliary is goes by the arena that was in hand when it was made, and not by a
/// place.
#[test]
fn a_mutual_block_may_stand_at_a_ticket() {
    let mut h = Host::new(&[]);
    let at = h.names.place(Handle(1));
    let member = |h: &mut Host, name: &str| {
        let mut g = h.b.group(&[], &[]);
        let (ty, body) = (g.universe(Level::num(1), at), g.universe(Level::num(0), at));
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let name = h.names.given(&super::nm(name), BY, at).expect("a name");
        g.function(name, ty).expect("closes")
    };
    let members = vec![member(&mut h, "a"), member(&mut h, "b")];
    let block = crate::build::mutual(&[], members, false).expect("closes");
    let out = h.entry.submit(&h.names, &block);
    // (The block is taken for what it is, and judged: two functions that match nothing are no block, and that is what is said, at the ticket. Blocks that
    // are admitted stand at tickets in [`the_accepted_texts_at_tickets`].)
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let errors: Vec<_> = out.reports.iter().flat_map(|d| &d.errors).collect();
    assert!(
        !errors.is_empty()
            && errors
                .iter()
                .all(|e| e.span == at && !e.words().contains("ticket")),
        "{errors:#?}"
    );
}

/// The plug-in of the root `T`, whose one module `T.M` it fills with `x`, at a ticket under the handle 9.
struct Tickets;

impl Plugin for Tickets {
    fn root(&self) -> &str {
        "T"
    }
    fn describe(&self) -> String {
        BY.into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        let m = Child {
            name: "M".to_string(),
            public: true,
        };
        Some(if name == "T" { vec![m] } else { Vec::new() })
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        match name {
            "T.M" => Ok(PluginModule {
                built: Some(BuiltModule::default()),
                syntax: Vec::new(),
                identity: String::new(),
                keeps_its_imports: false,
            }),
            _ => Err(format!("no module `{name}`")),
        }
    }
    fn build(&self, at: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
