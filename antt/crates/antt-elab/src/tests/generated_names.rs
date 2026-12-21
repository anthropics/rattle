// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Names that stand in no text: what a front end generates as it translates,
//! through the public API as a front end uses it, and the tests' rig for records (`Entry::open_recording`).
//!
//! The "front end" here reads one line of a made-up language. Every generated name is anchored at
//! the bracket `[..]` of that line.

use antt_elab::ast::{BinderKind, GlobalId};
use antt_elab::build::{
    ArgPat, Argument, Bind, Group, LamBind, Level, Lhs, MisuseKind, Node, Pat, PatHead, Var,
};
use antt_elab::names::{NameTable, Origin, branded};
use antt_elab::session::entry::{Entry, Records, Submitted};
use antt_elab::session::{CheckOptions, DeclReport, NoModules, Status};
use antt_elab::span::Span;

/// The name that `text` spells in antt's own notation, or else the atom of those characters.
fn nm(text: &str) -> antt_elab::names::Name {
    use antt_elab::names::Name;
    (Name::read(text).or_else(|_| Name::atom(text))).unwrap_or_else(|e| panic!("{e}"))
}

const SRC: &str = "fn f A B x y = [..] aux N zero suc";
const BY: &str = "the test's front end";

fn at(what: &str) -> Span {
    let s = SRC
        .find(what)
        .unwrap_or_else(|| panic!("{what} is in the text"));
    Span::new(s, s + what.len())
}
fn anchor() -> Span {
    at("[..]")
}
fn whole() -> Span {
    Span::new(0, SRC.len())
}
fn open<'t>() -> Entry<'t> {
    Entry::open(
        "M",
        &[],
        &mut NoModules,
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
    )
    .expect("opens")
}
/// Call `test` with a new entry and a new name table over `SRC`.
fn front_end(test: impl for<'t> FnOnce(Entry<'t>, NameTable<'_, 't>)) {
    branded(|brand| test(open(), NameTable::new(SRC, brand)))
}
fn generated<'t>(names: &mut NameTable<'_, 't>, hint: &str) -> Var<'t> {
    Var::generated(names, &nm(hint), BY, anchor()).unwrap_or_else(|e| panic!("{hint}: {e}"))
}
fn explicit<'t>(name: Var<'t>, ty: Node) -> Bind<'t> {
    let kind = BinderKind::Explicit;
    Bind::Named { name, kind, ty }
}
fn type0(g: &mut Group<'_>) -> Node {
    g.universe(Level::num(0), whole())
}

/// `(A B : Type 0) → A → B → A`, by binders of its own.
fn first_of_two<'t>(names: &mut NameTable<'_, 't>, g: &mut Group<'t>) -> Node {
    let (a, b) = (generated(names, "A"), generated(names, "B"));
    let (p, q) = (generated(names, "p"), generated(names, "q"));
    let (ta, tb) = (type0(g), type0(g));
    let (pa, qb, cod) = (
        g.local(a, whole()),
        g.local(b, whole()),
        g.local(a, whole()),
    );
    let binds = vec![
        explicit(a, ta),
        explicit(b, tb),
        explicit(p, pa),
        explicit(q, qb),
    ];
    g.pi(binds, cod, whole())
}

/// Submit `name : (A B : Type 0) → A → B → A`, `name = λ A B first second. body`.
fn submit_choice<'t>(
    entry: &mut Entry<'t>,
    names: &mut NameTable<'_, 't>,
    [first, second]: [Var<'t>; 2],
    body: impl FnOnce(&mut Group<'t>) -> Node,
) -> Submitted<'t> {
    let f = names.name(&nm("f"), at("f")).expect("f");
    let (a, b) = (
        Var::named(names, &nm("A"), at("A")).expect("A"),
        Var::named(names, &nm("B"), at("B")).expect("B"),
    );
    let mut builder = entry.builder();
    let mut g = builder.group(&[], &[]);
    let ty = first_of_two(names, &mut g);
    let body = body(&mut g);
    let binds = [a, b, first, second].map(LamBind::Name).into();
    let lam = g.lam(binds, body, whole());
    g.clause(Lhs::Alias, lam, Vec::new(), whole());
    let built = g.function(f, ty).expect("well shaped");
    entry.submit(names, &built)
}

fn status(out: &Submitted<'_>) -> Status {
    assert!(out.refused.is_none(), "{:?}", out.refused);
    out.reports.last().expect("a report").status
}

/// A generated binder spelled like a written one around it captures no use of the written one, and
/// a use of the generated one means that one.
#[test]
fn a_generated_binder_captures_nothing_of_its_spelling() {
    for (use_generated, expected) in [(false, Status::Admitted), (true, Status::Rejected)] {
        front_end(|mut entry, mut names| {
            let x = Var::named(&mut names, &nm("x"), at("x")).expect("x");
            let inner = generated(&mut names, "x");
            let used = if use_generated { inner } else { x };
            // (λ A B x x. x : … → A → B → A holds only of the outer x)
            let out = submit_choice(&mut entry, &mut names, [x, inner], |g| {
                g.local(used, at("x"))
            });
            assert_eq!(status(&out), expected, "{:?}", out.reports);
        });
    }
}

/// Two generated binders of one hint at one anchor are two binders, each in the other's scope.
#[test]
fn two_generated_binders_share_a_hint_and_an_anchor() {
    for (use_inner, expected) in [(false, Status::Admitted), (true, Status::Rejected)] {
        front_end(|mut entry, mut names| {
            let (outer, inner) = (generated(&mut names, "v"), generated(&mut names, "v"));
            assert_ne!(outer, inner);
            assert_ne!(outer.id(), inner.id());
            assert_eq!((outer.name(), outer.id().place()), (None, None));
            let used = if use_inner { inner } else { outer };
            let out = submit_choice(&mut entry, &mut names, [outer, inner], |g| {
                g.local(used, anchor())
            });
            assert_eq!(status(&out), expected, "{:?}", out.reports);
        });
    }
}

/// A goal shows a generated binder by its hint, told apart from what else is so spelled, and as
/// out of the text's reach. The written binder of the same spelling around it stays in reach.
#[test]
fn a_goal_lists_a_generated_binder_as_one_that_cannot_be_written() {
    front_end(|mut entry, mut names| {
        let x = Var::named(&mut names, &nm("x"), at("x")).expect("x");
        let inner = generated(&mut names, "x");
        let out = submit_choice(&mut entry, &mut names, [x, inner], |g| {
            g.hole(None, None, anchor())
        });
        let report = out.reports.last().expect("a report");
        let [goal] = report.goals.as_slice() else {
            panic!("one goal: {:?}", report.goals)
        };
        let shown: Vec<(&str, bool)> =
            (goal.context.iter().map(|e| (e.name.as_str(), e.in_scope))).collect();
        assert_eq!(
            shown,
            [("A", true), ("B", true), ("x", true), ("x'", false)]
        );
    });
}

/// A clause's generated pattern variable is listed under its hint, not under the signature's name
/// for its argument place, and as out of reach: `f : (x : Type 0) → Type 1`, `f y = ?`.
#[test]
fn a_goal_lists_a_generated_pattern_variable_by_its_hint() {
    front_end(|mut entry, mut names| {
        let f = names.name(&nm("f"), at("f")).expect("f");
        let x = Var::named(&mut names, &nm("x"), at("x")).expect("x");
        let y = generated(&mut names, "y");
        let mut builder = entry.builder();
        let mut g = builder.group(&[], &[]);
        let (dom, cod) = (type0(&mut g), g.universe(Level::num(1), whole()));
        let ty = g.pi(vec![explicit(x, dom)], cod, whole());
        let body = g.hole(None, None, anchor());
        let lhs = Lhs::Patterns {
            pats: vec![ArgPat::explicit(Pat::var(y))],
            head_parts: vec![at("f")],
        };
        g.clause(lhs, body, Vec::new(), whole());
        let out = entry.submit(&names, &g.function(f, ty).expect("well shaped"));
        assert!(out.refused.is_none(), "{:?}", out.refused);
        let context = &out.reports[0].goals[0].context;
        let shown: Vec<(&str, bool)> =
            (context.iter().map(|e| (e.name.as_str(), e.in_scope))).collect();
        assert_eq!(shown, [("y", false)]);
    });
}

/// A use of a generated binder outside its scope, and one bound inside its own scope, are refused
/// as a written one's are. The first refusal says whose name it is.
#[test]
fn the_scoping_checks_hold_a_generated_binder_too() {
    front_end(|mut entry, mut names| {
        let (p, q) = (generated(&mut names, "p"), generated(&mut names, "q"));
        let stray = generated(&mut names, "stray");
        let out = submit_choice(&mut entry, &mut names, [p, q], |g| g.local(stray, anchor()));
        let why = out.refused.expect("refused").message.finding();
        assert!(why.contains("`stray`") && why.contains(BY), "{why}");
    });

    front_end(|mut entry, mut names| {
        let p = generated(&mut names, "p");
        let out = submit_choice(&mut entry, &mut names, [p, p], |g| g.local(p, anchor()));
        let why = out.refused.expect("refused").message.finding();
        assert!(why.contains("inside the scope of the first"), "{why}");
    });
}

/// Where a binder's name is also a label, which text finds by its spelling, a generated one is a
/// misuse: an implicit binder, a record's field. (A product's named component is no label: its components are projected by `.0`, `.1`.
/// `shapes_that_no_text_gives_read_back` in src/tests/print.rs builds one under a generated name.)
#[test]
fn a_generated_name_is_no_label() {
    let refused = |build: &dyn for<'t> Fn(&mut NameTable<'_, 't>, &mut Group<'t>, Var<'t>)| {
        front_end(|entry, mut names| {
            let mut builder = entry.builder();
            let mut g = builder.group(&[], &[]);
            let x = generated(&mut names, "x");
            build(&mut names, &mut g, x);
            let misuse = g.misuse().expect("a misuse");
            assert!(
                matches!(misuse.kind, MisuseKind::WrongShape(why) if why.contains("generated name")),
                "{misuse}"
            );
        });
    };
    refused(&|_, g, x| {
        let (ty, cod) = (type0(g), type0(g));
        let kind = BinderKind::Implicit;
        let _ = g.pi(vec![Bind::Named { name: x, kind, ty }], cod, whole());
    });
    refused(&|_, g, x| {
        let ty = type0(g);
        g.field_decl(x, ty, None);
    });
}

/// What is refused as a hint or as an anchor, and what a generated name says of itself.
#[test]
fn a_hint_is_a_name_and_an_anchor_lies_in_the_text() {
    branded(|brand| {
        let mut names = NameTable::new(SRC, brand);
        // (a hint is a name by its type: what is none is refused where the name is made)
        for hint in ["", "_", "a b", "?h", "deriving", "@generated"] {
            assert!(antt_elab::names::Name::atom(hint).is_err(), "{hint}");
            assert!(antt_elab::names::Name::read(hint).is_err(), "{hint}");
        }
        let past = Span::new(SRC.len(), SRC.len() + 1);
        let why = names
            .generated(&nm("h"), BY, past)
            .expect_err("refused")
            .to_string();
        assert!(why.contains("anchor"), "{why}");
        // (the text at the anchor is not read: it need not spell the hint; a reserved word is a name
        // that antt's own text writes escaped)
        // (a hint with a hole that is no operator's name is the atom of its characters)
        for (given, hint) in [
            ("h", "h"),
            ("in", "in"),
            ("x₁", "x₁"),
            ("count_0", "count_0"),
        ] {
            let n = names
                .generated(&nm(given), BY, anchor())
                .unwrap_or_else(|e| panic!("{given}: {e}"));
            let (by, anchor) = (BY, anchor());
            assert_eq!(names.origin(n), Origin::Generated { hint, by, anchor });
        }
    });
}

/// `name : Type 1`, `name = Type 0`, or a mention of `of` in place of `Type 0`.
fn constant<'t>(
    entry: &mut Entry<'t>,
    names: &NameTable<'_, 't>,
    name: impl Into<antt_elab::build::Declaring<'t>>,
    of: Option<GlobalId>,
) -> Submitted<'t> {
    let mut builder = entry.builder();
    let mut g = builder.group(&[], &[]);
    let ty = g.universe(Level::num(1), whole());
    let body = match of {
        Some(id) => g.global(id, anchor()),
        None => type0(&mut g),
    };
    g.clause(Lhs::Alias, body, Vec::new(), whole());
    entry.submit(names, &g.function(name, ty).expect("well shaped"))
}

/// Declarations by generated names: two at one anchor and a written one spelled like the first
/// stand side by side; none of the generated is exported; a later group mentions one by its id;
/// and each report is tied to its own kernel item. A second declaration by one hint is a duplicate.
#[test]
fn a_generated_name_declares_what_no_text_can_cite() {
    front_end(|mut entry, mut names| {
        let (g0, g1) = (
            names.generated(&nm("aux"), BY, anchor()).expect("aux"),
            names.generated(&nm("aux₁"), BY, anchor()).expect("aux₁"),
        );
        let written = names.name(&nm("aux"), at("aux")).expect("aux");
        let first = constant(&mut entry, &names, g0, None);
        let [(n0, id0)] = first.generated.as_slice() else {
            panic!("one id: {:?}", first.generated)
        };
        assert!(first.minted.is_empty() && *n0 == g0);
        let second = constant(&mut entry, &names, g1, Some(*id0));
        let third = constant(&mut entry, &names, written, Some(second.generated[0].1));
        assert!(third.generated.is_empty() && third.minted[0].0 == written);
        let outs = [&first, &second, &third];
        let reports: Vec<_> = outs
            .iter()
            .flat_map(|o| o.reports.iter().cloned())
            .collect();
        let said: Vec<(&str, Status, Span)> =
            (reports.iter().map(|r| (r.name.as_str(), r.status, r.span))).collect();
        assert_eq!(
            said,
            [
                ("aux.@generated", Status::Admitted, anchor()),
                ("aux₁.@generated", Status::Admitted, anchor()),
                ("aux", Status::Admitted, at("aux")),
            ]
        );
        let held: Vec<String> = (entry.kernel_views(&reports).into_iter())
            .map(|v| v.expect("the kernel holds it").name)
            .collect();
        assert_eq!(held, ["M.aux.@generated", "M.aux₁.@generated", "M.aux"]);
        let exported: Vec<String> =
            (entry.exports().names.iter().map(|i| i.spelling.clone())).collect();
        assert_eq!(exported, ["aux"]);
        let again = names.generated(&nm("aux"), BY, anchor()).expect("aux");
        let fourth = constant(&mut entry, &names, again, None);
        assert_eq!(status(&fourth), Status::Rejected);
        let why = &fourth.reports[0].errors[0];
        assert_eq!(why.kind.name(), "DuplicateDefinition", "{why:?}");
    });
}

/// `data N : Type 0 where zero : N; suc : (x : N) → N`, by written names: the ids of the three.
fn declare_nat<'t>(entry: &mut Entry<'t>, names: &mut NameTable<'_, 't>) -> [GlobalId; 3] {
    let declared = ["N", "zero", "suc"].map(|n| names.name(&nm(n), at(n)).expect(n));
    let [nat, zero, suc] = declared;
    let x = Var::named(names, &nm("x"), at("x")).expect("x");
    let mut builder = entry.builder();
    let mut g = builder.group(&[], &[]);
    let ty = g.sibling(nat, at("N"));
    g.constructor_decl(&[zero], ty);
    let (dom, cod) = (g.sibling(nat, at("N")), g.sibling(nat, at("N")));
    let ty = g.pi(vec![explicit(x, dom)], cod, whole());
    g.constructor_decl(&[suc], ty);
    let ty = type0(&mut g);
    let data = g.data(nat, Vec::new(), ty).expect("well shaped");
    let out = entry.submit(names, &data);
    assert_eq!(status(&out), Status::Admitted);
    declared.map(|n| {
        (out.minted.iter().find(|(m, _)| *m == n))
            .expect("minted")
            .1
    })
}

/// Under a constructor pattern too a generated variable is listed under its hint, as out of reach:
/// `f : N → N`, `f zero = zero`, `f (suc y) = ?`, where the constructor calls its field `x`.
#[test]
fn a_goal_lists_a_generated_variable_under_a_constructor_pattern() {
    fn test<'t>(mut entry: Entry<'t>, mut names: NameTable<'_, 't>) {
        let [nat, zero, suc] = declare_nat(&mut entry, &mut names);
        let f = names.name(&nm("f"), at("f")).expect("f");
        let y = generated(&mut names, "y");
        let mut builder = entry.builder();
        let mut g = builder.group(&[], &[]);
        let clause = |pat: Pat<'t>| Lhs::Patterns {
            pats: vec![ArgPat::explicit(pat)],
            head_parts: vec![at("f")],
        };
        let pat = g.pat_con(PatHead::Con(vec![zero]), Vec::new(), anchor());
        let body = g.constructor_ref(vec![zero], anchor());
        g.clause(clause(pat), body, Vec::new(), whole());
        let pats = vec![ArgPat::explicit(Pat::var(y))];
        let pat = g.pat_con(PatHead::Con(vec![suc]), pats, anchor());
        let body = g.hole(None, None, anchor());
        g.clause(clause(pat), body, Vec::new(), whole());
        let (dom, cod) = (g.global(nat, anchor()), g.global(nat, anchor()));
        let (kind, marker) = (BinderKind::Explicit, at("N"));
        let ty = g.pi(
            vec![Bind::Domain {
                kind,
                ty: dom,
                marker,
            }],
            cod,
            whole(),
        );
        let out = entry.submit(&names, &g.function(f, ty).expect("well shaped"));
        assert!(out.refused.is_none(), "{:?}", out.refused);
        let context = &out.reports[0].goals[0].context;
        let shown: Vec<(&str, bool)> =
            (context.iter().map(|e| (e.name.as_str(), e.in_scope))).collect();
        assert_eq!(shown, [("y", false)]);
    }
    front_end(test);
}

/// Two generated variables of one hint on one left-hand side are two variables, and the body names each by its binder, whatever they are
/// shown as: `f : N → (N → N) → N`, `f zero v = v zero`, `f (suc v) v = v v`, where the function is the second `v` and its argument the first.
#[test]
fn two_generated_variables_of_one_hint_stand_on_one_left_hand_side() {
    fn test<'t>(mut entry: Entry<'t>, mut names: NameTable<'_, 't>) {
        let [nat, zero, suc] = declare_nat(&mut entry, &mut names);
        let f = names.name(&nm("f"), at("f")).expect("f");
        let mut builder = entry.builder();
        let mut g = builder.group(&[], &[]);
        let clause = |first: Pat<'t>, second: Pat<'t>| Lhs::Patterns {
            pats: vec![ArgPat::explicit(first), ArgPat::explicit(second)],
            head_parts: vec![at("f")],
        };
        let v = generated(&mut names, "v");
        let pat = g.pat_con(PatHead::Con(vec![zero]), Vec::new(), anchor());
        let (function, argument) = (
            g.local(v, anchor()),
            g.constructor_ref(vec![zero], anchor()),
        );
        let body = g.app(function, Argument::Explicit(argument), anchor());
