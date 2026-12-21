
































                "where a system's parts end",
                (false, false) => fresh().admit_trusted(grant(), item),
                (false, true) => fresh().check(item).verdict,
                (true, false) => worker.admit_trusted(grant(), item),
                (true, true) => worker.check(item).verdict,
                inner_of_four(),
                inner_of_four(),
                let of = |d| ts.add(Tm::Def(d, levels(ts, &[])));
                Of::Circle => circle,
                Of::Two => two,
                system(&[system(&[a, b]), c, d, e]),
                Tm::App(ts.add(Tm::App(of(b), of(a))), of(b))
                universe(ts, Level::constant(l + 1)),
                universe(ts, Level::constant(l)),
            "a constructor",
            "a definition",
            "a path constructor",
            "a record",
            "a sort",
            "an eliminator",
            "B applied to A and to B",
            "{name}: the stray node is outside the block"
            &[ItemRef::Data(s1)],
            &[ItemRef::Data(two)],
            &[ItemRef::Data(two)],
            &[ItemRef::Data(two)],
            &[ItemRef::Def(a), ItemRef::Def(b)],
            &[ItemRef::Def(a)],
            &[ItemRef::Record(r)],
            &|ts| Tm::Con(ConRef { data: two, con: 1 }, ts.args(&[])),
            &|ts| Tm::DataTy(SortRef { data: two, sort: 0 }, levels(ts, &[])),
            &|ts| Tm::Def(a, levels(ts, &[])),
            &|ts| Tm::Elim(SortRef { data: two, sort: 0 }, levels(ts, &[zero()])),
            &|ts| Tm::PathCon(ConRef { data: s1, con: 1 }, levels(ts, &[])),
            &|ts| Tm::RecordTy(r, levels(ts, &[])),
            &|ts| {
            (
            ("a field's name", field("a"), field("a"), field("b")),
            ("a metavariable", meta(0), meta(0), meta(1)),
            ("an index", a, var(ts, 0), b),
            (f.into(), sort(ts, data, &[], &[]))
            (g, f)
            ),
            );
            ..empty_record("R")
            .admit_trusted(TrustedAdmission::granted_by_the_user(), item)
            .admit_trusted(TrustedAdmission::granted_by_the_user(), item)
            .chain((g.datas().iter().flatten()).map(|d| g.data_hash(d.id).expect("held")))
            .chain((g.records().iter().flatten()).map(|r| g.record_hash(r.id).expect("held")))
            .collect();
            .collect();
            .expect("well scoped");
            .expect("well scoped");
            .flat_map(|d| [g.iface_hash(d), g.body_hash(d)])
            .flatten()
            .is_clean_under::<Decides>()
            .map(|(k, item)| match (through_a_worker, k % 2 == 0) {
            .map(|d| g.lookup(&d.name).expect("held"))
            .map(|verdict| verdict.map_err(|e| (e.kind, e.words())))
            .trust_report()
            .with_natives(idle.expect("in the registry")),
            .worker(StackBudget::UNLIMITED)
            assert_eq!(hash(one), hash(again), "{what}");
            assert_ne!(hash(one), hash(other), "{what}");
            checked(&mut g, "C1"),
            checked(&mut g, "C2"),
            checked(&mut g, "C3"),
            checked(&mut g, "C4"),
            checked(&mut g, "C5"),
            checked(&mut g, "C6"),
            fields: fields.iter().map(field).collect(),
            g.iface_hash(f).expect("f")
            g.iface_hash(f).expect("f")
            let (g, f) = session(l);
            let (ty, body) = (
            let (ty, body) = (universe(ts, Level::constant(1)), universe(ts, zero()));
            let (type1, type0) = (universe(ts, Level::constant(1)), universe(ts, zero()));
            let data = match of {
            let f = g.add_definition("f", &[], ty, body).expect("f");
            let f = g.add_definition("f", levels, ty, body).expect("f");
            let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
            let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
            let ts = g.terms();
            let ts = g.terms();
            let ts = g.terms();
            level_names: levels.iter().map(|&l| l.into()).collect(),
            prepared.block().contains(no_part_of_it),
            PreparedItem::Data(g.prepare_data(plain("D", vec![constant("c")])))
            PreparedItem::Data(g.prepare_data(plain("D", vec![constant("c")]))),
            PreparedItem::Def(g.prepare_assumed_definition("H", &[], type0)),
            PreparedItem::Def(g.prepare_definition("A", &[], type1, type0))
            PreparedItem::Def(g.prepare_definition("D", &[], type1, type0)),
            PreparedItem::Def(g.prepare_definition("ill-typed", &[], type0, type0)),
            PreparedItem::Def(g.prepare_definition("open", &[], type1, open)),
            PreparedItem::Def(g.prepare_definition(name, &[], type1, type0))
            PreparedItem::Record(g.prepare_record(&empty_record("R")))
            PreparedItem::Record(g.prepare_record(&empty_record("R"))),
            })
            },
            };
        "a declaration that is not installed"
        "a sort that the declaration does not have"
        "idle"
        "installed (left: through a worker)"
        "nothing"
        "the report's on_trust"
        "the report's on_trust"
        "the verdicts (left: through a worker)"
        (
        (
        (
        (
        (
        (
        (
        ("A", |g| {
        ("D", |g| {
        ("R", |g| {
        (11, ErrorKind::UnboundVariable),
        (9, ErrorKind::DuplicateDefinition),
        (g.iface_hash(f).expect("f"), g.body_hash(f).expect("f"))
        (verdicts, installed, g.trust_report(), hashes)
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        );
        ..constant("b")
        .add_definition("unused", &[], type1, type0)
        .collect();
        .expect("unused");
        .filter_map(|(k, v)| v.as_ref().err().map(|e| (k, e.0)))
        // (asked with the other's id first, before either has made a hash)
        // (the two systems have the same nodes in the same order: only the counts of parts differ)
        // `f : Type (l + 1) = Type l`, in a session of its own
        ["ill-typed", "H", "D", "R"],
        ["Z", "Y", "K", "M", "B", "A"],
        [("a", 0), ("b", 0), ("a", 1), ("b", 1)].map(|(name, sort)| found(declared, sort, name)),
        [Some(0), None, None, Some(1)]
        ] {
        ];
        assert!(
        assert!(!report.is_clean_under::<Decides>());
        assert!(g.lookup(name).is_some_and(|d| g.is_prelude(d)), "{name}");
        assert!(g.trust_report().is_clean_under::<Decides>());
        assert_eq!(at(Of::Two), at(Of::Two));
        assert_eq!(at_alpha, of_the_universe(alpha()));
        assert_eq!(crossed, (fresh(0), fresh(1)));
        assert_eq!(f0, f1, "the two have one number");
        assert_eq!(g.admitted_on_trust(), 1);
        assert_eq!(g.finish_checking(checking), 1);
        assert_eq!(g0.body_hash(antt_terms::syntax::DefId(u32::MAX)), None);
        assert_eq!(g0.iface_hash(antt_terms::syntax::DefId(u32::MAX)), None);
        assert_eq!(interface(&[]), interface(&[]));
        assert_eq!(named("a", "b"), named("a", "b"));
        assert_eq!(of_the_record(&[], &[]), of_the_record(&[], &[]));
        assert_eq!(on_trust, [name]);
        assert_eq!(plain, of_the_universe(two_or(0)));
        assert_eq!(prepared.mentions(), items, "a body that is {name}");
        assert_ne!(at(Of::Two), at(Of::Circle));
        assert_ne!(at_alpha.0, at_beta.0);
        assert_ne!(at_alpha.1, at_beta.1);
        assert_ne!(crossed.0, crossed.1);
        assert_ne!(interface(&[]), interface(&["α"]));
        assert_ne!(named("a", "b"), named("b", "a"));
        assert_ne!(of_the_record(&[], &[]), of_the_record(&["α"], &[]));
        assert_ne!(plain.0, raised.0);
        assert_ne!(plain.1, raised.1);
        by_a_worker.0, verdicts,
        by_a_worker.1, installed,
        checking
        Circle,
        definition(&mut g, "Y"),
        definition(&mut g, "Z"),
        for (what, one, again, other) in [
        found(declared, 2, "a"),
        found(not_installed, 0, "a"),
        fresh()
        g.abandon_prepared();
        g.record_hash(r).expect("R")
        Globals::on(antt_terms::StackBudget::UNLIMITED)
        indices: vec![],
        indices: vec![],
        judged(Globals::on(antt_terms::StackBudget::UNLIMITED))
        let ((g0, f0), (g1, f1)) = (session(0), session(1));
        let (plain, raised) = (of_the_universe(two_or(0)), of_the_universe(two_or(1)));
        let (two, circle) = (two(&mut g), circle(&mut g));
        let (ty, body) = (universe(ts, l.plus(1).expect("small")), universe(ts, l));
        let (ty, body) = (universe(ts, zero()), ts.add(form(ts)));
        let (type1, type0) = (universe(ts, Level::constant(1)), universe(ts, zero()));
        let (type1, type0) = (universe(ts, Level::constant(1)), universe(ts, zero()));
        let [a, b, c, d, e] = [0, 1, 2, 3, 4].map(|i| var(ts, i));
        let at = |of| of_the_record(&[], &[("p", of)]);
        let at_alpha = of_the_universe(alpha());
        let at_beta = of_the_universe(Level::param(LevelParam(1), 0));
        let checked = |g: &mut Globals, name: &str| {
        let checking = g.begin_checking(&[&item]);
        let checking = g.begin_checking(&items.iter().collect::<Vec<_>>());
        let crossed = (g0.iface_hash(f1).expect("f"), g1.iface_hash(f0).expect("f"));
        let f = g.add_definition("f", &["α", "β"], ty, body).expect("f");
        let field = |&(f, of): &(&str, Of)| {
        let field = |f| ts.add(Tm::Proj(a, ts.name(f)));
        let fresh = |l| {
        let fresh = || checking.worker(StackBudget::UNLIMITED);
        let g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let grant = TrustedAdmission::granted_by_the_user;
        let hash = |t| digest::hash_term(ts, &g, t);
        let hashes: Vec<Digest> = (g.defs().iter().flatten())
        let inner_of_four = || system(&[system(&[a, b, c, d]), e]);
        let installed = g.finish_checking(checking);
        let interface = |levels: &[&str]| {
        let item = prepare(&mut g);
        let items = [
        let meta = |n| ts.add(Tm::Meta(MetaId(n)));
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut worker = checking.worker(StackBudget::UNLIMITED);
        let named = |f, g| of_the_record(&[], &[(f, Of::Two), (g, Of::Two)]);
        let no_part_of_it = ts.add(Tm::Def(unused, levels(ts, &[])));
        let on_trust: Vec<&str> = report.on_trust.iter().map(|n| &**n).collect();
        let open = var(ts, 0);
        let prepared = g.prepare_definition("mentions", &[], ty, body);
        let r = g.add_record(&sig).expect("R");
        let report = g.trust_report();
        let session = |l: u32| {
        let sig = RecordSig {
        let system = |parts: &[TmId]| ts.add(Tm::Sys(ts.args(parts)));
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let two_or = |n| Level::constant(2).max(&Level::param(LevelParam(0), n));
        let verdicts: Vec<_> = (items.into_iter().enumerate())
        name: name.into(),
        name: name.into(),
        None,
        None,
        on_trust,
        on_trust,
        PreparedItem::Data(g.prepare_data(data(vec![sort("K"), sort("E")], vec![]))),
        PreparedItem::Data(g.prepare_data(plain("M", vec![constant("c")]))),
        PreparedItem::Def(g.prepare_definition(name, &[], type1, type0))
        PreparedItem::Record(g.prepare_record(&empty_record("A"))),
        PreparedItem::Record(g.prepare_record(&empty_record("B"))),
        sort: 1,
        Two,
        }
        }),
        }),
        }),
        };
        };
        };
        };
        };
        };
    #[derive(Clone, Copy)]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    );
    );
    );
    );
    );
    );
    );
    );
    );
    /// `digest::hash_term` asked directly, of terms that differ in one node or in where a node's parts
    /// `f : Type 1 = Type 0` and `f {α} : Type 1 = Type 0`. "The content hash of definition `d`'s interface: its
    /// `record R : Type 0` and `record R {α} : Type 0`, with no field.
    /// `Type (2 ⊔ α)` and `Type (2 ⊔ (α + 1))`: the constant and the parameter are the same.
    /// `Type α` and `Type β`.
    /// `{a : Two; b : Two}` and `{b : Two; a : Two}`: `r.a` is the first field of the one and the
    /// `{p : Two}` and `{p : S¹}`.
    /// A hash is asked for by id, of the session that holds the definition. An id that another session issued gets the
    /// definition of that number HERE, or nothing. So no call hashes one session's definition over another's terms.
    /// end. The tests above compare digests of admitted items, and no admitted item holds a
    /// level arity, its type" (`DigestsOf::iface_hash`): a reference to the one takes
    /// metavariable.
    /// no level, to the other one.
    /// second of the other ("fields are projected by name", `syntax::Name`).
    /// session of its own.
    /// The hash of `record R {levels} : Type 0` with the fields given, in a session of its own.
    /// The hashes of the interface and of the body of `f {α β} : Type (l + 1) = Type l`, in a
    /// The type of a field.
    /// What a body is, the body, and the items that it mentions.
    ];
    ];
    ];
    ];
    assert!(
    assert!(!report.is_clean_under::<Decides>());
    assert!(matches!(opened_after.get(eliminator), Tm::Pi(..)));
    assert!(matches!(opened_after.get(former), Tm::Type(_)));
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(by_a_worker.2, report, "the report (left: through a worker)");
    assert_eq!(by_a_worker.3, hashes, "the hashes (left: through a worker)");
    assert_eq!(g.admitted_on_trust(), 6);
    assert_eq!(g.finish_checking(checking), 6);
    assert_eq!(g.item_refs().count(), 7);
    assert_eq!(installed, 9, "the items before the first that is refused");
    assert_eq!(of(0), of(0));
    assert_eq!(refused, due, "what the checker's doors refuse");
    assert_eq!(report.native_extensions, ["idle"]);
    assert_ne!(of(0), of(1));
    enum Of {
    fn a_hash_is_asked_of_the_session_that_holds_the_definition() {
    fn name(&self) -> &'static str {
    fn of_the_record(levels: &[&str], fields: &[(&str, Of)]) -> Digest {
    fn of_the_universe(l: Level) -> (Digest, Digest) {
    fn summary(&self) -> &'static str {
    fn two_definitions_that_differ_in_how_many_level_parameters_they_have() {
    fn two_definitions_that_differ_in_what_they_add_to_a_level_parameter() {
    fn two_definitions_that_differ_in_which_level_parameter_they_name() {
    fn two_records_that_differ_in_how_many_level_parameters_they_have() {
    fn two_records_that_differ_in_the_type_of_a_field() {
    fn two_records_that_differ_in_which_field_bears_which_name() {
    fn two_terms_that_differ_in_one_node_or_in_where_its_parts_end() {
    for (name, form, items) in forms {
    for (name, prepare) in kinds {
    for item in items.into_iter().rev() {
    for name in names.into_iter().chain(kan) {
    let (two, s1) = (two(&mut g), circle(&mut g));
    let (type1, type0) = (universe(ts, Level::constant(1)), universe(ts, zero()));
    let (verdicts, installed, report, hashes) = session(false);
    let a = g.add_definition("A", &[], type1, type0).expect("A");
    let b = ConSig {
    let b = g.add_definition("B", &[], type1, type0).expect("B");
    let by_a_worker = session(true);
    let checking = g.begin_checking(&items.iter().collect::<Vec<_>>());
    let declared = g.add_data(&sig).expect("A, B");
    let definition = |g: &mut Globals, name: &str| {
    let due = [
    let eliminator = g.data(two).expect("Two").sorts[0].elim_ty;
    let former = g.record(r).expect("R").formation_ty;
    let forms: [Body; 7] = [
    let found = |data, sort, name| g.con_of_sort(SortRef { data, sort }, name).map(|c| c.con);
    let fresh = || checking.worker(StackBudget::UNLIMITED);
    let g = judged(
    let g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let idle = NativeRegistry::new(&EXTENSIONS).select("idle");
    let items = [
    let kan = ["hcom:V", "coe:V/along", "coe:V/across", "hcom:composite"];
    let kinds: [(&str, Prepare); 3] = [
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let named = |name: &str| SortSig {
    let names = ["Prim.Fiber", "Prim.IsContr", "Prim.Equiv"];
    let not_installed = DataId(declared.0 + 1);
    let of = |v| Clause::default().with_var(CofVar::Bound(v));
    let on_trust: Vec<&str> = report.on_trust.iter().map(|n| &**n).collect();
    let on_trust: Vec<&str> = report.on_trust.iter().map(|n| &**n).collect();
    let opened_after = Terms::over(g.terms().shared());
    let opened_after = Terms::over(g.terms().shared());
    let r = g.add_record(&empty_record("R")).expect("R");
    let r = g.add_record(&empty_record("R")).expect("R");
    let refused: Vec<_> = (verdicts.iter().enumerate())
    let report = g.trust_report();
    let report = g.trust_report();
    let session = |through_a_worker: bool| {
    let sig = data(vec![named("A"), named("B")], vec![constant("a"), b]);
    let sort = |name: &str| SortSig {
    let ts = g.terms();
    let two = two(&mut g);
    let unused = g
    static EXTENSIONS: [ExtensionRef; 1] = [&Idle];
    type Body<'a> = (&'a str, &'a dyn Fn(&Terms) -> Tm, &'a [ItemRef]);
    type Prepare = fn(&mut Globals) -> PreparedItem;
    use super::*;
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
    }
    }
    }
    }
    }
    }
    }
    };
    };
    };
    };
    };
#[derive(Debug)]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// (`docs/parallelism.md`, "The writer"), so an arena opened over the shared tables after a door has
// ---- clauses ----
// ---- content hashes ----
// ---- the built-in prelude ----
// ---- the session's report ----
// ---- what an item mentions, and what a name finds ----
// ---- what is installed is published ----
// answered (`Terms::over`) holds what that door installed, and reads it.
// By `digest::hash_term`, two terms "give one stream exactly if they are one tree up to
// Copyright 2026 Anthropic PBC
// name differ in their hashes, and one has one hash in every session: each test's control.
// SPDX-License-Identifier: Apache-2.0
// They are antt-text's, made from the kernel's public API.
// What the driver builds is published "when it becomes final: at each admission"
// α-equivalence". So declarations that differ in more than a binder's
//! `api_refusals.rs` holds. This file stands outside the crate too, so the compiler holds it to
//! module.
//! public items. Each test is named for the promise, those on content hashes together with their
//! What the kernel's public Rust API promises a caller beyond its refusals, which
/// "Equality and `Debug` are those of the two slices").
/// "Every other item its terms mention" (`PreparedItem::mentions`): each form that names an item, alone in
/// (`TrustReport::on_trust`), each kind in the order prepared.
/// (That the worker's arena is emptied between a check and an admission cannot be seen from outside.)
/// (Within a kind the names now fall in the alphabet, now rise.)
/// `con_of_sort`: "The constructor of sort `sort` named `name`", and "`None` if the sort is not installed or has
/// `TrustReport::is_clean`: "Whether this session's kernel checked everything it admitted, and runs
/// a body whose type names nothing. A node that lies in the item's block and is no part of its terms is
/// A new session holds the prelude's seven definitions and nothing else. This file links the kernel as other crates
/// afterward. Six items on trust, each after a check through the same worker: one is ill typed, which
/// An extension that contributes nothing.
/// declarations (by their first sort) and records installed WITHOUT a check" (`TrustReport`).
/// do, where the reader of the prelude's text knows none of the forms that the unit tests' notation adds.
/// fresh session.
/// in id order" (`PreparedDef::mentions`).
/// no door on trust minds; the last two are refused, for a name that is taken and for an open term.
/// no native code". A session with an extension enabled, and nothing else to report. The twin: a
/// no such constructor". In `data A, B` with `a : A` and `b : B`, the sister sort's constructor is none of `A`'s.
/// not mentioned. Then a body that names two items, the later first and one of them twice: "each once,
/// One worker for the load, or a new one for each item: the same verdicts in the same words, and the same session
/// Six items on trust in one load, two of each kind, one declaration of two sorts, admitted last to first.
/// The report lists "definitions, data declarations (by their first sort) and records"
/// The type of `R`'s former, after `Globals::add_record`, with nothing admitted since.
/// The type of `Two`'s eliminator, after `Globals::add_data`, with nothing admitted since.
/// Two clauses are equal when their equations and their cofibration variables are (`Clause`:
/// What came in on trust is named in the session's report, whatever its kind: "Definitions, data
fn a_data_declaration_is_published_when_it_is_installed() {
fn a_new_session_holds_the_seven_built_in_definitions() {
fn a_record_is_published_when_it_is_installed() {
fn a_session_with_an_extension_enabled_is_not_clean() {
fn a_sister_sorts_constructor_is_not_found_under_a_sort() {
fn a_workers_door_on_trust() {
fn each_form_that_names_an_item_is_a_mention_of_it() {
fn the_report_lists_what_came_in_on_trust_by_kind_and_then_in_order() {
fn two_clauses_that_differ_in_a_cofibration_variable() {
fn what_came_in_on_trust_is_reported_whatever_its_kind() {
impl NativeExtension for Idle {
mod content_hashes_tell_apart {
struct Idle;
use antt_terms::data::{ConSig, SortSig};
use antt_terms::globals::{ItemRef, PreparedItem};
use antt_terms::interval::{Clause, CofVar};
use antt_terms::level::{Level, LevelParam};
use antt_terms::native::{ExtensionRef, NativeExtension, NativeRegistry};
use antt_terms::record::RecordSig;
use antt_terms::syntax::{ConRef, DataId, MetaId, SortRef, Terms, Tm, TmId};
use antt_terms::trust::TrustedAdmission;
use antt_terms::{ErrorKind, Globals, StackBudget};
use common::*;
use common::digest::Hashed;
use common::hash::Digest;
use common::Words;
use crate::common;
use crate::judged::{Decides, judged};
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
}
}
