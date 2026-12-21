// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the kernel's public Rust API promises a caller beyond its refusals, which
//! `api_refusals.rs` holds. This file stands outside the crate too, so the compiler holds it to
//! public items. Each test is named for the promise, those on content hashes together with their
//! module.

use crate::common;
use crate::judged::{Decides, judged};
use common::Words;
use common::digest::Hashed;
use common::hash::Digest;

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

// ---- the session's report ----

/// What came in on trust is named in the session's report, whatever its kind: "Definitions, data
/// declarations (by their first sort) and records installed WITHOUT a check" (`TrustReport`).
#[test]
fn what_came_in_on_trust_is_reported_whatever_its_kind() {
    type Prepare = fn(&mut Globals) -> PreparedItem;
    let kinds: [(&str, Prepare); 3] = [
        ("A", |g| {
            let ts = g.terms();
            let (type1, type0) = (universe(ts, Level::constant(1)), universe(ts, zero()));
            PreparedItem::Def(g.prepare_definition("A", &[], type1, type0))
        }),
        ("D", |g| {
            PreparedItem::Data(g.prepare_data(plain("D", vec![constant("c")])))
        }),
        ("R", |g| {
            PreparedItem::Record(g.prepare_record(&empty_record("R")))
        }),
    ];
    for (name, prepare) in kinds {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        assert!(g.trust_report().is_clean_under::<Decides>());
        let item = prepare(&mut g);
        let checking = g.begin_checking(&[&item]);
        checking
            .worker(StackBudget::UNLIMITED)
            .admit_trusted(TrustedAdmission::granted_by_the_user(), item)
            .expect("well scoped");
        assert_eq!(g.finish_checking(checking), 1);
        let report = g.trust_report();
        let on_trust: Vec<&str> = report.on_trust.iter().map(|n| &**n).collect();
        assert_eq!(on_trust, [name]);
        assert!(!report.is_clean_under::<Decides>());
        assert_eq!(g.admitted_on_trust(), 1);
    }
}

/// Six items on trust in one load, two of each kind, one declaration of two sorts, admitted last to first.
/// The report lists "definitions, data declarations (by their first sort) and records"
/// (`TrustReport::on_trust`), each kind in the order prepared.
/// (Within a kind the names now fall in the alphabet, now rise.)
#[test]
fn the_report_lists_what_came_in_on_trust_by_kind_and_then_in_order() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let definition = |g: &mut Globals, name: &str| {
        let ts = g.terms();
        let (type1, type0) = (universe(ts, Level::constant(1)), universe(ts, zero()));
        PreparedItem::Def(g.prepare_definition(name, &[], type1, type0))
    };
    let sort = |name: &str| SortSig {
        name: name.into(),
        indices: vec![],
    };
    let items = [
        PreparedItem::Record(g.prepare_record(&empty_record("B"))),
        PreparedItem::Data(g.prepare_data(data(vec![sort("K"), sort("E")], vec![]))),
        definition(&mut g, "Z"),
        PreparedItem::Data(g.prepare_data(plain("M", vec![constant("c")]))),
        PreparedItem::Record(g.prepare_record(&empty_record("A"))),
        definition(&mut g, "Y"),
    ];
    let checking = g.begin_checking(&items.iter().collect::<Vec<_>>());
    let fresh = || checking.worker(StackBudget::UNLIMITED);
    for item in items.into_iter().rev() {
        fresh()
            .admit_trusted(TrustedAdmission::granted_by_the_user(), item)
            .expect("well scoped");
    }
    assert_eq!(g.finish_checking(checking), 6);
    let report = g.trust_report();
    let on_trust: Vec<&str> = report.on_trust.iter().map(|n| &**n).collect();
    assert_eq!(
        on_trust,
        ["Z", "Y", "K", "M", "B", "A"],
        "the report's on_trust"
    );
    assert_eq!(g.admitted_on_trust(), 6);
}

/// One worker for the load, or a new one for each item: the same verdicts in the same words, and the same session
/// afterward. Six items on trust, each after a check through the same worker: one is ill typed, which
/// no door on trust minds; the last two are refused, for a name that is taken and for an open term.
/// (That the worker's arena is emptied between a check and an admission cannot be seen from outside.)
#[test]
fn a_workers_door_on_trust() {
    let session = |through_a_worker: bool| {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let ts = g.terms();
        let (type1, type0) = (universe(ts, Level::constant(1)), universe(ts, zero()));
        let open = var(ts, 0);
        let checked = |g: &mut Globals, name: &str| {
            PreparedItem::Def(g.prepare_definition(name, &[], type1, type0))
        };
        let items = [
            checked(&mut g, "C1"),
            PreparedItem::Def(g.prepare_definition("ill-typed", &[], type0, type0)),
            checked(&mut g, "C2"),
            PreparedItem::Data(g.prepare_data(plain("D", vec![constant("c")]))),
            checked(&mut g, "C3"),
            PreparedItem::Record(g.prepare_record(&empty_record("R"))),
            checked(&mut g, "C4"),
            PreparedItem::Def(g.prepare_assumed_definition("H", &[], type0)),
            checked(&mut g, "C5"),
            PreparedItem::Def(g.prepare_definition("D", &[], type1, type0)),
            checked(&mut g, "C6"),
            PreparedItem::Def(g.prepare_definition("open", &[], type1, open)),
        ];
        let checking = g.begin_checking(&items.iter().collect::<Vec<_>>());
        let grant = TrustedAdmission::granted_by_the_user;
        let mut worker = checking.worker(StackBudget::UNLIMITED);
        let fresh = || checking.worker(StackBudget::UNLIMITED);
        let verdicts: Vec<_> = (items.into_iter().enumerate())
            .map(|(k, item)| match (through_a_worker, k % 2 == 0) {
                (true, true) => worker.check(item).verdict,
                (true, false) => worker.admit_trusted(grant(), item),
                (false, true) => fresh().check(item).verdict,
                (false, false) => fresh().admit_trusted(grant(), item),
            })
            .map(|verdict| verdict.map_err(|e| (e.kind, e.words())))
            .collect();
        let installed = g.finish_checking(checking);
        let hashes: Vec<Digest> = (g.defs().iter().flatten())
            .map(|d| g.lookup(&d.name).expect("held"))
            .flat_map(|d| [g.iface_hash(d), g.body_hash(d)])
            .flatten()
            .chain((g.datas().iter().flatten()).map(|d| g.data_hash(d.id).expect("held")))
            .chain((g.records().iter().flatten()).map(|r| g.record_hash(r.id).expect("held")))
            .collect();
        (verdicts, installed, g.trust_report(), hashes)
    };
    let (verdicts, installed, report, hashes) = session(false);
    let refused: Vec<_> = (verdicts.iter().enumerate())
        .filter_map(|(k, v)| v.as_ref().err().map(|e| (k, e.0)))
        .collect();
    let due = [
        (9, ErrorKind::DuplicateDefinition),
        (11, ErrorKind::UnboundVariable),
    ];
    assert_eq!(refused, due, "what the checker's doors refuse");
    assert_eq!(installed, 9, "the items before the first that is refused");
    let on_trust: Vec<&str> = report.on_trust.iter().map(|n| &**n).collect();
    assert_eq!(
        on_trust,
        ["ill-typed", "H", "D", "R"],
        "the report's on_trust"
    );
    let by_a_worker = session(true);
    assert_eq!(
        by_a_worker.0, verdicts,
        "the verdicts (left: through a worker)"
    );
    assert_eq!(
        by_a_worker.1, installed,
        "installed (left: through a worker)"
    );
    assert_eq!(by_a_worker.2, report, "the report (left: through a worker)");
    assert_eq!(by_a_worker.3, hashes, "the hashes (left: through a worker)");
}

/// An extension that contributes nothing.
#[derive(Debug)]
struct Idle;

impl NativeExtension for Idle {
    fn name(&self) -> &'static str {
        "idle"
    }
    fn summary(&self) -> &'static str {
        "nothing"
    }
}

/// `TrustReport::is_clean`: "Whether this session's kernel checked everything it admitted, and runs
/// no native code". A session with an extension enabled, and nothing else to report. The twin: a
/// fresh session.
#[test]
fn a_session_with_an_extension_enabled_is_not_clean() {
    static EXTENSIONS: [ExtensionRef; 1] = [&Idle];
    assert!(
        judged(Globals::on(antt_terms::StackBudget::UNLIMITED))
            .trust_report()
            .is_clean_under::<Decides>()
    );
    let idle = NativeRegistry::new(&EXTENSIONS).select("idle");
    let g = judged(
        Globals::on(antt_terms::StackBudget::UNLIMITED)
            .with_natives(idle.expect("in the registry")),
    );
    let report = g.trust_report();
    assert_eq!(report.native_extensions, ["idle"]);
    assert!(!report.is_clean_under::<Decides>());
}

// ---- clauses ----

/// Two clauses are equal when their equations and their cofibration variables are (`Clause`:
/// "Equality and `Debug` are those of the two slices").
#[test]
fn two_clauses_that_differ_in_a_cofibration_variable() {
    let of = |v| Clause::default().with_var(CofVar::Bound(v));
    assert_eq!(of(0), of(0));
    assert_ne!(of(0), of(1));
}

// ---- content hashes ----
// They are antt-text's, made from the kernel's public API.
// By `digest::hash_term`, two terms "give one stream exactly if they are one tree up to
// α-equivalence". So declarations that differ in more than a binder's
// name differ in their hashes, and one has one hash in every session: each test's control.

mod content_hashes_tell_apart {
    use super::*;

    /// The hashes of the interface and of the body of `f {α β} : Type (l + 1) = Type l`, in a
    /// session of its own.
    fn of_the_universe(l: Level) -> (Digest, Digest) {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let ts = g.terms();
        let (ty, body) = (universe(ts, l.plus(1).expect("small")), universe(ts, l));
        let f = g.add_definition("f", &["α", "β"], ty, body).expect("f");
        (g.iface_hash(f).expect("f"), g.body_hash(f).expect("f"))
    }

    /// `Type α` and `Type β`.
    #[test]
    fn two_definitions_that_differ_in_which_level_parameter_they_name() {
        let at_alpha = of_the_universe(alpha());
        assert_eq!(at_alpha, of_the_universe(alpha()));
        let at_beta = of_the_universe(Level::param(LevelParam(1), 0));
        assert_ne!(at_alpha.0, at_beta.0);
        assert_ne!(at_alpha.1, at_beta.1);
    }

    /// `Type (2 ⊔ α)` and `Type (2 ⊔ (α + 1))`: the constant and the parameter are the same.
    #[test]
    fn two_definitions_that_differ_in_what_they_add_to_a_level_parameter() {
        let two_or = |n| Level::constant(2).max(&Level::param(LevelParam(0), n));
        let (plain, raised) = (of_the_universe(two_or(0)), of_the_universe(two_or(1)));
        assert_eq!(plain, of_the_universe(two_or(0)));
        assert_ne!(plain.0, raised.0);
        assert_ne!(plain.1, raised.1);
    }

    /// `f : Type 1 = Type 0` and `f {α} : Type 1 = Type 0`. "The content hash of definition `d`'s interface: its
    /// level arity, its type" (`DigestsOf::iface_hash`): a reference to the one takes
    /// no level, to the other one.
