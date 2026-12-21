// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A group of items goes into a session whole or not at all (`Globals::begin_group`,
//! `Globals::end_group`), and an id is issued once (`docs/soundness-ledger.md`, I1). This file stands
//! outside the crate, so the compiler holds it to public items.

use crate::common;
use crate::judged::{Decides, judged};

use antt_terms::data::{ConSig, SortSig};
use antt_terms::globals::{DataName, ItemRef, PreparedItem, Statement};
use antt_terms::level::Level;
use antt_terms::native::{ExtensionRef, NativeRegistry};
use antt_terms::syntax::{ConRef, DataId, DefId, RecordId, SortRef, Terms, Tm, TmId};
use antt_terms::trust::TrustedAdmission;
use antt_terms::{Error, ErrorKind, Globals, StackBudget};
use common::digest::Hashed as _;
use common::*;
use std::panic::{AssertUnwindSafe, catch_unwind};

fn type0(ts: &Terms) -> TmId {
    universe(ts, zero())
}

fn type1(ts: &Terms) -> TmId {
    universe(ts, Level::constant(1))
}

fn def(ts: &Terms, d: DefId) -> TmId {
    ts.add(Tm::Def(d, levels(ts, &[])))
}

fn record(ts: &Terms, r: RecordId) -> TmId {
    ts.add(Tm::RecordTy(r, levels(ts, &[])))
}

/// The ids of [`fill`]'s items.
#[derive(Clone, Copy, PartialEq, Debug)]
struct Filled {
    a: DefId,
    b: DefId,
    d: DataId,
    r: RecordId,
    h: DefId,
}

const NAMES: [&str; 7] = ["M.A", "M.B", "M.D", "M.c", "M.l", "M.R", "M.h"];

/// `M.A : Type 1 = Type 0`, `M.B : Type 1 = M.A`,
/// `data M.D = M.c | M.l [i] [i = 0 ↦ M.c | i = 1 ↦ M.c]`, `record M.R`, and `M.h : M.D` with no body.
fn fill(g: &mut Globals) -> Filled {
    let (t1, t0) = (type1(g.terms()), type0(g.terms()));
    let a = g.add_definition("M.A", &[], t1, t0).expect("M.A");
    let of_a = def(g.terms(), a);
    let b = g.add_definition("M.B", &[], t1, of_a).expect("M.B");
    let l = {
        let ts = g.terms();
        let c = point(ts, g.next_data_id(), 0, &[]);
        ConSig {
            dims: vec!["i".into()],
            boundary: vec![(at_end(ts, 0, Tm::I0), c), (at_end(ts, 0, Tm::I1), c)],
            ..constant("M.l")
        }
    };
    let d = (g.add_data(&plain("M.D", vec![constant("M.c"), l]))).expect("M.D");
    let r = g.add_record(&empty_record("M.R")).expect("M.R");
    let of_d = sort(g.terms(), d, &[], &[]);
    let h = (g.add_assumed_definition("M.h", &[], of_d)).expect("M.h");
    Filled { a, b, d, r, h }
}

/// Closed terms that name each item of `f`, the data declaration by each form that names one, each
/// with the kind of the refusal of a term that names nothing.
fn naming(ts: &Terms, f: Filled) -> [(TmId, ErrorKind); 8] {
    let path = Tm::PathCon(ConRef { data: f.d, con: 1 }, levels(ts, &[]));
    let elim = Tm::Elim(SortRef { data: f.d, sort: 0 }, levels(ts, &[zero()]));
    [
        (def(ts, f.a), ErrorKind::UnknownDefinition),
        (def(ts, f.b), ErrorKind::UnknownDefinition),
        (def(ts, f.h), ErrorKind::UnknownDefinition),
        (sort(ts, f.d, &[], &[]), ErrorKind::UnknownData),
        (point(ts, f.d, 0, &[]), ErrorKind::UnknownData),
        (ts.add(path), ErrorKind::UnknownData),
        (ts.add(elim), ErrorKind::UnknownData),
        (record(ts, f.r), ErrorKind::UnknownData),
    ]
}

fn kind<T>(r: Result<T, Error>) -> ErrorKind {
    match r {
        Ok(_) => panic!("accepted, but a refusal was expected"),
        Err(e) => e.kind,
    }
}

/// What each road into the kernel says of `X : ty = body`: the one-shot call, `judge`, a load that
/// checks and a load on trust. Nothing is left of it.
fn by_every_road(g: &mut Globals, ty: TmId, body: TmId) -> [Result<(), Error>; 4] {
    g.begin_group();
    let one_shot = g.add_definition("X", &[], ty, body).map(|_| ());
    g.end_group(false);
    let judged = (g.judge(&[], Statement::Holds { ty, tm: body })).map(|_| ());
    let mut load = |on_trust: bool| {
        let item = PreparedItem::Def(g.prepare_definition("X", &[], ty, body));
        let checking = g.begin_checking(&[&item]);
        let verdict = {
            let fresh = || checking.worker(StackBudget::UNLIMITED);
            match on_trust {
                true => fresh().admit_trusted(TrustedAdmission::granted_by_the_user(), item),
                false => fresh().check(item).verdict,
            }
        };
        drop(checking);
        g.abandon_prepared();
        verdict
    };
    [one_shot, judged, load(false), load(true)]
}

/// Takes `items`, which are all that is prepared, on trust.
fn take_on_trust<const N: usize>(g: &mut Globals, items: [PreparedItem; N]) {
    let checking = g.begin_checking(&items.iter().collect::<Vec<_>>());
    let fresh = || checking.worker(StackBudget::UNLIMITED);
    for item in items {
        let grant = TrustedAdmission::granted_by_the_user();
        fresh().admit_trusted(grant, item).expect("admitted");
    }
    assert_eq!(g.finish_checking(checking), N);
}

/// Every term of `terms` is refused by every road, with its kind.
fn each_is_refused(g: &mut Globals, terms: &[(TmId, ErrorKind)]) {
    for &(t, unknown) in terms {
        // (a point constructor is checked against its type, which names the declaration too)
        let ty = type1(g.terms());
        for (road, verdict) in by_every_road(g, ty, t).into_iter().enumerate() {
            assert_eq!(kind(verdict), unknown, "road {road}, term {t:?}");
        }
    }
}

/// After `end_group(false)` the session holds what it held when the group was opened: the same items,
/// the same trust report, and none of the group's names.
#[test]
fn a_withdrawn_group_leaves_nothing() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    two(&mut g);
    let before: Vec<ItemRef> = g.item_refs().collect();
    let (report, on_trust) = (g.trust_report(), g.admitted_on_trust());
    g.begin_group();
    let f = fill(&mut g);
    assert!(NAMES.iter().all(|n| g.name_taken(n)) && g.name_heads_an_item("M"));
    assert_eq!(g.trust_report().assumed.len(), 1);
    g.end_group(false);
    assert_eq!(g.item_refs().collect::<Vec<_>>(), before);
    assert_eq!(
        (g.trust_report(), g.admitted_on_trust()),
        (report, on_trust)
    );
    for name in NAMES {
        assert!(!g.name_taken(name) && !g.name_taken_for_con(name), "{name}");
        assert!(
            g.lookup(name).is_none() && g.lookup_data(name).is_none(),
            "{name}"
        );
        assert!(g.cons_named(name).is_empty(), "{name}");
    }
    assert!(!g.name_heads_an_item("M"));
    assert!(g.def(f.a).is_none() && g.def(f.b).is_none() && g.def(f.h).is_none());
    assert!(g.data(f.d).is_none() && g.record(f.r).is_none());
    g.mentions_cover_traces().expect("what is left is whole");
}

/// A constructor's name that another declaration shares is still that declaration's.
#[test]
fn a_withdrawn_constructor_leaves_the_others_of_its_name() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let kept = (g.add_data(&plain("K", vec![constant("c")]))).expect("K");
    g.begin_group();
    (g.add_data(&plain("W", vec![constant("c"), constant("w")]))).expect("W");
    assert_eq!(g.cons_named("c").len(), 2);
    g.end_group(false);
    assert_eq!(
        g.cons_named("c").iter().map(|c| c.data).collect::<Vec<_>>(),
        [kept]
    );
    assert!(g.cons_named("w").is_empty());
}

/// The same items can be admitted again under the same names. They get ids of their own, and a term
/// that was built for a withdrawn item names nothing, by whatever road it comes.
#[test]
fn a_withdrawn_id_is_not_issued_again() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    g.begin_group();
    let first = fill(&mut g);
    let stale = naming(g.terms(), first);
    g.end_group(false);
    let again = fill(&mut g);
    assert!(
        again.a > first.h && again.d > first.d && again.r > first.r,
        "{again:?}"
    );
    each_is_refused(&mut g, &stale);
    // (the twins, which name the items that are there)
    let (t1, t0) = (type1(g.terms()), type0(g.terms()));
    for (k, (t, ty)) in [
        (def(g.terms(), again.a), t1),
        (sort(g.terms(), again.d, &[], &[]), t0),
    ]
    .into_iter()
    .enumerate()
    {
        for (road, verdict) in by_every_road(&mut g, ty, t).into_iter().enumerate() {
            verdict.unwrap_or_else(|e| panic!("twin {k}, road {road}: {e}"));
        }
    }
    // (and each of the stale terms' own twins, on trust: there the scope pass alone is asked, so that
    // most of them are not of `Type 1` does not matter)
    for (k, (t, _)) in naming(g.terms(), again).into_iter().enumerate() {
        let [.., on_trust] = by_every_road(&mut g, t1, t);
        on_trust.unwrap_or_else(|e| panic!("twin {k} of the stale terms: {e}"));
    }
}

/// Each sort's name and each constructor's goes with a declaration of several sorts.
#[test]
fn a_withdrawn_declaration_of_two_sorts_leaves_none_of_its_names() {
    let sorts = ["Even", "Odd"].map(|name| SortSig {
        name: name.into(),
        indices: vec![],
    });
    let of_odd = ConSig {
        sort: 1,
        ..constant("o")
    };
    let sig = data(sorts.to_vec(), vec![constant("e"), of_odd]);
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    g.begin_group();
    let first = g.add_data(&sig).expect("Even and Odd");
    let odd = SortRef {
        data: first,
        sort: 1,
    };
    assert_eq!(g.lookup_data("Odd"), Some(DataName::Sort(odd)));
    assert_eq!(
        g.cons_named("o"),
        [ConRef {
            data: first,
            con: 1
        }]
    );
    g.end_group(false);
    for name in ["Even", "Odd", "e", "o"] {
        assert!(!g.name_taken(name) && !g.name_taken_for_con(name), "{name}");
        assert!(
            g.lookup_data(name).is_none() && g.cons_named(name).is_empty(),
            "{name}"
        );
    }
    assert_eq!(g.add_data(&sig).expect("again"), DataId(first.0 + 1));
}

/// With `keep` the session is the one that no group was opened in.
#[test]
fn a_kept_group_is_as_if_none_had_been_opened() {
    let (mut plain, mut grouped) = (
        judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
        judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
    );
    let f = fill(&mut plain);
    grouped.begin_group();
    assert_eq!(fill(&mut grouped), f);
    grouped.end_group(true);
    let seen = |g: &Globals| {
        let hashes: Vec<_> = (g.defs().iter().flatten())
            .map(|d| (d.name.clone(), g.lookup(&d.name).expect("held")))
            .map(|(name, d)| (name, g.iface_hash(d), g.body_hash(d)))
            .collect();
        (g.item_refs().collect::<Vec<_>>(), hashes, g.trust_report())
    };
    assert_eq!(seen(&grouped), seen(&plain));
    // (and it is closed for good: the next group's end does not reach it)
    grouped.begin_group();
    grouped.end_group(false);
    assert_eq!(seen(&grouped), seen(&plain));
}

/// What a load installs inside a group goes with the group. Here an item of each kind is taken on
/// trust: the trust report and its count are then those of before the group, which list what was
/// taken on trust before it.
#[test]
fn a_load_inside_a_withdrawn_group_goes_with_it() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let (t1, t0) = (type1(g.terms()), type0(g.terms()));
    let earlier = [PreparedItem::Def(g.prepare_definition("K", &[], t1, t0))];
    take_on_trust(&mut g, earlier);
    let before: Vec<ItemRef> = g.item_refs().collect();
    let (report, on_trust) = (g.trust_report(), g.admitted_on_trust());
    assert_eq!((report.on_trust.len(), on_trust), (1, 1));
    g.begin_group();
    let items = [
        PreparedItem::Def(g.prepare_definition("A", &[], t1, t0)),
        PreparedItem::Data(g.prepare_data(plain("D", vec![constant("c")]))),
        PreparedItem::Record(g.prepare_record(&empty_record("R"))),
    ];
    take_on_trust(&mut g, items);
    assert_eq!(
        (g.trust_report().on_trust.len(), g.admitted_on_trust()),
        (4, 4)
    );
    g.end_group(false);
    assert_eq!(g.item_refs().collect::<Vec<_>>(), before);
    assert_eq!(
        (g.trust_report(), g.admitted_on_trust()),
        (report, on_trust)
    );
}

/// A session that kept nothing of what it was given holds only the prelude, whatever ids it has
/// spent. One that kept a group does not.
#[test]
fn a_session_that_kept_nothing_holds_only_the_prelude() {
    type Touch = fn(&mut Globals);
    let touches: [(&str, Touch, bool); 3] = [
        (
            "a withdrawn group",
            |g| {
                g.begin_group();
                fill(g);
                g.end_group(false);
            },
            true,
        ),
        (
            "an abandoned item of each kind",
            |g| {
                let (t1, t0) = (type1(g.terms()), type0(g.terms()));
                let _ = g.prepare_definition("A", &[], t1, t0);
                let _ = g.prepare_data(plain("D", vec![constant("c")]));
                let _ = g.prepare_record(&empty_record("R"));
                g.abandon_prepared();
            },
            true,
        ),
        (
            "a kept group",
            |g| {
                g.begin_group();
                fill(g);
                g.end_group(true);
            },
            false,
        ),
    ];
    for (what, touch, only_the_prelude) in touches {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        touch(&mut g);
        assert_eq!(g.holds_only_prelude(), only_the_prelude, "{what}");
    }
}

/// An id that `prepare_…` issued and that was abandoned is spent: the item prepared next gets the
/// next one, and a term built for the abandoned item names nothing.
#[test]
fn an_abandoned_id_is_not_issued_again() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let (t1, t0) = (type1(g.terms()), type0(g.terms()));
    let a = g.prepare_definition("A", &[], t1, t0).id();
    let d = g.prepare_data(plain("D", vec![constant("c")])).id();
    let r = g.prepare_record(&empty_record("R")).id();
    let ts = g.terms();
    let stale = [
        (def(ts, a), ErrorKind::UnknownDefinition),
        (sort(ts, d, &[], &[]), ErrorKind::UnknownData),
        (record(ts, r), ErrorKind::UnknownData),
    ];
    g.abandon_prepared();
    assert!(g.def(a).is_none() && g.data(d).is_none() && g.record(r).is_none());
    let next = g.prepare_definition("A", &[], t1, t0);
    assert_eq!(next.id(), DefId(a.0 + 1));
    assert_eq!(g.next_data_id(), DataId(d.0 + 1));
    loaded(&mut g, [PreparedItem::Def(next)]).expect("A");
    assert_eq!(g.lookup("A"), Some(DefId(a.0 + 1)));
    each_is_refused(&mut g, &stale);
}

/// A load installs its items up to the first that was refused. The ids of the rest are spent.
#[test]
fn what_a_load_does_not_install_is_not_issued_again() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let (t1, t0) = (type1(g.terms()), type0(g.terms()));
    let items = [
        PreparedItem::Def(g.prepare_definition("A", &[], t1, t0)),
        PreparedItem::Def(g.prepare_definition("ill-typed", &[], t0, t0)),
        PreparedItem::Def(g.prepare_definition("C", &[], t1, t0)),
    ];
    let ids = items.each_ref().map(|i| match i.item() {
        ItemRef::Def(d) => d,
        other => panic!("{other:?}"),
    });
    let checking = g.begin_checking(&items.iter().collect::<Vec<_>>());
    let fresh = || checking.worker(StackBudget::UNLIMITED);
    let verdicts = items.map(|item| fresh().check(item).verdict.is_ok());
    assert_eq!(verdicts, [true, false, true]);
    assert_eq!(g.finish_checking(checking), 1);
    assert!(g.def(ids[0]).is_some() && g.def(ids[1]).is_none() && g.def(ids[2]).is_none());
    let c = g.add_definition("C", &[], t1, t0).expect("C");
    assert_eq!(c, DefId(ids[2].0 + 1));
    let stale: Vec<_> = (ids[1..].iter())
        .map(|&d| (def(g.terms(), d), ErrorKind::UnknownDefinition))
        .collect();
    each_is_refused(&mut g, &stale);
}

/// A one-shot call hands its candidate's id to nobody unless it admits it, but a caller can foretell
/// that id (`next_data_id`, a table's length) and write terms on it. So a refused candidate's id is
/// spent, at each of the four calls and whatever refused it, a taken name too. It keeps an empty row,
/// the next candidate gets the next id, and a term written on it names nothing, by whatever road it
/// comes.
#[test]
fn a_one_shot_call_that_refuses_spends_its_id() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let (t1, t0) = (type1(g.terms()), type0(g.terms()));
    g.add_definition("taken", &[], t1, t0).expect("taken");
    let held: Vec<ItemRef> = g.item_refs().collect();
    let lengths = |g: &Globals| [g.defs().len(), g.datas().len(), g.records().len()];
    let before = lengths(&g).map(|n| u32::try_from(n).expect("few"));
    assert_eq!(g.next_data_id(), DataId(before[1]));

    let mut cost = antt_terms::globals::TaskCost::default();
    assert_eq!(
        kind(g.add_definition("ill-typed", &[], t0, t0)),
        ErrorKind::TypeMismatch
    );
    assert_eq!(
        kind(g.add_definition_with_cost(&mut cost, "taken", &[], t1, t0)),
        ErrorKind::DuplicateDefinition
    );
    assert_eq!(
        cost.steps, 0,
        "a taken name is refused before anything runs"
    );
    assert_eq!(
        kind(g.add_assumed_definition("taken", &[], t0)),
        ErrorKind::DuplicateDefinition
    );
    let hole = g.terms().add(Tm::Meta(antt_terms::syntax::MetaId(0)));
    assert_eq!(
        kind(g.add_assumed_definition("typed by a hole", &[], hole)),
        ErrorKind::MetaInKernel
    );
    let no_such_sort = ConSig {
        sort: 7,
        ..constant("c")
    };
    assert_eq!(
        kind(g.add_data(&plain("D", vec![no_such_sort]))),
        ErrorKind::InvalidSignature
    );
    assert_eq!(
        kind(g.add_data(&plain("taken", vec![constant("c")]))),
        ErrorKind::DuplicateDefinition
    );
    let too_large = antt_terms::record::RecordSig {
        fields: vec![("f".into(), t0)],
        ..empty_record("R")
    };
    assert_eq!(kind(g.add_record(&too_large)), ErrorKind::InvalidSignature);
    assert_eq!(
        kind(g.add_record(&empty_record("taken"))),
        ErrorKind::DuplicateDefinition
    );

