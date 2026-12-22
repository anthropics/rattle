





























                        constructor("leaf", vec![]),
                        constructor("node", vec![recursive("l".into()), recursive("r".into())]),
                        path("p", vec![(at_zero, face)]),
                        path("seg", vec![]),
                    ],
                    interned: 1 << 21,
                    nodes: 1 << 24,
                    runs: 1 << 24,
                    vec![
                    vec![],
                )
                ..constructor(name, vec![])
                ..declaration(
                .add_definition("t", &[], ty, body)
                .chain([("f".into(), f)])
                .collect(),
                .collect();
                .expect_err("no such field");
                .map(|k| ts.level(Level::param(LevelParam(k), 0)))
                boundary,
                ConRef { data: own, con: 2 },
                constructor("leaf", vec![]),
                constructor("tag", vec![tagged, recursive("x".into())]),
                dims: vec!["i".into()],
                level: Level::constant(0),
                level_names: (0..LEVELS).map(|k| format!("l{k}")).collect(),
                Limits::on(antt_terms::StackBudget::UNLIMITED).with_arena(ArenaCapacity {
                p,
                proj(0, "A"),
                proj(2, "B"),
                proj(4, "A"),
                proj(5, last),
                r,
                r,
                three,
                ts.add(Tm::Con(ConRef { data: own, con: 1 }, ts.args(&[m, m])))
                ts.add(Tm::Lam(ts.name("_"), b))
                ts.level_args(&[ts.level(Level::constant(0))]),
                ts.level_args(&[ts.level(Level::constant(3))]),
                ts.level_args(&levels),
                var(2),
                var(5),
                }),
            "{}",
            "{}",
            (before.iter().rev()).fold(*last, |b, a| ts.add(Tm::Pi(ts.name("_"), *a, b)))
            ));
            ));
            ));
            ));
            ..record_sharing(10, t)
            .collect();
            .map(|k| (ts.name(&format!("f{k}")), if k == 0 { p } else { t }))
            // {l} (P Q : Type 0) (r : R {3} P Q) → r.A → Q → r.B → P → r.A → r.last → Type 3
            ],
            ];
            assert!(g.prepare_data(sig).derived());
            assert_eq!(g.add_definition(last, &["l"], ty, body).is_ok(), admitted);
            assert_eq!(refused.kind, ErrorKind::UnknownField);
            const LEVELS: u32 = 1_000_000;
            constructor("c", (0..each).map(|k| recursive(format!("x{k}"))).collect()),
            constructor("first", vec![]),
            constructor("last", vec![]),
            ErrorKind::ResourceLimit,
            fields: (["V", "W", "A", "U", "B"].map(of_type0).into_iter())
            indices: vec![],
            interned: 1 << 16,
            let (last, before) = parts.split_last().expect("a codomain");
            let (three, t) = (universe(ts, Level::constant(3)), type0(ts));
            let (ts, own) = (g.terms(), g.next_data_id());
            let at = ts.add(Tm::App(ts.add(Tm::App(former, var(1))), var(0)));
            let at = ts.add(Tm::App(ts.add(Tm::App(former, var(1))), var(0)));
            let at_zero = ts.add(Tm::CofEq(ts.add(Tm::Var(Ix(0))), ts.add(Tm::I0)));
            let body = (0..3).fold(ts.add(Tm::Proj(var(0), ts.name(missing))), |b, _| {
            let body = lam(lam(lam(proj(0, "f"))));
            let face = (0..16).fold(seg_0, |m, _| {
            let former = ts.add(Tm::RecordTy(
            let former = ts.add(Tm::RecordTy(
            let its = [
            let lam = |b| ts.add(Tm::Lam(ts.name("_"), b));
            let leaf = ts.add(Tm::Var(Ix(2_000)));
            let levels: Vec<_> = (0..LEVELS)
            let limits = Limits::on(antt_terms::StackBudget::UNLIMITED).with_max_steps(100_000);
            let mut g = judged(Globals::with_limits(
            let path = |name: &str, boundary: Vec<(TmId, TmId)>| ConSig {
            let proj = |i, f| ts.add(Tm::Proj(var(i), ts.name(f)));
            let redex = ts.add(Tm::App(lam, type0(ts)));
            let refused = g
            let seg = ts.add(Tm::PathCon(
            let seg_0 = ts.add(Tm::App(seg, ts.add(Tm::I0)));
            let sig = DataSig {
            let t = (0..2_000).fold(leaf, |t, _| ts.add(Tm::Pi(ts.name("_"), t, t)));
            let t = type0(ts);
            let ts = g.terms();
            let ts = g.terms();
            let ts = g.terms();
            let ty = arrows(ts, &[t, t, at, arrows(ts, &its)]);
            let ty = arrows(ts, &[t, t, at, t]);
            let var = |i| ts.add(Tm::Var(Ix(i)));
            let var = |i| ts.add(Tm::Var(Ix(i)));
            level: Level::param(LevelParam(0), 1),
            level_names: vec!["l".into()],
            name,
            name: "a".into(),
            name: "R".into(),
            name: "X".into(),
            nodes: room,
            params: vec![of_type0("P"), of_type0("Q")],
            record_over(ts, 2_001, 1, t)
            refusal.kind,
            refusal.words()
            refusal.words()
            refusal.words().contains("at constructor `c`"),
            refusals(limits, |g| sharing(100_000, bushy(g.terms(), 19)));
            runs: room,
            ts.add(Tm::App(acc, redex))
            ty: t,
            vec![
            vec![],
            |con: u32, args: &[TmId]| ts.add(Tm::Con(ConRef { data: own, con }, ts.args(args)));
            });
            });
            };
            };
        "are a shared node's level arguments compared at every visit?",
        "is the scope walk visiting the type once per field?",
        (0..each).map(|k| (format!("P{k}"), t)).collect(),
        )
        );
        );
        ..record_sharing(fields, t)
        .add_data(&sig(&g))
        .collect();
        .expect_err("refused by the one-shot door");
        .expect_err("the face is junk, and the check refuses it");
        .map(|k| (ts.name(&format!("f{k}")), type0(ts)))
        .with_arena(ArenaCapacity {
        .with_max_steps(max_steps)
        // (the first `A` and the first `B` are one node)
        // a name that is no field's, first met between two that are, and one met after them all
        // record R {l} (P Q : Type 0) where V W A U B : Type 0; f : A → Q → B → P → A → B → Type l
        ],
        assert!(
        assert_eq!(
        boundary: vec![],
        bushy_over(ts, levels - 1, leaf),
        bushy_over(ts, levels - 1, leaf),
        cons,
        declaration(
        dims: vec![],
        doms: vec![],
        fields,
        fields: (0..fields).map(|k| (format!("x{k}"), t)).collect(),
        for (last, admitted) in [("B", true), ("A", false), ("U", false)] {
        for missing in ["P", "_", "g"] {
        g.add_data(&honest).expect("the session goes on");
        g.add_record(&sig).expect("admitted");
        g.set_limits(limits);
        g.set_limits(limits.with_max_steps(prepared_under));
        indices: vec![],
        let (p, t) = (ts.add(Tm::Var(Ix(0))), type0(ts));
        let (ts, own) = (g.terms(), g.next_data_id());
        let (two, own) = (var(2), universe(ts, Level::param(LevelParam(0), 0)));
        let apply =
        let arrows = |ts: &Terms, parts: &[TmId]| {
        let at_zero = ts.add(Tm::CofEq(ts.add(Tm::Var(Ix(0))), ts.add(Tm::I0)));
        let body = ts.add(Tm::Sys(ts.args(&vec![t; 20_000])));
        let e = (0..200).fold(t, |acc, _| {
        let f = arrows(ts, &[two, var(6), two, var(9), var(6), var(5), own]);
        let fs: Vec<_> = (0..10_000)
        let honest = sharing(1, type0(g.terms()));
        let lam = ts.add(Tm::Lam(ts.name("_"), body));
        let limits = little_room(100_000);
        let mut g = judged(Globals::with_limits(limits));
        let mut p = constructor("p", vec![]);
        let name = format!("R{k}");
        let of_type0 = |x: &str| (x.to_string(), type0(ts));
        let prepared = g.prepare_record(&sig);
        let r = prepared.id();
        let sig = antt_terms::record::RecordSig {
        let sig = antt_terms::record::RecordSig {
        let t = type0(ts);
        let tagged = FieldSig::Ext {
        let ts = g.terms();
        let ts = g.terms();
        let universe = |ts: &Terms, l| ts.add(Tm::Type(ts.level(l)));
        let var = |i| ts.add(Tm::Var(Ix(i)));
        level: Level::constant(1),
        level: Level::constant(1),
        level_names: vec![],
        level_names: vec![],
        loaded(&mut g, [PreparedItem::Record(prepared)]).expect("admitted");
        name,
        name: "R".into(),
        name: format!("x{k}"),
        name: name.into(),
        p.boundary = vec![(at_zero, apply(1, &[e, apply(0, &[])]))];
        p.dims = vec!["i".into()];
        params,
        params: (0..params).map(|k| (format!("P{k}"), type0(ts))).collect(),
        params: vec![],
        record_over(g.terms(), 10, 5_000, bushy_over(g.terms(), 9, 9))
        record_over(ts, 1, 5_000, ts.add(Tm::RecTy(ts.fields(&fs))))
        recursive_fields_under_parameters(g, 2_000)
        return ts.add(Tm::Var(Ix(leaf)));
        return type0(ts);
        sharing(5_000, bushy(g.terms(), 9))
        sharing(5_000, wide(g.terms(), 10_000))
        sort: 0,
        sort: 0,
        sorts: vec![SortSig {
        target_indices: vec![],
        the_record_door_answers(little_room(100_000), |g| {
        ty: t,
        vec![
        || {
        || {
        }
        }
        })
        })
        });
        },
        },
        };
        };
        };
        };
        }],
    )
    );
    );
    );
    // 2,000 fields of 4,001 terms each
    // 5,000 copies of 1,023 terms
    // 5,000 copies of one term over 10,000 entries
    // 5,000 walks over 1,023 terms
    // 5,000 walks over one term of 10,000 entries
    // 500 fields of 1,001 terms each: the typed check of this signature is well within the limit,
    // so the derivation's refusal is the one reported
    [one_shot, split]
    _ = g.add_record(&sig);
    antt_terms::record::RecordSig {
    antt_terms::record::RecordSig {
    antt_terms::with_large_stack(|_| {
    assert!(!prepared.derived());
    assert!(built < 10_000, "the derivation built {built} terms");
    assert!(prepared.derived());
    ConSig {
    DataSig {
    declaration(
    declaration(vec![], vec![constructor("c", fields.collect())])
    FieldSig::Rec {
    for k in 0..200 {
    for prepared_under in [0, 100_000] {
    for refusal in [&one_shot, &split] {
    for refusal in refusals(limits, |g| recursive_fields_under_parameters(g, 500)) {
    g.add_data(&honest).expect("the session goes on");
    g.discard_open_terms();
    goes_on(&mut g);
    goes_on(&mut g);
    if levels == 0 {
    if levels == 0 {
    let (a, b) = (
    let (a, b) = (bushy(ts, levels - 1), bushy(ts, levels - 1));
    let built = g.terms().len() - terms;
    let fields = (0..fields).map(|k| FieldSig::Ext {
    let fs: Vec<_> = (0..fields)
    let goes_on = |g: &mut Globals| {
    let honest = sharing(1, type0(g.terms()));
    let limits = Limits::on(antt_terms::StackBudget::UNLIMITED).with_max_steps(100_000);
    let limits = little_room(100_000);
    let mut g = judged(Globals::with_limits(limits));
    let mut g = judged(Globals::with_limits(limits));
    let mut g = judged(Globals::with_limits(limits));
    let mut g = judged(Globals::with_limits(limits));
    let mut g = judged(Globals::with_limits(little_room(100_000)));
    let one_shot = g
    let prepared = g.prepare_data(sig(&g));
    let prepared = g.prepare_data(sig);
    let room = 6 * max_steps as usize;
    let sig = sig(&g);
    let sig = sig(&g);
    let sig = |g: &Globals| {
    let split = loaded(&mut g, [PreparedItem::Data(prepared)]).expect_err("refused when submitted");
    let t = bushy(g.terms(), 9);
    let t = type0(g.terms());
    let terms = g.terms().len();
    limits: Limits,
    Limits::on(antt_terms::StackBudget::UNLIMITED)
    loaded(&mut g, [PreparedItem::Data(prepared)])
    promptly(
    promptly(
    refusals(little_room(100_000), |g| {
    refusals(little_room(100_000), |g| {
    refusals(little_room(100_000), |g| {
    sig: impl Fn(&Globals) -> antt_terms::record::RecordSig,
    the_record_door_answers(little_room(100_000), |g| {
    the_record_door_answers(little_room(100_000), |g| {
    ts.add(Tm::Pi(ts.name("_"), a, b))
    ts.add(Tm::Pi(ts.name("_"), a, b))
    ts.add(Tm::RecTy(ts.fields(&fs)))
    ts.add(Tm::Type(ts.level(Level::constant(0))))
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
    });
    });
    });
    });
    });
    });
    });
    };
    };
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
#[test]
#[test]
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! builds terms with no parser in front, so a small signature can ask for far more than its size:
//! many fields sharing one type, recursive fields under many parameters. Such a declaration is
//! prepared, before any task counts anything. A Rust caller, like the reader of a cache artifact,
//! refused as a resource limit by the door it is submitted to, and the session goes on.
//! The terms of a data declaration's signature are read and copied when the declaration is
/// (Shallow, because the typed check that follows preparation recurses on a type's nesting.)
/// 10¹¹ visits.
/// [`bushy`] with the variable `leaf` at every leaf: free, if `leaf` is `levels` or more.
/// `data X (P₀ … : Type 0) : Type 1 where c : X P̄ → … → X P̄ → X P̄`, as many recursive fields as
/// `data X : Type 1 where c : (x₀ … : T) → X` with `fields` fields, all of the one type `t`.
/// `data X : Type 1 where leaf : X; tag : Type 0 → X → X; p : (i : 𝕀) → X [i = 0 ↦ tag e leaf]`, `e`
/// `data X params : Type 1 where cons`.
/// `data X {ℓ₀ …} : Type 0 where leaf : X; node : X → X → X; seg : (i : 𝕀) → X;
/// `limits`, refuse it as a resource limit, and the session then admits a small declaration. The
/// `node m m` over ONE `seg{ℓ̄} 0`. The walk of the face meets that node 65,536 times, well within
/// `record R (P₀ … : Type 0) : Type 1` with `fields` fields, all of the one type `t`.
/// `record R : Type 1` with `fields` fields, all of the one type `t`.
/// `record { f₀ … : Type 0 }` with `fields` fields: one term over that many entries.
/// A balanced tree of arrows over `Type 0`, `levels` deep: 2^(levels + 1) - 1 terms, none shared.
/// A hundred thousand fields share a type of a million nodes. The scope walk remembers what it has
/// A projection's type, with the list of the fields that it names and with none (prepared under a limit of no step).
/// A recursive field's type spells the sort out at all the parameters, with nothing copied.
/// An arena with room for a few times the step limit and no more. Preparation that stops at the
/// Both ways of submitting the declaration `sig` builds, each in a session of its own under
/// comparisons.
/// entries a redex, eight million in all). It is derived within a limit of 100,000 terms and as
/// holding 200 redexes that share one λ over one term of 20,000 entries. The derivation contracts no
/// learned about a node, so this is refused in about a second. Walking the type once per field is
/// limit fits. Preparation that goes on fills the arena, which ends the session instead of refusing
/// many entries, in 1,318 terms. The check that follows refuses it: the face is junk.
/// No type is copied, so records that share one leave the arena its room.
/// One field of 2,001 terms, each met under every number of binders up to its depth: two million looks.
/// p : (i : 𝕀) → X [i = 0 ↦ m]`, with a million level parameters and `m` sixteen levels of
/// parameters.
/// redex, so the shared body is not copied out once for each (which was a dozen terms and 40,000
/// refusals come back. (Which limit is reported is not the point: where the typed check of the
/// signature meets its task's limit first, that one is. What shows that preparation stopped is
/// that it returned, underived, instead of unwinding with the arena full.)
/// the declaration.
/// The door answers (a verdict, not an unwinding with the arena full), and the session goes on.
/// the step limit, and compares its level arguments once. Comparing them at every visit is 6.5·10¹⁰
fn a_projection_has_one_type_with_the_list_and_by_the_walk() {
fn a_records_fields_share_a_large_open_type() {
fn a_records_fields_share_a_wide_open_type() {
fn a_records_open_field_is_shared_under_many_binders() {
fn a_shared_path_constructor_under_many_level_parameters_is_prepared_promptly() {
fn bushy(ts: &Terms, levels: u32) -> TmId {
fn bushy_over(ts: &Terms, levels: u32, leaf: u32) -> TmId {
fn constructor(name: &str, fields: Vec<FieldSig>) -> ConSig {
fn declaration(params: Vec<(String, TmId)>, cons: Vec<ConSig>) -> DataSig {
fn fields_sharing_a_large_type_are_refused_before_the_arena_fills() {
fn fields_sharing_a_very_large_type_are_refused_promptly() {
fn fields_sharing_a_wide_type_are_refused_before_the_arena_fills() {
fn little_room(max_steps: u64) -> Limits {
fn record_over(ts: &Terms, params: usize, fields: usize, t: TmId) -> antt_terms::record::RecordSig {
fn record_sharing(fields: usize, t: TmId) -> antt_terms::record::RecordSig {
fn records_that_share_a_closed_type_leave_room() {
fn recursive(name: String) -> FieldSig {
fn recursive_fields_under_many_parameters_are_refused_before_the_arena_fills() {
fn recursive_fields_under_parameters(g: &Globals, each: usize) -> DataSig {
fn redexes_that_share_a_wide_body_are_not_copied_out() {
fn refusals(limits: Limits, sig: impl Fn(&Globals) -> DataSig) -> [Error; 2] {
fn sharing(fields: usize, t: TmId) -> DataSig {
fn the_record_door_answers(
fn the_refusal_names_the_constructor_whose_fields_grew() {
fn type0(ts: &Terms) -> TmId {
fn wide(ts: &Terms, fields: usize) -> TmId {
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::PreparedItem;
use antt_terms::level::{Level, LevelParam};
use antt_terms::store::Limits;
use antt_terms::syntax::{ArenaCapacity, ConRef, Ix, Terms, Tm, TmId};
use antt_terms::{Error, ErrorKind, Globals};
use common::Words;
use common::{loaded, promptly};
use crate::common;
use crate::judged::judged;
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
}
}
}
}
}
}
}
}
}
