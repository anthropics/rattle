// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The terms of a data declaration's signature are read and copied when the declaration is
//! prepared, before any task counts anything. A Rust caller, like the reader of a cache artifact,
//! builds terms with no parser in front, so a small signature can ask for far more than its size:
//! many fields sharing one type, recursive fields under many parameters. Such a declaration is
//! refused as a resource limit by the door it is submitted to, and the session goes on.

use crate::common;
use crate::judged::judged;
use common::Words;

use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::PreparedItem;
use antt_terms::level::{Level, LevelParam};
use antt_terms::store::Limits;
use antt_terms::syntax::{ArenaCapacity, ConRef, Ix, Terms, Tm, TmId};
use antt_terms::{Error, ErrorKind, Globals};
use common::{loaded, promptly};

fn constructor(name: &str, fields: Vec<FieldSig>) -> ConSig {
    ConSig {
        name: name.into(),
        fields,
        sort: 0,
        target_indices: vec![],
        dims: vec![],
        boundary: vec![],
    }
}

fn recursive(name: String) -> FieldSig {
    FieldSig::Rec {
        name,
        doms: vec![],
        sort: 0,
        indices: vec![],
    }
}

/// `data X params : Type 1 where cons`.
fn declaration(params: Vec<(String, TmId)>, cons: Vec<ConSig>) -> DataSig {
    DataSig {
        level_names: vec![],
        level: Level::constant(1),
        params,
        sorts: vec![SortSig {
            name: "X".into(),
            indices: vec![],
        }],
        cons,
    }
}

/// `data X : Type 1 where c : (x₀ … : T) → X` with `fields` fields, all of the one type `t`.
fn sharing(fields: usize, t: TmId) -> DataSig {
    let fields = (0..fields).map(|k| FieldSig::Ext {
        name: format!("x{k}"),
        ty: t,
    });
    declaration(vec![], vec![constructor("c", fields.collect())])
}

fn type0(ts: &Terms) -> TmId {
    ts.add(Tm::Type(ts.level(Level::constant(0))))
}

/// A balanced tree of arrows over `Type 0`, `levels` deep: 2^(levels + 1) - 1 terms, none shared.
/// (Shallow, because the typed check that follows preparation recurses on a type's nesting.)
fn bushy(ts: &Terms, levels: u32) -> TmId {
    if levels == 0 {
        return type0(ts);
    }
    let (a, b) = (bushy(ts, levels - 1), bushy(ts, levels - 1));
    ts.add(Tm::Pi(ts.name("_"), a, b))
}

/// `record { f₀ … : Type 0 }` with `fields` fields: one term over that many entries.
fn wide(ts: &Terms, fields: usize) -> TmId {
    let fs: Vec<_> = (0..fields)
        .map(|k| (ts.name(&format!("f{k}")), type0(ts)))
        .collect();
    ts.add(Tm::RecTy(ts.fields(&fs)))
}

/// Both ways of submitting the declaration `sig` builds, each in a session of its own under
/// `limits`, refuse it as a resource limit, and the session then admits a small declaration. The
/// refusals come back. (Which limit is reported is not the point: where the typed check of the
/// signature meets its task's limit first, that one is. What shows that preparation stopped is
/// that it returned, underived, instead of unwinding with the arena full.)
fn refusals(limits: Limits, sig: impl Fn(&Globals) -> DataSig) -> [Error; 2] {
    let goes_on = |g: &mut Globals| {
        let honest = sharing(1, type0(g.terms()));
        g.add_data(&honest).expect("the session goes on");
    };
    let mut g = judged(Globals::with_limits(limits));
    let one_shot = g
        .add_data(&sig(&g))
        .expect_err("refused by the one-shot door");
    goes_on(&mut g);

    let mut g = judged(Globals::with_limits(limits));
    let prepared = g.prepare_data(sig(&g));
    assert!(!prepared.derived());
    let split = loaded(&mut g, [PreparedItem::Data(prepared)]).expect_err("refused when submitted");
    g.discard_open_terms();
    goes_on(&mut g);
    for refusal in [&one_shot, &split] {
        assert_eq!(
            refusal.kind,
            ErrorKind::ResourceLimit,
            "{}",
            refusal.words()
        );
    }
    [one_shot, split]
}

/// An arena with room for a few times the step limit and no more. Preparation that stops at the
/// limit fits. Preparation that goes on fills the arena, which ends the session instead of refusing
/// the declaration.
fn little_room(max_steps: u64) -> Limits {
    let room = 6 * max_steps as usize;
    Limits::on(antt_terms::StackBudget::UNLIMITED)
        .with_max_steps(max_steps)
        .with_arena(ArenaCapacity {
            nodes: room,
            runs: room,
            interned: 1 << 16,
        })
}

#[test]
fn fields_sharing_a_large_type_are_refused_before_the_arena_fills() {
    // 5,000 copies of 1,023 terms
    refusals(little_room(100_000), |g| {
        sharing(5_000, bushy(g.terms(), 9))
    });
}

#[test]
fn fields_sharing_a_wide_type_are_refused_before_the_arena_fills() {
    // 5,000 copies of one term over 10,000 entries
    refusals(little_room(100_000), |g| {
        sharing(5_000, wide(g.terms(), 10_000))
    });
}

/// `data X (P₀ … : Type 0) : Type 1 where c : X P̄ → … → X P̄ → X P̄`, as many recursive fields as
/// parameters.
fn recursive_fields_under_parameters(g: &Globals, each: usize) -> DataSig {
    let t = type0(g.terms());
    declaration(
        (0..each).map(|k| (format!("P{k}"), t)).collect(),
        vec![
            constructor("first", vec![]),
            constructor("c", (0..each).map(|k| recursive(format!("x{k}"))).collect()),
            constructor("last", vec![]),
        ],
    )
}

/// A recursive field's type spells the sort out at all the parameters, with nothing copied.
#[test]
fn recursive_fields_under_many_parameters_are_refused_before_the_arena_fills() {
    // 2,000 fields of 4,001 terms each
    refusals(little_room(100_000), |g| {
        recursive_fields_under_parameters(g, 2_000)
    });
}

#[test]
fn the_refusal_names_the_constructor_whose_fields_grew() {
    // 500 fields of 1,001 terms each: the typed check of this signature is well within the limit,
    // so the derivation's refusal is the one reported
    let limits = Limits::on(antt_terms::StackBudget::UNLIMITED).with_max_steps(100_000);
    for refusal in refusals(limits, |g| recursive_fields_under_parameters(g, 500)) {
        assert!(
            refusal.words().contains("at constructor `c`"),
            "{}",
            refusal.words()
        );
    }
}

/// `data X : Type 1 where leaf : X; tag : Type 0 → X → X; p : (i : 𝕀) → X [i = 0 ↦ tag e leaf]`, `e`
/// holding 200 redexes that share one λ over one term of 20,000 entries. The derivation contracts no
/// redex, so the shared body is not copied out once for each (which was a dozen terms and 40,000
/// entries a redex, eight million in all). It is derived within a limit of 100,000 terms and as
/// many entries, in 1,318 terms. The check that follows refuses it: the face is junk.
#[test]
fn redexes_that_share_a_wide_body_are_not_copied_out() {
    let limits = little_room(100_000);
    let sig = |g: &Globals| {
        let (ts, own) = (g.terms(), g.next_data_id());
        let t = type0(ts);
        let apply =
            |con: u32, args: &[TmId]| ts.add(Tm::Con(ConRef { data: own, con }, ts.args(args)));
        let body = ts.add(Tm::Sys(ts.args(&vec![t; 20_000])));
        let lam = ts.add(Tm::Lam(ts.name("_"), body));
        let e = (0..200).fold(t, |acc, _| {
            let redex = ts.add(Tm::App(lam, type0(ts)));
            ts.add(Tm::App(acc, redex))
        });
        let mut p = constructor("p", vec![]);
        p.dims = vec!["i".into()];
        let at_zero = ts.add(Tm::CofEq(ts.add(Tm::Var(Ix(0))), ts.add(Tm::I0)));
        p.boundary = vec![(at_zero, apply(1, &[e, apply(0, &[])]))];
        let tagged = FieldSig::Ext {
            name: "a".into(),
            ty: t,
        };
        declaration(
            vec![],
            vec![
                constructor("leaf", vec![]),
                constructor("tag", vec![tagged, recursive("x".into())]),
                p,
            ],
        )
    };
    let mut g = judged(Globals::with_limits(limits));
    let sig = sig(&g);
    let terms = g.terms().len();
    let prepared = g.prepare_data(sig);
    assert!(prepared.derived());
    let built = g.terms().len() - terms;
    assert!(built < 10_000, "the derivation built {built} terms");
    loaded(&mut g, [PreparedItem::Data(prepared)])
        .expect_err("the face is junk, and the check refuses it");
}

/// A hundred thousand fields share a type of a million nodes. The scope walk remembers what it has
/// learned about a node, so this is refused in about a second. Walking the type once per field is
/// 10¹¹ visits.
