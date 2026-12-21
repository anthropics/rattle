



















                    .contains("nested deeper than the checker can follow"),
                    .words()
                "{nests}: {}",
                "{nests}: {}",
                "{shares}: {}",
                "{shares}: {}",
                con: SEG,
                data: own,
                ErrorKind::ResourceLimit,
                ErrorKind::ResourceLimit,
                let stack = StackBudget::at_thread_entry(STACK);
                let tube = ts.add(Tm::Bind(ts.name("j"), m));
                refusals(Limits::on(stack), 0, &face)
                refused
                refused.kind,
                refused.kind,
                refused.words()
                refused.words()
                refused.words()
                refused.words()
                refused.words().contains("takes more than the step limit"),
                SortRef { data: own, sort: 0 },
                ts.add(Tm::HCom(ts.args(&[zero, one, x, leaf, top, tube])))
                ts.level_args(&[]),
            ));
            );
            );
            );
            );
            .expect("a thread")
            .expect("refused, not a panic");
            .fold(seg, |f, ix| ts.add(Tm::App(f, ts.add(Tm::Var(Ix(ix))))));
            .fold(x, |f, ix| ts.add(Tm::App(f, ts.add(Tm::Var(Ix(ix))))));
            .join()
            .rev()
            .rev()
            .spawn(move || {
            .stack_size(STACK)
            apply(ts, own, NODE, &[h, h])
            assert!(
            assert!(
            assert_eq!(
            assert_eq!(
            assert_eq!(refused.limit, Some(stack), "{nests}");
            assert_eq!(refused.limit, Some(steps), "{shares}");
            ConRef {
            constructor("leaf", vec![]),
            constructor("node", vec![recursive("l"), recursive("r")]),
            constructor("tag", vec![tagged, recursive("x")]),
            indices: vec![],
            let (zero, one, top) = (ts.add(Tm::I0), ts.add(Tm::I1), ts.add(Tm::CofTop));
            let h = ts.add(Tm::HCom(ts.args(&[zero, one, at_params, m])));
            let leaf = apply(ts, own, LEAF, &[]);
            let leaf = apply(ts, own, LEAF, &[]);
            let stack = antt_terms::store::Resource::Stack;
            let steps = antt_terms::store::Resource::Steps;
            let tube = ts.add(Tm::Bind(ts.name("j"), m));
            let tube = ts.add(Tm::Bind(ts.name("j"), m));
            let x = ts.add(Tm::DataTy(
            Limits::on(antt_terms::StackBudget::UNLIMITED).with_max_steps(100_000),
            name: "b".into(),
            name: "X".into(),
            p,
            seg,
            SortRef { data: own, sort: 0 },
            SortRef { data: own, sort: 0 },
            SortRef { data: own, sort: 0 },
            tower(ts, own, LEVELS, |m| apply(ts, own, NODE, &[leaf, m]))
            tower(ts, own, levels, |m| apply(ts, own, NODE, &[m, m]))
            tower(ts, own, LEVELS, |m| {
            ts.add(Tm::HCom(ts.args(&[zero, one, x, m, phi, tube])))
            ts.add(Tm::HCom(ts.args(&[zero, one, x, m, psi, tube])))
            ts.add(Tm::Type(ts.level(Level::constant(0)))),
            ts.add(Tm::Type(ts.level(Level::constant(1)))),
            ts.level_args(&[]),
            ts.level_args(&[]),
            ts.level_args(&[]),
            ts.level_args(&[]),
            ty: g.terms().add(Tm::I0),
            })
            })
            },
        "{}",
        "{}",
        "{}",
        (
        ("a composition's cap and tube", 0, &cap_and_tube),
        ("a composition's type", 1_000, &shared_type),
        ("a tube's face", 0, &shared_face),
        ("an application spine", 1_000, &shared_spine),
        ("an external term", 0, &shared_external),
        ("binders", |ts, own| {
        ("constructors", |ts, own| {
        ("node m m, 26 levels", 0, &doubling(26)),
        ("node m m, 70 levels", 0, &doubling(70)),
        (0..12).fold(spine, |m, _| apply(ts, own, NODE, &[m, m]))
        (refused.kind, common::said(&refused, g.showing()))
        )
        ));
        ));
        ));
        ));
        ));
        .admit_trusted(TrustedAdmission::granted_by_the_user(), item)
        .expect_err("refused on trust too");
        .worker(StackBudget::UNLIMITED)
        // (a tube's binder: a λ stands only at a recursive field that has a domain for it)
        // the constructor with the face also has a field whose type is no type
        ],
        boundary: vec![],
        cons: vec![
        dims: vec![],
        doms: vec![],
        ErrorKind::ResourceLimit,
        ErrorKind::ResourceLimit,
        ErrorKind::ResourceLimit,
        fields,
        for refused in refusals(limits, params, face) {
        for refused in refused {
        g.add_data(&honest).expect("the session goes on");
        indices: vec![],
        let (zero, one) = (ts.add(Tm::I0), ts.add(Tm::I1));
        let (zero, one) = (ts.add(Tm::I0), ts.add(Tm::I1));
        let (zero, one) = (ts.add(Tm::I0), ts.add(Tm::I1));
        let at_params = (1..=1_000)
        let atom = ts.add(Tm::CofEq(ts.add(Tm::Var(Ix(0))), zero));
        let e = (0..1_000).fold(type0, |b, _| ts.add(Tm::Pi(ts.name("_"), type0, b)));
        let honest = with_face(g, 0, |ts, own| apply(ts, own, LEAF, &[]));
        let mut g = judged(Globals::with_limits(
        let mut sig = with_face(&g, 0, |ts, own| {
        let p = sig.cons.last_mut().expect("p");
        let phi = ts.add(Tm::CofEq(ts.add(Tm::Var(Ix(0))), zero));
        let psi = (0..24).fold(atom, |f, _| ts.add(Tm::CofAnd(f, f)));
        let refused = g.add_data(&sig).expect_err("refused");
        let refused = std::thread::Builder::new()
        let seg = ts.add(Tm::PathCon(
        let spine = (0..=1_000)
        let ts = g.terms();
        let type0 = ts.add(Tm::Type(ts.level(Level::constant(0))));
        let x = ts.add(Tm::DataTy(
        let x = ts.add(Tm::DataTy(
        let x = ts.add(Tm::DataTy(
        level: Level::constant(1),
        level_names: vec![],
        Limits::on(antt_terms::StackBudget::UNLIMITED),
        Limits::on(antt_terms::StackBudget::UNLIMITED).with_max_steps(100_000),
        Limits::on(antt_terms::StackBudget::UNLIMITED).with_max_steps(100_000),
        Limits::on(antt_terms::StackBudget::UNLIMITED).with_max_steps(1_000),
        move |ts: &Terms, own: DataId| tower(ts, own, levels, |m| apply(ts, own, NODE, &[m, m]))
        name: "a".into(),
        name: name.into(),
        name: name.into(),
        p.fields = vec![FieldSig::Ext {
        params: (0..params).map(|k| (format!("P{k}"), type0)).collect(),
        refusal.kind,
        refusal.kind,
        refusal.kind,
        refusal.words()
        refusal.words()
        refusal.words()
        sort: 0,
        sort: 0,
        sorts: vec![SortSig {
        target_indices: vec![],
        tower(ts, own, 1, |m| {
        tower(ts, own, 12, |m| {
        tower(ts, own, 1_000, |m| apply(ts, own, TAG, &[e, m]))
        tower(ts, own, 70, |m| {
        ty: type0,
        }
        }
        })
        })
        })
        }),
        }),
        });
        }],
        }];
    (0..levels).fold(apply(ts, own, LEAF, &[]), |m, _| step(m))
    ));
    ));
    );
    );
    );
    );
    // 26 levels before 70: an uncounted walk would still come back from 26, and fail here
    // hcom 0 1 X [φ ↦ j. m] m: the shared term stands under different numbers of binders
    // hcom 0 1 X [ψ ↦ j. leaf] leaf with ψ = ψ' ∧ ψ', 24 levels
    // node h h with h = hcom 0 1 (X P₀ … P₉₉₉) [] m, twelve levels: the type is the long application
    // node m m
    // node m m, twelve levels over `seg P₀ … P₉₉₉ i`: few boundary terms, each a long application
    // tag e (tag e (… leaf)): a thousand boundary terms share one external term of a thousand nodes
    // the face is 2,047 nodes as a tree
    [one_shot, split]
    ];
    ];
    admits_an_honest_declaration(&mut g);
    admits_an_honest_declaration(&mut g);
    admits_an_honest_declaration(&mut g);
    assert!(!prepared.derived());
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(answer(70), answer(0));
    assert_eq!(g.admitted_on_trust(), 0);
    assert_eq!(g.finish_checking(checking), 0, "nothing is installed");
    assert_eq!(g.finish_checking(checking), 0, "nothing is installed");
    assert_ne!(answer(0).0, ErrorKind::ResourceLimit);
    ConSig {
    const LEVELS: usize = 300_000;
    const STACK: usize = 8 << 20;
    DataSig {
    FieldSig::Rec {
    for (nests, face) in faces {
    for (shares, params, face) in faces {
    fresh().check(later).verdict.expect("well typed by itself");
    g.add_data(&honest).expect("the session goes on");
    g.add_data(&sig).expect("admitted under the larger limit");
    g.discard_open_terms();
    g.discard_open_terms();
    g.set_limits(large);
    goes_on(&mut g);
    goes_on(&mut g);
    let (small, large) = (
    let (ts, own) = (g.terms(), g.next_data_id());
    let (ty, body) = {
    let answer = |levels| {
    let at_zero = ts.add(Tm::CofEq(ts.add(Tm::Var(Ix(0))), ts.add(Tm::I0)));
    let cap_and_tube = |ts: &Terms, own: DataId| {
    let checking = g.begin_checking(&[&item]);
    let checking = g.begin_checking(&[&refused, &later]);
    let doubling = |levels| {
    let faces: [(&str, Nest); 2] = [
    let faces: [(&str, usize, &Face); 7] = [
    let fresh = || checking.worker(StackBudget::UNLIMITED);
    let goes_on = |g: &mut Globals| {
    let honest = with_face(g, 0, |ts, own| apply(ts, own, LEAF, &[]));
    let item = PreparedItem::Data(g.prepare_data(with_face(&g, 0, doubled(70))));
    let later = PreparedItem::Def(g.prepare_definition("later", &[], ty, body));
    let limits = Limits::on(antt_terms::StackBudget::UNLIMITED).with_max_steps(100_000);
    let mut g = judged(Globals::with_limits(
    let mut g = judged(Globals::with_limits(
    let mut g = judged(Globals::with_limits(large));
    let mut g = judged(Globals::with_limits(limits));
    let mut g = judged(Globals::with_limits(limits));
    let mut g = judged(Globals::with_limits(small));
    let mut p = constructor("p", vec![]);
    let mut seg = constructor("seg", vec![]);
    let one_shot = g.add_data(&sig).expect_err("refused by the one-shot door");
    let prepared = g.prepare_data(with_face(&g, 0, doubled(10)));
    let prepared = g.prepare_data(with_face(&g, params, face));
    let refusal = checking
    let refusal = fresh().check(refused).verdict.expect_err("refused");
    let refusal = loaded(&mut g, [PreparedItem::Data(prepared)]).expect_err("refused");
    let refused = PreparedItem::Data(g.prepare_data(with_face(&g, 0, doubled(70))));
    let shared_external = |ts: &Terms, own: DataId| {
    let shared_face = |ts: &Terms, own: DataId| {
    let shared_spine = |ts: &Terms, own: DataId| {
    let shared_type = |ts: &Terms, own: DataId| {
    let sig = with_face(&g, 0, doubled(10));
    let sig = with_face(&g, params, face);
    let split = loaded(&mut g, [PreparedItem::Data(prepared)]).expect_err("refused when submitted");
    let tagged = FieldSig::Ext {
    let type0 = ts.add(Tm::Type(ts.level(Level::constant(0))));
    move |ts, own| tower(ts, own, levels, |m| apply(ts, own, NODE, &[m, m]))
    p.boundary = vec![(at_zero, face(ts, own))];
    p.dims = vec!["i".into()];
    seg.dims = vec!["i".into()];
    ts.add(Tm::Con(ConRef { data, con }, ts.args(args)))
    type Nest = fn(&Terms, DataId) -> TmId;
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
    };
    };
    };
    };
    };
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A path constructor's boundary terms are read by recursion when the declaration is prepared,
//! before any task has counted or probed them: by the boundary grammar's check, then by the
//! derivation of the eliminator. A Rust caller, like the reader of a cache artifact, builds terms
//! nodes are many, or be nested deeper than the stack. Either is refused as a resource limit by
//! the door the declaration is submitted to, and the session goes on.
//! with no parser in front, so a face can share subterms and be far larger as a tree than its
/// `data X (P₀ … : Type 0) : Type 1 where leaf : X; node : X → X → X; tag : Type 0 → X → X;
/// `levels` applications of `step` to `leaf`; a `step` that uses its argument twice shares it.
/// `node m m`, `levels` deep: 2^(levels + 1) - 1 nodes as a tree.
/// A front end acts on some kinds of error (the elaborator prunes dead positions and submits
/// After each answer the same session must still admit the declaration whose face is `leaf`.
/// again), so a face too large to read must not hide what else is wrong with the signature.
/// Builds a face in the arena of the session that will declare it, whose id it is given.
/// declaration is refused under any later limit.
/// declaration of `g`.
/// Preparation goes by the session's limits at that moment. If they are too small for the face, the
/// seg : (i : 𝕀) → X; p : (i : 𝕀) → X [i = 0 ↦ face]` with `params` parameters, as the next
/// session of its own under `limits`: the one-shot door, then preparation and submission apart.
/// What each way of submitting the declaration with `params` parameters and `face` answers, in a
const LEAF: u32 = 0;
const NODE: u32 = 1;
const SEG: u32 = 3;
const TAG: u32 = 2;
fn a_face_larger_as_a_tree_than_the_step_limit_is_refused() {
fn a_face_nested_deeper_than_the_stack_is_refused() {
fn a_load_of_several_items_installs_nothing_from_the_refused_one_on() {
fn admission_on_trust_refuses_a_face_that_was_not_read_to_its_end() {
fn admits_an_honest_declaration(g: &mut Globals) {
fn an_error_elsewhere_in_the_signature_is_reported_before_the_limit() {
fn apply(ts: &Terms, data: DataId, con: u32, args: &[TmId]) -> TmId {
fn constructor(name: &str, fields: Vec<FieldSig>) -> ConSig {
fn doubled(levels: usize) -> impl Fn(&Terms, DataId) -> TmId {
fn recursive(name: &str) -> FieldSig {
fn refusals(limits: Limits, params: usize, face: &Face) -> [Error; 2] {
fn tower(ts: &Terms, own: DataId, levels: usize, step: impl Fn(TmId) -> TmId) -> TmId {
fn what_was_prepared_under_too_small_a_limit_is_never_admitted() {
fn with_face(g: &Globals, params: usize, face: impl FnOnce(&Terms, DataId) -> TmId) -> DataSig {
type Face = dyn Fn(&Terms, DataId) -> TmId;
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::PreparedItem;
use antt_terms::level::Level;
use antt_terms::store::Limits;
use antt_terms::syntax::{ConRef, DataId, Ix, SortRef, Terms, Tm, TmId};
use antt_terms::trust::TrustedAdmission;
use antt_terms::{Error, ErrorKind, Globals, StackBudget};
use common::{Words, loaded};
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
