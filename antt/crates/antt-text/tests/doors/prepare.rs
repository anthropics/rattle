// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loads (`docs/parallelism.md`, stage two, Phase A / Phase B): a whole file's
//! items PREPARED — terms frozen, ids fixed, data declarations derived — before any is checked,
//! then checked and published in order; and the invariants that hold the two halves together.

use crate::build::*;
use crate::common::loaded;
use crate::data::{bin_sig, kind, nat, nat_sig, self_applied_face_tower};
use PreparedItem::{Data, Def};
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::error::ErrorKind;
use antt_terms::globals::{ItemRef, PreparedItem};
use antt_terms::record::RecordSig;
use antt_terms::syntax::{ArenaCapacity, ConRef, MetaId, SortRef, Tm};
use antt_text::digest::Hashed as _;

/// Three definitions prepared up front, each built against the ids the earlier ones WILL have,
/// then admitted in order: the same table as admitting them one by one, ids as announced,
/// mentions as written. The id of the one that is rejected is spent.
#[test]
fn prepared_definitions_are_admitted_in_order_with_their_announced_ids() {
    let mut b = B::new();
    let ty1 = b.ty(1);
    // A : Type 1 = Type 0
    let p_a = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    // B : Type 1 = A        (mentions A by the id prepare announced, before A is checked)
    let p_b =
        b.g.prepare_definition("B", &[], b.ty(1), b.def(p_a.id(), &[]));
    // C : B = A   — ill-typed (A : Type 1, B's value is Type 0… A : Type 1 ≠ Type 0 = B) to be
    // rejected AFTER A and B are in
    let p_c =
        b.g.prepare_definition("C", &[], b.def(p_b.id(), &[]), b.def(p_a.id(), &[]));
    assert_eq!(p_b.id().0, p_a.id().0 + 1);
    assert_eq!(p_c.id().0, p_a.id().0 + 2);
    assert_eq!(p_a.mentions(), &[] as &[ItemRef]);
    assert_eq!(p_b.mentions(), &[ItemRef::Def(p_a.id())]);
    assert_eq!(
        p_c.mentions(),
        &[ItemRef::Def(p_a.id()), ItemRef::Def(p_b.id())]
    );
    // blocks are disjoint and in order
    assert!(p_a.block().end <= p_b.block().start && p_b.block().end <= p_c.block().start);
    let (a, bb, c) = (p_a.id(), p_b.id(), p_c.id());
    assert_eq!(
        kind(loaded(&mut b.g, [p_a, p_b, p_c].map(Def))),
        ErrorKind::TypeMismatch
    );
    assert_eq!(b.g.lookup("A"), Some(a));
    assert_eq!(b.g.lookup("B"), Some(bb));
    assert_eq!(b.g.def(bb).unwrap().mentions, vec![ItemRef::Def(a)]);
    assert_eq!(b.g.lookup("C"), None);
    // the rejected item's id is spent: what is prepared next gets the one after it, and a term
    // that names it is refused
    let p_d = b.g.prepare_definition("D", &[], ty1, b.ty(0));
    assert_eq!(p_d.id().0, c.0 + 1);
    loaded(&mut b.g, [Def(p_d)]).unwrap();
    assert!(b.g.def(c).is_none());
    assert_eq!(
        kind(b.g.add_definition("E", &[], b.ty(1), b.def(c, &[]))),
        ErrorKind::UnknownDefinition
    );
}

/// After a call has panicked and kept its id: a one-shot door is refused in words, [`Globals::abandon_prepared`] spends the id, and
/// the session goes on.
fn the_id_is_outstanding_until_it_is_abandoned(g: &mut Globals) {
    // (the door refuses before it reads a term)
    let any = g.def(DefId(0)).expect("of the prelude").ty;
    let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        g.add_definition("after-the-panic", &[], any, any)
    }));
    let said = refused.expect_err("an id is outstanding");
    let said = said.downcast_ref::<String>().expect("words");
    assert!(
        said.contains("called while a prepared item is outstanding"),
        "{said}"
    );
    g.abandon_prepared();
}

/// A handle that `b`'s arena has not issued, nor is about to.
fn not_issued(b: &B) -> TmId {
    let other = Terms::new();
    let far = (0..b.t().len() + 8).map(|_| other.add(Tm::I0)).last();
    far.expect("some")
}

/// A `prepare_…` takes its id before it reads or writes a term, so one that panics while it prepares an item keeps the id, and the id
/// is nobody's.
/// Here the body is a handle that was not issued. A term written on the foretold id names nothing afterward.
#[test]
fn a_preparation_that_panics_keeps_its_id() {
    let mut b = B::new();
    let (dropped, ty1) = (not_issued(&b), b.ty(1));
    let foretold = DefId(b.g.defs().len() as u32);
    let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        b.g.prepare_definition("A", &[], ty1, dropped)
    }));
    assert!(
        refused.is_err(),
        "a handle the arena has not issued was taken"
    );
    the_id_is_outstanding_until_it_is_abandoned(&mut b.g);
    let a = b.g.add_definition("A", &[], b.ty(1), b.ty(0)).unwrap();
    // (the one-shot door that was refused at its entry kept an id too)
    assert_eq!(a.0, foretold.0 + 2);
    for spent in [foretold, DefId(foretold.0 + 1)] {
        assert_eq!(
            kind(b.g.add_definition("B", &[], b.ty(1), b.def(spent, &[]))),
            ErrorKind::UnknownDefinition
        );
    }
}

/// The same for the record door, whose field type is such a handle.
#[test]
fn a_preparation_of_a_record_that_panics_keeps_its_id() {
    let mut b = B::new();
    let dropped = not_issued(&b);
    let sig = |field| RecordSig {
        name: "R".into(),
        level_names: vec![],
        level: Level::constant(1),
        params: vec![],
        fields: vec![("f".into(), field)],
    };
    let foretold = b.g.records().len();
    let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        b.g.prepare_record(&sig(dropped))
    }));
    assert!(
        refused.is_err(),
        "a handle the arena has not issued was taken"
    );
    the_id_is_outstanding_until_it_is_abandoned(&mut b.g);
    let r = b.g.add_record(&sig(b.ty(0))).unwrap();
    assert_eq!(r.0 as usize, foretold + 1);
}

/// The same for the data door, where the preparation unwinds late: the derivation fills the smallest arena there is. (Eight
/// thousand levels: the signature takes a quarter of the nodes, and the derivation wants more than twice what there is.)
#[test]
fn a_preparation_of_a_data_declaration_that_unwinds_keeps_its_id() {
    antt_terms::with_large_stack(|stack| {
        let limits = LIMITS
            .with_stack(stack)
            .with_arena(ArenaCapacity::with_nodes(1 << 16))
            .with_max_steps(u64::MAX);
        let mut b = B {
            g: judged(Globals::with_limits(limits)),
        };
        let foretold = b.g.next_data_id();
        let sig = self_applied_face_tower(&b, 8_000);
        let unwound =
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| b.g.prepare_data(sig)));
        assert!(
            unwound.is_err(),
            "the derivation outgrows an arena of 65,536 nodes"
        );
        the_id_is_outstanding_until_it_is_abandoned(&mut b.g);
        assert_eq!(b.g.next_data_id().0, foretold.0 + 1);
    });
}

/// A symbol's sort `𝔽` is a node that the kernel writes itself. It writes it after the id is taken, so a full arena leaves the id
/// to nobody too, at `prepare_symbol` and at the one-shot door.
#[test]
fn a_symbol_that_meets_a_full_arena_keeps_its_id() {
    for one_shot in [false, true] {
        let limits = LIMITS.with_arena(ArenaCapacity::with_nodes(1 << 16));
        let mut b = B {
            g: judged(Globals::with_limits(limits)),
        };
        let top = b.t().add(Tm::CofTop);
        let foretold = DefId(b.g.defs().len() as u32);
        let (on_it, ty1, ty0) = (b.def(foretold, &[]), b.ty(1), b.ty(0));
        let full = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut last = top;
            loop {
                last = b.t().add(Tm::App(last, last));
            }
        }));
        assert!(full.is_err(), "the arena has an end");
        let call = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| match one_shot {
            true => drop(b.g.add_symbol(&mut Default::default(), "s", top)),
            false => drop(b.g.prepare_symbol("s", top)),
        }));
        assert!(
            call.is_err(),
            "one_shot = {one_shot}: there was room for a node"
        );
        b.g.abandon_prepared();
        let next = b.g.add_definition("next", &[], ty1, ty0).unwrap();
        assert_eq!(next.0, foretold.0 + 1, "one_shot = {one_shot}");
        assert_eq!(
            kind(b.g.add_definition("on-it", &[], ty1, on_it)),
            ErrorKind::UnknownDefinition
        );
    }
}

#[test]
#[should_panic(expected = "begin_checking: the definition `B` is LISTED OUT OF ITS PLACE")]
fn a_prepared_definition_out_of_order_is_a_driver_bug() {
    let mut b = B::new();
    let ty1 = b.ty(1);
    let _first = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    let second = b.g.prepare_definition("B", &[], ty1, b.ty(0));
    let _ = loaded(&mut b.g, [Def(second)]);
}

/// A duplicate name is refused when the prepared item is submitted, in the kernel's usual
/// words — the driver's earlier refusal is a courtesy, not the authority.
#[test]
fn a_prepared_duplicate_is_refused_at_submission() {
    let mut b = B::new();
    let ty1 = b.ty(1);
    let p1 = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    let p2 = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    assert_eq!(
        kind(loaded(&mut b.g, [Def(p1), Def(p2)])),
        ErrorKind::DuplicateDefinition
    );
    assert!(b.g.lookup("A").is_some());
}

fn list_sig(b: &B, elem: TmId) -> DataSig {
    // data List (A : Type 0) : Type 0 where nil | cons (x : A) (xs : List A)
    DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![("A".into(), elem)],
        sorts: vec![SortSig {
            name: "List".into(),
            indices: vec![],
        }],
        cons: vec![
            ConSig {
                name: "nil".into(),
                fields: vec![],
                sort: 0,
                target_indices: vec![],
                dims: vec![],
                boundary: vec![],
            },
            ConSig {
                name: "cons".into(),
                fields: vec![
                    FieldSig::Ext {
                        name: "x".into(),
                        ty: b.v(0),
                    },
                    FieldSig::Rec {
                        name: "xs".into(),
                        doms: vec![],
                        sort: 0,
                        indices: vec![],
                    },
                ],
                sort: 0,
                target_indices: vec![],
                dims: vec![],
                boundary: vec![],
            },
        ],
    }
}

/// A data declaration is derived when PREPARED — before its parameter types are even checked —
/// and a definition using its constructors can be prepared against the announced id; both
/// then check in order.
#[test]
fn a_data_declaration_is_derived_at_preparation_and_usable_by_the_next_item() {
    let mut b = B::new();
    let (n, _zero, _suc) = nat(&mut b);
    let id = b.g.next_data_id();
    assert_eq!(id.0, n.data.0 + 1);
    let sig = list_sig(&b, b.ty(0));
    let p = b.g.prepare_data(sig);
    assert_eq!(p.id(), id);
    assert!(
        p.derived(),
        "a well-shaped signature derives at preparation"
    );
    assert!(b.g.data(id).is_none(), "nothing is installed by preparing");
    // empty : List ℕ = nil — prepared now, against the announced id
    let list_ty0 = {
        let ls = b.t().level_args(&[]);
        let head = b.t().add(Tm::DataTy(SortRef { data: id, sort: 0 }, ls));
        b.app(head, b.data_ty_(n))
    };
    let nil = {
        let a = b.t().args(&[]);
        b.t().add(Tm::Con(ConRef { data: id, con: 0 }, a))
    };
    let p_def = b.g.prepare_definition("empty", &[], list_ty0, nil);
    assert_eq!(
        p_def.mentions(),
        &[ItemRef::Data(n.data), ItemRef::Data(id)]
    );
    if let Err(e) = loaded(&mut b.g, [Data(p), Def(p_def)]) {
        panic!("{:?}: {}", e.kind, e.words());
    }
    assert_eq!(b.g.data(id).unwrap().cons.len(), 2);
    assert!(b.g.data(id).unwrap().mentions.is_empty());
    assert!(b.g.lookup("empty").is_some());
}

/// A signature whose SHAPE does not allow deriving (a recursive field targeting a sort the
/// declaration does not have) is prepared without deriving and rejected by the signature check
/// with its usual verdict — the shape check never speaks to the user.
#[test]
fn a_shapeless_signature_derives_nothing_and_is_rejected_as_usual() {
    let mut b = B::new();
    let mut sig = list_sig(&b, b.ty(0));
    if let FieldSig::Rec { sort, .. } = &mut sig.cons[1].fields[1] {
        *sort = 7;
    }
    // one-shot door: today's verdict and text
    let one_shot = b.g.add_data(&sig.clone()).unwrap_err();
    assert_eq!(one_shot.kind, ErrorKind::InvalidSignature);
    assert!(
        one_shot.words().contains("targets sort #7"),
        "{}",
        one_shot.words()
    );
    // a load: same verdict, nothing derived in between
    let p = b.g.prepare_data(sig);
    assert!(!p.derived());
    // (the one-shot door has spent its candidate's id; the other is spent when the load ends)
    assert_eq!((b.held()[1], b.spent()[1]), (0, 1));
    let split = loaded(&mut b.g, [Data(p)]).unwrap_err();
    assert_eq!(
        (split.kind, &split.words()),
        (one_shot.kind, &one_shot.words())
    );
    assert_eq!((b.held()[1], b.spent()[1]), (0, 2));
}

/// An out-of-scope index in a field type is a shape failure too (derivation re-scopes field
/// types and must not meet one): prepared without deriving, rejected by the scope check exactly
/// as the one-shot door rejects it.
#[test]
fn an_ill_scoped_field_type_is_a_shape_failure_and_an_ordinary_rejection() {
    let mut b = B::new();
    // cons (x : #3) … — index 3 under one parameter
    let sig = list_sig(&b, b.v(3));
    let one_shot = b.g.add_data(&sig.clone()).unwrap_err();
    assert_eq!(one_shot.kind, ErrorKind::UnboundVariable);
    let p = b.g.prepare_data(sig);
    assert!(!p.derived());
    // (the one-shot door has spent its candidate's id; the other is spent when the load ends)
    assert_eq!((b.held()[1], b.spent()[1]), (0, 1));
    let split = loaded(&mut b.g, [Data(p)]).unwrap_err();
    assert_eq!(
        (split.kind, &split.words()),
        (one_shot.kind, &one_shot.words())
    );
    assert_eq!((b.held()[1], b.spent()[1]), (0, 2));
}

/// `data K (A : Type 0) : Type 0 where pt : A → K A | ln : (a : A) (i : 𝕀) → K A [i = 0 ↦ f0 | i = 1 ↦ f1]`
/// with the two face terms supplied (scoped under A, a, i: `A` is index 2, `a` index 1, `i`
/// index 0), built against the id the declaration will get.
fn k_sig(b: &B, faces: impl FnOnce(&B, ConRef) -> (TmId, TmId)) -> DataSig {
    let id = b.g.next_data_id();
    let pt = ConRef { data: id, con: 0 };
    let (f0, f1) = faces(b, pt);
    let i = b.v(0);
    let eq0 = b.t().add(Tm::CofEq(i, b.t().add(Tm::I0)));
    let eq1 = b.t().add(Tm::CofEq(i, b.t().add(Tm::I1)));
    DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![("A".into(), b.ty(0))],
        sorts: vec![SortSig {
            name: "K".into(),
            indices: vec![],
        }],
        cons: vec![
            ConSig {
                name: "pt".into(),
                fields: vec![FieldSig::Ext {
                    name: "x".into(),
                    ty: b.v(0),
                }],
                sort: 0,
                target_indices: vec![],
                dims: vec![],
                boundary: vec![],
            },
            ConSig {
                name: "ln".into(),
                fields: vec![FieldSig::Ext {
                    name: "a".into(),
                    ty: b.v(0),
                }],
                sort: 0,
                target_indices: vec![],
                dims: vec!["i".into()],
                boundary: vec![(eq0, f0), (eq1, f1)],
            },
        ],
    }
}

fn con_tm(b: &B, c: ConRef, args: &[TmId]) -> TmId {
    let a = b.t().args(args);
    b.t().add(Tm::Con(c, a))
}

/// The one-shot door and a load agree on [`k_sig`] with `faces` — same verdict, same words —
/// and neither panics; returns whether preparation derived. The signature is built afresh for each
/// door, on the id that its declaration will get: the first door's refusal spends the first id.
fn doors_agree(b: &mut B, faces: impl Fn(&B, ConRef) -> (TmId, TmId)) -> (antt_terms::Error, bool) {
    let spent = b.spent()[1];
    let one_shot = b.g.add_data(&k_sig(b, &faces)).unwrap_err();
    let one_shot_said = common::said(&one_shot, b.g.showing());
    let p = b.g.prepare_data(k_sig(b, &faces));
    let derived = p.derived();
    let item = Data(p);
    let load = b.g.begin_checking(&[&item]);
    let mut worker = load.worker(antt_terms::StackBudget::UNLIMITED);
    let split = worker.check(item).verdict.unwrap_err();
    let split_said = common::said(&split, worker.last_check().expect("checked"));
    assert_eq!((split.kind, split_said), (one_shot.kind, one_shot_said));
    drop(worker);
    b.g.finish_checking(load);
    assert_eq!((b.held()[1], b.spent()[1]), (0, spent + 2));
    (one_shot, derived)
}

/// A hole in a face is a leaf to the shape check and to derivation (refusing it
/// there would make the kernel's "shape ⊆ signature check" invariant fire on user input): the
/// declaration derives at preparation and is rejected where a hole always is — when the face
/// is typed.
#[test]
fn a_hole_in_a_face_derives_and_is_rejected_when_the_face_is_typed() {
    let mut b = B::new();
    // [i = 0 ↦ pt ?0 | i = 1 ↦ pt ?0] — the hole in an external position
    let (e, derived) = doors_agree(&mut b, |b, pt| {
        let hole = b.t().add(Tm::Meta(MetaId(0)));
        (con_tm(b, pt, &[hole]), con_tm(b, pt, &[hole]))
    });
    assert!(derived, "a hole is a leaf to the shape check");
    assert_eq!(e.kind, ErrorKind::MetaInKernel);
    // and in a tube's cofibration of a face composition: hcom 0 1 (K A) [? ↦ j. pt a] (pt a)
    let (e, derived) = doors_agree(&mut b, |b, pt| {
        let pt_a = con_tm(b, pt, &[b.v(1)]);
        let hole = b.t().add(Tm::Meta(MetaId(1)));
        let k_a = {
            let ls = b.t().level_args(&[]);
            let head = b.t().add(Tm::DataTy(
                SortRef {
                    data: b.g.next_data_id(),
                    sort: 0,
                },
                ls,
            ));
            b.app(head, b.v(2))
        };
        let tube = b.t().add(Tm::Bind(b.name("j"), con_tm(b, pt, &[b.v(2)])));
        let i0 = b.t().add(Tm::I0);
        let i1 = b.t().add(Tm::I1);
        let run = b.t().args(&[i0, i1, k_a, pt_a, hole, tube]);
        (pt_a, b.t().add(Tm::HCom(run)))
    });
    assert!(derived);
    assert_eq!(e.kind, ErrorKind::MetaInKernel);
}

/// An out-of-scope variable inside a face's external subterm is refused by the boundary
/// grammar (so by the shape check and by the signature check alike): prepared without deriving,
/// rejected in the signature check's words, no panic.
#[test]
fn an_ill_scoped_face_external_is_refused_by_grammar_on_both_doors() {
    let mut b = B::new();
    let (e, derived) = doors_agree(&mut b, |b, pt| {
        (con_tm(b, pt, &[b.v(7)]), con_tm(b, pt, &[b.v(1)]))
    });
    assert!(!derived);
    assert_eq!(e.kind, ErrorKind::InvalidSignature);
    assert!(e.words().contains("ill-scoped"), "{}", e.words());
}

/// References to other items are leaves to the shape check too (derivation copies them);
/// what they denote is the boundary check's to judge, as before.
#[test]
fn an_item_reference_in_a_face_derives_and_is_judged_by_typing() {
    let mut b = B::new();
    let fiber = b.g.prelude().fiber;
    let (e, derived) = doors_agree(&mut b, |b, pt| {
        // pt Fiber — a definition where an element of A is wanted
        (
            con_tm(b, pt, &[b.def(fiber, &[Level::constant(0)])]),
            con_tm(b, pt, &[b.v(1)]),
        )
    });
    assert!(derived);
    assert_eq!(e.kind, ErrorKind::TypeMismatch);
}

/// An API-built face mentioning a definition that does not exist is an ordinary rejection:
/// nothing looks the name up before the boundary check has refused the reference.
#[test]
fn a_nonexistent_definition_in_a_face_is_refused_not_a_panic() {
    let mut b = B::new();
    let (e, derived) = doors_agree(&mut b, |b, pt| {
        let bogus = b.def(antt_terms::syntax::DefId(9_999), &[]);
        (con_tm(b, pt, &[bogus]), con_tm(b, pt, &[b.v(1)]))
    });
    assert!(derived, "an item reference is a leaf to the shape check");
    assert_eq!(e.kind, ErrorKind::UnknownDefinition);
}

/// The parallel checker's path under a stack budget (what a pool thread runs: `Checking::worker`
/// with the thread's own budget, then `check`): an item whose check recurses deeper than the
/// thread's stack — a numeral written out as two hundred thousand nested applications, which
/// the checker's own recursion on the term cannot fit in 4 MiB (conversion would not do: its
/// depth is heap) — is that item's `ResourceLimit` verdict,
/// and the same worker admits the next.
#[test]
fn a_worker_under_a_stack_budget_refuses_the_deep_item_and_admits_the_next() {
    const STACK: usize = 4 << 20;
    let (deep, small) = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let stack = antt_terms::StackBudget::at_thread_entry(STACK);
            let mut b = B::new();
            // Nat through the one-shot door; then the deep numeral and a small one, prepared
            let nat_body = b.pi(
                "N",
                b.ty(0),
                b.pi("s", b.pi("_", b.v(0), b.v(1)), b.pi("z", b.v(1), b.v(2))),
            );
            let nat = b.g.add_definition("Nat", &[], b.ty(1), nat_body).unwrap();
            let natt = |b: &B| b.def(nat, &[]);
            let num = |b: &mut B, k: usize| {
                let mut body = b.v(0);
                for _ in 0..k {
                    body = b.app(b.v(1), body);
                }
                b.lams(&["N", "s", "z"], body)
            };
            let five = num(&mut b, 5);
            let five = b.g.add_definition("five", &[], natt(&b), five).unwrap();
            let huge = num(&mut b, 200_000);
            let p_deep = b.g.prepare_definition("deep", &[], natt(&b), huge);
            let p_small =
                b.g.prepare_definition("small", &[], natt(&b), b.def(five, &[]));
            let items = vec![PreparedItem::Def(p_deep), PreparedItem::Def(p_small)];
            let refs: Vec<&PreparedItem> = items.iter().collect();
            let checking = b.g.begin_checking(&refs);
            let mut ck = checking.worker(stack);
            let mut it = items.into_iter();
            let deep = ck.check(it.next().unwrap()).verdict;
            let small = ck.check(it.next().unwrap()).verdict;
            (deep, small)
        })
        .unwrap()
        .join()
        .expect("no stack overflow, no stray panic");
    assert_eq!(kind(deep.map(|()| 0)), ErrorKind::ResourceLimit);
    assert!(small.is_ok(), "{small:?}");
}

/// An item reaching one it mentions before that one is published is the scheduler's bug, and
/// the kernel says so rather than wait.
#[test]
#[should_panic(expected = "read before it is published")]
fn an_item_checked_before_its_mentions_are_published_panics() {
    let mut b = B::new();
    let ty1 = b.ty(1);
    let p_a = b.g.prepare_definition("A", &[], ty1, b.ty(0));
    let p_b =
        b.g.prepare_definition("B", &[], b.ty(1), b.def(p_a.id(), &[]));
    let items = vec![PreparedItem::Def(p_a), PreparedItem::Def(p_b)];
    let refs: Vec<&PreparedItem> = items.iter().collect();
    let checking = b.g.begin_checking(&refs);
    let mut ck = checking.worker(antt_terms::StackBudget::UNLIMITED);
    let mut it = items.into_iter();
    let (_ia, ib) = (it.next().unwrap(), it.next().unwrap());
    let _ = ck.check(ib); // B before A
}

/// The hashes of what was taken on trust are
/// those that a session which checked the items gives. (The kernel makes no hash at either admission.)
#[test]
fn what_is_taken_on_trust_hashes_as_what_is_checked() {
    use antt_terms::trust::TrustedAdmission;
    // `A : Type 1 = Type 0` and `B : Type 1 = A`, checked; or those two, `data List (P : A)` and `record R` with a
    // field `f : A`, taken on trust
    let session = |on_trust: bool| {
        let mut b = B::new();
        let ty1 = b.ty(1);
        let p_a = b.g.prepare_definition("A", &[], ty1, b.ty(0));
        let a = p_a.id();
        let p_b = b.g.prepare_definition("B", &[], ty1, b.def(a, &[]));
        let second = p_b.id();
        let mut items = vec![PreparedItem::Def(p_a), PreparedItem::Def(p_b)];
        if on_trust {
