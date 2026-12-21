// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A one-shot front door spends its candidate's id when its own PREPARATION unwinds
//! (`docs/kernel/interface.md` "After an error"): a data declaration's
//! sorts, constructors and eliminators and a record's formation type are derived
//! when it is prepared, outside any task, and a table of the term arena can fill there. What it
//! had built stays, so the session goes on as far as there is room. And what "goes on" means after an ORDINARY
//! refusal: the next item is checked as a session that never saw the refused ones checks it, under
//! an id of its own.

use crate::build::*;
use crate::data::self_applied_face_tower;
use antt_terms::level::Level;
use antt_terms::record::RecordSig;
use antt_terms::store::{Resource, ResourceLimitExceeded};
use antt_terms::syntax::ArenaCapacity;

/// A session with the smallest node table there is (65,536 nodes), 8,192 entries in each run table (`with_nodes` alone would give 65,536),
/// and no step limit to meet first.
fn small_session() -> B {
    small_session_on(antt_terms::StackBudget::UNLIMITED)
}

/// [`small_session`], its recursions asking `stack`.
fn small_session_on(stack: antt_terms::StackBudget) -> B {
    let limits = LIMITS
        .with_stack(stack)
        .with_arena(ArenaCapacity {
            runs: 1 << 13,
            ..ArenaCapacity::with_nodes(1 << 16)
        })
        .with_max_steps(u64::MAX);
    B {
        g: judged(Globals::with_limits(limits)),
    }
}

/// The payload of `unwound`, which must be the term arena's limit (raised OUTSIDE any task: one
/// raised inside a check is caught around the task and comes back as a returned error).
fn arena_limit<T: std::fmt::Debug>(unwound: std::thread::Result<T>) {
    let payload = unwound.expect_err("the preparation outgrows an arena of 65,536 nodes");
    let limit = payload
        .downcast::<ResourceLimitExceeded>()
        .expect("the unwinding is the term arena's limit");
    assert!(matches!(limit.resource, Resource::TermArena(_)));
}

/// The tower has eight thousand levels: its signature takes a quarter of the nodes (16,014), and its derivation
/// wants more than twice what the arena has (144,221: [`self_applied_face_tower`]).
#[test]
fn an_arena_filled_while_a_door_prepares_spends_the_id_and_stays_as_full() {
    antt_terms::with_large_stack(|stack| {
        let mut b = small_session_on(stack);
        let (held, next) = (b.held(), b.g.next_data_id());
        let sig = self_applied_face_tower(&b, 8_000);
        let sort = antt_terms::syntax::SortRef {
            data: next,
            sort: 0,
        };
        let stale = antt_terms::syntax::Tm::DataTy(sort, b.t().level_args(&[]));
        let (stale, type1, type0) = (b.t().add(stale), b.ty(1), b.ty(0));
        let entered = b.t().len();
        let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| b.g.add_data(&sig)));
        arena_limit(unwound);
        // nothing was installed, the declaration's id is spent, and what the derivation had built is still there
        assert_eq!((b.held(), b.spent()), (held, [0, 1, 0]));
        assert_eq!(b.g.next_data_id().0, next.0 + 1);
        assert!(b.t().len() > entered);
        // what needs no room goes in, and a term that was written on the spent id names nothing
        b.g.add_definition("small", &[], type1, type0).unwrap();
        let e = (b.g.add_definition("user", &[], type0, stale)).expect_err("it names nothing");
        assert_eq!(e.kind, antt_terms::error::ErrorKind::UnknownData, "{e}");
    });
}

/// The same at the RECORD's door: the node table fills while the formation type is built, BEFORE
/// the block is closed. Eight places are left, and a record of 64 parameters wants more.
#[test]
fn an_arena_filled_while_the_record_door_prepares_spends_the_id_and_stays_full() {
    let mut b = small_session();
    let (type1, type0) = (b.ty(1), b.ty(0));
    while b.t().len() + 8 < 1 << 16 {
        b.t().add(Tm::I0);
    }
    let sig = RecordSig {
        name: "Long".into(),
        level_names: vec![],
        level: Level::constant(1),
        params: (0..64).map(|k| (format!("p{k}"), type0)).collect(),
        fields: vec![],
    };
    let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| b.g.add_record(&sig)));
    arena_limit(unwound);
    assert_eq!((b.held()[2], b.spent()[2]), (0, 1));
    // what needs no room goes in; a record needs a node, so the next one spends its id too
    b.g.add_definition("small", &[], type1, type0).unwrap();
    let small = empty_record("E");
    let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| b.g.add_record(&small)));
    arena_limit(unwound);
    assert_eq!((b.held()[2], b.spent()[2]), (0, 2));
}

/// After ordinary refusals at every one-shot door (an ill-typed definition that unfolds a
/// definition the later item unfolds too, a duplicate name, a data declaration with an ill-typed
/// constructor, a record with an ill-typed field, a definition with no body whose type is not a
/// type) and one at a resource limit, the next definition gets the step count and the store peak
/// it gets in a session that admitted the same items and never saw the refused ones, and the trust
/// report stays clean. Its id lies past the refused ones': each refusal spent one, and what names
/// a spent id names nothing.
#[test]
fn after_ordinary_refusals_the_next_item_is_checked_as_in_a_session_that_never_saw_them() {
    use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
    use antt_terms::error::ErrorKind;
    use antt_terms::globals::TaskCost;
    fn admitted(b: &mut B, refuse_between: bool) -> (DefId, DefId, TaskCost) {
        // id : (A : Type 0) → A → A
        let id_ty = b.pi("A", b.ty(0), b.pi("_", b.v(0), b.v(1)));
        let id =
            b.g.add_definition("id", &[], id_ty, b.lams(&["A", "x"], b.v(0)))
                .unwrap();
        if refuse_between {
            // Type 0 is not an element of Type 0
            let (ty, body) = (b.ty(0), b.ty(0));
            let e = b.g.add_definition("bad", &[], ty, body).unwrap_err();
            assert_eq!(e.kind, ErrorKind::TypeMismatch, "{e}");
            // λ A x. id A x is not a family of types: the check unfolds `id`, as `twice`'s will
            let ty = b.pi("A", b.ty(0), b.pi("_", b.v(0), b.ty(0)));
            let call = b.apps(b.def(id, &[]), &[b.v(1), b.v(0)]);
            let e =
                b.g.add_definition("bad2", &[], ty, b.lams(&["A", "x"], call))
                    .unwrap_err();
            assert_eq!(e.kind, ErrorKind::TypeMismatch, "{e}");
            // a name that is taken
            let (ty, body) = (b.ty(1), b.ty(0));
            let e = b.g.add_definition("id", &[], ty, body).unwrap_err();
            assert_eq!(e.kind, ErrorKind::DuplicateDefinition, "{e}");
            // a constructor whose field's type is not a type
            let not_a_type = b.lam("y", b.v(0));
            let sig = DataSig {
                level_names: vec![],
                level: Level::constant(0),
                params: vec![],
                sorts: vec![SortSig {
                    name: "Bad".into(),
                    indices: vec![],
                }],
                cons: vec![ConSig {
                    name: "mkBad".into(),
                    fields: vec![FieldSig::Ext {
                        name: "x".into(),
                        ty: not_a_type,
                    }],
                    sort: 0,
                    target_indices: vec![],
                    dims: vec![],
                    boundary: vec![],
                }],
            };
            assert!(b.g.add_data(&sig).is_err());
            // a record whose field's type is not a type
            let rsig = RecordSig {
                name: "BadR".into(),
                level_names: vec![],
                level: Level::constant(0),
                params: vec![],
                fields: vec![("f".into(), not_a_type)],
            };
            assert!(b.g.add_record(&rsig).is_err());
            // a definition with no body whose type is not a type
            assert!(b.g.add_assumed_definition("ax", &[], not_a_type).is_err());
            // and one refused at a resource limit: no step is not enough for anything
            b.g.set_limits(LIMITS.with_max_steps(0));
            let (ty, body) = (b.ty(1), b.ty(0));
            let e = b.g.add_definition("slow", &[], ty, body).unwrap_err();
            assert_eq!(e.kind, ErrorKind::ResourceLimit, "{e}");
            b.g.set_limits(LIMITS);
            for name in ["bad", "bad2", "ax", "slow"] {
                assert!(b.g.lookup(name).is_none(), "{name} was published");
            }
            assert!(b.g.lookup_data("Bad").is_none() && b.g.lookup_data("BadR").is_none());
        }
        // twice : (A : Type 0) → (A → A) → A → A = λ A f x. f (id A (f x))
        let a_to_a = |b: &B, a: u32| b.pi("_", b.v(a), b.v(a + 1));
        let ty = b.pi(
            "A",
            b.ty(0),
            b.pi("f", a_to_a(b, 0), b.pi("x", b.v(1), b.v(2))),
        );
        let inner = b.app(b.v(1), b.v(0));
        let via_id = b.apps(b.def(id, &[]), &[b.v(2), inner]);
        let body = b.lams(&["A", "f", "x"], b.app(b.v(1), via_id));
        let mut cost = TaskCost::default();
        let twice =
            b.g.add_definition_with_cost(&mut cost, "twice", &[], ty, body)
