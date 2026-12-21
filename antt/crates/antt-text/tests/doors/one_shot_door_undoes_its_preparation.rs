













                        name: "x".into(),
                        ty: not_a_type,
                    .unwrap_err();
                    boundary: vec![],
                    dims: vec![],
                    fields: vec![FieldSig::Ext {
                    indices: vec![],
                    name: "Bad".into(),
                    name: "mkBad".into(),
                    sort: 0,
                    target_indices: vec![],
                    }],
                "{name} with {held} outstanding: {said}"
                && said.contains("before its id was spent"),
                .unwrap();
                .unwrap();
                assert!(b.g.lookup(name).is_none(), "{name} was published");
                b.g.add_definition("bad2", &[], ty, b.lams(&["A", "x"], call))
                cons: vec![ConSig {
                fields: vec![("f".into(), not_a_type)],
                level: Level::constant(0),
                level: Level::constant(0),
                level_names: vec![],
                level_names: vec![],
                name: "BadR".into(),
                params: vec![],
                params: vec![],
                said.starts_with(name) && said.contains("while a prepared item is outstanding"),
                sorts: vec![SortSig {
                || door(&mut b),
                }],
                }],
            "A",
            "{said}"
            && plain.g.trust_report().is_clean_under::<Decides>()
            && said.contains("LISTED OUT OF ITS PLACE"),
            )));
            );
            ..ArenaCapacity::with_nodes(1 << 16)
            // a constructor whose field's type is not a type
            // a definition with no body whose type is not a type
            // a name that is taken
            // a record whose field's type is not a type
            // and once the caller lets go of it the door is open again
            // and one refused at a resource limit: no step is not enough for anything
            // Type 0 is not an element of Type 0
            // λ A x. id A x is not a family of types: the check unfolds `id`, as `twice`'s will
            assert!(
            assert!(b.g.add_assumed_definition("ax", &[], not_a_type).is_err());
            assert!(b.g.add_data(&sig).is_err());
            assert!(b.g.add_record(&rsig).is_err());
            assert!(b.g.lookup_data("Bad").is_none() && b.g.lookup_data("BadR").is_none());
            assert_eq!(e.kind, ErrorKind::DuplicateDefinition, "{e}");
            assert_eq!(e.kind, ErrorKind::ResourceLimit, "{e}");
            assert_eq!(e.kind, ErrorKind::TypeMismatch, "{e}");
            assert_eq!(e.kind, ErrorKind::TypeMismatch, "{e}");
            assert_eq!(installed(&b), before, "{name} with {held} outstanding");
            assert_ne!(installed(&b), before, "{name} after abandon_prepared");
            b.g.abandon_prepared();
            b.g.add_data(&sig).expect("two levels are admitted");
            b.g.add_definition("id", &[], id_ty, b.lams(&["A", "x"], b.v(0)))
            b.g.add_definition_with_cost(&mut cost, "twice", &[], ty, body)
            b.g.set_limits(LIMITS);
            b.g.set_limits(LIMITS.with_max_steps(0));
            b.pi("f", a_to_a(b, 0), b.pi("x", b.v(1), b.v(2))),
            b.ty(0),
            data: next,
            door(&mut b);
            for name in ["bad", "bad2", "ax", "slow"] {
            let (ty, body) = (b.ty(0), b.ty(0));
            let (ty, body) = (b.ty(1), b.ty(0));
            let (ty, body) = (b.ty(1), b.ty(0));
            let (ty, body) = (b.ty(1), b.ty(0));
            let (ty, body) = (b.ty(1), b.ty(0));
            let _ = b.g.add_assumed_definition("e", &[], ty);
            let _ = b.g.add_data(&sig);
            let _ = b.g.add_definition("e", &[], ty, body);
            let _ = b.g.add_record(&empty_record("R"));
            let _ = b.g.prepare_data(sig);
            let _ = b.g.prepare_definition("d", &[], ty, body);
            let _ = b.g.prepare_record(&empty_record("P"));
            let before = installed(&b);
            let call = b.apps(b.def(id, &[]), &[b.v(1), b.v(0)]);
            let e =
            let e = b.g.add_definition("bad", &[], ty, body).unwrap_err();
            let e = b.g.add_definition("id", &[], ty, body).unwrap_err();
            let e = b.g.add_definition("slow", &[], ty, body).unwrap_err();
            let installed = |b: &B| (b.g.defs().len(), b.g.datas().len(), b.g.records().len());
            let mut b = small_session();
            let not_a_type = b.lam("y", b.v(0));
            let rsig = RecordSig {
            let said = refusal(std::panic::catch_unwind(std::panic::AssertUnwindSafe(
            let sig = DataSig {
            let sig = self_applied_face_tower(&b, 2);
            let sig = self_applied_face_tower(b, 2);
            let sig = self_applied_face_tower(b, 2);
            let ty = b.pi("A", b.ty(0), b.pi("_", b.v(0), b.ty(0)));
            let ty = b.ty(0);
            prepare(&mut b);
            runs: 1 << 13,
            said.starts_with("Globals::begin_checking: the prepared item `d`")
            sort: 0,
            || drop(b.g.begin_checking(&[&item])),
            }
            };
            };
        "the ids of the admitted items"
        "the step count of the item after the refusals"
        "{said}"
        ("a data declaration", |b| {
        ("a definition", |b| {
        ("a record", |b| {
        ("Globals::add_assumed_definition", |b| {
        ("Globals::add_data", |b| {
        ("Globals::add_definition", |b| {
        ("Globals::add_record", |b| {
        (id, twice, cost)
        (id_a, DefId(twice_a.0 + 5)),
        (id_b, twice_b),
        )))
        );
        );
        .downcast::<ResourceLimitExceeded>()
        .downcast::<String>()
        .expect("the refusal is a panic with a message")
        .expect("the unwinding is the term arena's limit");
        .expect_err("the call is refused")
        .with_arena(ArenaCapacity {
        .with_max_steps(u64::MAX);
        .with_stack(stack)
        // id : (A : Type 0) → A → A
        // nothing was installed, the declaration's id is spent, and what the derivation had built is still there
        // twice : (A : Type 0) → (A → A) → A → A = λ A f x. f (id A (f x))
        // what needs no room goes in, and a term that was written on the spent id names nothing
        arena_limit(unwound);
        assert!(
        assert!(b.t().len() > entered);
        assert!(refused.g.def(DefId(spent)).is_none());
        assert_eq!((b.held(), b.spent()), (held, [0, 1, 0]));
        assert_eq!(b.g.next_data_id().0, next.0 + 1);
        assert_eq!(e.kind, antt_terms::error::ErrorKind::UnknownData, "{e}");
        assert_eq!(e.unwrap_err().kind, ErrorKind::UnknownDefinition);
        b.g.abandon_prepared();
        b.g.add_definition("small", &[], type1, type0).unwrap();
        b.t().add(Tm::I0);
        cost_a.steps, cost_b.steps,
        fields: (0..8193).map(|_| ("f".into(), field)).collect(),
        fields: vec![],
        fields: vec![],
        for (name, door) in doors {
        g: judged(Globals::with_limits(limits)),
        if admit_between {
        if refuse_between {
        let (held, next) = (b.held(), b.g.next_data_id());
        let (stale, type1, type0) = (b.t().add(stale), b.ty(1), b.ty(0));
        let (ty, body) = (b.ty(1), b.ty(0));
        let (ty, names_it) = (refused.ty(1), refused.def(DefId(spent), &[]));
        let a_to_a = |b: &B, a: u32| b.pi("_", b.v(a), b.v(a + 1));
        let body = b.lams(&["A", "f", "x"], b.app(b.v(1), via_id));
        let e = (b.g.add_definition("user", &[], type0, stale)).expect_err("it names nothing");
        let e = refused.g.add_definition("user", &[], ty, names_it);
        let entered = b.t().len();
        let id =
        let id_ty = b.pi("A", b.ty(0), b.pi("_", b.v(0), b.v(1)));
        let inner = b.app(b.v(1), b.v(0));
        let kept = b.g.prepare_definition("d", &[], ty, body);
        let mut b = small_session();
        let mut b = small_session_on(stack);
        let mut cost = TaskCost::default();
        let said = refused(&mut b, Def(kept));
        let sig = self_applied_face_tower(&b, 8_000);
        let sort = antt_terms::syntax::SortRef {
        let stale = antt_terms::syntax::Tm::DataTy(sort, b.t().level_args(&[]));
        let twice =
        let ty = b.pi(
        let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| b.g.add_data(&sig)));
        let via_id = b.apps(b.def(id, &[]), &[b.v(2), inner]);
        level: Level::constant(0),
        level: Level::constant(1),
        level: Level::constant(1),
        level_names: vec![],
        level_names: vec![],
        level_names: vec![],
        name: "Long".into(),
        name: "Wide".into(),
        name: name.into(),
        params: (0..64).map(|k| (format!("p{k}"), type0)).collect(),
        params: vec![],
        params: vec![],
        refusal(std::panic::catch_unwind(std::panic::AssertUnwindSafe(
        refused.g.trust_report().is_clean_under::<Decides>()
        said.starts_with("begin_checking: the data declaration")
        }
        }
        }
        })
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        };
    );
    );
    );
    );
    *unwound
    // (five definitions were refused between the two: bad, bad2, a second id, ax, slow)
    // admitted since
    // kept past abandon_prepared: with something of another kind admitted since, and with nothing
    // prepared second, submitted first
    // the end of a load spends ids as abandon_prepared does
    // the session goes on
    // what needs no room goes in; a record needs a node, so the next one spends its id too
    ];
    ];
    antt_terms::with_large_stack(|stack| {
    arena_limit(unwound);
    arena_limit(unwound);
    arena_limit(unwound);
    assert!(
    assert!(
    assert!(b.g.def(small).unwrap().block.start > field.index());
    assert!(b.g.lookup_data("Wide").is_none());
    assert!(cost_a.steps > 0);
    assert!(matches!(limit.resource, Resource::TermArena(_)));
    assert!(said.contains("before its id was spent"), "{said}");
    assert!(said.contains("before its id was spent"), "{said}");
    assert!(said.contains("before its id was spent"), "{said}");
    assert_eq!(
    assert_eq!(
    assert_eq!((b.held()[2], b.spent()[2]), (0, 1));
    assert_eq!((b.held()[2], b.spent()[2]), (0, 1));
    assert_eq!((b.held()[2], b.spent()[2]), (0, 2));
    assert_eq!((refused.spent(), plain.spent()), ([5, 1, 1], [0, 0, 0]));
    assert_eq!(b.g.add_record(&empty_record("E")).unwrap().0, 1);
    assert_eq!(cost_a.peak_store_bytes, cost_b.peak_store_bytes);
    assert_eq!(refused.held(), plain.held());
    B {
    b.g.abandon_prepared();
    b.g.abandon_prepared();
    b.g.add_definition("small", &[], type1, type0).unwrap();
    b.g.finish_checking(load);
    common::loaded(&mut b.g, [Def(first)]).expect("the first prepared is still admitted");
    fn admitted(b: &mut B, refuse_between: bool) -> (DefId, DefId, TaskCost) {
    for (held, prepare) in outstanding {
    for admit_between in [true, false] {
    for spent in (id_b.0 + 1)..twice_b.0 {
    let (id_a, twice_a, cost_a) = admitted(&mut plain, false);
    let (id_b, twice_b, cost_b) = admitted(&mut refused, true);
    let (mut plain, mut refused) = (B::new(), B::new());
    let (ty, body) = (b.ty(1), b.ty(0));
    let (ty, body) = (b.ty(1), b.ty(0));
    let (ty, body) = (b.ty(1), b.ty(0));
    let (type1, type0) = (b.ty(1), b.ty(0));
    let doors: [(&str, Act); 4] = [
    let field = b.ty(0);
    let first = b.g.prepare_definition("d", &[], ty, body);
    let kept = b.g.prepare_data(sig);
    let kept = b.g.prepare_definition("d", &[], ty, body);
    let kept = b.g.prepare_record(&empty_record("P"));
    let limit = payload
    let limits = LIMITS
    let load = b.g.begin_checking(&[]);
    let mut b = small_session();
    let mut b = small_session();
    let mut b = small_session();
    let mut b = small_session();
    let mut b = small_session();
    let outstanding: [(&str, Act); 3] = [
    let payload = unwound.expect_err("the preparation outgrows an arena of 65,536 nodes");
    let refused = |b: &mut B, item: PreparedItem| {
    let said = refused(&mut b, Data(kept));
    let said = refused(&mut b, Data(second));
    let said = refused(&mut b, Def(kept));
    let said = refused(&mut b, Record(kept));
    let second = b.g.prepare_data(sig);
    let sig = RecordSig {
    let sig = RecordSig {
    let sig = self_applied_face_tower(&b, 2);
    let sig = self_applied_face_tower(&b, 2);
    let small = b.g.add_definition("small", &[], ty, body).unwrap();
    let small = empty_record("E");
    let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| b.g.add_record(&sig)));
    let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| b.g.add_record(&sig)));
    let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| b.g.add_record(&small)));
    RecordSig {
    small_session_on(antt_terms::StackBudget::UNLIMITED)
    type Act = fn(&mut B);
    use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
    use antt_terms::error::ErrorKind;
    use antt_terms::globals::PreparedItem::{self, Data, Def, Record};
    use antt_terms::globals::TaskCost;
    while b.t().len() + 8 < 1 << 16 {
    }
    }
    }
    }
    }
    }
    }
    });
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
//! (`docs/kernel/interface.md` "After an error"): a data declaration's
//! A one-shot front door spends its candidate's id when its own PREPARATION unwinds
//! an id of its own.
//! had built stays, so the session goes on as far as there is room. And what "goes on" means after an ORDINARY
//! refusal: the next item is checked as a session that never saw the refused ones checks it, under
//! sorts, constructors and eliminators and a record's formation type are derived
//! when it is prepared, outside any task, and a table of the term arena can fill there. What it
/// [`small_session`], its recursions asking `stack`.
/// A load refuses a prepared item unless it still holds its id and exactly what was before it at its
/// A one-shot door called while a prepared item holds an id is refused as it is entered, whatever
/// A preparation that unwinds AFTER it has closed its block. A record's two field runs are interned after the close, so a
/// A session with the smallest node table there is (65,536 nodes), 8,192 entries in each run table (`with_nodes` alone would give 65,536),
/// a spent id names nothing.
/// After ordinary refusals at every one-shot door (an ill-typed definition that unfolds a
/// and no step limit to meet first.
/// constructor, a record with an ill-typed field, a definition with no body whose type is not a
/// definition the later item unfolds too, a duplicate name, a data declaration with an ill-typed
/// does, so they show the refusal and its words, not that a release build makes it.)
/// installed, the block stays closed as dead nodes that no item names, and the session goes on.
/// it gets in a session that admitted the same items and never saw the refused ones, and the trust
/// one kept past `abandon_prepared`, which spent its id.
/// preparation is installed or listed: one listed without an earlier-prepared item of another kind, and
/// raised inside a check is caught around the task and comes back as a returned error).
/// record with more fields than the run table holds (8,193 against 8,192 here) gets there. The id is spent, nothing is
/// report stays clean. Its id lies past the refused ones': each refusal spent one, and what names
/// the block is closed. Eight places are left, and a record of 64 parameters wants more.
/// The payload of `unwound`, which must be the term arena's limit (raised OUTSIDE any task: one
/// The same at the RECORD's door: the node table fills while the formation type is built, BEFORE
/// The tower has eight thousand levels: its signature takes a quarter of the nodes (16,014), and its derivation
/// the two kinds, and installs nothing. (These run with debug assertions on, as every test here
/// type) and one at a resource limit, the next definition gets the step count and the store peak
/// wants more than twice what the arena has (144,221: [`self_applied_face_tower`]).
/// What a refused call panicked with.
fn a_one_shot_door_is_refused_while_a_prepared_item_is_outstanding() {
fn a_prepared_item_is_refused_out_of_the_order_it_was_prepared_in() {
fn after_ordinary_refusals_the_next_item_is_checked_as_in_a_session_that_never_saw_them() {
fn an_arena_filled_while_a_door_prepares_spends_the_id_and_stays_as_full() {
fn an_arena_filled_while_the_record_door_prepares_spends_the_id_and_stays_full() {
fn an_unwinding_after_the_block_was_closed_spends_the_id_and_leaves_dead_nodes() {
fn arena_limit<T: std::fmt::Debug>(unwound: std::thread::Result<T>) {
fn empty_record(name: &str) -> RecordSig {
fn refusal<T: std::fmt::Debug>(unwound: std::thread::Result<T>) -> String {
fn small_session() -> B {
fn small_session_on(stack: antt_terms::StackBudget) -> B {
use antt_terms::level::Level;
use antt_terms::record::RecordSig;
use antt_terms::store::{Resource, ResourceLimitExceeded};
use antt_terms::syntax::ArenaCapacity;
use crate::build::*;
use crate::data::self_applied_face_tower;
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
