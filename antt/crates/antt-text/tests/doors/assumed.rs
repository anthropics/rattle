








                .all(|m| !matches!(m, antt_terms::globals::ItemRef::Def(d) if *d == s.k))
                .iter()
                .mentions
            .check(item);
            .expect("ℕ is a type");
            .map_err(|e| e.kind),
            .map_err(|e| e.kind),
            .map_err(|e| e.kind),
            .worker(antt_terms::StackBudget::UNLIMITED)
            || def
        .add_definition("sucK", &[], s.nat, suc_k)
        .admit_trusted(TrustedAdmission::granted_by_the_user(), three)
        .expect("admitted on trust");
        .expect("suc k : ℕ");
        .expect("Type 0 is a type");
        .expect("λ x. x : A → A");
        .worker(antt_terms::StackBudget::UNLIMITED)
        _ => unreachable!(),
        antt_terms::globals::ItemRef::Def(d) => d,
        assert_eq!((def.body, def.admission), (DefBody::Assumed, admission));
        b,
        b.g.add_assumed_definition("A", &[], ty0)
        b.g.add_assumed_definition("bad", &[], not_a_type)
        b.g.add_assumed_definition("k", &[], nat)
        b.g.add_definition("bad", &[], bad_ty, bad)
        common::loaded(&mut s.b.g, [antt_terms::globals::PreparedItem::Def(p)]).map_err(|e| e.kind),
        def.mentions.is_empty()
        Err(ErrorKind::CannotInfer)
        Err(ErrorKind::CannotInfer)
        Err(ErrorKind::DuplicateDefinition)
        Err(ErrorKind::ExpectedFunction)
        k,
        let def = g.def(id).expect("installed");
        let out = checking
        let t = g.terms();
        let two_tm = t.add(Tm::Def(two_id, t.level_args(&[])));
        nat,
        out.verdict.expect("both check");
        suc,
        t.add(Tm::Con(s.suc, t.args(&[two_tm])))
        zero,
    );
    );
    );
    );
    );
    // (`k` and `n` are `setup`'s, through `add_assumed_definition`)
    // `zero` is not a type
    // A : Type 0 assumed; idA : (x : A) → A := λ x. x checks; two variables of type A compare
    // a load on trust
    // a load: `two : ℕ` assumed, and `sucTwo : ℕ = suc two` checked against it
    // a reference to it infers the declared type: `suc k : ℕ` is admitted
    // and a duplicate name is refused like any definition's
    // but A is not, say, a function type: applying an x : A is rejected
    // by the variable rule under it
    // nothing was published under the name
    assert!(
    assert!(b.g.lookup("bad").is_none());
    assert!(s.b.g.lookup("bad").is_none());
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(def.body, DefBody::Assumed);
    assert_eq!(g.finish_checking(checking), 1);
    assert_eq!(g.finish_checking(checking), 2);
    assert_eq!(names(&report.assumed), ["k", "two", "three"]);
    assert_eq!(names(&report.on_trust), ["three"]);
    b.g.add_assumed_definition("A", &[], ty0)
    b.g.add_definition("idA", &[], id_ty, id_body)
    b: B,
    checking
    for (id, admission) in [(two_id, Admission::Assumed), (three_id, Admission::Trusted)] {
    for item in items {
    k: DefId,
    let (_, zero, _) = nat(&mut b);
    let (sort, zero, suc) = nat(&mut b);
    let a = b.g.add_assumed_definition("A", &[], b.ty(0)).unwrap();
    let a_ty = b.def(a, &[]);
    let bad = b.lam("x", b.app(b.v(0), b.v(0)));
    let bad_ty = b.pi("x", a_ty, a_ty);
    let checking = g.begin_checking(&[&three]);
    let checking = g.begin_checking(&items.iter().collect::<Vec<_>>());
    let def = s.b.g.def(s.k).expect("published");
    let g = &mut s.b.g;
    let id_body = b.lam("x", b.v(0));
    let id_ty = b.pi("x", a_ty, a_ty);
    let items = [PreparedItem::Def(two), PreparedItem::Def(user)];
    let k =
    let mut b = B::new();
    let mut b = B::new();
    let mut b = B::new();
    let mut s = setup();
    let mut s = setup();
    let mut s = setup();
    let names = |l: &[std::sync::Arc<str>]| l.iter().map(|n| n.to_string()).collect::<Vec<_>>();
    let nat = b.t().add(Tm::DataTy(sort, b.t().level_args(&[])));
    let not_a_type = b.con(zero, &[]);
    let not_a_type = s.b.con(s.zero, &[]);
    let p = s.b.g.prepare_assumed_definition("bad", &[], not_a_type);
    let report = g.trust_report();
    let suc_k = s.b.con(s.suc, &[s.b.def(s.k, &[])]);
    let suc_two = {
    let three = PreparedItem::Def(g.prepare_assumed_definition("three", &[], s.nat));
    let three_id = match three.item() {
    let two = g.prepare_assumed_definition("two", &[], s.nat);
    let two_id = two.id();
    let ty0 = b.ty(0);
    let user = g.prepare_definition("sucTwo", &[], s.nat, suc_two);
    nat: TmId,
    s.b.g
    Setup {
    suc: ConRef,
    use antt_terms::globals::PreparedItem;
    use antt_terms::trust::{Admission, TrustedAdmission};
    zero: ConRef,
    }
    }
    }
    };
    };
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A definition admitted WITHOUT a body (`Globals::add_assumed_definition`, the door by which an axiom, or a
//! arguments and with nothing else — the variable rule. Nothing admitted AGAINST it can depend
//! declaration with holes under `antt check --allow-holes`, is checked and goes in; docs/kernel/interface.md): it is typed by
//! its declared type, unfolds to nothing, and is convertible with itself at the same level
//! on a body it does not have, which is what makes such an admission survive any later body.
/// `add_assumed_definition`'s; the one admitted on trust is under `on_trust` too.
/// `Globals::prepare_assumed_definition` is the first half of the same door. Through each door that
/// `k : ℕ` assumed, and ℕ's constructors.
/// Its type is checked as that door's is: what is not a type is refused, and nothing is installed.
/// takes a prepared definition (a load's check, a load's admission on trust)
/// the session's trust report lists it under `assumed` exactly as it lists
/// what is installed has no body, a later item of the same load is checked against its type, and
fn a_prepared_assumed_definition_is_an_assumption_at_every_door() {
fn an_assumed_definition_is_published_without_a_body_and_typed_by_its_type() {
fn an_assumed_type_former_is_a_type() {
fn setup() -> Setup {
fn the_type_of_a_prepared_assumed_definition_is_checked() {
fn the_type_of_an_assumed_definition_is_checked() {
struct Setup {
use antt_terms::error::ErrorKind;
use antt_terms::globals::DefBody;
use antt_terms::syntax::ConRef;
use crate::build::*;
use crate::data::nat;
}
}
}
}
}
}
}
