// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a check is recorded to have read, the blocks of terms that items own, and the content hashes.

use crate::build::*;
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::ItemRef;
use antt_terms::level::Level;
use antt_terms::syntax::{ConRef, DefId, SortRef, Tm, TmId};
use antt_terms::trace::ReadKind;

struct N {
    b: B,
    nat: SortRef,
    zero: ConRef,
    suc: ConRef,
    add: DefId,
}

fn nat_session() -> N {
    let mut b = B::new();
    let sig = DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        sorts: vec![SortSig {
            name: "ℕ".into(),
            indices: vec![],
        }],
        cons: vec![
            ConSig {
                name: "zero".into(),
                fields: vec![],
                sort: 0,
                target_indices: vec![],
                dims: vec![],
                boundary: vec![],
            },
            ConSig {
                name: "suc".into(),
                fields: vec![FieldSig::Rec {
                    name: "n".into(),
                    doms: vec![],
                    sort: 0,
                    indices: vec![],
                }],
                sort: 0,
                target_indices: vec![],
                dims: vec![],
                boundary: vec![],
            },
        ],
    };
    let d = b.g.add_data(&sig).unwrap();
    let (nat, zero, suc) = (
        SortRef { data: d, sort: 0 },
        ConRef { data: d, con: 0 },
        ConRef { data: d, con: 1 },
    );
    let nat_ty = {
        let ls = b.t().level_args(&[]);
        b.t().add(Tm::DataTy(nat, ls))
    };
    let elim = {
        let ls = b.t().level_args(&[b.t().level(Level::constant(0))]);
        b.t().add(Tm::Elim(nat, ls))
    };
    let motive = b.lam("_", nat_ty);
    let suc_ih = {
        let a = b.t().args(&[b.v(0)]);
        b.t().add(Tm::Con(suc, a))
    };
    let step = b.lams(&["k", "ih"], suc_ih);
    let add_body = b.lams(&["m", "n"], b.apps(elim, &[motive, b.v(0), step, b.v(1)]));
    let add =
        b.g.add_definition(
            "add",
            &[],
            b.pi("_", nat_ty, b.pi("_", nat_ty, nat_ty)),
            add_body,
        )
        .unwrap();
    N {
        b,
        nat,
        zero,
        suc,
        add,
    }
}

impl N {
    fn ty(&self) -> TmId {
        let ls = self.b.t().level_args(&[]);
        self.b.t().add(Tm::DataTy(self.nat, ls))
    }
    fn num(&self, n: u32) -> TmId {
        let mut t = {
            let a = self.b.t().args(&[]);
            self.b.t().add(Tm::Con(self.zero, a))
        };
        for _ in 0..n {
            let a = self.b.t().args(&[t]);
            t = self.b.t().add(Tm::Con(self.suc, a));
        }
        t
    }
    /// EqN a b = (P : ℕ → Type 0) → P a → P b, and its proof λ P p. p (checks iff a ≡ b)
    fn eqn(&self, a: TmId, c: TmId) -> TmId {
        let b = &self.b;
        b.pi(
            "P",
            b.pi("_", self.ty(), b.ty(0)),
            b.pi("_", b.app(b.v(0), a), b.app(b.v(1), c)),
        )
    }
    fn refl(&self) -> TmId {
        self.b.lams(&["P", "p"], self.b.v(0))
    }
}

/// A refusal says what its check read, and one that no check gave says nothing.
#[test]
fn a_refusal_says_what_its_check_read() {
    let mut s = nat_session();
    let two = s.b.g.add_definition("two", &[], s.ty(), s.num(2)).unwrap();
    let sum =
        s.b.apps(s.b.def(s.add, &[]), &[s.b.def(two, &[]), s.b.def(two, &[])]);
    let stmt = s.eqn(sum, s.num(5));
    let no = s.b.g.add_definition("pf", &[], stmt, s.refl()).unwrap_err();
    for unfolded in [two, s.add] {
        assert!(no.reads().contains(ItemRef::Def(unfolded), ReadKind::Body));
    }
    let usual = s.b.g.limits();
    let read_under = |steps: u64| {
        s.b.g.set_limits(usual.with_max_steps(steps));
        let stopped = s.b.g.add_definition("pf", &[], stmt, s.refl()).unwrap_err();
        stopped.limit.is_some() && (stopped.reads()).contains(ItemRef::Def(s.add), ReadKind::Body)
    };
    assert!((1..1000).any(read_under), "so does a stop at a limit");
    s.b.g.set_limits(usual);
    let taken = s.b.g.add_definition("two", &[], s.ty(), s.num(2));
    assert!(taken.unwrap_err().reads().reads.is_empty());
}

/// Sharper precision: a definition mentioned under a binder that checking never
/// enters is an interface read, not a look-through; a data type mentioned only in a type is an
/// interface read.
#[test]
fn mentions_are_not_look_throughs() {
    let mut s = nat_session();
    let nat_ty = s.ty();
    let two = s.b.g.add_definition("two", &[], nat_ty, s.num(2)).unwrap();
    // k = λ x. two : ℕ → ℕ — two is mentioned, its type read, its body never needed
    let k =
        s.b.g
            .add_definition(
                "k",
                &[],
                s.b.pi("_", nat_ty, nat_ty),
                s.b.lam("x", s.b.def(two, &[])),
            )
            .unwrap();
    let t = &s.b.g.def(k).unwrap().trace;
    assert!(t.contains(ItemRef::Def(two), ReadKind::Interface));
    assert!(!t.contains(ItemRef::Def(two), ReadKind::Body));
    assert!(t.contains(ItemRef::Data(s.nat.data), ReadKind::Interface));
}

/// Per-definition term blocks (parallelism.md): the admitted items' blocks are disjoint ranges of
/// the arena, in the order of admission. What an item reaches lies below its block's end: a subterm
/// shared across definitions by handle stays where it was first written.
#[test]
fn admitted_items_own_disjoint_term_blocks() {
    let mut s = nat_session();
    let nat_ty = s.ty(); // ONE handle, reused below by several definitions
    let two = s.b.g.add_definition("two", &[], nat_ty, s.num(2)).unwrap();
    let four_tm =
        s.b.apps(s.b.def(s.add, &[]), &[s.b.def(two, &[]), s.b.def(two, &[])]);
    let four = s.b.g.add_definition("four", &[], nat_ty, four_tm).unwrap();
    let pf =
        s.b.g
            .add_definition("pf", &[], s.eqn(s.b.def(four, &[]), s.num(4)), s.refl())
            .unwrap();
    let mut prev_end = 0;
    // the data declaration's block comes first
    let db = s.b.g.data(s.nat.data).unwrap().block;
    let decl = s.b.g.data(s.nat.data).unwrap();
    assert!(!db.is_empty());
    assert!(db.contains(decl.sorts[0].formation_ty) && db.contains(decl.sorts[0].elim_ty));
    assert!(decl.cons.iter().all(|c| db.contains(c.ctor_ty)
        && db.contains(c.ctor_tm)
        && db.contains(c.iota.lhs)
        && db.contains(c.iota.rhs)));
    assert!(db.start >= prev_end);
    prev_end = db.end;
    for d in [s.add, two, four, pf] {
        let def = s.b.g.def(d).unwrap();
        let b = def.block;
        assert!(
            b.start >= prev_end,
