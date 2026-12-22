









                    doms: vec![],
                    indices: vec![],
                    name: "n".into(),
                    sort: 0,
                "k",
                &[],
                boundary: vec![],
                boundary: vec![],
                dims: vec![],
                dims: vec![],
                fields: vec![],
                fields: vec![FieldSig::Rec {
                n += u32::from(matches!(node, antt_terms::syntax::Tm::Pi(..)));
                name: "suc".into(),
                name: "T".into(),
                name: "zero".into(),
                s.b.lam("x", s.b.def(two, &[])),
                s.b.pi("_", nat_ty, nat_ty),
                sort: 0,
                sort: 0,
                t = b.pi("y", shared, t);
                target_indices: vec![],
                target_indices: vec![],
                ty: bad_ty,
                }],
            "add",
            "blocks are disjoint and in admission order"
            "d".into()
            "d".into()
            "P",
            "r".into()
            "r".into()
            "s".into()
            "s".into()
            "x"
            "x"
            "{}: roots below the block's end",
            &[],
            ("s".into(), "c".into())
            ("s".into(), "c".into())
            (n, d.len())
            )
            .add_definition(
            .add_definition("pf", &[], s.eqn(s.b.def(four, &[]), s.num(4)), s.refl())
            .unwrap();
            .unwrap();
            add_body,
            b.pi("_", b.app(b.v(0), a), b.app(b.v(1), c)),
            b.pi("_", nat_ty, b.pi("_", nat_ty, nat_ty)),
            b.pi("_", self.ty(), b.ty(0)),
            b.start >= prev_end,
            boundary: vec![],
            boundary: vec![],
            ConSig {
            ConSig {
            def.name
            def.ty.index() < b.end && def.body.term().is_none_or(|t| t.index() < b.end),
            dims: vec![],
            dims: vec![],
            fields: vec![],
            fields: vec![FieldSig::Ext {
            for _ in 0..DEPTH {
            indices: vec![],
            indices: vec![],
            indices: vec![],
            let a = self.b.t().args(&[]);
            let a = self.b.t().args(&[t]);
            let b = B::new();
            let d = antt_text::digest::hash_term(ts, &NoNames, t).to_hex();
            let mut n = 0u32;
            let mut t = shared;
            let shared = b.ty(0);
            let ts = b.t();
            name: "Big".into(),
            name: "mk".into(),
            name: "Other".into(),
            name: "two".into(),
            name: "ℕ".into(),
            self.b.t().add(Tm::Con(self.zero, a))
            sort: 0,
            sort: 0,
            t = self.b.t().add(Tm::Con(self.suc, a));
            target_indices: vec![],
            target_indices: vec![],
            ts.for_each_reachable(&[t], |_, node| {
            }
            });
            },
            },
            }],
        && db.contains(c.ctor_tm)
        && db.contains(c.iota.lhs)
        && db.contains(c.iota.rhs)));
        )
        )
        );
        );
        .expect("the thread ended normally: no stack overflow");
        .join()
        .spawn(|| {
        .stack_size(STACK)
        .unwrap()
        .unwrap();
        ],
        add,
        antt_text::digest::hash_term(b2.t(), &NoNames, b2.app(id, b2.lam("y", b2.v(0))))
        antt_text::digest::hash_term(b2.t(), &NoNames, b2.app(id, id)),
        antt_text::digest::hash_term(b2.t(), &NoNames, b2.lam("x", b2.v(0))).to_hex(),
        antt_text::digest::hash_term(b2.t(), &NoNames, b2.lam("y", b2.v(0))).to_hex(),
        antt_text::digest::hash_term(b2.t(), &NoNames, b2.ty(0)).to_hex(),
        antt_text::digest::hash_term(b2.t(), &NoNames, r1),
        antt_text::digest::hash_term(b2.t(), &NoNames, r2)
        antt_text::digest::hash_term(b2.t(), &NoNames, shared).to_hex(),
        antt_text::digest::hash_term(b2.t(), &NoNames, unshared).to_hex(),
        assert!(
        assert!(
        assert!(no.reads().contains(ItemRef::Def(unfolded), ReadKind::Body));
        b,
        b.g.add_definition(
        b.pi(
        b.t().add(Tm::Con(suc, a))
        b.t().add(Tm::DataTy(nat, ls))
        b.t().add(Tm::Elim(nat, ls))
        ConRef { data: d, con: 0 },
        ConRef { data: d, con: 1 },
        cons: vec![
        cons: vec![ConSig {
        cons: vec![ConSig {
        fn con_key(&self, _: ConRef) -> (std::sync::Arc<str>, std::sync::Arc<str>) {
        fn con_key(&self, _: ConRef) -> (std::sync::Arc<str>, std::sync::Arc<str>) {
        fn def_name(&self, _: antt_terms::syntax::DefId) -> std::sync::Arc<str> {
        fn def_name(&self, _: antt_terms::syntax::DefId) -> std::sync::Arc<str> {
        fn ext_name(&self, _: antt_terms::native::ExtIx) -> &'static str {
        fn ext_name(&self, _: antt_terms::native::ExtIx) -> &'static str {
        fn record_name(&self, _: antt_terms::syntax::RecordId) -> std::sync::Arc<str> {
        fn record_name(&self, _: antt_terms::syntax::RecordId) -> std::sync::Arc<str> {
        fn sort_name(&self, _: SortRef) -> std::sync::Arc<str> {
        fn sort_name(&self, _: SortRef) -> std::sync::Arc<str> {
        for _ in 0..n {
        h0
        h1
        h1
        let a = b.t().args(&[b.v(0)]);
        let b = &self.b;
        let b = def.block;
        let def = s.b.g.def(d).unwrap();
        let ls = b.t().level_args(&[]);
        let ls = b.t().level_args(&[b.t().level(Level::constant(0))]);
        let ls = self.b.t().level_args(&[]);
        let mut t = {
        let stopped = s.b.g.add_definition("pf", &[], stmt, s.refl()).unwrap_err();
        level: Level::constant(0),
        level: Level::constant(0),
        level: Level::constant(0),
        level_names: vec![],
        level_names: vec![],
        level_names: vec![],
        nat,
        params: vec![],
        params: vec![],
        params: vec![],
        PINNED_SHARED
        PINNED_SHARED
        prev_end = b.end;
        s.b.apps(s.b.def(s.add, &[]), &[s.b.def(two, &[]), s.b.def(two, &[])]);
        s.b.apps(s.b.def(s.add, &[]), &[s.b.def(two, &[]), s.b.def(two, &[])]);
        s.b.g
        s.b.g
        s.b.g.def(again).unwrap().block,
        s.b.g.def(five).unwrap().block,
        s.b.g.set_limits(usual.with_max_steps(steps));
        self.b.lams(&["P", "p"], self.b.v(0))
        self.b.t().add(Tm::DataTy(self.nat, ls))
        SortRef { data: d, sort: 0 },
        sorts: vec![SortSig {
        sorts: vec![SortSig {
        sorts: vec![SortSig {
        stopped.limit.is_some() && (stopped.reads()).contains(ItemRef::Def(s.add), ReadKind::Body)
        suc,
        t
        zero,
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
        })
        };
        }],
        }],
        }],
        }],
        }], // `two` is taken
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // a definition whose terms were all written earlier has an empty block, which begins where the
    // a tree that was written before is back-referenced, so `x x` over ONE `x` node and over two
    // and building the same terms again (fresh handles) gives the same digests
    // and what is admitted after rejected candidates — a definition, or a data declaration rejected
    // are one stream
    // for a taken name or after derivation — has its block above theirs
    // k = λ x. two : ℕ → ℕ — two is mentioned, its type read, its body never needed
    // next one does: (start, end) still gives the order of admission
    // nor does a binder that is renamed in one of two equal parts move a content hash
    // the data declaration's block comes first
    // the shared handle is both users'
    // α-equivalent terms hash equally; field names, which conversion does compare, still count
    /// EqN a b = (P : ℕ → Type 0) → P a → P b, and its proof λ P p. p (checks iff a ≡ b)
    add: DefId,
    assert!(!db.is_empty());
    assert!(!t.contains(ItemRef::Def(two), ReadKind::Body));
    assert!((1..1000).any(read_under), "so does a stop at a limit");
    assert!(ba.is_empty() && ba.start == bf.start && (ba.start, ba.end) < (bf.start, bf.end));
    assert!(db.contains(decl.sorts[0].formation_ty) && db.contains(decl.sorts[0].elim_ty));
    assert!(db.start >= prev_end);
    assert!(decl.cons.iter().all(|c| db.contains(c.ctor_ty)
    assert!(s.b.g.add_data(&clash).is_err());
    assert!(s.b.g.add_data(&too_big).is_err());
    assert!(s.b.g.add_definition("bad", &[], nat_ty, bad_ty).is_err());
    assert!(s.b.g.def(six).unwrap().block.start > bad_ty.index());
    assert!(t.contains(ItemRef::Data(s.nat.data), ReadKind::Interface));
    assert!(t.contains(ItemRef::Def(two), ReadKind::Interface));
    assert!(taken.unwrap_err().reads().reads.is_empty());
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!((depth_walked, digest_len), (DEPTH, 64));
    assert_eq!((t2, t4), (nat_ty, nat_ty));
    assert_eq!(h0, PINNED_TYPE0);
    assert_eq!(h1, PINNED_ID);
    assert_ne!(
    b: B,
    const DEPTH: u32 = 2_000_000;
    const STACK: usize = 4 << 20;
    eprintln!("Type 0 ↦ {h0}\nλx.x ↦ {h1}");
    fn eqn(&self, a: TmId, c: TmId) -> TmId {
    fn num(&self, n: u32) -> TmId {
    fn refl(&self) -> TmId {
    fn ty(&self) -> TmId {
    for d in [s.add, two, four, pf] {
    for unfolded in [two, s.add] {
    impl antt_text::digest::RefNames for NoNames {
    impl antt_text::digest::RefNames for NoNames {
    let (ba, bf) = (
    let (depth_walked, digest_len) = std::thread::Builder::new()
    let (nat, zero, suc) = (
    let (t2, t4) = (s.b.g.def(two).unwrap().ty, s.b.g.def(four).unwrap().ty);
    let _pad = b2.ty(3);
    let add =
    let add_body = b.lams(&["m", "n"], b.apps(elim, &[motive, b.v(0), step, b.v(1)]));
    let again = s.b.g.add_definition("again", &[], nat_ty, two_tm).unwrap();
    let b = B::new();
    let b2 = B::new();
    let bad_ty = s.b.ty(0);
    let clash = DataSig {
    let d = b.g.add_data(&sig).unwrap();
    let db = s.b.g.data(s.nat.data).unwrap().block;
    let decl = s.b.g.data(s.nat.data).unwrap();
    let elim = {
    let five = s.b.g.add_definition("five", &[], nat_ty, s.num(5)).unwrap();
    let four = s.b.g.add_definition("four", &[], nat_ty, four_tm).unwrap();
    let four_tm =
    let h0 = antt_text::digest::hash_term(b.t(), &NoNames, ty0).to_hex();
    let h1 = antt_text::digest::hash_term(b.t(), &NoNames, id).to_hex();
    let id = b.lam("x", b.v(0));
    let id = b2.lam("x", b2.v(0));
    let k =
    let motive = b.lam("_", nat_ty);
    let mut b = B::new();
    let mut prev_end = 0;
    let mut s = nat_session();
    let mut s = nat_session();
    let mut s = nat_session();
    let nat_ty = s.ty();
    let nat_ty = s.ty(); // ONE handle, reused below by several definitions
    let nat_ty = {
    let no = s.b.g.add_definition("pf", &[], stmt, s.refl()).unwrap_err();
    let pf =
    let r1 = b2.rec_ty(&[("a", b2.ty(0))]);
    let r2 = b2.rec_ty(&[("b", b2.ty(0))]);
    let read_under = |steps: u64| {
    let shared = b2.app(x, x);
    let sig = DataSig {
    let six = s.b.g.add_definition("six", &[], nat_ty, s.num(6)).unwrap();
    let step = b.lams(&["k", "ih"], suc_ih);
    let stmt = s.eqn(sum, s.num(5));
    let suc_ih = {
    let sum =
    let t = &s.b.g.def(k).unwrap().trace;
    let taken = s.b.g.add_definition("two", &[], s.ty(), s.num(2));
    let too_big = DataSig {
    let two = s.b.g.add_definition("two", &[], nat_ty, s.num(2)).unwrap();
    let two = s.b.g.add_definition("two", &[], nat_ty, s.num(2)).unwrap();
    let two = s.b.g.add_definition("two", &[], s.ty(), s.num(2)).unwrap();
    let two_tm = s.b.g.def(two).unwrap().body.term().unwrap();
    let ty0 = b.ty(0);
    let unshared = b2.app(b2.v(0), b2.v(0));
    let usual = s.b.g.limits();
    let x = b2.v(0);
    N {
    nat: SortRef,
    prev_end = db.end;
    s.b.g.set_limits(usual);
    struct NoNames;
    struct NoNames;
    suc: ConRef,
    zero: ConRef,
    }
    }
    }
    }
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
#[test]
#[test]
#[test]
#[test]
#[test]
//                                                         are not hashed: λy. y is the same — end)
//                                                         back-reference to node #1, end)
//   Type 0 = 05 | u64le 0 | u32le 0 | FF                  (tag, level constant, no params, end)
//   x x    = 08 | 01 | u32le 0 | 00 | u32le 1 | FF         (App, Var 0 as node #1, then a
//   λx. x  = 07 | 01 | u32le 0 | FF                       (tag, then Var 0 inline — binder names
// Copyright 2026 Anthropic PBC
// Independently reproduced (outside Rust: hashlib) as SHA-256 of the documented byte streams:
// SPDX-License-Identifier: Apache-2.0
//! What a check is recorded to have read, the blocks of terms that items own, and the content hashes.
/// A refusal says what its check read, and one that no check gave says nothing.
/// A term as deep as a flat program can make it — a binder group `(y0 … yN : A)` is N nested Π —
/// both are explicit-stack walks, there being no stack probe in reach where they run. Two
/// enters is an interface read, not a look-through; a data type mentioned only in a type is an
/// from one build must mean the same term to the next): pin three small digests so that a change
/// goes through the walk of all that it reaches (`for_each_reachable`) and through the content hash
/// interface read.
/// million levels is orders past what recursion on 4 MiB could follow.
/// on a 4 MiB thread without overflowing it:
/// Per-definition term blocks (parallelism.md): the admitted items' blocks are disjoint ranges of
/// shared across definitions by handle stays where it was first written.
/// Sharper precision: a definition mentioned under a binder that checking never
/// the arena, in the order of admission. What an item reaches lies below its block's end: a subterm
/// The encoding behind the content hashes is part of the cache's contract (a cached verdict
/// to the encoding — a renumbered tag, a different integer width — is a visible, deliberate act.
const PINNED_ID: &str = "2dd2af33974cb77512885ea68c3c47fd0322483acb4aa75612a8de29604b6f14";
const PINNED_SHARED: &str = "417c4125ed96c0ca9d777f34107782bd3b6ea94509200800e50a6ed3e32ce616";
const PINNED_TYPE0: &str = "17e94415c1d30f04872b86c46d6017696364e8a43dc4c9162215e70ef8d6190b";
fn a_refusal_says_what_its_check_read() {
fn a_term_two_million_deep_is_walked_and_hashed_on_a_small_stack() {
fn admitted_items_own_disjoint_term_blocks() {
fn mentions_are_not_look_throughs() {
fn nat_session() -> N {
fn term_hash_encoding_is_pinned() {
impl N {
struct N {
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::ItemRef;
use antt_terms::level::Level;
use antt_terms::syntax::{ConRef, DefId, SortRef, Tm, TmId};
use antt_terms::trace::ReadKind;
use crate::build::*;
}
}
}
}
}
}
}
}
