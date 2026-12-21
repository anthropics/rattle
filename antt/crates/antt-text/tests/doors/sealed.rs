// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sealed constants and proposition symbols at the kernel's doors (`docs/kernel/sealed.md`). What the
//! rules accept and refuse of a text is held by `fixtures/{accept,reject}/sealed`; here stands what
//! only a Rust caller can try.

use crate::build::*;
use crate::data::nat;
use antt_terms::error::ErrorKind;
use antt_terms::globals::{DefBody, ItemRef, PreparedItem, TaskCost};
use antt_terms::interval::{Clause, CofVar};
use antt_terms::syntax::ConRef;
use antt_terms::trust::{Admission, TrustedAdmission};

/// `symbol υf`, `δf : ℕ → ℕ = λ n. suc n` and `sealed f : Sub (ℕ → ℕ) [Υ υf ↦ δf]`.
struct Setup {
    b: B,
    nat: TmId,
    zero: ConRef,
    suc: ConRef,
    sym: DefId,
    body: DefId,
    f: DefId,
}

impl Setup {
    fn symbol(&self) -> TmId {
        self.b.t().add(Tm::CofSym(self.sym))
    }
    /// `Sub a [phi ↦ u]`
    fn sub(&self, a: TmId, phi: TmId, u: TmId) -> TmId {
        self.b.t().add(Tm::SubTy(a, phi, u))
    }
    /// A reference to `f`: it is read as `out_s` of the constant, and has the type `ℕ → ℕ`.
    fn mention(&self) -> TmId {
        self.b.def(self.f, &[])
    }
    fn seal(&mut self, name: &str, ty: TmId) -> Result<DefId, ErrorKind> {
        let sealed = (self.b.g).add_sealed_definition(&mut TaskCost::default(), name, &[], ty);
        sealed.map_err(|e| e.kind)
    }
}

fn setup() -> Setup {
    let mut b = B::new();
    let (sort, zero, suc) = nat(&mut b);
    let nat = b.t().add(Tm::DataTy(sort, b.t().level_args(&[])));
    let arrow = b.pi("_", nat, nat);
    let suc_n = b.con(suc, &[b.v(0)]);
    let top = b.t().add(Tm::CofTop);
    let sym = (b.g.add_symbol(&mut TaskCost::default(), "υf", top)).expect("υf");
    let body = (b.g.add_definition("δf", &[], arrow, b.lam("n", suc_n))).expect("δf");
    let mut s = Setup {
        b,
        nat,
        zero,
        suc,
        sym,
        body,
        f: DefId(u32::MAX),
    };
    let ty = s.sub(arrow, s.symbol(), s.b.def(body, &[]));
    s.f = s.seal("f", ty).expect("f");
    s
}

fn names(l: &[std::sync::Arc<str>]) -> Vec<String> {
    l.iter().map(|n| n.to_string()).collect()
}

#[test]
fn a_sealed_constant_has_no_body_and_the_trust_report_does_not_name_it() {
    let mut s = setup();
    let def = s.b.g.def(s.f).expect("published");
    assert_eq!(
        (def.body, def.admission),
        (DefBody::Sealed, Admission::Checked)
    );
    // (a symbol in a face is a mention of its declaration)
    let by_its_symbol = s.sub(s.nat, s.symbol(), s.b.con(s.zero, &[]));
    let c = s.seal("c", by_its_symbol).expect("c");
    assert!(
        s.b.g
            .def(c)
            .expect("c")
            .mentions
            .contains(&ItemRef::Def(s.sym))
    );
    let report = s.b.g.trust_report();
    assert!(report.is_clean_under::<Decides>(), "{report:?}");
}

/// An item that looks through `f` by way of another definition's body depends on `f`'s face and term, which only
/// `f`'s INTERFACE holds: its body's hash is a fixed marker, and `g`'s body names `f` alone. So the look records an
/// interface read of `f`, though `via` does not name it.
#[test]
fn a_look_through_a_reference_reads_the_constants_interface() {
    let mut s = setup();
    let arrow = s.b.pi("_", s.nat, s.nat);
    let call_f = s.b.app(s.mention(), s.b.v(0));
    let g = (s.b.g.add_definition("g", &[], arrow, s.b.lam("n", call_f))).expect("g");
    // `via : [Υ υf] → Path ℕ (g zero) (suc zero)`, by reflexivity
    let t = s.b.app(s.b.def(g, &[]), s.b.con(s.zero, &[]));
    let one = s.b.con(s.suc, &[s.b.con(s.zero, &[])]);
    let ts = s.b.t();
    let path = ts.pathp(ts.name("_"), s.nat, t, one);
    let ty = s.b.pi("_", ts.add(Tm::PrfType(s.symbol())), path);
    let refl = ts.add(Tm::ExtLam(ts.name("_"), one));
    let via = (s.b.g).add_definition("via", &[], ty, ts.add(Tm::LamP(s.symbol(), refl)));
    let trace = &s.b.g.def(via.expect("via")).expect("admitted").trace;
    assert!(trace.reads.iter().any(|r| {
        r.kind == antt_terms::trace::ReadKind::Interface
            && s.b.g.items().name_of(r.item()).is_some_and(|n| &**n == "f")
    }));
}

/// The shape rule at every door, on trust too, where nothing is typed.
#[test]
fn every_door_holds_a_sealed_constant_to_the_shape_rule() {
    let mut s = setup();
    let zero = s.b.con(s.zero, &[]);
    let ts = s.b.t();
    let (top, bot, sym) = (ts.add(Tm::CofTop), ts.add(Tm::CofBot), s.symbol());
    let (i0, empty) = (ts.add(Tm::I0), ts.add(Tm::Sys(ts.args(&[]))));
    let or = ts.add(Tm::CofOr(sym, top));
    let bad = [
        ("no subtype", s.nat),
        ("⊥", s.sub(s.nat, bot, empty)),
        ("an equation", s.sub(s.nat, ts.add(Tm::CofEq(i0, i0)), zero)),
        ("∨", s.sub(s.nat, or, zero)),
        ("∨ under ∧", s.sub(s.nat, ts.add(Tm::CofAnd(or, sym)), zero)),
        (
            "∨ under ∧, on the right",
            s.sub(s.nat, ts.add(Tm::CofAnd(sym, or)), zero),
        ),
    ];
    for (what, ty) in bad {
        assert_eq!(s.seal("bad", ty), Err(ErrorKind::InvalidSeal), "{what}");
        let p = s.b.g.prepare_sealed_definition("bad", &[], ty);
        let checked = common::loaded(&mut s.b.g, [PreparedItem::Def(p)]).map_err(|e| e.kind);
        assert_eq!(checked, Err(ErrorKind::InvalidSeal), "{what}");
        let p = PreparedItem::Def(s.b.g.prepare_sealed_definition("bad", &[], ty));
        let checking = s.b.g.begin_checking(&[&p]);
        let on_trust = (checking.worker(antt_terms::StackBudget::UNLIMITED))
            .admit_trusted(TrustedAdmission::granted_by_the_user(), p);
        assert_eq!(
            on_trust.map_err(|e| e.kind),
            Err(ErrorKind::InvalidSeal),
            "{what}"
        );
        assert_eq!(s.b.g.finish_checking(checking), 0);
        assert!(s.b.g.lookup("bad").is_none());
    }
    let both =
