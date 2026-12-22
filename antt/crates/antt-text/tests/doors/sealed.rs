














                        .g
                        .is_some_and(|n| &**n == "δf")
                        .items()
                        .name_of(r.item())
                    && s.b
                r.kind == kind
            "{what}"
            "∨ under ∧, on the right",
            && s.b.g.items().name_of(r.item()).is_some_and(|n| &**n == "f")
            (trace.reads.iter()).any(|r| {
            .add(Tm::CofAnd(s.b.t().add(Tm::CofAnd(sym, top)), sym));
            .admit_trusted(TrustedAdmission::granted_by_the_user(), p);
            .admit_trusted(TrustedAdmission::granted_by_the_user(), p);
            .admit_trusted(TrustedAdmission::granted_by_the_user(), p);
            .contains(&ItemRef::Def(s.sym))
            .def(c)
            .expect("c")
            .mentions
            Err(ErrorKind::InvalidSeal),
            of(antt_terms::trace::ReadKind::Body),
            of(antt_terms::trace::ReadKind::Interface),
            on_trust.map_err(|e| e.kind),
            s.sub(s.nat, ts.add(Tm::CofAnd(sym, or)), zero),
            })
        (
        (
        ("an equation", s.sub(s.nat, ts.add(Tm::CofEq(i0, i0)), zero)),
        ("no subtype", s.nat),
        ("∨ under ∧", s.sub(s.nat, ts.add(Tm::CofAnd(or, sym)), zero)),
        ("∨", s.sub(s.nat, or, zero)),
        ("⊥", s.sub(s.nat, bot, empty)),
        (def.body, def.admission),
        (DefBody::Sealed, Admission::Checked)
        (Tm::CofBot, ErrorKind::InvalidSeal),
        (Tm::CofSym(own), ErrorKind::UnknownDefinition),
        (Tm::CofSym(s.body), ErrorKind::ExpectedCofibration),
        )
        ),
        );
        .admit_trusted(TrustedAdmission::granted_by_the_user(), p)
        .expect("well scoped, and of the shape");
        // `hcom 0 1 ℕ [0 = 1 ↦ z. λ[Υ #of]. zero] zero`: the tube is dead, and is walked all the same
        antt_terms::interval::Cof::top(antt_terms::interval::ILvl(0)).clause(&clause)
        as_a_term.err().map(|e| e.kind),
        assert!(s.b.g.lookup("bad").is_none());
        assert_eq!(
        assert_eq!(checked, Err(ErrorKind::InvalidSeal), "{what}");
        assert_eq!(checked.err().map(|e| e.kind), Some(kind));
        assert_eq!(door.err().map(|e| e.kind), Some(kind));
        assert_eq!(door.err().map(|e| e.kind), unknown);
        assert_eq!(door.err().map(|e| e.kind), unknown);
        assert_eq!(on_trust.err().map(|e| e.kind), Some(kind));
        assert_eq!(on_trust.err().map(|e| e.kind), unknown);
        assert_eq!(s.b.g.finish_checking(checking), 0);
        assert_eq!(s.b.g.finish_checking(checking), 0);
        assert_eq!(s.b.g.finish_checking(checking), 0);
        assert_eq!(s.seal("bad", sealed).err(), unknown);
        assert_eq!(s.seal("bad", ty), Err(ErrorKind::InvalidSeal), "{what}");
        assert_eq!(s.seal("bad", under_it).err(), refused);
        b,
        body,
        declared.expect("declared")
        f: DefId(u32::MAX),
        let (i0, i1) = (ts.add(Tm::I0), ts.add(Tm::I1));
        let body = ts.add(Tm::LamP(sym, zero));
        let bound = s.b.t().add(bound);
        let bound = s.b.t().add(Tm::CofSym(bound));
        let checked = common::loaded(&mut s.b.g, [PreparedItem::Def(p)]).map_err(|e| e.kind);
        let checked = common::loaded(&mut s.b.g, [PreparedItem::Def(p)]);
        let checking = s.b.g.begin_checking(&[&p]);
        let checking = s.b.g.begin_checking(&[&p]);
        let checking = s.b.g.begin_checking(&[&p]);
        let dead = ts.add(Tm::HCom(ts.args(&[i0, i1, s.nat, zero, never, tube])));
        let declared = s.b.g.add_symbol(&mut TaskCost::default(), name, bound);
        let door = s.b.g.add_definition("bad", &[], s.nat, dead);
        let door = s.b.g.add_definition("bad", &[], ty, body);
        let door = s.b.g.add_symbol(&mut TaskCost::default(), "bad", bound);
        let never = ts.add(Tm::CofEq(i0, i1));
        let of = |kind| {
        let on_trust = (checking.worker(antt_terms::StackBudget::UNLIMITED))
        let on_trust = (checking.worker(antt_terms::StackBudget::UNLIMITED))
        let on_trust = (checking.worker(antt_terms::StackBudget::UNLIMITED))
        let p = PreparedItem::Def(s.b.g.prepare_definition("bad", &[], ty, body));
        let p = PreparedItem::Def(s.b.g.prepare_sealed_definition("bad", &[], ty));
        let p = PreparedItem::Def(s.b.g.prepare_symbol("bad", bound));
        let p = s.b.g.prepare_sealed_definition("bad", &[], ty);
        let p = s.b.g.prepare_symbol("bad", bound);
        let refused = Some(ErrorKind::ExpectedCofibration);
        let sealed = (self.b.g).add_sealed_definition(&mut TaskCost::default(), name, &[], ty);
        let sealed = s.sub(s.nat, sym, zero);
        let sym = ts.add(Tm::CofSym(of));
        let trace = &s.b.g.def(d).expect("admitted").trace;
        let ts = s.b.t();
        let ts = s.b.t();
        let tube = ts.add(Tm::Bind(ts.name("z"), body));
        let ty = s.b.pi("_", ts.add(Tm::PrfType(sym)), s.nat);
        let under_it = s.sub(s.nat, s.b.t().add(Tm::CofSym(of)), zero);
        nat,
        r.kind == antt_terms::trace::ReadKind::Interface
        s.b.g
        s.b.t()
        sealed.map_err(|e| e.kind)
        self.b.def(self.f, &[])
        self.b.t().add(Tm::CofSym(self.sym))
        self.b.t().add(Tm::SubTy(a, phi, u))
        Some(ErrorKind::ExpectedCofibration)
        suc,
        sym,
        unreachable!("a symbol is neither true nor false at the top")
        zero,
        };
    (checking.worker(antt_terms::StackBudget::UNLIMITED))
    (k, under(s, "υm", k))
    );
    );
    );
    // (`Υ` stands before a declared symbol's name alone: a definition has none, nor has a sealed constant)
    // (a symbol in a face is a mention of its declaration)
    // (and a symbol's name is no term)
    // (the reference carries nothing, so nothing of `δf` is read, not even its interface)
    // `via : [Υ υf] → Path ℕ (g zero) (suc zero)`, by reflexivity
    /// `Sub a [phi ↦ u]`
    /// A reference to `f`: it is read as `out_s` of the constant, and has the type `ℕ → ℕ`.
    ];
    ];
    assert!(
    assert!(!open.var_holds(CofVar::Symbol(s.sym)));
    assert!(!report.is_clean_under::<Decides>());
    assert!(open.var_holds(CofVar::Symbol(k)));
    assert!(report.is_clean_under::<Decides>(), "{report:?}");
    assert!(trace.reads.iter().any(|r| {
    assert_eq!(
    assert_eq!(
    assert_eq!(names(&report.on_trust), ["f2"]);
    assert_eq!(read(&s, open.expect("open")), (false, true));
    assert_eq!(read(&s, shut), (false, false));
    assert_eq!(s.b.g.finish_checking(checking), 1);
    b: B,
    body: DefId,
    else {
    f: DefId,
    fn mention(&self) -> TmId {
    fn seal(&mut self, name: &str, ty: TmId) -> Result<DefId, ErrorKind> {
    fn sub(&self, a: TmId, phi: TmId, u: TmId) -> TmId {
    fn symbol(&self) -> TmId {
    for (bound, kind) in bad {
    for (what, ty) in bad {
    for of in [DefId(s.b.g.defs().len() as u32), DefId(9999)] {
    for of in [s.body, s.f] {
    l.iter().map(|n| n.to_string()).collect()
    let (i0, empty) = (ts.add(Tm::I0), ts.add(Tm::Sys(ts.args(&[]))));
    let (k, _) = chain(&mut s);
    let (sort, zero, suc) = nat(&mut b);
    let (top, bot, sym) = (ts.add(Tm::CofTop), ts.add(Tm::CofBot), s.symbol());
    let antt_terms::interval::Holds::Under(open) =
    let arrow = b.pi("_", nat, nat);
    let arrow = s.b.pi("_", s.nat, s.nat);
    let as_a_term = s.b.g.add_definition("bad", &[], s.nat, s.b.def(s.sym, &[]));
    let bad = [
    let bad = [
    let body = (b.g.add_definition("δf", &[], arrow, b.lam("n", suc_n))).expect("δf");
    let both =
    let by_its_symbol = s.sub(s.nat, s.symbol(), s.b.con(s.zero, &[]));
    let c = s.seal("c", by_its_symbol).expect("c");
    let call_f = s.b.app(s.mention(), s.b.v(0));
    let checking = s.b.g.begin_checking(&[&p]);
    let clause = Clause::default().with_var(CofVar::Symbol(k));
    let def = s.b.g.def(s.f).expect("published");
    let g = (s.b.g.add_definition("g", &[], arrow, s.b.lam("n", call_f))).expect("g");
    let good = s.sub(s.nat, both, zero);
    let k = under(s, "υk", s.sym);
    let mut b = B::new();
    let mut s = Setup {
    let mut s = setup();
    let mut s = setup();
    let mut s = setup();
    let mut s = setup();
    let mut s = setup();
    let mut s = setup();
    let mut s = setup();
    let mut s = setup();
    let nat = b.t().add(Tm::DataTy(sort, b.t().level_args(&[])));
    let one = s.b.con(s.suc, &[s.b.con(s.zero, &[])]);
    let one = s.b.con(s.suc, &[s.b.con(s.zero, &[])]);
    let open = (s.b.g).add_definition("open", &[], ty, ts.add(Tm::LamP(s.symbol(), refl)));
    let or = ts.add(Tm::CofOr(sym, top));
    let own = DefId(s.b.g.defs().len() as u32);
    let p = PreparedItem::Def(s.b.g.prepare_sealed_definition("f2", &[], ty));
    let path = ts.pathp(ts.name("_"), s.nat, t, one);
    let path = ts.pathp(ts.name("_"), s.nat, t, one);
    let read = |s: &Setup, d: DefId| {
    let refl = ts.add(Tm::ExtLam(ts.name("_"), one));
    let refl = ts.add(Tm::ExtLam(ts.name("_"), one));
    let report = s.b.g.trust_report();
    let report = s.b.g.trust_report();
    let shut = s.b.g.add_definition("shut", &[], s.nat, t).expect("shut");
    let suc_n = b.con(suc, &[b.v(0)]);
    let sym = (b.g.add_symbol(&mut TaskCost::default(), "υf", top)).expect("υf");
    let t = s.b.app(s.b.def(g, &[]), s.b.con(s.zero, &[]));
    let t = s.b.app(s.mention(), s.b.con(s.zero, &[]));
    let top = b.t().add(Tm::CofTop);
    let trace = &s.b.g.def(via.expect("via")).expect("admitted").trace;
    let ts = s.b.t();
    let ts = s.b.t();
    let ts = s.b.t();
    let ty = s.b.g.def(s.f).expect("f").ty;
    let ty = s.b.pi("_", ts.add(Tm::PrfType(s.symbol())), path);
    let ty = s.b.pi("_", ts.add(Tm::PrfType(s.symbol())), path);
    let ty = s.sub(arrow, s.symbol(), s.b.def(body, &[]));
    let under = |s: &mut Setup, name: &str, bound: DefId| {
    let unknown = Some(ErrorKind::UnknownDefinition);
    let via = (s.b.g).add_definition("via", &[], ty, ts.add(Tm::LamP(s.symbol(), refl)));
    let zero = s.b.con(s.zero, &[]);
    let zero = s.b.con(s.zero, &[]);
    nat: TmId,
    s
    s.f = s.seal("f", ty).expect("f");
    s.seal("good", good).expect("symbols, ⊤ and ∧");
    suc: ConRef,
    sym: DefId,
    zero: ConRef,
    }
    }
    }
    }
    }
    }
    }
    }
    }));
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
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! only a Rust caller can try.
//! rules accept and refuse of a text is held by `fixtures/{accept,reject}/sealed`; here stands what
//! Sealed constants and proposition symbols at the kernel's doors (`docs/kernel/sealed.md`). What the
/// `f`'s INTERFACE holds: its body's hash is a fixed marker, and `g`'s body names `f` alone. So the look records an
/// `symbol υf`, `δf : ℕ → ℕ = λ n. suc n` and `sealed f : Sub (ℕ → ℕ) [Υ υf ↦ δf]`.
/// `symbol υk ≤ Υ υf` and `symbol υm ≤ Υ υk` (`docs/kernel/sealed.md`, "The symbol").
/// An item that looks through `f` by way of another definition's body depends on `f`'s face and term, which only
/// Each door holds a symbol's bound to the scope pass and to the shape rule's grammar, on trust too: a symbol that is
/// interface read of `f`, though `via` does not name it.
/// not declared yet (its own id is the first such), a definition's id after `Υ`, and `⊥`.
/// nothing and with a far one, at each door, on trust too, and in a dead position.
/// One installed on trust is listed as on trust, and the report is not clean.
/// that it computes at is `f`'s, whose interface it has read, and evaluation goes by the body alone.
/// The check of an item that mentions `f` with nothing assumed reads nothing of `δf`; one that assumes
/// The scope pass: after `Υ` stands a symbol that is declared. Tried with the first id that names
/// The shape rule at every door, on trust too, where nothing is typed.
/// The solver by itself knows no order: a branch that was not closed holds less, never more.
/// the symbol and computes reads its body. Its interface it does not read: its text does not name `δf`, the type
fn a_branch_that_was_not_closed_holds_the_symbol_alone() {
fn a_look_through_a_reference_reads_the_constants_interface() {
fn a_sealed_constant_has_no_body_and_the_trust_report_does_not_name_it() {
fn a_sealed_constant_on_trust_counts_against_a_clean_report() {
fn chain(s: &mut Setup) -> (DefId, DefId) {
fn every_door_holds_a_sealed_constant_to_the_shape_rule() {
fn every_door_holds_a_symbols_bound_to_the_scope_pass_and_the_shape_rule() {
fn names(l: &[std::sync::Arc<str>]) -> Vec<String> {
fn no_body_is_read_across_a_seal() {
fn setup() -> Setup {
fn the_scope_pass_refuses_a_symbol_that_is_not_declared() {
impl Setup {
struct Setup {
use antt_terms::error::ErrorKind;
use antt_terms::globals::{DefBody, ItemRef, PreparedItem, TaskCost};
use antt_terms::interval::{Clause, CofVar};
use antt_terms::syntax::ConRef;
use antt_terms::trust::{Admission, TrustedAdmission};
use crate::build::*;
use crate::data::nat;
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
