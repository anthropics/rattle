// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Several functions of the term arena (`Terms`) state one fact about a term in different ways. Each is
//! compared with a list written by hand from the documentation of `enum Tm` and of `children_under`,
//! or with the function that it repeats. The terms are not well typed: nothing here checks them.

use antt_terms::syntax::{Args, Ix, Terms, Tm, TmId};
use std::panic::{AssertUnwindSafe, catch_unwind};

/// Builds a form over leaves that differ from one another, so that a walk which drops, doubles or
/// swaps a part shows, and writes down by hand what a walk of the form is to list.
struct Leaves<'a> {
    ts: &'a Terms,
    next: u32,
    /// The parts made since the last form, each with the number of variables bound over it.
    parts: Vec<(TmId, u32)>,
}

impl<'a> Leaves<'a> {
    fn new(ts: &'a Terms) -> Self {
        let (next, parts) = (0, Vec::new());
        Leaves { ts, next, parts }
    }

    fn node(&mut self) -> TmId {
        self.next += 1;
        self.ts.add(Tm::Var(Ix(self.next)))
    }

    /// A part that the form binds nothing over.
    fn leaf(&mut self) -> TmId {
        let t = self.node();
        self.parts.push((t, 0));
        t
    }

    fn leaves(&mut self, n: usize) -> Vec<TmId> {
        (0..n).map(|_| self.leaf()).collect()
    }

    /// A part that lies under the form's own binder.
    fn under(&mut self) -> TmId {
        let t = self.node();
        self.parts.push((t, 1));
        t
    }

    /// `z. t`, a line or a tube: the walks look through the `Bind` and list `t` under one binder.
    fn bound(&mut self) -> TmId {
        let t = self.under();
        self.ts.add(Tm::Bind(self.ts.name("z"), t))
    }

    /// A head of `plain` leaves and then `groups` groups, each of whose parts is a leaf or, where
    /// `group` says `true`, a `Bind` over one.
    fn run(&mut self, plain: usize, groups: usize, group: &[bool]) -> Args {
        let mut parts = self.leaves(plain);
        for _ in 0..groups {
            for &binds in group {
                parts.push(if binds { self.bound() } else { self.leaf() });
            }
        }
        self.ts.args(&parts)
    }
}

/// Makes a form's parts and puts the form over them.
type Build<'b> = &'b dyn Fn(&mut Leaves) -> Tm;

/// A form, and its parts as [`Leaves`] wrote them down.
type Form = (String, TmId, Vec<(TmId, u32)>);

/// Every cubical form that has parts; those whose run can grow at several sizes, 0 among them where
/// the form allows it.
fn cubical_forms(ts: &Terms) -> Vec<Form> {
    let mut l = Leaves::new(ts);
    let x = ts.name("x");
    let mut forms = Vec::new();
    let mut form = |l: &mut Leaves, name: String, build: Build| {
        l.parts.clear();
        let t = ts.add(build(l));
        forms.push((name, t, std::mem::take(&mut l.parts)));
    };
    let fixed: [(&str, Build); 20] = [
        ("r = s", &|l| Tm::CofEq(l.leaf(), l.leaf())),
        ("φ ∧ ψ", &|l| Tm::CofAnd(l.leaf(), l.leaf())),
        ("φ ∨ ψ", &|l| Tm::CofOr(l.leaf(), l.leaf())),
        ("[φ]", &|l| Tm::PrfType(l.leaf())),
        ("x. t", &|l| Tm::Bind(x, l.under())),
        ("λ over 𝕀", &|l| Tm::ILam(x, l.under())),
        ("λ over 𝔽", &|l| Tm::CLam(x, l.under())),
        ("λ [φ]", &|l| Tm::LamP(l.leaf(), l.under())),
        ("Ext", &|l| Tm::Ext(x, l.under())),
        ("Ext's body", &|l| Tm::ExtBody(l.leaf(), l.leaf())),
        ("⟨x⟩ t", &|l| Tm::ExtLam(x, l.under())),
        ("A [φ ↦ u]", &|l| Tm::SubTy(l.leaf(), l.leaf(), l.leaf())),
        ("in_s", &|l| Tm::InS(l.leaf())),
        ("out_s", &|l| Tm::OutS(l.leaf())),
        ("coe", &|l| Tm::Coe(l.leaf(), l.leaf(), l.bound(), l.leaf())),
        ("fcoe", &|l| {
            Tm::FCoe(l.leaf(), l.leaf(), l.bound(), l.leaf())
        }),
        ("V", &|l| Tm::V(l.leaf(), l.leaf(), l.leaf(), l.leaf())),
        ("vin", &|l| Tm::VIn(l.run(6, 0, &[]))),
        ("vproj", &|l| Tm::VProj(l.run(5, 0, &[]))),
        ("a tcoe's line", &|l| Tm::Spec(l.run(3, 0, &[]))),
    ];
    for (name, build) in fixed {
        form(&mut l, name.into(), build);
    }
    for n in [0, 1, 2, 3] {
        form(&mut l, format!("a system of {n}"), &|l| {
            Tm::Sys(l.run(0, n, &[false, false]))
        });
        form(&mut l, format!("hcom, {n} tubes"), &|l| {
            Tm::HCom(l.run(4, n, &[false, true]))
        });
        form(&mut l, format!("cap, {n} tubes"), &|l| {
            Tm::Cap(l.run(4, n, &[false, true]))
        });
        form(&mut l, format!("box, {n} sides"), &|l| {
            Tm::Box(l.run(4, n, &[false, true, false]))
        });
        form(&mut l, format!("tcoe, {n} indices"), &|l| {
            let mut parts = vec![l.leaf(), l.leaf(), l.bound(), l.leaf()];
            parts.extend(l.leaves(n));
            Tm::TCoe(ts.args(&parts))
        });
    }
    // where a line or a tube is due and what stands there is no `Bind`, nothing is bound over it
    form(&mut l, "coe, no Bind for its line".into(), &|l| {
        Tm::Coe(l.leaf(), l.leaf(), l.leaf(), l.leaf())
    });
    form(&mut l, "tcoe, no Bind for its line".into(), &|l| {
        Tm::TCoe(l.run(5, 0, &[]))
    });
    form(&mut l, "hcom, no Bind for its tubes".into(), &|l| {
        Tm::HCom(l.run(8, 0, &[]))
    });
    form(&mut l, "box, no Bind in its sides".into(), &|l| {
        Tm::Box(l.run(10, 0, &[]))
    });
    for n in [1, 2, 3] {
        // e, n dimensions
        form(&mut l, format!("e @ {n} dimensions"), &|l| {
            Tm::ExtApp(l.run(1 + n, 0, &[]))
        });
    }
    forms
}

/// The three walks of a cubical form list its parts, in order, each with the number of variables
/// bound over it: `children_under`; `shape`, which marks the bound ones; and `map_shape`, which hands
/// them to its function and, given the identity, builds the form again.
#[test]
fn the_three_walks_of_a_cubical_form_list_its_parts() {
    let ts = &Terms::new();
    for (name, t, parts) in cubical_forms(ts) {
        let written = "(left) against the parts as written down";
        assert_eq!(
            ts.children_under(t),
            parts,
            "{name}: children_under {written}"
        );
        let (_, shown) = ts
            .shape(t)
            .unwrap_or_else(|| panic!("{name}: shape has no arm for it"));
        let shown: Vec<_> = (shown.iter())
            .map(|c| (c.tm, u32::from(c.binder.is_some())))
            .collect();
        assert_eq!(shown, parts, "{name}: shape {written}");
        let mut handed = Vec::new();
        let again = ts.map_shape(t, &mut |part, binders| {
            handed.push((part, binders));
            part
        });
