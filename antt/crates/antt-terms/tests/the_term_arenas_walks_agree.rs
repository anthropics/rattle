






















                    .as_deref()
                    .is_some_and(|w| w.contains("not the length")),
                "add should refuse {name} over a run of {n} in the words \"not the length\", but: {words:?}"
                "{n} binders: bdry_parts"
                (names_of(ts, n), system),
                parts.push(if binds { self.bound() } else { self.leaf() });
                ts.bdry_parts(bound),
                words
            "a body over what is no system",
            "{name}: children_under {written}"
            "{name}: map_shape built another form"
            "{name}: map_shape built it with other parts"
            "{what}: the end point at 1"
            (Tm::Var(Ix(1)), Tm::Var(Ix(4))),
            (ts.get(f), ts.get(u)),
            );
            );
            .as_path_boundary(s)
            .collect();
            .map(|c| (c.tm, u32::from(c.binder.is_some())))
            .shape(t)
            .unwrap_or_else(|| panic!("{name}: shape has no arm for it"));
            .unwrap_or_else(|| panic!("{what}: no path boundary"));
            assert!(
            assert_eq!(
            assert_eq!((names, a, s), due, "Ext of {n}: ext_parts");
            assert_eq!(ts.bdry_parts(ext).1, system, "Ext of {n}: bdry_parts");
            assert_eq!(words, None, "add should take {name} over a run of {n}");
            ext_chain(ts, 1, ts.add(Tm::ExtBody(family, no_system))),
            for &binds in group {
            handed.push((part, binders));
            let (names, a, s) = ts.ext_parts(ext).expect("an extension type");
            let bound = bind_chain(ts, n, system);
            let due = (names_of(ts, n), family, system);
            let ext = ext_chain(ts, n, body);
            let mut parts = vec![l.leaf(), l.leaf(), l.bound(), l.leaf()];
            let words = refusal(ts, form, n);
            let words = refusal(ts, form, n);
            panic!("{what}: the end point at 1 is {:?}", ts.get(b1))
            part
            parts,
            parts,
            parts.extend(l.leaves(n));
            std::mem::discriminant(&ts.get(again)),
            std::mem::discriminant(&ts.get(t)),
            Tm::Box(l.run(4, n, &[false, true, false]))
            Tm::Cap(l.run(4, n, &[false, true]))
            Tm::ExtApp(l.run(1 + n, 0, &[]))
            Tm::FCoe(l.leaf(), l.leaf(), l.bound(), l.leaf())
            Tm::HCom(l.run(4, n, &[false, true]))
            Tm::Sys(l.run(0, n, &[false, false]))
            Tm::TCoe(ts.args(&parts))
            ts.children_under(again),
            ts.children_under(t),
            }
        "papp, as ext_app_parts reads it"
        "pathp: the name and the family"
        (
        ("[φ]", &|l| Tm::PrfType(l.leaf())),
        ("A [φ ↦ u]", &|l| Tm::SubTy(l.leaf(), l.leaf(), l.leaf())),
        ("a body under no layer", ts.add(Tm::ExtBody(family, system))),
        ("a chain that ends in a leaf", ext_chain(ts, 2, family)),
        ("a chain that ends in a system", ext_chain(ts, 2, system)),
        ("a leaf", family),
        ("a system", Tm::Sys, &[0, 2, 4], &[1, 3]),
        ("a tcoe's line", &|l| Tm::Spec(l.run(3, 0, &[]))),
        ("a tcoe's line", Tm::Spec, &[1, 2], &[0]),
        ("box", Tm::Box, &[4, 7], &[1, 3, 5, 6]),
        ("cap", Tm::Cap, &[4, 6], &[0, 2, 3, 5]),
        ("coe", &|l| Tm::Coe(l.leaf(), l.leaf(), l.bound(), l.leaf())),
        ("e @ r", Tm::ExtApp, &[2, 3], &[0, 1]),
        ("Ext", &|l| Tm::Ext(x, l.under())),
        ("Ext's body", &|l| Tm::ExtBody(l.leaf(), l.leaf())),
        ("fcoe", &|l| {
        ("hcom", Tm::HCom, &[4, 6], &[0, 2, 3, 5]),
        ("in_s", &|l| Tm::InS(l.leaf())),
        ("out_s", &|l| Tm::OutS(l.leaf())),
        ("r = s", &|l| Tm::CofEq(l.leaf(), l.leaf())),
        ("tcoe", Tm::TCoe, &[4, 5], &[0, 3]),
        ("V", &|l| Tm::V(l.leaf(), l.leaf(), l.leaf(), l.leaf())),
        ("vin", &|l| Tm::VIn(l.run(6, 0, &[]))),
        ("vin", Tm::VIn, &[6], &[5, 7]),
        ("vproj", &|l| Tm::VProj(l.run(5, 0, &[]))),
        ("vproj", Tm::VProj, &[5], &[4, 6]),
        ("x. t", &|l| Tm::Bind(x, l.under())),
        ("λ [φ]", &|l| Tm::LamP(l.leaf(), l.under())),
        ("λ over 𝔽", &|l| Tm::CLam(x, l.under())),
        ("λ over 𝕀", &|l| Tm::ILam(x, l.under())),
        ("φ ∧ ψ", &|l| Tm::CofAnd(l.leaf(), l.leaf())),
        ("φ ∨ ψ", &|l| Tm::CofOr(l.leaf(), l.leaf())),
        ("⟨x⟩ t", &|l| Tm::ExtLam(x, l.under())),
        (0..n).map(|_| self.leaf()).collect()
        (names, a),
        (p, vec![r]),
        (vec![x], family),
        ),
        );
        );
        );
        );
        .expect("an extension type");
        .ext_parts(ts.pathp(x, family, a0, a1))
        // e, n dimensions
        assert!(ts.ext_parts(t).is_none(), "{name}: ext_parts");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(handed, parts, "{name}: map_shape {written}");
        assert_eq!(read, (head, dims), "ext_app_parts: {dimensions} dimensions");
        assert_eq!(shown, parts, "{name}: shape {written}");
        assert_eq!(ts.get(b0), Tm::Var(Ix(1)), "{what}: the end point at 0");
        assert_eq!(ts.sys_parts(system).len(), clauses, "a system of {clauses}");
        for &n in refused {
        for &n in taken {
        for _ in 0..groups {
        for n in [1, 2, 3] {
        form(&mut l, format!("a system of {n}"), &|l| {
        form(&mut l, format!("box, {n} sides"), &|l| {
        form(&mut l, format!("cap, {n} tubes"), &|l| {
        form(&mut l, format!("e @ {n} dimensions"), &|l| {
        form(&mut l, format!("hcom, {n} tubes"), &|l| {
        form(&mut l, format!("tcoe, {n} indices"), &|l| {
        form(&mut l, name.into(), build);
        forms.push((name, t, std::mem::take(&mut l.parts)));
        l.parts.clear();
        Leaves { ts, next, parts }
        let (_, shown) = ts
        let (b0, b1) = ts
        let (head, dims) = (l.leaf(), l.leaves(dimensions));
        let (next, parts) = (0, Vec::new());
        let again = again.unwrap_or_else(|| panic!("{name}: map_shape has no arm for it"));
        let again = ts.map_shape(t, &mut |part, binders| {
        let body = ts.add(Tm::ExtBody(family, system));
        let family = l.leaf();
        let mut handed = Vec::new();
        let mut parts = self.leaves(plain);
        let mut parts = vec![head];
        let read = ts.ext_app_parts(ts.args(&parts));
        let shown: Vec<_> = (shown.iter())
        let system = ts.add(Tm::Sys(l.run(0, clauses, &[false, false])));
        let t = self.node();
        let t = self.node();
        let t = self.under();
        let t = ts.add(build(l));
        let Tm::App(f, u) = ts.get(b1) else {
        let written = "(left) against the parts as written down";
        None => "(a panic without words)".into(),
        panic!("papp builds no extension application")
        parts.extend(&dims);
        self.next += 1;
        self.parts.push((t, 0));
        self.parts.push((t, 1));
        self.ts.add(Tm::Bind(self.ts.name("z"), t))
        self.ts.add(Tm::Var(Ix(self.next)))
        self.ts.args(&parts)
        Some(words) => words.clone(),
        t
        t
        Tm::Box(l.run(10, 0, &[]))
        Tm::Coe(l.leaf(), l.leaf(), l.leaf(), l.leaf())
        Tm::HCom(l.run(8, 0, &[]))
        Tm::TCoe(l.run(5, 0, &[]))
        ts.ext_app_parts(run),
        }
        }
        }
        }
        }),
        });
        });
        });
        });
        });
        });
        });
        };
    &'static [usize],
    &'static [usize],
    &'static str,
    (0..n).fold(core, |t, k| ts.add(Tm::Bind(ts.name(&format!("x{k}")), t)))
    (0..n).fold(core, |t, k| ts.add(Tm::Ext(ts.name(&format!("x{k}")), t)))
    (0..n).rev().map(|k| ts.name(&format!("x{k}"))).collect()
    );
    );
    // (end points that mention index 0: weakened, they mention index 1)
    // an application: the head, then the dimensions
    // what is no extension type: no layer; a chain that ends in no body; a body over no system
    // where a line or a tube is due and what stands there is no `Bind`, nothing is bound over it
    /// `group` says `true`, a `Bind` over one.
    /// `z. t`, a line or a tube: the walks look through the `Bind` and list `t` under one binder.
    /// A head of `plain` leaves and then `groups` groups, each of whose parts is a leaf or, where
    /// A part that lies under the form's own binder.
    /// A part that the form binds nothing over.
    /// The parts made since the last form, each with the number of variables bound over it.
    ];
    ];
    ];
    assert_eq!(
    assert_eq!(
    assert_eq!(ts.arg_vec(run), [p, r], "papp: the run is p, r");
    fn bound(&mut self) -> TmId {
    fn leaf(&mut self) -> TmId {
    fn leaves(&mut self, n: usize) -> Vec<TmId> {
    fn new(ts: &'a Terms) -> Self {
    fn node(&mut self) -> TmId {
    fn run(&mut self, plain: usize, groups: usize, group: &[bool]) -> Args {
    fn under(&mut self) -> TmId {
    fn(Args) -> Tm,
    for (name, build) in fixed {
    for (name, form, taken, refused) in forms {
    for (name, t) in malformed {
    for (name, t, parts) in cubical_forms(ts) {
    for clauses in [0, 1, 2, 5] {
    for dimensions in [1, 3] {
    for n in [0, 1, 2, 3] {
    for n in [1, 2, 3] {
    form(&mut l, "box, no Bind in its sides".into(), &|l| {
    form(&mut l, "coe, no Bind for its line".into(), &|l| {
    form(&mut l, "hcom, no Bind for its tubes".into(), &|l| {
    form(&mut l, "tcoe, no Bind for its line".into(), &|l| {
    forms
    let (a0, a1) = (var(0), ts.add(Tm::App(var(0), var(3))));
    let (family, no_system) = (l.leaf(), l.leaf());
    let (names, a, s) = ts
    let (p, r) = (var(5), var(6));
    let (x, family) = (ts.name("x"), var(7));
    let fixed: [(&str, Build); 20] = [
    let forms: [OverARun; 9] = [
    let malformed = [
    let mut form = |l: &mut Leaves, name: String, build: Build| {
    let mut forms = Vec::new();
    let mut l = Leaves::new(ts);
    let mut l = Leaves::new(ts);
    let refused = catch_unwind(AssertUnwindSafe(|| ts.add(form(run)))).err()?;
    let run = Leaves::new(ts).run(n, 0, &[]);
    let system = ts.add(Tm::Sys(l.run(0, 2, &[false, false])));
    let Tm::ExtApp(run) = ts.get(ts.papp(p, r)) else {
    let ts = &Terms::new();
    let ts = &Terms::new();
    let ts = &Terms::new();
    let ts = &Terms::new();
    let var = |i| ts.add(Tm::Var(Ix(i)));
    let weakened = |s: TmId, what: &str| {
    let x = ts.name("x");
    next: u32,
    parts: Vec<(TmId, u32)>,
    Some(match refused.downcast_ref::<String>() {
    ts: &'a Terms,
    weakened(s, "pathp");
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
    }
    })
    });
    });
    });
    });
    };
    };
    };
#[test]
#[test]
#[test]
#[test]
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! compared with a list written by hand from the documentation of `enum Tm` and of `children_under`,
//! or with the function that it repeats. The terms are not well typed: nothing here checks them.
//! Several functions of the term arena (`Terms`) state one fact about a term in different ways. Each is
/// `add` refuses the others. For each: the least lengths that it takes, and the wrong ones beside them.
/// `n` `Bind` layers around `core`: the innermost binds `x0`.
/// `n` `Ext` layers around `core`: the innermost binds `x0`.
/// `pathp` and `papp` spell a path type and a path application as the unary extension forms, the
/// A form over a run: its name, the form, some lengths that it takes, some that it does not.
/// A form, and its parts as [`Leaves`] wrote them down.
/// bound over it: `children_under`; `shape`, which marks the bound ones; and `map_shape`, which hands
/// Builds a form over leaves that differ from one another, so that a walk which drops, doubles or
/// Eight of the nine forms over a run take runs of some lengths only (a constructor takes any), and
/// Every cubical form that has parts; those whose run can grow at several sizes, 0 among them where
/// Makes a form's parts and puts the form over them.
/// not.
/// swaps a part shows, and writes down by hand what a walk of the form is to list.
/// the form allows it.
/// The names of [`ext_chain`] and [`bind_chain`], outermost first.
/// The readers of an extension type's and a boundary's parts, on what is well formed and on what is
/// The refusals are panics: a failure's output shows them all, and the failure last.
/// The three walks of a cubical form list its parts, in order, each with the number of variables
/// them to its function and, given the identity, builds the form again.
/// type's end points weakened under the binder.
/// What `add` says of `form` over a run of `n` leaves: `None` if it takes it.
fn add_refuses_a_run_of_a_length_that_the_form_does_not_take() {
fn bind_chain(ts: &Terms, n: usize, core: TmId) -> TmId {
fn cubical_forms(ts: &Terms) -> Vec<Form> {
fn ext_chain(ts: &Terms, n: usize, core: TmId) -> TmId {
fn names_of(ts: &Terms, n: usize) -> Vec<antt_terms::syntax::Name> {
fn refusal(ts: &Terms, form: fn(Args) -> Tm, n: usize) -> Option<String> {
fn the_path_spellings_are_the_unary_extension_forms() {
fn the_readers_of_parts_answer_on_what_is_well_formed_and_on_what_is_not() {
fn the_three_walks_of_a_cubical_form_list_its_parts() {
impl<'a> Leaves<'a> {
struct Leaves<'a> {
type Build<'b> = &'b dyn Fn(&mut Leaves) -> Tm;
type Form = (String, TmId, Vec<(TmId, u32)>);
type OverARun = (
use antt_terms::syntax::{Args, Ix, Terms, Tm, TmId};
use std::panic::{AssertUnwindSafe, catch_unwind};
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
