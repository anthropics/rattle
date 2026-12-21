













                            .contains("nested deeper than the checker can follow"),
                            .to_string()
                        "{shape}: {refusal}"
                        refusal
                    "g",
                    "{shape}: the derivation visits the face ({terms_small} terms for {small} levels)"
                    "{shape}: {small} deep built {terms_small} terms but {large} deep built {terms_large} — more than 5×, so not linear"
                    (ts.add(Tm::CofEq(i, i0)), face),
                    (ts.add(Tm::CofEq(i, i1)), leaf),
                    (ts.add(Tm::CofEq(k, i0)), lp_face),
                    (ts.add(Tm::CofEq(k, i1)), lp_face),
                    (ts.add(Tm::CofEq(l2, i0)), nest),
                    (ts.add(Tm::CofEq(l2, i1)), nest),
                    );
                    assert!(
                    assert_eq!(refusal.kind, ErrorKind::ResourceLimit, "{shape}");
                    doms: vec![],
                    Err(crate::data::NotDerived::Limit(refusal)) => refusal,
                    indices: vec![],
                    name: "n".into(),
                    other => panic!("{shape}: the grammar check answered {other:?}"),
                    sort: 0,
                    terms_large < 5 * terms_small,
                    terms_small > small,
                    vec![("y".into(), nat_ty); if shape == "lams" { n } else { 1 }],
                "40 deep built {small} terms but 80 deep built {large}: more than 2.5×"
                "the derivation visits the nest: {small} terms"
                );
                );
                )],
                .fold(head, |f, a| ts.add(Tm::App(f, a)))
                .into_iter()
                // (as many domains as the face has λs: the grammar of faces counts them)
                2 * large < 5 * small,
                ],
                ],
                ],
                assert!(
                assert!(
                assert!(matches!(ts.get(u), Tm::Var(Ix(0))));
                boundary: vec![
                boundary: vec![
                boundary: vec![
                boundary: vec![],
                boundary: vec![],
                boundary: vec![],
                boundary: vec![],
                boundary: vec![],
                cur = f;
                dims: vec!["i".into()],
                dims: vec!["k".into(), "l".into()],
                dims: vec!["k".into()],
                dims: vec![],
                dims: vec![],
                dims: vec![],
                dims: vec![],
                dims: vec![],
                fields: vec![],
                fields: vec![],
                fields: vec![],
                fields: vec![FieldSig::Rec {
                fields: vec![rec(
                fields: vec![rec("x")],
                fields: vec![rec("x")],
                fields: vec![rec("x", vec![])],
                for refusal in [read, derived.expect_err("not derived")] {
                indices: vec![],
                let (id, sig) = deep_face(&b, nat_ty, shape, 300_000);
                let (small, large) = (5_000, 20_000);
                let derived = crate::data::derive(b.t(), id, &sig, &limits).map(|_| ());
                let read = match crate::data::check_shape(b.t(), id, &sig, &limits) {
                let terms_large = derive_w(&b, nat_ty, shape, large);
                let terms_small = derive_w(&b, nat_ty, shape, small);
                n += 1;
                name: "suc".into(),
                name: "zero".into(),
                name: format!("b{shape}{n}"),
                name: format!("f{shape}{n}"),
                name: format!("lp{n}"),
                name: format!("p{shape}{n}"),
                name: format!("tw{n}"),
                name: format!("w{shape}{n}"),
                name: format!("X{k}"),
                small > 20 * 40,
                sort: 0,
                sort: 0,
                sort: 0,
                sort: 0,
                sort: 0,
                sort: 0,
                sort: 0,
                sort: 0,
                t = ts.add(Tm::App(t, z));
                target_indices: vec![],
                target_indices: vec![],
                target_indices: vec![],
                target_indices: vec![],
                target_indices: vec![],
                target_indices: vec![],
                target_indices: vec![],
                target_indices: vec![],
                }
                };
                }],
            "fields" => sig(vec![], vec![con(fields(t))]),
            "{who}: {entries} entries"
            );
            );
            .collect(),
            .collect();
            .collect::<Vec<_>>()
            .expect_err("more than the limit allows");
            .map(|(name, ty)| FieldSig::Ext { name, ty })
            .map(|_| ())
            .map(|k| (ts.name(&format!("f{k}")), type0))
            .map(|k| SortSig {
            // (no constructor: one would have to give all the indices)
            // the head, source level 0 → target level 1 of 3 → index 1; the argument, level 1 → 2 → 0
            [inner, beside, var(1)]
            _ => sig(named(t), vec![]),
            assert!(
            assert!(
            assert!(matches!(ts.get(cur), Tm::Var(Ix(1))));
            assert_eq!(n, 1_000_000);
            b.con(cref(2), &[body])
            ConSig {
            ConSig {
            ConSig {
            ConSig {
            ConSig {
            ConSig {
            ConSig {
            ConSig {
            crate::store::Limits::on(crate::StackBudget::UNLIMITED).with_max_steps(u64::MAX);
            crate::store::Limits::on(crate::StackBudget::UNLIMITED).with_max_steps(u64::MAX);
            doms: vec![],
            entries <= MAX as usize + WIDE + slack,
            for _ in 0..1_000_000 {
            for shape in ["nest", "lams"] {
            for shape in ["nest", "lams"] {
            indices: vec![],
            indices: vec![],
            indices: vec![],
            indices: vec![],
            indices: vec![],
            let (n, _, _) = nat(&mut b);
            let (n, _, _) = nat(&mut b);
            let (small, large) = (terms(&b, 40), terms(&b, 80));
            let b = B::new();
            let b = B::new();
            let beside = b.con(cref(1), &[var(2)]);
            let body = (0..n).fold(leaf, |t, _| ts.add(Tm::Lam(y, t)));
            let limits = crate::store::Limits::on(stack);
            let mut b = B::new();
            let mut b = B::new();
            let mut cur = r;
            let mut n = 0;
            let mut t = ts.add(Tm::Var(Ix(1)));
            let nat_ty = b.data_ty(n, &[]);
            let nat_ty = b.data_ty(n, &[]);
            let r = crate::data::rescope(ts, t, 2, &[1, 2], 3);
            let stack = crate::StackBudget::at_thread_entry(STACK);
            let ts = b.t();
            let y = ts.name("y");
            let z = ts.add(Tm::Var(Ix(0)));
            name: "X".into(),
            name: "ℕ".into(),
            name: format!("R{n}"),
            name: format!("W{shape}{n}"),
            name: name.into(),
            plain(&format!("b{n}"), vec![]),
            plain(&format!("nd{n}"), vec![rec("x")]),
            sort: 0,
            while let Tm::App(f, u) = ts.get(cur) {
            }
            }
            }
            }
            })
            },
            },
            },
            },
            },
            },
            },
            },
        "lams" => {
        "nest" => (0..n).fold(leaf, |t, _| b.con(cref(1), &[t])),
        "{refusal}"
        ("fields", &long, "built more than"),
        ("fields", &wide_record, "wrote more than"),
        ("fields", &wide_system, "wrote more than"),
        ("indices", &long, "built more than"),
        (0..1_000).fold(type0, |c, _| ts.add(Tm::Pi(ts.name("_"), type0, c)))
        (named(t).into_iter())
        );
        .expect("a thread")
        .expect("a thread")
        .expect("a thread")
        .expect("derived without overflowing");
        .expect("derived without overflowing");
        .expect("no stack overflow");
        .expect("refused without overflowing");
        .expect_err("more than the limit allows");
        .expect_err("more than the limit allows");
        .join()
        .join()
        .join()
        .join()
        .map(|_| ())
        .map(|_| ())
        .spawn(|| {
        .spawn(|| {
        .spawn(|| {
        .spawn(|| {
        .stack_size(crate::STACK_BYTES)
        .stack_size(crate::STACK_BYTES)
        .stack_size(STACK)
        .stack_size(STACK)
        .unwrap()
        // the later constructor's faces: scoped t, k, l
        // w2, in `lp`'s place: scoped u, v, k
        ],
        ],
        ],
        _ => unreachable!(),
        assert!(
        assert!(refusal.to_string().contains(says), "{who}: {refusal}");
        assert!(terms <= MAX as usize + slack, "{who}: {terms} terms");
        assert_eq!(refusal.kind, ErrorKind::ResourceLimit, "{who}");
        boundary: vec![],
        boundary: vec![],
        boundary: vec![],
        cons,
        cons: vec![
        cons: vec![
        cons: vec![
        cons: vec![],
        cons: vec![nullary("first"), nullary("second")],
        crate::data::check_shape(ts, id, &sig, &limits).expect("the shape derivation needs");
        crate::data::check_shape(ts, id, &sig, &limits).expect("the shape derivation needs");
        crate::data::derive(ts, id, &sig, &limits).expect("derived");
        dims: vec![],
        dims: vec![],
        dims: vec![],
        doms,
        doms: vec![],
        fields,
        fields,
        fields: vec![],
        indices,
        indices: vec![],
        indices: vec![],
        let (i0, i1) = (ts.add(Tm::I0), ts.add(Tm::I1));
        let (id, sig) = deep_face(b, nat_ty, shape, n);
        let (terms, entries) = (ts.len() - terms, ts.run_entries() - entries);
        let (terms, entries) = (ts.len(), ts.run_entries());
        let _ = crate::data::derive(ts, id, &sig, &limits);
        let app = ts.add(Tm::App(lp_head, t));
        let b = B::new();
        let before = ts.len();
        let before = ts.len();
        let cref = |con| ConRef { data: id, con };
        let ends = [i0, i1].map(|e| (ts.add(Tm::CofEq(var(0), e)), nest));
        let ends = [i0, i1].map(|e| (ts.add(Tm::CofEq(var(0), e)), var(1)));
        let fs: Vec<_> = (0..WIDE)
        let head = ts.add(Tm::PathCon(cref(2), ts.level_args(&[])));
        let id = b.g.next_data_id();
        let limits =
        let limits =
        let mut sig = self_applied_face_tower(b, 0);
        let nest = (0..n).fold(var(2), |inner, _| {
        let rec = |name: &str| FieldSig::Rec {
        let refusal = crate::data::derive(ts, b.g.next_data_id(), &sig, &limits)
        let sig = match who {
        let slack = 10 * MANY;
        let t = shared(ts);
        let ts = b.t();
        let ts = b.t();
        let ts = b.t();
        let type0 = ts.add(Tm::Type(ts.level(Level::constant(0))));
        let type0 = ts.add(Tm::Type(ts.level(Level::constant(0))));
        let type0 = ts.add(Tm::Type(ts.level(Level::constant(0))));
        let var = |i: u32| ts.add(Tm::Var(Ix(i)));
        level: Level::constant(0),
        level: Level::constant(0),
        level: Level::constant(0),
        level: Level::constant(0),
        level: Level::constant(1),
        level: Level::constant(1),
        level_names: vec![],
        level_names: vec![],
        level_names: vec![],
        level_names: vec![],
        level_names: vec![],
        level_names: vec![],
        name: "c".into(),
        name: "X".into(),
        name: name.into(),
        name: name.into(),
        name: name.into(),
        name: name.into(),
        params: (0..6_000).map(|k| (format!("P{k}"), type0)).collect(),
        params: vec![],
        params: vec![],
        params: vec![],
        params: vec![],
        params: vec![],
        refusal.to_string().contains("at constructor `first`"),
        self.t().add(Tm::DataTy(s, self.t().level_args(&[])))
        sig.cons[2].boundary = ends.to_vec();
        sig.cons[2].fields = vec![rec("u"), rec("v")];
        sig.cons[3].boundary = ends.to_vec();
        sort: 0,
        sort: 0,
        sort: 0,
        sort: 0,
        sort: 0,
        sorts: (0..SORTS)
        sorts: vec![sort(indices)],
        sorts: vec![SortSig {
        sorts: vec![SortSig {
        sorts: vec![SortSig {
        sorts: vec![SortSig {
        target_indices: vec![],
        target_indices: vec![],
        target_indices: vec![],
        ts.add(Tm::App(app, k2))
        ts.add(Tm::RecTy(ts.fields(&fs)))
        ts.add(Tm::Sys(ts.args(&vec![type0; WIDE])))
        ts.add(Tm::Var(Ix(0))),
        ts.add(Tm::Var(Ix(1))),
        ts.add(Tm::Var(Ix(2))),
        ts.len() - before
        ts.len() - before
        }
        })
        })
        })
        })
        });
        };
        };
        }],
        }],
        }],
        }],
    (id, sig)
    (SortRef { data, sort: 0 }, con(0), con(1))
    );
    );
    // lp : (x : R) (k : 𝕀) → R [k = 0 ↦ nd x | k = 1 ↦ nd x] — scoped x, k
    // one node over WIDE entries of a run table (the derivation types nothing)
    // parenthesis or binder per level); here, as in the checker, they get a large stack
    // scoped Γ_P (none) ++ fields (none) ++ [i]
    // the number of terms the derivation adds to the arena
    // the readers recurse once per nesting level (the front ends' parsers bound that depth at a
    // tw : (x : R) (k l : 𝕀) → R [l = 0 ↦ lp (… (nd x) k …) k | l = 1 ↦ same] — scoped x, k, l
    // Type 0 → (… → Type 0): closed, so no variable is ever replaced in it
    ];
    assert!(
    assert!(refusal.to_string().contains("built more than"), "{refusal}");
    assert!(terms <= MAX as usize + 10 * SORTS, "{terms} terms");
    assert_eq!(refusal.kind, ErrorKind::ResourceLimit);
    b.on_trust(item);
    const MANY: usize = 2_000;
    const MAX: u64 = 50_000;
    const MAX: u64 = 50_000;
    const SORTS: usize = 1_000;
    const STACK: usize = 4 << 20;
    const STACK: usize = 8 << 20;
    const WIDE: usize = 10_000;
    DataSig {
    DataSig {
    fn data_ty(&self, s: SortRef, _: &[Level]) -> TmId {
    fn derive_w(b: &B, nat_ty: TmId, shape: &str, n: usize) -> usize {
    fn terms(b: &B, n: usize) -> usize {
    for (who, shared, says) in cases {
    let (i0, i1) = (ts.add(Tm::I0), ts.add(Tm::I1));
    let (i0, i1) = (ts.add(Tm::I0), ts.add(Tm::I1));
    let (x2, k2, l2) = (
    let b = B::new();
    let b = B::new();
    let cases: [(&str, Shared<'_>, &str); 4] = [
    let con = |con| ConRef { data, con };
    let con = |fields| ConSig {
    let cref = |con| ConRef { data: id, con };
    let cref = |con| ConRef { data: id, con };
    let data = b.g.next_data_id();
    let face = match shape {
    let fields = |t: TmId| {
    let i = ts.add(Tm::Var(Ix(0)));
    let id = b.g.next_data_id();
    let id = b.g.next_data_id();
    let item = PreparedItem::Data(b.g.prepare_data(nat_sig()));
    let k = ts.add(Tm::Var(Ix(0)));
    let la = ts.level_args(&[]);
    let leaf = b.con(cref(0), &[]);
    let limits = crate::store::Limits::on(crate::StackBudget::UNLIMITED).with_max_steps(10_000);
    let limits = crate::store::Limits::on(crate::StackBudget::UNLIMITED).with_max_steps(MAX);
    let limits = crate::store::Limits::on(crate::StackBudget::UNLIMITED).with_max_steps(MAX);
    let long = |ts: &Terms| {
    let lp_face = b.con(cref(1), &[ts.add(Tm::Var(Ix(1)))]);
    let lp_head = ts.add(Tm::PathCon(cref(2), la));
    let named = |t: TmId| (0..MANY).map(|k| (format!("x{k}"), t)).collect::<Vec<_>>();
    let nest = (0..n).fold(b.con(cref(1), &[x2]), |t, _| {
    let nullary = |name: &str| ConSig {
    let plain = |name: &str, fields: Vec<FieldSig>| ConSig {
    let rec = |name: &str, doms: Vec<(String, TmId)>| FieldSig::Rec {
    let rec = |name: &str| FieldSig::Rec {
    let refusal = crate::data::derive(ts, b.g.next_data_id(), &sig, &limits)
    let refusal = crate::data::derive(ts, b.g.next_data_id(), &sig, &limits)
    let sig = DataSig {
    let sig = DataSig {
    let sig = DataSig {
    let sig = |indices, cons| DataSig {
    let sort = |indices| SortSig {
    let terms = ts.len() - terms;
    let terms = ts.len();
    let ts = b.t();
    let ts = b.t();
    let ts = b.t();
    let ts = b.t();
    let type0 = ts.add(Tm::Type(ts.level(Level::constant(0))));
    let wide_record = |ts: &Terms| {
    let wide_system = |ts: &Terms| {
    std::thread::Builder::new()
    std::thread::Builder::new()
    std::thread::Builder::new()
    std::thread::Builder::new()
    type Shared<'a> = &'a dyn Fn(&Terms) -> TmId;
    use crate::syntax::Ix;
    use crate::syntax::Ix;
    use crate::syntax::Ix;
    use crate::syntax::Ix;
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
    };
    };
    };
    };
    };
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
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What is derived from a signature is made within the limits, and in linear space.
/// (20,000 nested constructors exhausted 20 GiB) and the second quadratic in terms and cubic in
/// `data W : Type 0 where b : W; w : W → W; f : (ℕ → … → W) → W;
/// `data ℕ : Type 0 = zero | suc (n : ℕ)`, on trust.
/// `lp` inside itself `n` deep (`lp (lp (… (nd x) k …) k) k`). The signature is 2 n + 14 terms. Its derived
/// `w2 : (u v : R) (k : 𝕀) → R [k = 0 ↦ v | k = 1 ↦ v]`, nested `n` deep through `u`, the field its faces do not
/// A constructor's type spells its sort out at all the parameters. Under enough of them the first
/// A Rust caller or a cache artifact can give many fields or indices ONE type. The
/// An application spine a million arguments long is re-scoped on a 4 MiB thread.
/// asserted). Two other nesting shapes stay super-linear as TREES under the present spelling of
/// at a time and with nothing copied. The count is tested at each sort.
/// constructor applied inside itself (each level holds the plain reading of those inside it:
/// constructor applied n times (`w (w (… b))`), or one λ with n binders around a boundary term —
/// constructor's alone passes the limit, and having no field it is noticed only when the derivation
/// constructor, enters a binder by counting instead of re-weakening every replacement, and the
/// costs terms and time linear in n: the dependent reading assembles each nested boundary
/// derivation and the checks are each as deep as the nest.
/// derivation copies it for each, so what it builds is their number times the type's size, though
/// Deriving a declaration whose path-constructor face nests deep — an earlier recursive
/// deterministic).
/// Each of the two readers that recurse once per level of a face stops at the end of its thread's
/// Each sort's eliminator type spells out a motive for every sort, so S sorts make S × S terms, one
/// grammar check keeps one stack of binders; before that the first was quadratic in terms
/// height).
/// level around it holds them as they are, copying nothing: the terms grow with n, forty a level (40 n + 226).
/// level's plain reading is weakened under the filler's binder: n²) and an earlier path
/// may add at most 5× the terms (it measures 4.0×; the counts are deterministic, so no timing is
/// mention, beside `nd t` for `v`, the field that they do. Each level's two readings are made once, and the
/// n²; a tower of constructors, each twice in the next one's faces, is exponential in its
/// or binders, "lams"):
/// p : (i : 𝕀) → W [ i = 0 ↦ FACE | i = 1 ↦ b ]`.
/// stack by itself: through the front doors the grammar check always meets a deep face first.
/// task. A caller with a large `n` runs on the large stack: the reading, the
/// term's substitution from its subterms' instead of re-substituting it per enclosing
/// terms are 18 n + 221, and are built when the declaration is PREPARED, outside any
/// The declaration `R n` with a path constructor `lp` and a second one, `tw`, whose face applies
/// the dependent reading and are not tested here: compositions nested in a face's cap (each
/// The next declaration of `b`'s session, with a face `n` levels deep (`shape`: constructors, "nest",
/// the signature is only their sum. It tests its counts before every node a copy adds, so it stops
/// time (10,000 binders: 142 s) — prepare-time work outside every task's budget. Four times n
/// turns to the second. The refusal names the one that built the terms.
/// Twice n may add at most 2.5× the terms (it measures 1.88×; the counts are
/// within what one node adds, plus what it makes one term at a time for one field.
/// ℕ's signature: `ℕ : Type 0, zero : ℕ, suc : (n : ℕ) → ℕ`.
fn a_million_argument_spine_is_rescoped_on_a_small_stack() {
fn a_nest_beside_a_mentioned_field_is_derived_in_linear_space() {
fn an_overrun_noticed_at_the_next_constructor_is_reported_against_the_one_before() {
fn deep_boundary_faces_are_derived_in_linear_space() {
fn deep_face(b: &B, nat_ty: TmId, shape: &str, n: usize) -> (crate::syntax::DataId, DataSig) {
fn each_reader_of_a_deep_face_stops_at_the_end_of_the_stack() {
fn nat(b: &mut B) -> (SortRef, ConRef, ConRef) {
fn the_derivation_stops_at_the_limit_among_many_sorts() {
fn the_derivation_stops_at_the_limit_whatever_the_signature_shares() {
impl B {
pub(super) fn nat_sig() -> DataSig {
pub(super) fn self_applied_face_tower(b: &B, n: usize) -> DataSig {
use crate::data::{ConSig, DataSig, FieldSig, SortSig};
use crate::error::ErrorKind;
use crate::syntax::SortRef;
use super::*;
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
