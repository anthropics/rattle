// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Data declarations through `Globals::add_data`.

use crate::build::*;
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::error::ErrorKind;
use antt_terms::level::{Level, LevelParam};
use antt_terms::syntax::{ConRef, SortRef, Tm, TmId};

pub fn kind<T>(r: Result<T, antt_terms::Error>) -> ErrorKind {
    match r {
        Ok(_) => panic!("accepted, but a rejection was expected"),
        Err(e) => e.kind,
    }
}

impl B {
    fn data_ty(&self, s: SortRef, levels: &[Level]) -> TmId {
        let ls: Vec<_> = levels.iter().map(|l| self.t().level(l.clone())).collect();
        let ls = self.t().level_args(&ls);
        self.t().add(Tm::DataTy(s, ls))
    }
    pub fn data_ty_(&self, s: SortRef) -> TmId {
        self.data_ty(s, &[])
    }
    pub fn elim(&self, s: SortRef, levels: &[Level]) -> TmId {
        let ls: Vec<_> = levels.iter().map(|l| self.t().level(l.clone())).collect();
        let ls = self.t().level_args(&ls);
        self.t().add(Tm::Elim(s, ls))
    }
    pub fn con(&self, c: ConRef, args: &[TmId]) -> TmId {
        let a = self.t().args(args);
        self.t().add(Tm::Con(c, a))
    }
}

/// ℕ's signature: `ℕ : Type 0, zero : ℕ, suc : (n : ℕ) → ℕ`.
pub fn nat_sig() -> DataSig {
    DataSig {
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
    }
}

/// ℕ : N : Type 0, zero : N, suc : (n : N) → N
pub fn nat(b: &mut B) -> (SortRef, ConRef, ConRef) {
    let d = b.g.add_data(&nat_sig()).unwrap();
    (
        SortRef { data: d, sort: 0 },
        ConRef { data: d, con: 0 },
        ConRef { data: d, con: 1 },
    )
}

#[test]
fn constructors_are_checked_against_their_sort() {
    let mut b = B::new();
    let (n, zero, suc) = nat(&mut b);
    let nat_ty = b.data_ty(n, &[]);
    // suc applied to a type, wrong arity, a constructor at the wrong type, a bare constructor
    assert_eq!(
        kind(b.g.add_definition("e1", &[], nat_ty, b.con(suc, &[b.ty(0)]))),
        ErrorKind::TypeMismatch
    );
    assert_eq!(
        kind(b.g.add_definition("e2", &[], nat_ty, b.con(suc, &[]))),
        ErrorKind::ConstructorArity
    );
    assert_eq!(
        kind(b.g.add_definition("e3", &[], b.ty(0), b.con(zero, &[]))),
        ErrorKind::ExpectedDataType
    );
    assert_eq!(
        kind(b.g.add_definition("e4", &[], b.ty(1), b.app(b.con(zero, &[]), b.ty(0)))),
        ErrorKind::CannotInfer
    );
    // ℕ : Type 0, not Type 1 (non-cumulative), and elim takes exactly one level argument
    assert_eq!(
        kind(b.g.add_definition("e5", &[], b.ty(1), nat_ty)),
        ErrorKind::TypeMismatch
    );
    b.g.add_definition("N", &[], b.ty(0), nat_ty).unwrap();
    assert_eq!(
        kind(b.g.add_definition("e6", &[], b.ty(0), b.elim(n, &[]))),
        ErrorKind::LevelArity
    );
    // names are taken
    assert_eq!(
        kind(b.g.add_definition("suc", &[], b.ty(0), nat_ty)),
        ErrorKind::DuplicateDefinition
    );
}

/// S, P ⊢ W : sup : (s : S) →Ext (f : (p : P s) →ext W) → W — an infinitary field, whose
/// hypothesis is a function.
#[test]
fn w_types_and_infinitary_hypotheses() {
    let mut b = B::new();
    let sig = DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![
            ("S".into(), b.ty(0)),
            ("P".into(), b.pi("_", b.v(0), b.ty(0))),
        ],
        sorts: vec![SortSig {
            name: "W".into(),
            indices: vec![],
        }],
        cons: vec![ConSig {
            name: "sup".into(),
            fields: vec![
                FieldSig::Ext {
                    name: "s".into(),
                    ty: b.v(1),
                }, // s : S   (ctx S P)
                FieldSig::Rec {
                    name: "f".into(),
                    doms: vec![("p".into(), b.app(b.v(1), b.v(0)))],
                    sort: 0,
                    indices: vec![],
                }, // p : P s (ctx S P s)
            ],
            sort: 0,
            target_indices: vec![],
            dims: vec![],
            boundary: vec![],
        }],
    };
    let d = b.g.add_data(&sig).unwrap();
    let w = SortRef { data: d, sort: 0 };
    // the derived eliminator type mentions the hypothesis as a function: print it
    let decl = b.g.data(d).unwrap();
    let p = antt_text::print::Printer::of(&b.g, antt_terms::StackBudget::UNLIMITED)
        .with_level_names(vec!["κ".into()]);
    let ety = p.term(&[], decl.sorts[0].elim_ty);
    assert_eq!(
        ety,
        "(S : Type 0) → (P : S → Type 0) → (P' : W S P → Type κ) → \
         ((s : S) → (f : P s → W S P) → ((p : P s) → P' (f p)) → P' (sup s f)) → \
         (x : W S P) → P' x"
    );
    let _ = w;
}

/// A constructor with a dimension and an EMPTY boundary is a point constructor taking a
/// dimension (Cavallo–Harper Def. 3.1 allows x̄ non-empty with no faces): admitted.
#[test]
fn a_dimension_with_an_empty_boundary_is_admitted() {
    let mut b = B::new();
    let circle = DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        sorts: vec![SortSig {
            name: "S¹".into(),
            indices: vec![],
        }],
        cons: vec![
            ConSig {
                name: "base".into(),
                fields: vec![],
                sort: 0,
                target_indices: vec![],
                dims: vec![],
                boundary: vec![],
            },
            ConSig {
                name: "loop".into(),
                fields: vec![],
                sort: 0,
                target_indices: vec![],
                dims: vec!["i".into()],
                boundary: vec![],
            },
        ],
    };
    b.g.add_data(&circle).expect("admitted");
    assert_eq!(b.g.cons_named("base").len(), 1);
}

/// Soundness: all sorts of a signature live in one universe (R6 — the signature
/// has ONE level), so SET split over two sorts cannot be declared with the second sort larger;
/// at the shared universe its large external field does not fit (the paradox of trees).
#[test]
fn sorts_of_one_signature_share_a_universe() {
    let mut b = B::new();
    let sig = DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        sorts: vec![
            SortSig {
                name: "S".into(),
                indices: vec![],
            },
            SortSig {
                name: "Big".into(),
                indices: vec![],
            },
        ],
        cons: vec![
            // mkBig : (X : Type 0) →Ext (f : X →ext S) → Big ;  mkS : (b : Big) → S
            ConSig {
                name: "mkBig".into(),
                fields: vec![
                    FieldSig::Ext {
                        name: "X".into(),
                        ty: b.ty(0),
                    },
                    FieldSig::Rec {
                        name: "f".into(),
                        doms: vec![("x".into(), b.v(0))],
                        sort: 0,
                        indices: vec![],
                    },
                ],
                sort: 1,
                target_indices: vec![],
                dims: vec![],
                boundary: vec![],
            },
            ConSig {
                name: "mkS".into(),
                fields: vec![FieldSig::Rec {
                    name: "b".into(),
                    doms: vec![],
                    sort: 1,
                    indices: vec![],
                }],
                sort: 0,
                target_indices: vec![],
                dims: vec![],
                boundary: vec![],
            },
        ],
    };
    assert_eq!(kind(b.g.add_data(&sig)), ErrorKind::InvalidSignature);
    assert_eq!((b.held()[1], b.spent()[1]), (0, 1));
}

/// The empty type: no constructors, an eliminator with no methods (ex falso).
#[test]
fn the_empty_type() {
    let mut b = B::new();
    let sig = DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        sorts: vec![SortSig {
            name: "⊥".into(),
            indices: vec![],
        }],
        cons: vec![],
    };
    let d = b.g.add_data(&sig).unwrap();
    let bot = SortRef { data: d, sort: 0 };
    // exfalso {ℓ} : (A : Type ℓ) → ⊥ → A  =  λ A x. elim ⊥ {ℓ} (λ _. A) x
    let a = Level::param(LevelParam(0), 0);
    let ty = b.pi(
        "A",
        b.ty_l(a.clone()),
        b.pi("_", b.data_ty(bot, &[]), b.v(1)),
    );
    let body = b.lams(
        &["A", "x"],
        b.apps(b.elim(bot, &[a]), &[b.lam("_", b.v(2)), b.v(0)]),
    );
    b.g.add_definition("exfalso", &["ℓ"], ty, body)
        .unwrap_or_else(|e| panic!("{}", e.words()));
}

/// A data or record reference with an out-of-range index under an absurd hypothesis
/// is rejected by admission's scope check, not admitted and then met by the dependency hash
/// (which indexes the declaration's sorts and constructors by these numbers).
#[test]
fn out_of_range_data_references_under_an_absurd_hypothesis() {
    let mut b = B::new();
    let (nat, _zero, _suc) = nat(&mut b);
    let (ty, dead_con, dead_sort, dead_arity, dead_record) = {
        let ts = b.g.terms();
        let (i0, i1) = (ts.add(Tm::I0), ts.add(Tm::I1));
        let absurd = ts.add(Tm::CofEq(i0, i1));
        let prf = ts.add(Tm::PrfType(absurd));
        let u = b.ty(0);
        let ty = ts.add(Tm::Pi(ts.name("_"), prf, u));
        let under = |t| ts.add(Tm::LamP(absurd, t));
        let no_args = ts.args(&[]);
        let bad_con = ts.add(Tm::Con(
            ConRef {
                data: nat.data,
                con: 99,
            },
            no_args,
        ));
        let no_levels = ts.level_args(&[]);
        let bad_sort = ts.add(Tm::DataTy(
            SortRef {
                data: nat.data,
                sort: 7,
            },
            no_levels,
        ));
        let one_level = ts.level_args(&[ts.level(Level::constant(0))]);
        let bad_arity = ts.add(Tm::DataTy(nat, one_level));
        let bad_record = ts.add(Tm::RecordTy(antt_terms::syntax::RecordId(99), no_levels));
        (
            ty,
            under(bad_con),
            under(bad_sort),
            under(bad_arity),
            under(bad_record),
        )
    };
    assert_eq!(
        kind(b.g.add_definition("deadCon", &[], ty, dead_con)),
        ErrorKind::UnknownData
    );
    assert_eq!(
        kind(b.g.add_definition("deadSort", &[], ty, dead_sort)),
        ErrorKind::UnknownData
    );
    assert_eq!(
        kind(b.g.add_definition("deadArity", &[], ty, dead_arity)),
        ErrorKind::LevelArity
    );
    assert_eq!(
        kind(b.g.add_definition("deadRecord", &[], ty, dead_record)),
        ErrorKind::UnknownData
    );
}

/// The same scope check guards the other front doors: a signature's parameter or field type with
/// an out-of-range reference in a dead branch is refused, not installed and then met by the
/// declaration hash or the re-scoping of field types.
#[test]
fn dead_branches_in_a_signature_are_scope_checked() {
    let mut b = B::new();
    let (nat, _zero, _suc) = nat(&mut b);
    let bad_field_ty = {
        let ts = b.g.terms();
        // the U [⊤ ↦ ℕ | 0=1 ↦ Con#99]  — the second component is dead and ill-scoped
        let (i0, i1) = (ts.add(Tm::I0), ts.add(Tm::I1));
        let absurd = ts.add(Tm::CofEq(i0, i1));
        let top = ts.add(Tm::CofTop);
        let nat_ty = ts.add(Tm::DataTy(nat, ts.level_args(&[])));
        let bad = ts.add(Tm::Con(
            ConRef {
                data: nat.data,
                con: 99,
            },
            ts.args(&[]),
        ));
        let sys = ts.add(Tm::Sys(ts.args(&[top, nat_ty, absurd, bad])));
        let u = ts.add(Tm::Type(ts.level(Level::constant(0))));
        ts.add(Tm::The(u, sys))
    };
    let sig = DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        sorts: vec![SortSig {
            name: "Box".into(),
            indices: vec![],
        }],
        cons: vec![ConSig {
            name: "box".into(),
            fields: vec![FieldSig::Ext {
                name: "x".into(),
                ty: bad_field_ty,
            }],
            sort: 0,
            target_indices: vec![],
            dims: vec![],
            boundary: vec![],
        }],
    };
    assert_eq!(kind(b.g.add_data(&sig)), ErrorKind::UnknownData);
}

// ------------------------------------------------------------------------------------------
// Constructor names shared between sorts (`docs/kernel/signatures.md`, "Names")
// ------------------------------------------------------------------------------------------

/// `Bin` with constructors `zero`, `twice`: its `zero` shares ℕ's constructor's name.
pub fn bin_sig() -> DataSig {
    DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        sorts: vec![SortSig {
            name: "Bin".into(),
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
                name: "twice".into(),
                fields: vec![FieldSig::Rec {
                    name: "b".into(),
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
    }
}

/// Two sorts may each have a constructor `zero`; the kernel addresses each by (declaration,
/// index), checks it against ITS sort whatever it is called, prints it by its sort exactly when
/// the other is in view, and hashes it by (sort name, constructor name). Definition, sort and
/// record names stay unique among all names, constructors' included; one declaration's constructors
/// have distinct names.
#[test]
fn constructor_names_are_shared_between_sorts_only() {
    let mut b = B::new();
    let (n, zero, suc) = nat(&mut b);
    let nat_ty = b.data_ty(n, &[]);
    // with ℕ alone in view, `zero` prints bare
    let one = b.con(suc, &[b.con(zero, &[])]);
    assert_eq!(
        antt_text::print::Printer::of(&b.g, antt_terms::StackBudget::UNLIMITED).term(&[], one),
        "suc zero"
    );
    let h_nat_zero_before = antt_text::digest::hash_term(b.t(), &b.g, b.con(zero, &[]));
    // Bin's `zero` is admitted beside ℕ's
    let bin =
        b.g.add_data(&bin_sig())
            .expect("Bin admitted: its zero is another sort's");
    let (bin_s, bzero, twice) = (
        SortRef { data: bin, sort: 0 },
        ConRef { data: bin, con: 0 },
        ConRef { data: bin, con: 1 },
    );
    assert_eq!(b.g.cons_named("zero"), &[zero, bzero]);
    assert_eq!(b.g.con_of_sort(n, "zero"), Some(zero));
    assert_eq!(b.g.con_of_sort(bin_s, "zero"), Some(bzero));
    assert_eq!(b.g.con_of_sort(bin_s, "suc"), None);
    assert!(b.g.name_taken("zero") && !b.g.name_taken_for_con("zero"));
    assert!(b.g.name_taken_for_con("ℕ") && b.g.name_taken_for_con("Prim.Fiber"));
    // the display's question: a module's name as its items carry it (`Prim` of `Prim.Fiber`) — not
    // a name merely sharing a prefix, not a full dotted name
    assert!(b.g.name_heads_an_item("Prim"));
    assert!(!b.g.name_heads_an_item("Pri") && !b.g.name_heads_an_item("Prim.Fiber"));
    assert!(!b.g.name_heads_an_item("zero") && !b.g.name_taken("Prim"));
    // each is checked against its own sort: the name buys nothing
    let bin_ty = b.data_ty(bin_s, &[]);
    b.g.add_definition("b1", &[], bin_ty, b.con(twice, &[b.con(bzero, &[])]))
