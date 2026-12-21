// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The kernel's public Rust API is a trust boundary: there is to be "no way to misuse the kernel
//! API". This file stands outside
//! the crate, so the compiler holds it to public items. Each test hands the API something wrong and
//! is named for it. A "twin" is the same input with the fault mended, to show what is refused.

use crate::common;
use crate::judged::judged;
use common::Words;

use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::{ItemRef, PreparedItem};
use antt_terms::level::{Level, LevelParam};
use antt_terms::native::{
    ExtensionRef, Field, NativeExtension, NativeRegistry, Peeled, ScalarLiterals,
};
use antt_terms::record::RecordSig;
use antt_terms::store::Limits;
use antt_terms::syntax::{
    Args, ConRef, DataId, DefId, Ix, Lit, MetaId, RecordId, SortRef, Terms, Tm, TmId,
};
use antt_terms::trust::TrustedAdmission;
use antt_terms::{Error, ErrorKind, Globals, StackBudget};
use common::*;
use std::panic::{AssertUnwindSafe, catch_unwind};

fn kind<T>(r: Result<T, Error>) -> ErrorKind {
    match r {
        Ok(_) => panic!("accepted, but a refusal was expected"),
        Err(e) => e.kind,
    }
}

/// `c {ls} xs`: the form of a constructor that takes dimensions.
fn path(ts: &Terms, data: DataId, con: u32, ls: &[Level], xs: &[TmId]) -> TmId {
    let c = ts.add(Tm::PathCon(ConRef { data, con }, levels(ts, ls)));
    apps(ts, c, xs)
}

/// `hcom 0 1 ty [] cap`.
fn hcom(ts: &Terms, ty: TmId, cap: TmId) -> TmId {
    let run = [ts.add(Tm::I0), ts.add(Tm::I1), ty, cap];
    ts.add(Tm::HCom(ts.args(&run)))
}

/// One more than the largest level that a term may hold (`interface.md`: `LevelTooLarge`).
fn too_large() -> Level {
    Level::constant(u32::try_from(Level::INPUT_MAX).expect("it fits") + 1)
}

/// `T {v u}`, a definition; `S {v u} = pt | ln [i]`; `R {v u}`, a record with no field.
struct OverTwoLevels {
    t: DefId,
    data: DataId,
    r: RecordId,
}

fn over_two_levels(g: &mut Globals) -> OverTwoLevels {
    declared_over(g, &["v", "u"])
}

/// The same three declarations over the level parameters `names`.
fn declared_over(g: &mut Globals, names: &[&str]) -> OverTwoLevels {
    let over = || names.iter().map(|n| (*n).into()).collect();
    let (ty, body) = (
        universe(g.terms(), Level::constant(1)),
        universe(g.terms(), zero()),
    );
    let t = g.add_definition("T", names, ty, body).expect("T");
    let ln = ConSig {
        dims: vec!["i".into()],
        ..constant("ln")
    };
    let s = DataSig {
        level_names: over(),
        ..plain("S", vec![constant("pt"), ln])
    };
    let r = RecordSig {
        level_names: over(),
        ..empty_record("R")
    };
    let data = g.add_data(&s).expect("S");
    let r = g.add_record(&r).expect("R");
    OverTwoLevels { t, data, r }
}

/// Each kind of constant that takes level arguments, with how many: an eliminator takes the
/// declaration's, then the motives' universe.
const CONSTANTS: [(&str, usize); 5] = [("T", 2), ("S", 2), ("elim S", 3), ("R", 2), ("ln", 2)];

impl OverTwoLevels {
    /// The constant of that name at those levels; `Type` is the universe at the first of them.
    fn at(&self, ts: &Terms, constant: &str, ls: &[Level]) -> TmId {
        let (sort, args) = (
            SortRef {
                data: self.data,
                sort: 0,
            },
            levels(ts, ls),
        );
        ts.add(match constant {
            "T" => Tm::Def(self.t, args),
            "S" => Tm::DataTy(sort, args),
            "elim S" => Tm::Elim(sort, args),
            "R" => Tm::RecordTy(self.r, args),
            "ln" => Tm::PathCon(
                ConRef {
                    data: self.data,
                    con: 1,
                },
                args,
            ),
            "Type" => Tm::Type(ts.level_arg_id(args, 0)),
            other => unreachable!("{other}"),
        })
    }
}

/// A level that is out of bounds, with what is said of it: one that is too large to write, and a
/// parameter where there is none.
fn out_of_bounds() -> [(Level, ErrorKind); 2] {
    [
        (too_large(), ErrorKind::LevelTooLarge),
        (alpha(), ErrorKind::LevelScope),
    ]
}

// ---- a term at the door for definitions ----

/// `bad : S¹ = loop`, with `loop` written as a point constructor applied to no field. A constructor
/// that takes dimensions is written `Tm::PathCon` (`syntax::Tm::Con`). No document names the kind.
#[test]
fn a_path_constructor_in_the_form_of_a_point_constructor() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let s1 = circle(&mut g);
    let ts = g.terms();
    let (ty, lp) = (sort(ts, s1, &[], &[]), point(ts, s1, 1, &[]));
    assert!(g.add_definition("bad", &[], ty, lp).is_err());
}

/// `bad : Two = in_s a`. "`in_s a : A [φ ↦ u]`" (`docs/kernel/cubical.md`): it introduces an element
/// of a cubical subtype, and `Two` is none. No document names the kind. The twin:
/// `ok : (i : 𝕀) → Two [i = 0 ↦ a] = λ i. in_s a`.
#[test]
fn an_element_of_a_subtype_at_a_type_that_is_none() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let two = two(&mut g);
    // (`Two`, `in_s a`), built anew for each definition
    let parts = |ts: &Terms| {
        let ins = ts.add(Tm::InS(point(ts, two, 0, &[])));
        (sort(ts, two, &[], &[]), ins)
    };
    let ts = g.terms();
    let ((ty, ins), i) = (parts(ts), ts.name("i"));
    let subtype = ts.add(Tm::SubTy(ty, at_end(ts, 0, Tm::I0), point(ts, two, 0, &[])));
    let line = ts.add(Tm::Pi(i, ts.add(Tm::IType), subtype));
    let at_each = ts.add(Tm::ILam(i, ins));
    g.add_definition("ok", &[], line, at_each).expect("ok");
    let (ty, ins) = parts(g.terms());
    assert!(g.add_definition("bad", &[], ty, ins).is_err());
}

// ---- data signatures ----

/// A declaration with no sort. "at least one sort" is the first condition on a signature's shape
/// (`data.rs`, `check_shape`).
#[test]
fn a_data_declaration_with_no_sort() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let verdict = g.add_data(&data(vec![], vec![]));
    assert_eq!(kind(verdict), ErrorKind::InvalidSignature);
}

/// A constructor of sort #1, in a declaration whose one sort is #0. "every constructor's target
/// sort and every recursive field's sort in range" (`data.rs`, `check_shape`).
#[test]
fn a_constructor_of_a_sort_the_declaration_does_not_have() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let c = ConSig {
        sort: 1,
        ..constant("c")
    };
    let verdict = g.add_data(&plain("X", vec![c]));
    assert_eq!(kind(verdict), ErrorKind::InvalidSignature);
}

/// On trust a signature of a wrong shape is refused in words that name what is wrong with it.
#[test]
fn on_trust_a_signature_of_a_wrong_shape_is_told_which() {
    let words = |sig: fn(&Terms) -> DataSig| {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let sig = sig(g.terms());
        let item = PreparedItem::Data(g.prepare_data(sig));
        let checking = g.begin_checking(&[&item]);
        let refused = (checking.worker(StackBudget::UNLIMITED))
            .admit_trusted(TrustedAdmission::granted_by_the_user(), item)
            .expect_err("refused");
        assert_eq!(refused.kind, ErrorKind::InvalidSignature);
        refused.words()
    };
    let no_sort = words(|_| data(vec![], vec![]));
    assert!(no_sort.contains("declares no sort"), "{no_sort}");
    let an_index_too_many = words(|ts| {
        let c = ConSig {
            target_indices: vec![universe(ts, zero())],
            ..constant("c")
        };
        plain("X", vec![c])
    });
    assert!(
        an_index_too_many.contains("wrong number of indices"),
        "{an_index_too_many}"
    );
}

/// A face on two ends is refused, and the words say whether it always holds or never does (`docs/kernel/hits.md`, "Constructors").
#[test]
fn a_face_on_two_ends_is_told_whether_it_always_or_never_holds() {
    for (end, said, why) in [
        (Tm::I0, "always holds", "its face everywhere"),
        (Tm::I1, "never holds", "never be reached"),
    ] {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let (ts, own) = (g.terms(), g.next_data_id());
        let face = ts.add(Tm::CofEq(ts.add(Tm::I0), ts.add(end)));
        let line = ConSig {
            dims: vec!["i".into()],
            boundary: vec![(face, point(ts, own, 0, &[]))],
            ..constant("line")
        };
        let refused = (g.add_data(&plain("X", vec![constant("pt"), line]))).expect_err(said);
        assert_eq!(refused.kind, ErrorKind::InvalidSignature);
        let words = refused.words();
        assert!(words.contains(said) && words.contains(why), "{words}");
    }
}

// A face is a term of `ConSig::boundary`, in a closed grammar (`docs/kernel/signatures.md`, BdryTm;
// its rules, and the words quoted below, are `bdry_term_ok`'s in `data.rs`). Each test breaks one
// rule and asks both doors: on trust nothing is typed, so there the grammar alone refuses the face.

/// What a checked door (`Globals::add_data` and its like) and the door on trust
/// (`Worker::admit_trusted`) say of one item.
#[derive(Debug, PartialEq)]
struct Doors {
    checked: Result<(), ErrorKind>,
    on_trust: Result<(), ErrorKind>,
}

const ADMITTED: Doors = Doors {
    checked: Ok(()),
    on_trust: Ok(()),
};

/// The checked door refuses with the kind `said`, the door on trust with `InvalidSignature`.
fn refused(said: ErrorKind) -> Doors {
    Doors {
        checked: Err(said),
        on_trust: Err(ErrorKind::InvalidSignature),
    }
}

/// What is handed to a door.
enum Candidate {
    /// `bad : ty = body`
    Definition {
        ty: TmId,
        body: TmId,
    },
    Data(DataSig),
    Record(RecordSig),
}

/// What the doors say of what `make` builds, each in a session of its own, which `new` opens.
fn at_both_doors_of(new: impl Fn() -> Globals, make: impl Fn(&mut Globals) -> Candidate) -> Doors {
    let mut g = new();
    let checked = match make(&mut g) {
        Candidate::Definition { ty, body } => g.add_definition("bad", &[], ty, body).map(|_| ()),
        Candidate::Data(sig) => g.add_data(&sig).map(|_| ()),
        Candidate::Record(sig) => g.add_record(&sig).map(|_| ()),
    };
    Doors {
        checked: checked.map_err(|e| e.kind),
        on_trust: on_trust_of(new, make),
    }
}

/// What the door on trust says of what `make` builds, in a session that `new` opens.
fn on_trust_of(
    new: impl Fn() -> Globals,
    make: impl Fn(&mut Globals) -> Candidate,
) -> Result<(), ErrorKind> {
    let mut g = new();
    let item = match make(&mut g) {
        Candidate::Definition { ty, body } => {
            PreparedItem::Def(g.prepare_definition("bad", &[], ty, body))
        }
        Candidate::Data(sig) => PreparedItem::Data(g.prepare_data(sig)),
        Candidate::Record(sig) => PreparedItem::Record(g.prepare_record(&sig)),
    };
    let checking = g.begin_checking(&[&item]);
    let on_trust = checking
        .worker(StackBudget::UNLIMITED)
        .admit_trusted(TrustedAdmission::granted_by_the_user(), item);
    let installed = g.finish_checking(checking);
    assert_eq!(installed, usize::from(on_trust.is_ok()));
    on_trust.map_err(|e| e.kind)
}

fn at_both_doors(make: impl Fn(&mut Globals) -> Candidate) -> Doors {
    at_both_doors_of(
        || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
        make,
    )
}

/// `bad : c {ℓ̄}`, for each kind of constant `c` and for `Type`, with each level in turn out of bounds.
/// The door on trust types nothing, so there the scope pass alone refuses (`interface.md`, "The
/// walk"), and an eliminator can stand as the "type". The twin, on trust: every level 0.
#[test]
fn a_level_argument_out_of_bounds_in_a_declared_type() {
    for (constant, arity) in CONSTANTS.into_iter().chain([("Type", 1)]) {
        let doors = |ls: &[Level]| {
            at_both_doors(|g| {
                let ty = over_two_levels(g).at(g.terms(), constant, ls);
                let body = universe(g.terms(), zero());
                Candidate::Definition { ty, body }
            })
        };
        let in_bounds = vec![zero(); arity];
        assert_eq!(doors(&in_bounds).on_trust, Ok(()), "{constant}");
        for (bad, said) in out_of_bounds() {
            for k in 0..arity {
                let mut ls = in_bounds.clone();
                ls[k] = bad.clone();
                assert_eq!(doors(&ls), refused_alike(said), "{constant}, argument {k}");
            }
        }
    }
}

/// The universe that a data type or a record declares for itself, out of bounds. It is a level, not
/// one of the signature's terms, and on trust the scope pass is the only thing that can refuse it
/// before it is installed: what later asks for the declaration's universe evaluates `Type ℓ` with
/// the level arguments it was given. The twin: `{u} … : Type u`.
#[test]
fn a_declared_universe_out_of_bounds() {
    let over_u = |mut data: DataSig, mut record: RecordSig| {
        (data.level_names, data.level) = (vec!["u".into()], alpha());
        (record.level_names, record.level) = (vec!["u".into()], alpha());
        (data, record)
    };
    let (data, record) = over_u(plain("D", vec![constant("c")]), empty_record("R"));
    assert_eq!(at_both_doors(|_| Candidate::Data(data.clone())), ADMITTED);
    assert_eq!(
        at_both_doors(|_| Candidate::Record(record.clone())),
        ADMITTED
    );
    for (bad, said) in out_of_bounds() {
        let data = at_both_doors(|_| {
            let mut sig = plain("D", vec![constant("c")]);
            sig.level = bad.clone();
            Candidate::Data(sig)
        });
        assert_eq!(data, refused_alike(said), "data D : Type {bad:?}");
        let record = at_both_doors(|_| {
            let mut sig = empty_record("R");
            sig.level = bad.clone();
            Candidate::Record(sig)
        });
        assert_eq!(record, refused_alike(said), "record R : Type {bad:?}");
    }
}

/// A refusal on trust leaves the name free and the session fit for use: `bad : T {ℓ, 0}` with `ℓ` too
/// large, and then its twin under the same name, in one session.
#[test]
fn a_name_that_was_refused_on_trust_is_free() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let declared = over_two_levels(&mut g);
    for (first, installs) in [(too_large(), 0), (zero(), 1)] {
        let ty = declared.at(g.terms(), "T", &[first, zero()]);
        let body = universe(g.terms(), zero());
        let item = PreparedItem::Def(g.prepare_definition("bad", &[], ty, body));
        let checking = g.begin_checking(&[&item]);
        let verdict = checking
            .worker(StackBudget::UNLIMITED)
            .admit_trusted(TrustedAdmission::granted_by_the_user(), item);
        assert_eq!(verdict.is_ok(), installs == 1);
        assert_eq!(g.finish_checking(checking), installs);
    }
}

/// The pieces a test writes the face `m` of [`with_face`] from.
struct Scope<'a> {
    ts: &'a Terms,
    /// `T`, the declaration being written.
    own: DataId,
    /// `O`, an earlier one over the same `{α} (A : Type α)`.
    other: DataId,
    /// The parameter `A`.
    a: TmId,
    /// The dimension `i`.
    i: TmId,
    /// The constructor `pt`.
    pt: TmId,
}

/// What the doors say, after `data O {α} (A : Type α) : Type α = o`, of `data T {α} (A : Type α) :
/// Type α = pt | seg [i] [i = 0 ↦ pt | i = 1 ↦ pt] | last [i] [i = 0 ↦ m]`, for the face `m` given.
fn with_face(m: impl Fn(&Scope<'_>) -> TmId) -> Doors {
    at_both_doors(|g| {
        let over_a = |g: &Globals, name: &str, cons| DataSig {
            level_names: vec!["α".into()],
            level: alpha(),
            params: vec![("A".into(), universe(g.terms(), alpha()))],
            ..plain(name, cons)
        };
        let o = over_a(g, "O", vec![constant("o")]);
        let other = g.add_data(&o).expect("O");
        let (ts, own) = (g.terms(), g.next_data_id());
        let pt = point(ts, own, 0, &[]);
        let (a, i) = (var(ts, 1), var(ts, 0));
        let seg = ConSig {
            dims: vec!["i".into()],
            boundary: vec![(at_end(ts, 0, Tm::I0), pt), (at_end(ts, 0, Tm::I1), pt)],
            ..constant("seg")
        };
        let scope = Scope {
            ts,
            own,
            other,
            a,
            i,
            pt,
        };
        let last = ConSig {
            dims: vec!["i".into()],
            boundary: vec![(at_end(ts, 0, Tm::I0), m(&scope))],
            ..constant("last")
        };
        Candidate::Data(over_a(g, "T", vec![constant("pt"), seg, last]))
    })
}

/// What the doors say, after `Two`, of `data Ix : (x : Two) → Type 0 = mk : Ix a | last (x : Two)
/// [i] : Ix a [i = 0 ↦ m]`, for the face `m`, written in context `x, i` from `Ix`, `a` and `mk`.
fn with_indexed_face(m: impl Fn(&Terms, [TmId; 3]) -> TmId) -> Doors {
    at_both_doors(|g| {
        let two = two(g);
        let (ts, own) = (g.terms(), g.next_data_id());
        let (a, two_ty) = (point(ts, two, 0, &[]), sort(ts, two, &[], &[]));
        let mk = ConSig {
            target_indices: vec![a],
            ..constant("mk")
        };
        let face = m(ts, [sort(ts, own, &[], &[]), a, point(ts, own, 0, &[])]);
        let last = ConSig {
            fields: vec![FieldSig::Ext {
                name: "x".into(),
                ty: two_ty,
            }],
            target_indices: vec![a],
            dims: vec!["i".into()],
            boundary: vec![(at_end(ts, 0, Tm::I0), face)],
            ..constant("last")
        };
        let ix = SortSig {
            name: "Ix".into(),
            indices: vec![("x".into(), two_ty)],
        };
        Candidate::Data(data(vec![ix], vec![mk, last]))
    })
}

/// [`with_indexed_face`] of `fcoe r 1 line mk`, for the end `r` and for `line` made of `Ix a`.
fn with_coercion(r: impl Fn(&Terms) -> TmId, line: impl Fn(&Terms, TmId) -> TmId) -> Doors {
    with_indexed_face(|ts, [ix, a, mk]| {
        let line = line(ts, ts.add(Tm::App(ix, a)));
        ts.add(Tm::FCoe(r(ts), ts.add(Tm::I1), line, mk))
    })
}

/// [`with_coercion`] along the line `z. Ix a`.
fn with_coercion_from(r: impl Fn(&Terms) -> TmId) -> Doors {
    with_coercion(r, |ts, ix_a| ts.add(Tm::Bind(ts.name("z"), ix_a)))
}

/// `hcom 0 1 (T {α} A) [i = 0 ↦ tube] pt`, in the scope of [`with_face`].
fn hcom_with_tube(s: &Scope<'_>, tube: TmId) -> TmId {
    let ts = s.ts;
    let ty = sort(ts, s.own, &[alpha()], &[s.a]);
    let on = at_end(ts, 0, Tm::I0);
    let run = [ts.add(Tm::I0), ts.add(Tm::I1), ty, s.pt, on, tube];
    ts.add(Tm::HCom(ts.args(&run)))
}

/// The twins of the faces below, each with its fault mended: `pt`, `seg {α} A i`,
/// `hcom 0 1 (T {α} A) [] pt`, the same with the tube `i = 0 ↦ z. pt`, and `fcoe 0 1 (z. Ix a) mk`.
#[test]
fn the_faces_below_are_admitted_when_well_formed() {
    assert_eq!(with_face(|s| s.pt), ADMITTED);
    let seg = with_face(|s| path(s.ts, s.own, 1, &[alpha()], &[s.a, s.i]));
    assert_eq!(seg, ADMITTED);
    let composed = with_face(|s| hcom(s.ts, sort(s.ts, s.own, &[alpha()], &[s.a]), s.pt));
    assert_eq!(composed, ADMITTED);
    let tubed = with_face(|s| hcom_with_tube(s, s.ts.add(Tm::Bind(s.ts.name("z"), s.pt))));
    assert_eq!(tubed, ADMITTED);
    assert_eq!(with_coercion_from(|ts| ts.add(Tm::I0)), ADMITTED);
}

/// `hcom 0 1 ty [] pt` for `ty` one of `O {α} A`, `T {α}` and `A`. A face is composed at "this
/// declaration's sort at its own level parameters and exactly its parameter variables"
/// (`data.rs`, `bdry_sort_instance_ok`).
#[test]
fn a_face_composed_at_a_type_that_is_not_the_sort_at_its_parameters() {
    let elsewhere = with_face(|s| hcom(s.ts, sort(s.ts, s.other, &[alpha()], &[s.a]), s.pt));
    assert_eq!(elsewhere, refused(ErrorKind::InvalidSignature));
    let short = with_face(|s| hcom(s.ts, sort(s.ts, s.own, &[alpha()], &[]), s.pt));
    assert_eq!(short, refused(ErrorKind::InvalidSignature));
    let no_sort = with_face(|s| hcom(s.ts, s.a, s.pt));
    assert_eq!(no_sort, refused(ErrorKind::InvalidSignature));
}

/// `hcom 0 1 (T {α} A) [i = 0 ↦ pt] pt`: the tube is `pt` and not `z. pt`, "a malformed tube".
#[test]
fn a_face_composed_with_a_tube_that_is_no_binder() {
    let said = with_face(|s| hcom_with_tube(s, s.pt));
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
}

/// `coe 0 1 (z. T {α} A) pt`. The grammar has no `coe`: "the parameters never vary in a boundary".
#[test]
fn a_face_coerced_with_coe() {
    let said = with_face(|s| {
        let ts = s.ts;
        let line = ts.add(Tm::Bind(
            ts.name("z"),
            sort(ts, s.own, &[alpha()], &[var(ts, 2)]),
        ));
        ts.add(Tm::Coe(ts.add(Tm::I0), ts.add(Tm::I1), line, s.pt))
    });
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
}

/// `hcom 0 1 (T {0} A) [] pt`: the sort at a level that is not the declaration's own `α`.
#[test]
fn a_face_composed_at_the_sort_at_other_levels() {
    let said = with_face(|s| hcom(s.ts, sort(s.ts, s.own, &[zero()], &[s.a]), s.pt));
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
}

/// `hcom 0 1 (T A) [] pt`: the sort without the declaration's level. (The text front end refuses this itself.)
#[test]
fn a_face_composed_at_the_sort_without_its_level() {
    let said = with_face(|s| hcom(s.ts, sort(s.ts, s.own, &[], &[s.a]), s.pt));
    assert_eq!(said, refused(ErrorKind::LevelArity));
}

/// `seg {0} A i`: an earlier constructor at a level that is not the declaration's own `α`.
#[test]
fn a_face_with_an_earlier_path_constructor_at_other_levels() {
    let said = with_face(|s| path(s.ts, s.own, 1, &[zero()], &[s.a, s.i]));
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
}

/// `seg {α} A #2`: the dimension argument is the first index past the face's context `A, i`.
#[test]
fn a_face_with_an_earlier_path_constructor_at_the_first_index_that_is_not_bound() {
    let said = with_face(|s| path(s.ts, s.own, 1, &[alpha()], &[s.a, var(s.ts, 2)]));
    assert!(said.checked.is_err());
    assert_eq!(said.on_trust, Err(ErrorKind::InvalidSignature));
}

/// `last {α} A i`: the constructor in its own face. A face applies "an earlier constructor WITH
/// dimensions" (`hits.md`, "This stage").
#[test]
fn a_face_with_the_constructor_itself() {
    let said = with_face(|s| path(s.ts, s.own, 2, &[alpha()], &[s.a, s.i]));
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
}

/// `seg` in the form of a point constructor. In a face, "as elsewhere", a constructor that takes
/// dimensions is the constant applied to the parameters, its fields and its dimensions.
#[test]
fn a_face_with_an_earlier_path_constructor_in_the_form_of_a_point_constructor() {
    let said = with_face(|s| point(s.ts, s.own, 1, &[]));
    assert_eq!(said, refused(ErrorKind::ConstructorArity));
}

/// Its mirror: `pt {α} A`, a point constructor in the form of one that takes dimensions. It has the
/// number of arguments that the form wants, the parameter alone. No text can write it: a term built
/// directly can.
#[test]
fn a_face_with_an_earlier_point_constructor_in_the_form_of_a_path_constructor() {
    let said = with_face(|s| path(s.ts, s.own, 0, &[alpha()], &[s.a]));
    assert_eq!(said, refused(ErrorKind::ConstructorArity));
}

/// `pt A`: a point constructor is applied to exactly its fields, and `pt` has none.
#[test]
fn a_face_with_an_earlier_constructor_given_a_field_too_many() {
    let said = with_face(|s| point(s.ts, s.own, 0, &[s.a]));
    assert_eq!(said, refused(ErrorKind::ConstructorArity));
}

/// `fcoe x 1 (z. Ix a) mk`, where `x` is a field of type `Two`. The ends of a coercion in a face
/// are "dimensions in scope or `0`/`1`".
#[test]
fn a_face_coerced_from_an_end_that_is_no_dimension() {
    let said = with_coercion_from(|ts| var(ts, 1));
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
}

/// `fcoe 0 1 (Ix a) mk`: the line is `Ix a` and not `z. Ix a`, "a malformed line".
#[test]
fn a_face_coerced_along_a_line_that_is_no_binder() {
    let said = with_coercion(|ts| ts.add(Tm::I0), |_, ix_a| ix_a);
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
}

// The grammar of faces counts arguments and index terms (`docs/kernel/theory-data.md`, 17.3, whose words
// are quoted below). On trust, and in a tube that cannot hold, nothing is typed, so nothing else does.

/// The pieces a test writes the face `m` of [`with_branching_face`] from.
struct Branching<'a> {
    ts: &'a Terms,
    /// `W`, the declaration being written.
    own: DataId,
    /// The field `f`.
    f: TmId,
    /// The dimension `i`.
    i: TmId,
    /// `a : Two`.
    a: TmId,
}

impl Branching<'_> {
    fn leaf(&self) -> TmId {
        point(self.ts, self.own, 0, &[])
    }

    fn node(&self, g: TmId) -> TmId {
        point(self.ts, self.own, 1, &[g])
    }

    /// `λ x. m`
    fn lam(&self, m: TmId) -> TmId {
        self.ts.add(Tm::Lam(self.ts.name("x"), m))
    }
}

/// What the doors say, after `Two`, of `data W : Type 0 = leaf | node (g : Two → W) | last (f : Two → W)
/// [i] [i = 0 ↦ m]`, for the face `m` given.
fn with_branching_face(m: impl Fn(&Branching<'_>) -> TmId) -> Doors {
    at_both_doors(|g| {
        let two = two(g);
        let (ts, own) = (g.terms(), g.next_data_id());
        let branches = |name: &str| FieldSig::Rec {
            name: name.into(),
            doms: vec![("x".into(), sort(ts, two, &[], &[]))],
            sort: 0,
            indices: vec![],
        };
        let node = ConSig {
            fields: vec![branches("g")],
            ..constant("node")
        };
        let pieces = Branching {
            ts,
            own,
            f: var(ts, 1),
            i: var(ts, 0),
            a: point(ts, two, 0, &[]),
        };
        let last = ConSig {
            fields: vec![branches("f")],
            dims: vec!["i".into()],
            boundary: vec![(at_end(ts, 0, Tm::I0), m(&pieces))],
            ..constant("last")
        };
        Candidate::Data(plain("W", vec![constant("leaf"), node, last]))
    })
}

/// The twins of the faces below: `f a`, `node f`, `node (λ x. f x)`, `node (λ x. leaf)` and
/// `hcom 0 1 (Ix a) [] mk`. (`fcoe 0 1 (z. Ix a) mk` is among the twins above.)
#[test]
fn the_faces_below_are_admitted_when_they_count() {
    assert_eq!(with_branching_face(|s| apps(s.ts, s.f, &[s.a])), ADMITTED);
    assert_eq!(with_branching_face(|s| s.node(s.f)), ADMITTED);
    let expanded = with_branching_face(|s| {
        let (f, x) = (var(s.ts, 2), var(s.ts, 0));
        s.node(s.lam(apps(s.ts, f, &[x])))
    });
    assert_eq!(expanded, ADMITTED);
    assert_eq!(with_branching_face(|s| s.node(s.lam(s.leaf()))), ADMITTED);
    let composed = with_indexed_face(|ts, [ix, a, mk]| hcom(ts, apps(ts, ix, &[a]), mk));
    assert_eq!(composed, ADMITTED);
}

/// `f` and `f a a` as the face, and `node (f a)`. "B1 at n is a field with `n + |ā|` infinitary domains",
/// and `f` has one.
#[test]
fn a_face_with_a_field_at_another_number_of_arguments_than_are_wanted() {
    let faces: [fn(&Branching<'_>) -> TmId; 3] = [
        |s| s.f,
        |s| apps(s.ts, s.f, &[s.a, s.a]),
        |s| s.node(apps(s.ts, s.f, &[s.a])),
    ];
    for (k, face) in faces.into_iter().enumerate() {
        let said = with_branching_face(face);
        assert_eq!(said, refused(ErrorKind::InvalidSignature), "face {k}");
    }
}

/// `λ x. leaf` as the face, and `node (λ x. λ x. leaf)`. "At 0 there is no B4."
#[test]
fn a_face_with_a_binder_where_no_argument_is_wanted() {
    let bare = with_branching_face(|s| s.lam(s.leaf()));
    assert_eq!(bare, refused(ErrorKind::InvalidSignature));
    let twice = with_branching_face(|s| s.node(s.lam(s.lam(s.leaf()))));
    assert_eq!(twice, refused(ErrorKind::InvalidSignature));
}

/// `node leaf`. "B2, B3, B5 and B6 stand at 0 only", and `node`'s field takes an argument.
#[test]
fn a_face_with_a_constructor_where_an_argument_is_wanted() {
    let said = with_branching_face(|s| s.node(s.leaf()));
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
}

/// `f i`, `f 0`, `f ⊤` and `f *`. An external term "is a TERM", though the walk takes all four as
/// arguments.
#[test]
fn a_face_with_a_field_given_an_argument_that_is_no_term() {
    let arguments: [fn(&Branching<'_>) -> TmId; 4] = [
        |s| s.i,
        |s| s.ts.add(Tm::I0),
        |s| s.ts.add(Tm::CofTop),
        |s| s.ts.add(Tm::Prf),
    ];
    for (k, argument) in arguments.into_iter().enumerate() {
        let said = with_branching_face(|s| apps(s.ts, s.f, &[argument(s)]));
        assert_eq!(said, refused(ErrorKind::InvalidSignature), "argument {k}");
    }
}

/// `hcom 0 1 ty [] mk` and `fcoe 0 1 (z. ty) mk`, for `ty` one of `Ix` and `Ix a a`. The index terms are
/// "as many as `Δ_τ` is long".
#[test]
fn a_face_at_the_sort_at_another_number_of_index_terms() {
    for indices in [0, 2] {
        let composed =
            with_indexed_face(|ts, [ix, a, mk]| hcom(ts, apps(ts, ix, &vec![a; indices]), mk));
        assert_eq!(composed, refused(ErrorKind::InvalidSignature), "{indices}");
        let coerced = with_indexed_face(|ts, [ix, a, mk]| {
            let line = ts.add(Tm::Bind(ts.name("z"), apps(ts, ix, &vec![a; indices])));
            ts.add(Tm::FCoe(ts.add(Tm::I0), ts.add(Tm::I1), line, mk))
        });
        assert_eq!(coerced, refused(ErrorKind::InvalidSignature), "{indices}");
    }
}

/// `fcoe 0 1 (z. T {α} A) pt`. A formal coercion stands "at a sort with `Δ_τ` not empty".
#[test]
fn a_face_coerced_at_a_sort_that_has_no_index() {
    let said = with_face(|s| {
        let ts = s.ts;
        let line = ts.add(Tm::Bind(
            ts.name("z"),
            sort(ts, s.own, &[alpha()], &[var(ts, 2)]),
        ));
        ts.add(Tm::FCoe(ts.add(Tm::I0), ts.add(Tm::I1), line, s.pt))
    });
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
}

// ---- the scope pass, where nothing is typed after it ----
// A door walks an item's terms before it types them, and on trust it types nothing: "known items at
// their level arity" (`docs/soundness-ledger.md` I13), "refused otherwise, as a check refuses them"
// (`trust::Admission::Trusted`). So both doors give the kind that `ErrorKind` has for the fault.

/// Both doors refuse with the kind `said`.
fn refused_alike(said: ErrorKind) -> Doors {
    Doors {
        checked: Err(said),
        on_trust: Err(said),
    }
}

/// What the doors say of the type that `ty` builds, as `bad : Type 0 = ty`, as the field of a
/// constructor and as the field of a record.
fn as_a_type(ty: impl Fn(&mut Globals) -> TmId) -> [Doors; 3] {
    let definition = at_both_doors(|g| {
        let body = ty(g);
        let ty = universe(g.terms(), zero());
        Candidate::Definition { ty, body }
    });
    let constructor = at_both_doors(|g| {
        let (name, ty) = ("x".into(), ty(g));
        let c = ConSig {
            fields: vec![FieldSig::Ext { name, ty }],
            ..constant("c")
        };
        Candidate::Data(plain("D", vec![c]))
    });
    let record = at_both_doors(|g| {
        let fields = vec![("f".into(), ty(g))];
        Candidate::Record(RecordSig {
            fields,
            ..empty_record("S")
        })
    });
    [definition, constructor, record]
}

/// Definition #99, in a session with fewer. The twin: a definition of the session.
#[test]
fn on_trust_a_definition_that_does_not_exist() {
    let at = |d: fn(DefId) -> DefId| {
        as_a_type(move |g| {
            let two = two(g);
            let (type0, two) = (universe(g.terms(), zero()), sort(g.terms(), two, &[], &[]));
            let a = g.add_definition("A", &[], type0, two).expect("A");
            g.terms().add(Tm::Def(d(a), levels(g.terms(), &[])))
        })
    };
    assert_eq!(at(|a| a), [ADMITTED; 3]);
    let said = ErrorKind::UnknownDefinition;
    assert_eq!(at(|_| DefId(99)), [said; 3].map(refused_alike));
}

/// The sort of data declaration #99, in a session with one. The twin: that one's.
#[test]
fn on_trust_a_sort_of_a_declaration_that_does_not_exist() {
    let at = |d: fn(DataId) -> DataId| {
        as_a_type(move |g| {
            let two = two(g);
            sort(g.terms(), d(two), &[], &[])
        })
    };
    assert_eq!(at(|two| two), [ADMITTED; 3]);
    let said = ErrorKind::UnknownData;
    assert_eq!(at(|_| DataId(99)), [said; 3].map(refused_alike));
}

/// `R {0}`, where the record `R` was declared with no level parameter. The twin: `R {}`.
#[test]
fn on_trust_a_record_former_at_the_wrong_number_of_levels() {
    let at = |ls: &'static [u32]| {
        as_a_type(move |g| {
            let r = g.add_record(&empty_record("R")).expect("R");
            let ls: Vec<Level> = ls.iter().map(|l| Level::constant(*l)).collect();
            g.terms().add(Tm::RecordTy(r, levels(g.terms(), &ls)))
        })
    };
    assert_eq!(at(&[]), [ADMITTED; 3]);
    let said = ErrorKind::LevelArity;
    assert_eq!(at(&[0]), [said; 3].map(refused_alike));
}

/// What the doors say of `bad : (i : 𝕀) → S¹ = c`, for the constant `c` made of the circle.
fn as_a_loop(c: impl Fn(&Terms, DataId) -> TmId) -> Doors {
    at_both_doors(|g| {
        let s1 = circle(g);
        let ts = g.terms();
        let ty = ts.add(Tm::Pi(
            ts.name("i"),
            ts.add(Tm::IType),
            sort(ts, s1, &[], &[]),
        ));
        let body = c(ts, s1);
        Candidate::Definition { ty, body }
    })
}

/// `bad : S¹ = base`, with `base` in the form of a constructor that takes dimensions. The twin: in its own form.
#[test]
fn on_trust_a_point_constructor_in_the_form_of_a_path_constructor() {
    let written = |base: fn(&Terms, DataId) -> TmId| {
        at_both_doors(move |g| {
            let s1 = circle(g);
            let (ty, body) = (sort(g.terms(), s1, &[], &[]), base(g.terms(), s1));
            Candidate::Definition { ty, body }
        })
    };
    assert_eq!(written(|ts, s1| point(ts, s1, 0, &[])), ADMITTED);
    let said = written(|ts, s1| path(ts, s1, 0, &[], &[]));
    assert_eq!(said, refused_alike(ErrorKind::ConstructorArity));
}

/// `loop {0}`, where the circle was declared with no level parameter. The twin: `loop {}`.
#[test]
fn on_trust_a_path_constructor_at_the_wrong_number_of_levels() {
    assert_eq!(as_a_loop(|ts, s1| path(ts, s1, 1, &[], &[])), ADMITTED);
    let said = as_a_loop(|ts, s1| path(ts, s1, 1, &[zero()], &[]));
    assert_eq!(said, refused_alike(ErrorKind::LevelArity));
}

/// Constructor #9 of the circle, which has two, and constructor #1 of data declaration #99, each in
/// the form of a constructor that takes dimensions.
#[test]
fn on_trust_a_path_constructor_that_does_not_exist() {
    let ninth = as_a_loop(|ts, s1| path(ts, s1, 9, &[], &[]));
    assert_eq!(ninth, refused_alike(ErrorKind::UnknownData));
    let nowhere = as_a_loop(|ts, _| path(ts, DataId(99), 1, &[], &[]));
    assert_eq!(nowhere, refused_alike(ErrorKind::UnknownData));
}

/// The first constructor the circle does not have, #2, and the first data declaration that does not
/// exist, in the form of a constructor that takes dimensions; each also with a level too many.
#[test]
fn on_trust_the_first_path_constructor_that_does_not_exist() {
    let second = as_a_loop(|ts, s1| path(ts, s1, 2, &[], &[]));
    assert_eq!(second, refused_alike(ErrorKind::UnknownData));
    let twice_wrong = as_a_loop(|ts, s1| path(ts, s1, 2, &[zero()], &[]));
    assert!(twice_wrong.checked.is_err() && twice_wrong.on_trust.is_err());
    for ls in [&[][..], &[zero()][..]] {
        let next = as_a_loop(|ts, s1| path(ts, DataId(s1.0 + 1), 1, ls, &[]));
        assert_eq!(next, refused_alike(ErrorKind::UnknownData));
    }
}

/// The first sort that `Two` does not have, #1, with no level and with one too many.
#[test]
fn on_trust_the_first_sort_that_does_not_exist() {
    let at = |ls: &'static [u32]| {
        as_a_type(move |g| {
            let data = two(g);
            let ts = g.terms();
            let ls: Vec<Level> = ls.iter().map(|l| Level::constant(*l)).collect();
            ts.add(Tm::DataTy(SortRef { data, sort: 1 }, levels(ts, &ls)))
        })
    };
    assert_eq!(at(&[]), [ErrorKind::UnknownData; 3].map(refused_alike));
    for said in at(&[0]) {
        assert!(said.checked.is_err() && said.on_trust.is_err());
    }
}

/// What the doors say of `bad : Two = body`.
fn as_a_two(body: impl Fn(&Terms, DataId) -> TmId) -> Doors {
    at_both_doors(|g| {
        let two = two(g);
        let ts = g.terms();
        let (ty, body) = (sort(ts, two, &[], &[]), body(ts, two));
        Candidate::Definition { ty, body }
    })
}

/// The first constructor that `Two` does not have, #2. The twin: #1.
#[test]
fn on_trust_the_first_point_constructor_that_does_not_exist() {
    assert_eq!(as_a_two(|ts, two| point(ts, two, 1, &[])), ADMITTED);
    let second = as_a_two(|ts, two| point(ts, two, 2, &[]));
    assert_eq!(second, refused_alike(ErrorKind::UnknownData));
}

/// The first index that is not bound: 0 in the empty context, and 1 under one binder.
#[test]
fn on_trust_the_first_index_that_is_not_bound() {
    let said = refused_alike(ErrorKind::UnboundVariable);
    assert_eq!(as_a_two(|ts, _| var(ts, 0)), said);
    let under = |i| {
        at_both_doors(move |g| {
            let two = two(g);
            let ts = g.terms();
            let two = sort(ts, two, &[], &[]);
            let ty = ts.add(Tm::Pi(ts.name("_"), two, two));
            let body = ts.add(Tm::Lam(ts.name("x"), var(ts, i)));
            Candidate::Definition { ty, body }
        })
    };
    assert_eq!(under(0), ADMITTED);
    assert_eq!(under(1), said);
}

/// Definition #99 in 13 places of the forms that are not cubical. On trust nothing else reads the
/// term (`docs/soundness-ledger.md` I13). The twin, on trust alone, for the forms are not well
/// typed: `Type 0` in that place.
#[test]
fn on_trust_a_definition_that_does_not_exist_beneath_each_form() {
    type Form = fn(&Terms, TmId, TmId) -> Tm;
    let forms: [(&str, Form); 13] = [
        ("a let's type", |ts, x, o| Tm::Let(ts.name("x"), x, o, o)),
        ("a let's definiens", |ts, x, o| {
            Tm::Let(ts.name("x"), o, x, o)
        }),
        ("a let's body", |ts, x, o| Tm::Let(ts.name("x"), o, o, x)),
        ("an ascription's type", |_, x, o| Tm::The(x, o)),
        ("an ascription's term", |_, x, o| Tm::The(o, x)),
        ("a function applied", |_, x, o| Tm::App(x, o)),
        ("an argument", |_, x, o| Tm::App(o, x)),
        ("a domain", |ts, x, o| Tm::Pi(ts.name("x"), x, o)),
        ("a codomain", |ts, x, o| Tm::Pi(ts.name("x"), o, x)),
        ("a λ's body", |ts, x, _| Tm::Lam(ts.name("x"), x)),
        ("a record type's later field", |ts, x, o| {
            Tm::RecTy(ts.fields(&[(ts.name("f"), o), (ts.name("g"), x)]))
        }),
        ("a record's later field", |ts, x, o| {
            Tm::Rec(ts.fields(&[(ts.name("f"), o), (ts.name("g"), x)]))
        }),
        ("what is projected from", |ts, x, _| {
            Tm::Proj(x, ts.name("f"))
        }),
    ];
    for (place, form) in forms {
        let with = |fault: bool| {
            at_both_doors(move |g| {
                let ts = g.terms();
                let type0 = universe(ts, zero());
                let nowhere = ts.add(Tm::Def(DefId(99), levels(ts, &[])));
                let body = ts.add(form(ts, if fault { nowhere } else { type0 }, type0));
                Candidate::Definition { ty: type0, body }
            })
        };
        assert_eq!(with(false).on_trust, Ok(()), "{place}");
        let said = refused_alike(ErrorKind::UnknownDefinition);
        assert_eq!(with(true), said, "{place}");
    }
}

/// Definition #99 in three more places of a data signature:
/// `data D : (k : Two) → Type 0 = c : ((y : Two) → D a) → D a`, with the fault for the index's
/// type, for the infinitary domain and for the recursive field's index.
#[test]
fn on_trust_a_definition_that_does_not_exist_in_three_places_of_a_signature() {
    let with = |fault: Option<usize>| {
        at_both_doors(move |g| {
            let two = two(g);
            let ts = g.terms();
            let nowhere = ts.add(Tm::Def(DefId(99), levels(ts, &[])));
            let (two, a) = (sort(ts, two, &[], &[]), point(ts, two, 0, &[]));
            let place = |k: usize, good: TmId| if fault == Some(k) { nowhere } else { good };
            let d = SortSig {
                name: "D".into(),
                indices: vec![("k".into(), place(0, two))],
            };
            let r = FieldSig::Rec {
                name: "r".into(),
                doms: vec![("y".into(), place(1, two))],
                sort: 0,
                indices: vec![place(2, a)],
            };
            let c = ConSig {
                fields: vec![r],
                target_indices: vec![a],
                ..constant("c")
            };
            Candidate::Data(data(vec![d], vec![c]))
        })
    };
    assert_eq!(with(None), ADMITTED);
    for place in 0..3 {
        let said = refused_alike(ErrorKind::UnknownDefinition);
        assert_eq!(with(Some(place)), said, "place {place}");
    }
}

/// What is planted in a place of a declaration: built from the number of variables bound there.
type InAPlace = fn(&Terms, u32) -> Tm;

/// Asserts that `declare`'s declaration is admitted at both doors, what they say of three faults in each place
/// in turn, and that the twins are admitted on trust. `declare` makes it, over one level parameter `α`, from
/// what stands at its places (`Type 0` wherever no fault is). `places` names each and says how many variables
/// are bound there. `of_an_unbound_index` is what is due for the first fault.
fn at_each_place(
    what: &str,
    places: &[(&str, u32)],
    of_an_unbound_index: Doors,
    declare: fn(&Terms, &[TmId]) -> Candidate,
) {
    let with = |place: usize, planted: InAPlace| {
        let bound = places[place].1;
        let n = places.len();
        move |g: &mut Globals| {
            let ts = g.terms();
            let mut filled = vec![universe(ts, zero()); n];
            filled[place] = ts.add(planted(ts, bound));
            declare(ts, &filled)
        }
    };
    let no_fault = at_both_doors(with(0, |ts, _| Tm::Type(ts.level(zero()))));
    assert_eq!(no_fault, ADMITTED, "{what}: with no fault");
    let faults: [(&str, InAPlace, Doors); 3] = [
        (
            "the first index that is not bound",
            |_, bound| Tm::Var(Ix(bound)),
            of_an_unbound_index,
        ),
        (
            "the first level that is not bound",
            |ts, _| Tm::Type(ts.level(Level::param(LevelParam(1), 0))),
            refused_alike(ErrorKind::LevelScope),
        ),
        (
            "definition #99",
            |ts, _| Tm::Def(DefId(99), levels(ts, &[])),
            refused_alike(ErrorKind::UnknownDefinition),
        ),
    ];
    for (place, &(name, bound)) in places.iter().enumerate() {
        for (fault, planted, said) in &faults {
            let doors = at_both_doors(with(place, *planted));
            assert_eq!(doors, *said, "{what}, {name}: {fault}");
        }
        // the twins: the last level and the last index that are bound. On trust alone: some are ill typed.
        let twin = on_trust_of(
            || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
            with(place, |ts, _| Tm::Type(ts.level(alpha()))),
        );
        assert_eq!(twin, Ok(()), "{what}, {name}: the twin with Type α");
        if bound > 0 {
            let twin = on_trust_of(
                || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
                with(place, |_, bound| Tm::Var(Ix(bound - 1))),
            );
            assert_eq!(
                twin,
                Ok(()),
                "{what}, {name}: the twin with the last bound index"
            );
        }
    }
}

/// A universe that holds `Type 0` and `Type α`, whichever stands at a place.
fn alpha_plus_two() -> Level {
    Level::param(LevelParam(0), 2)
}

/// Each type of a declaration has its own context: a parameter sees the parameters before it; a record's
/// field, those and the fields before it; a constructor's field, the parameters and the EXTERNAL fields
/// before it. In each place in turn: the first index that is not bound there, the first level, and
/// definition #99. On trust nothing is typed, and they are refused all the same.
#[test]
fn on_trust_the_first_index_and_level_that_are_not_bound_in_each_place_of_a_declaration() {
    let places = [
        ("the parameter p", 0),
        ("the parameter q", 1),
        ("the field f", 2),
        ("the field g", 3),
    ];
    let said = refused_alike(ErrorKind::UnboundVariable);
    at_each_place("a record", &places, said, |_, at| {
        Candidate::Record(RecordSig {
            level_names: vec!["α".into()],
            level: alpha_plus_two(),
            params: vec![("p".into(), at[0]), ("q".into(), at[1])],
            fields: vec![("f".into(), at[2]), ("g".into(), at[3])],
            ..empty_record("R")
        })
    });
    // `c : (x : _) (r : (y : _) → D p) (z : _) → D p`. The recursive field `r` is not bound in the type of `z`.
    // The two index terms `p` are not among the places. (Scope is a condition of the shape from which a
    // declaration's eliminator is derived, and on trust what has no such shape is an invalid signature.)
    let places = [
        ("the parameter p", 0),
        ("the parameter q", 1),
        ("the index k", 2),
        ("the external field x", 2),
        ("the domain y of the recursive field r", 3),
        ("the external field z", 3),
    ];
    let said = refused(ErrorKind::UnboundVariable);
    at_each_place("a data type", &places, said, |ts, at| {
        let d = SortSig {
            name: "D".into(),
            indices: vec![("k".into(), at[2])],
        };
        let external = |name: &str, ty| FieldSig::Ext {
            name: name.into(),
            ty,
        };
        // (under p q x y, and under p q x z, `p` is 3)
        let r = FieldSig::Rec {
            name: "r".into(),
            doms: vec![("y".into(), at[4])],
            sort: 0,
            indices: vec![var(ts, 3)],
        };
        let c = ConSig {
            fields: vec![external("x", at[3]), r, external("z", at[5])],
            target_indices: vec![var(ts, 3)],
            ..constant("c")
        };
        Candidate::Data(DataSig {
            level_names: vec!["α".into()],
            level: alpha_plus_two(),
            params: vec![("p".into(), at[0]), ("q".into(), at[1])],
            ..data(vec![d], vec![c])
        })
    });
}

/// `bad = bad`, by the id that `bad` would get. To its own terms that id does not exist, so "recursion is
/// impossible to express" (`Globals::add_definition`).
#[test]
fn a_definition_that_names_itself() {
    let doors = at_both_doors(|g| {
        let (ts, own) = (g.terms(), DefId(g.defs().len() as u32));
        let ty = universe(ts, Level::constant(1));
        let body = ts.add(Tm::Def(own, levels(ts, &[])));
        Candidate::Definition { ty, body }
    });
    assert_eq!(doors, refused_alike(ErrorKind::UnknownDefinition));
}

/// "A verdict never depends on what else has been checked by then" (`published.rs`): an item of a load
/// sees the items before it and no later one, though the later one has been admitted and published.
/// `early = late` is prepared before `late`, naming the id that `late` will get, and is shown to
/// each door after `late` was admitted. The twin: the two prepared in the other order.
#[test]
fn an_item_that_names_a_later_item_of_its_load() {
    /// The id that the item will get if one definition is prepared before it; how to prepare it; what
    /// is said of its id where it does not exist.
    type Late = (
        fn(&Globals) -> ItemRef,
        fn(&mut Globals) -> PreparedItem,
        ErrorKind,
    );
    let kinds: [Late; 3] = [
        (
            |g| ItemRef::Def(DefId(g.defs().len() as u32 + 1)),
            |g| {
                let ts = g.terms();
                let (ty, body) = (universe(ts, Level::constant(1)), universe(ts, zero()));
                PreparedItem::Def(g.prepare_definition("late", &[], ty, body))
            },
            ErrorKind::UnknownDefinition,
        ),
        (
            |g| ItemRef::Data(g.next_data_id()),
            |g| PreparedItem::Data(g.prepare_data(plain("late", vec![constant("c")]))),
            ErrorKind::UnknownData,
        ),
        (
            |g| ItemRef::Record(RecordId(g.records().len() as u32)),
            |g| PreparedItem::Record(g.prepare_record(&empty_record("late"))),
            ErrorKind::UnknownData,
        ),
    ];
    for (will_be, prepare_late, said) in kinds {
        for (on_trust, late_first) in [(false, false), (false, true), (true, false), (true, true)] {
            let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
            let before = late_first.then(|| prepare_late(&mut g));
            let late_is = before
                .as_ref()
                .map_or_else(|| will_be(&g), PreparedItem::item);
            let ts = g.terms();
            let none = levels(ts, &[]);
            let body = ts.add(match late_is {
                ItemRef::Def(d) => Tm::Def(d, none),
                ItemRef::Data(data) => Tm::DataTy(SortRef { data, sort: 0 }, none),
                ItemRef::Record(r) => Tm::RecordTy(r, none),
            });
            // (a definition `late` is `Type 0`, which is in `Type 1`; a sort or a record is in `Type 0`)
            let level = if matches!(late_is, ItemRef::Def(_)) {
                1
            } else {
                0
            };
            let ty = universe(ts, Level::constant(level));
            let early = PreparedItem::Def(g.prepare_definition("early", &[], ty, body));
            let late = before.unwrap_or_else(|| prepare_late(&mut g));
            let case = format!("{late_is:?}, on trust: {on_trust}, late first: {late_first}");
            assert_eq!(
                late.item(),
                late_is,
                "{case}: late got another id than early names"
            );
            let order = if late_first {
                [&late, &early]
            } else {
                [&early, &late]
            };
            let checking = g.begin_checking(&order);
            let fresh = || checking.worker(StackBudget::UNLIMITED);
            let door = |item| match on_trust {
                true => fresh().admit_trusted(TrustedAdmission::granted_by_the_user(), item),
                false => fresh().check(item).verdict,
            };
            door(late).unwrap_or_else(|e| panic!("{case}: late is refused: {e:?}"));
            let due = if late_first { Ok(()) } else { Err(said) };
            let verdict = door(early).map_err(|e| e.kind);
            assert_eq!(verdict, due, "{case}: what the door says of early");
            // (`late`, admitted and published, is not installed where `early` before it was refused)
            let installed = g.finish_checking(checking);
            assert_eq!(
                installed,
                if late_first { 2 } else { 0 },
                "{case}: installed"
            );
        }
    }
}

/// `bad : 𝕀`, `bad : 𝔽` and `bad : [0 = 0]` with no body, at every door. These sorts stand as a Π's
/// domain alone (`docs/kernel/raw-terms.md`, section 2): `bad : 𝕀` would be a closed dimension that is
/// neither 0 nor 1. The walk refuses them, so the door on trust does too. The twin: `bad : Type 0`.
#[test]
fn an_assumption_at_the_interval_the_cofibrations_or_a_proof() {
    /// A type's name, the type, and what is due for an assumption at it.
    type At = (&'static str, fn(&Terms) -> TmId, Result<(), ErrorKind>);
    let at: [At; 4] = [
        ("𝕀", |ts| ts.add(Tm::IType), Err(ErrorKind::IllSorted)),
        ("𝔽", |ts| ts.add(Tm::CofType), Err(ErrorKind::IllSorted)),
        (
            "[0 = 0]",
            |ts| {
                ts.add(Tm::PrfType(
                    ts.add(Tm::CofEq(ts.add(Tm::I0), ts.add(Tm::I0))),
                ))
            },
            Err(ErrorKind::IllSorted),
        ),
        ("Type 0", |ts| universe(ts, zero()), Ok(())),
    ];
    for (name, ty, due) in at {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let t = ty(g.terms());
        let one_shot = g.add_assumed_definition("bad", &[], t).map(|_| ());
        assert_eq!(
            one_shot.map_err(|e| e.kind),
            due,
            "bad : {name}, the one-shot door"
        );
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let t = ty(g.terms());
        let item = PreparedItem::Def(g.prepare_assumed_definition("bad", &[], t));
        let checking = g.begin_checking(&[&item]);
        let verdict = checking.worker(StackBudget::UNLIMITED).check(item).verdict;
        assert_eq!(verdict.map_err(|e| e.kind), due, "bad : {name}, in a load");
        assert_eq!(
            g.finish_checking(checking),
            usize::from(due.is_ok()),
            "bad : {name}: installed"
        );
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let t = ty(g.terms());
        let item = PreparedItem::Def(g.prepare_assumed_definition("bad", &[], t));
        let checking = g.begin_checking(&[&item]);
        let on_trust = checking
            .worker(StackBudget::UNLIMITED)
            .admit_trusted(TrustedAdmission::granted_by_the_user(), item);
        assert_eq!(on_trust.map_err(|e| e.kind), due, "bad : {name}, on trust");
        g.finish_checking(checking);
    }
}

// ---- native extensions ----

/// Naturals below 256 as literals of the sort `ℕ`: no byte for 0, else the number. The kernel knows it under the name `nat`.
#[derive(Debug)]
struct Bytes(&'static str);

impl NativeExtension for Bytes {
    fn name(&self) -> &'static str {
        self.0
    }
    fn summary(&self) -> &'static str {
        "small naturals"
    }
    fn scalar(&self) -> Option<&dyn ScalarLiterals> {
        Some(self)
    }
}

fn payload(n: u8) -> Vec<u8> {
    if n == 0 { vec![] } else { vec![n] }
}

/// `zero` of no byte, `suc` of the number before of any other payload.
fn peeled(bytes: &[u8]) -> Peeled {
    let (con, fields) = match bytes {
        [] => (0, vec![]),
        [n, ..] => (1, vec![payload(n - 1)]),
    };
    Peeled { con, fields }
}

impl ScalarLiterals for Bytes {
    fn sort(&self) -> &'static str {
        "ℕ"
    }
    fn shape(&self) -> &'static [&'static [Field]] {
        &[&[], &[Field::Own]]
    }
    fn witness(&self) -> Vec<u8> {
        vec![]
    }
    fn peel(&self, bytes: &[u8]) -> Peeled {
        peeled(bytes)
    }
    fn construct(&self, con: u32, fields: &[&[u8]]) -> Vec<u8> {
        match (con, fields) {
            (0, []) => vec![],
            (_, [n]) => payload(
                n.first()
                    .map_or(1, |n| n.checked_add(1).expect("below 256")),
            ),
            _ => panic!("constructor #{con} with {} fields", fields.len()),
        }
    }
    fn is_canonical(&self, bytes: &[u8]) -> bool {
        matches!(bytes, [] | [1..=255])
    }
    fn print(&self, bytes: &[u8]) -> String {
        bytes.first().copied().unwrap_or(0).to_string()
    }
    fn parse(&self, text: &str) -> Option<Vec<u8>> {
        text.parse().ok().map(payload)
    }
    // (to have an operation to bind; no test applies it to a literal, so there is no `reduce`)
    fn ops(&self) -> &'static [&'static str] {
        &["op"; COMPARE + 1]
    }
}

/// The number of `nat`'s comparison, which answers in an enumeration.
const COMPARE: usize = 5;

static EXTENSIONS: [ExtensionRef; 2] = [&Bytes("nat"), &Bytes("other")];

/// A session with both extensions enabled.
fn with_extensions() -> Globals {
    let both = NativeRegistry::new(&EXTENSIONS).select("nat,other");
    judged(
        Globals::on(antt_terms::StackBudget::UNLIMITED)
            .with_natives(both.expect("both are in the registry")),
    )
}

/// `data ℕ : Type 0 = zero | suc (n : ℕ)`.
fn naturals(g: &mut Globals) -> SortRef {
    let n = FieldSig::Rec {
        name: "n".into(),
        doms: vec![],
        sort: 0,
        indices: vec![],
    };
    let suc = ConSig {
        fields: vec![n],
        ..constant("suc")
    };
    let data = g.add_data(&plain("ℕ", vec![constant("zero"), suc]));
    SortRef {
        data: data.expect("ℕ"),
        sort: 0,
    }
}

