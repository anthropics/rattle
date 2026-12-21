// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The scope pass reads every part of a term, and each part at its own depth (how many variables
//! are bound there).
//!
//! "No door types or evaluates a term it is given before it has walked that term, whole"
//! (`docs/kernel/interface.md`, "The walk"). That walk alone judges two things:
//! - The terms of a definition admitted on trust (`docs/soundness-ledger.md`, I13).
//! - At EVERY door, whether a native literal's payload is canonical. No typing rule reads one:
//!   "`scope_check` refuses any other literal, and a non-canonical payload, before typing" (I12).
//!
//! So a part that the walk passed over, or read under a binder too many, would let in an open term
//! on trust, and a second spelling of a number at a door that checks. Only bytes (a cache file) or
//! a caller in Rust can ask this: no text is admitted on trust, and a front end turns a numeral
//! into a canonical payload. Here are the forms that are not cubical, and the index terms of a
//! signature. `api_refusals.rs` has the cubical forms (`on_trust_beneath_each_cubical_form`) and
//! the types in a signature.

use crate::common;
use crate::judged::judged;

use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::PreparedItem;
use antt_terms::native::{ExtensionRef, NativeExtension, NativeRegistry, Peeled, ScalarLiterals};
use antt_terms::syntax::{ConRef, DataId, DefId, Lit, MetaId, SortRef, Terms, Tm, TmId};
use antt_terms::trust::TrustedAdmission;
use antt_terms::{ErrorKind, Globals, StackBudget};
use common::*;

// ---- the doors ----

/// What a door is given.
enum Written {
    /// `bad : ty = body`.
    Definition {
        ty: TmId,
        body: TmId,
    },
    Data(DataSig),
}

impl Written {
    fn prepare(self, g: &mut Globals) -> PreparedItem {
        match self {
            Written::Definition { ty, body } => {
                PreparedItem::Def(g.prepare_definition("bad", &[], ty, body))
            }
            Written::Data(sig) => PreparedItem::Data(g.prepare_data(sig)),
        }
    }
}

/// A door: a call, or a run of calls, that admits an item.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Door {
    /// `add_definition`, `add_data`.
    Add,
    /// After `prepare_…` and `begin_checking`, and before `finish_checking`.
    InALoad(How),
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum How {
    Checked,
    OnTrust,
}

const ON_TRUST: [Door; 1] = [Door::InALoad(How::OnTrust)];

const THAT_CHECK: [Door; 2] = [Door::Add, Door::InALoad(How::Checked)];

const DOORS: [Door; 3] = [ON_TRUST[0], THAT_CHECK[0], THAT_CHECK[1]];

/// What `door` says of `written`.
fn says(g: &mut Globals, door: Door, written: Written) -> Result<(), ErrorKind> {
    let verdict = match door {
        Door::Add => match written {
            Written::Definition { ty, body } => g.add_definition("bad", &[], ty, body).map(drop),
            Written::Data(sig) => g.add_data(&sig).map(drop),
        },
        Door::InALoad(how) => {
            let item = written.prepare(g);
            let checking = g.begin_checking(&[&item]);
            let mut worker = checking.worker(StackBudget::UNLIMITED);
            let grant = TrustedAdmission::granted_by_the_user;
            let verdict = match how {
                How::Checked => worker.check(item).verdict,
                How::OnTrust => worker.admit_trusted(grant(), item),
            };
            drop(worker);
            assert_eq!(
                g.finish_checking(checking),
                usize::from(verdict.is_ok()),
                "a load of one item installs it exactly when it was admitted; {door:?}"
            );
            verdict
        }
    };
    verdict.map_err(|e| e.kind)
}

/// Asserts what each of `doors` says of what `write` makes, each in a session of its own, which
/// `new` opens. (Every door, though today they all make one walk: a door that came to make a walk
/// of its own would be held from its first day.)
fn each_says(
    doors: &[Door],
    due: Result<(), ErrorKind>,
    what: &str,
    new: fn() -> Globals,
    write: impl Fn(&mut Globals) -> Written,
) {
    let said = doors.iter().map(|&door| {
        let mut g = new();
        let written = write(&mut g);
        (door, says(&mut g, door, written))
    });
    let due = doors.iter().map(|&door| (door, due));
    assert_eq!(
        said.collect::<Vec<_>>(),
        due.collect::<Vec<_>>(),
        "{what}: what the doors say (left) is not what is due (right)"
    );
}

// ---- the parts ----

/// `data Triple : Type 0 = triple (l : of) (m : of) (n : of)`, all three fields external.
fn triple_of(g: &mut Globals, of: TmId) -> DataId {
    let field = |name: &str| FieldSig::Ext {
        name: name.into(),
        ty: of,
    };
    let triple = ConSig {
        fields: vec![field("l"), field("m"), field("n")],
        ..constant("triple")
    };
    g.add_data(&plain("Triple", vec![triple])).expect("Triple")
}

/// `triple l m n`.
fn triple(ts: &Terms, data: DataId, fields: [TmId; 3]) -> Tm {
    Tm::Con(ConRef { data, con: 0 }, ts.args(&fields))
}

/// The fields `f`, `g`, `h` of a record or a record type.
fn f_g_h(ts: &Terms, [f, g, h]: [TmId; 3]) -> antt_terms::syntax::Fields {
    ts.fields(&[(ts.name("f"), f), (ts.name("g"), g), (ts.name("h"), h)])
}

/// A part of a form.
#[derive(Clone, Copy)]
struct Part {
    name: &'static str,
    /// The form, with `x` at this part and `o` at its others. (It is given `Triple` too.)
    form: fn(&Terms, DataId, [TmId; 2]) -> Tm,
    /// How many variables the form itself binds at this part.
    binds: u32,
}

const fn part(name: &'static str, binds: u32, form: fn(&Terms, DataId, [TmId; 2]) -> Tm) -> Part {
    Part { name, form, binds }
}

/// The fields of a constructor. Three, as of every list that a fault here stands in, so that a walk
/// that stopped after two would be seen.
const FIELDS: [Part; 3] = [
    part("a constructor's first field", 0, |ts, d, [x, o]| {
        triple(ts, d, [x, o, o])
    }),
    part("a constructor's second field", 0, |ts, d, [x, o]| {
        triple(ts, d, [o, x, o])
    }),
    part("a constructor's third field", 0, |ts, d, [x, o]| {
        triple(ts, d, [o, o, x])
    }),
];

/// Every part of the other forms that are not cubical and have parts. A form added to `Tm` that is
/// not cubical owes this table a row for each part.
const OTHERS: [Part; 17] = [
    part("a let's type", 0, |ts, _, [x, o]| {
        Tm::Let(ts.name("v"), x, o, o)
    }),
    part("a let's definiens", 0, |ts, _, [x, o]| {
        Tm::Let(ts.name("v"), o, x, o)
    }),
    part("a let's body", 1, |ts, _, [x, o]| {
        Tm::Let(ts.name("v"), o, o, x)
    }),
    part("an ascription's type", 0, |_, _, [x, o]| Tm::The(x, o)),
    part("an ascription's term", 0, |_, _, [x, o]| Tm::The(o, x)),
    part("a function applied", 0, |_, _, [x, o]| Tm::App(x, o)),
    part("an argument", 0, |_, _, [x, o]| Tm::App(o, x)),
    part("a domain", 0, |ts, _, [x, o]| Tm::Pi(ts.name("v"), x, o)),
    part("a codomain", 1, |ts, _, [x, o]| Tm::Pi(ts.name("v"), o, x)),
    part("a λ's body", 1, |ts, _, [x, _]| Tm::Lam(ts.name("v"), x)),
    part("a record type's first field", 0, |ts, _, [x, o]| {
        Tm::RecTy(f_g_h(ts, [x, o, o]))
    }),
    part("a record type's second field", 1, |ts, _, [x, o]| {
        Tm::RecTy(f_g_h(ts, [o, x, o]))
    }),
    part("a record type's third field", 2, |ts, _, [x, o]| {
        Tm::RecTy(f_g_h(ts, [o, o, x]))
    }),
    part("a record's first field", 0, |ts, _, [x, o]| {
        Tm::Rec(f_g_h(ts, [x, o, o]))
    }),
    part("a record's second field", 0, |ts, _, [x, o]| {
        Tm::Rec(f_g_h(ts, [o, x, o]))
    }),
    part("a record's third field", 0, |ts, _, [x, o]| {
        Tm::Rec(f_g_h(ts, [o, o, x]))
    }),
    part("what is projected from", 0, |ts, _, [x, _]| {
        Tm::Proj(x, ts.name("f"))
    }),
];

/// Which term of a definition a form stands in.
#[derive(Clone, Copy, Debug)]
enum In {
    TheType,
    TheBody,
}

/// `λz. form` for the type or for the body of `bad`, with what `x` makes at the part. `Type 0`
/// stands at the form's other parts, and for the definition's other term. It is not well typed, nor
/// meant to be.
fn under_z(g: &mut Globals, part: Part, within: In, x: impl Fn(&Terms) -> TmId) -> Written {
    let two = two(g);
    let triple = triple_of(g, sort(g.terms(), two, &[], &[]));
    let ts = g.terms();
    let type0 = universe(ts, zero());
    let form = ts.add((part.form)(ts, triple, [x(ts), type0]));
    let under_z = ts.add(Tm::Lam(ts.name("z"), form));
    match within {
        In::TheType => Written::Definition {
            ty: under_z,
            body: type0,
        },
        In::TheBody => Written::Definition {
            ty: type0,
            body: under_z,
        },
    }
}

/// Each part stands under `z` and under what its own form binds there. The first index that is not
/// bound there is refused at every door: the pass comes first, so that no door gets as far as the
/// types. The twin, on trust alone: the last index that is bound there, which is `z`.
#[test]
fn each_part_is_read_at_its_depth() {
    for part in FIELDS.into_iter().chain(OTHERS) {
        for within in [In::TheType, In::TheBody] {
            let index = |i: u32| move |g: &mut Globals| under_z(g, part, within, |ts| var(ts, i));
            let (first_unbound, last_bound) = (index(part.binds + 1), index(part.binds));
            let place = format!("{}, in {within:?}", part.name);
            let what = format!("the first index that is not bound in {place}");
            let refused = Err(ErrorKind::UnboundVariable);
            each_says(
                &DOORS,
                refused,
                &what,
                || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
                first_unbound,
            );
            let what = format!("the last index that is bound in {place}");
            each_says(
                &ON_TRUST,
                Ok(()),
                &what,
                || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
                last_bound,
            );
        }
    }
}

/// Definition #99 and a hole, in each field of a constructor: two faults that are closed terms. (A
/// walk that passed over a closed field would pass the test above.) The twin, on trust alone:
/// `Type 0`.
#[test]
fn a_constructors_fields_are_read() {
    type Fault = (&'static str, fn(&Terms) -> Tm, ErrorKind);
    let faults: [Fault; 2] = [
        (
            "definition #99",
            |ts| Tm::Def(DefId(99), levels(ts, &[])),
            ErrorKind::UnknownDefinition,
        ),
        ("a hole", |_| Tm::Meta(MetaId(0)), ErrorKind::MetaInKernel),
    ];
    for part in FIELDS {
        for (fault, written, kind) in faults {
            let what = format!("{fault} in {}", part.name);
            each_says(
                &DOORS,
                Err(kind),
                &what,
                || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
                |g| under_z(g, part, In::TheBody, |ts| ts.add(written(ts))),
            );
        }
        let what = format!("Type 0 in {}", part.name);
        each_says(
            &ON_TRUST,
            Ok(()),
            &what,
            || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
            |g| under_z(g, part, In::TheBody, |ts| universe(ts, zero())),
        );
    }
}

// ---- the index terms of a signature ----

/// ```text
/// data D (p : Two) : (k l m : Two) → Type 0
///   c (x : Two) (r : (y : Two) → D p _ _ _) (z : Two) : D p _ _ _
/// ```
/// The index terms in `r`'s type stand under `p`, `x` and `y`. The target's stand under `p`, `x`
/// and `z`: a recursive field is not bound there. In each of the six in turn, the first index that
/// is not bound. A door that checks refuses it as an unbound variable. On trust it is an invalid
/// signature, since scope is a condition of the shape from which the eliminator is derived. No door
/// may panic. The twin, at every door: the last index that is bound, which is `p`, and well typed.
#[test]
fn an_index_term_of_a_signature_is_read_at_its_depth() {
    let with = |instance: [u32; 3], target: [u32; 3]| {
        move |g: &mut Globals| {
            let two = two(g);
            let ts = g.terms();
            let two = sort(ts, two, &[], &[]);
            let external = |name: &str| FieldSig::Ext {
                name: name.into(),
                ty: two,
            };
            let r = FieldSig::Rec {
                name: "r".into(),
                doms: vec![("y".into(), two)],
                sort: 0,
                indices: instance.map(|i| var(ts, i)).to_vec(),
            };
