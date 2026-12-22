









































                    .map_or(1, |n| n.checked_add(1).expect("below 256")),
                "a load of one item installs it exactly when it was admitted; {door:?}"
                &DOORS,
                &DOORS,
                &ON_TRUST,
                &ON_TRUST,
                &THAT_CHECK,
                &what,
                &what,
                &what,
                &what,
                &what,
                ..constant("c")
                ..constant("suc")
                ..data(vec![d], vec![c])
                .expect("it binds to ℕ");
                .with_natives(bytes.expect("in the registry")),
                body: ts.add(triple(ts, data, literals)),
                doms: vec![("y".into(), two)],
                doms: vec![],
                Err(kind),
                fields: vec![external("x"), r, external("z")],
                fields: vec![n],
                first_unbound,
                g.finish_checking(checking),
                How::Checked => worker.check(item).verdict,
                How::OnTrust => worker.admit_trusted(grant(), item),
                indices: ["k", "l", "m"].map(|k| (k.into(), two)).to_vec(),
                indices: instance.map(|i| var(ts, i)).to_vec(),
                indices: vec![],
                last_bound,
                let (x, ty) = (ts.name("x"), universe(ts, zero()));
                let after = |t| ts.add(Tm::App(ts.add(Tm::Lam(x, ty)), t));
                let bind = |face, t| ts.add(if face { Tm::CLam(x, t) } else { Tm::ILam(x, t) });
                let body = ts.add(Tm::App(right, under(Some(turned), after(shared))));
                let bytes = bytes.into();
                let fields = [vec![(x, ty); gap as usize], vec![(x, named)]].concat();
                let named = ts.add(Tm::ExtApp(ts.args(&Vec::from_iter(run))));
                let right = under(None, after(ts.add(Tm::App(shared, shared))));
                let run = [ty].into_iter().chain((0..dims).map(|k| var(ts, gap + k)));
                let shared = ts.add(Tm::RecTy(ts.fields(&fields)));
                let ts = g.terms();
                let under = |at, t| (0..dims).fold(t, |t, k| bind(Some(k) == at, t));
                n.first()
                name: "D".into(),
                name: "n".into(),
                name: "r".into(),
                name: name.into(),
                no_shape,
                Ok(()),
                params: vec![("p".into(), two)],
                PreparedItem::Def(g.prepare_definition("bad", &[], ty, body))
                refused,
                sort: 0,
                sort: 0,
                target_indices: target.map(|i| var(ts, i)).to_vec(),
                ts.add(Tm::Lit(ts.lit(Lit { ext, bytes }).0))
                ty: sort(ts, data, &[], &[]),
                ty: two,
                unbound,
                usize::from(verdict.is_ok()),
                written,
                written,
                Written::Definition { ty, body }
                |g| under_z(g, part, In::TheBody, |ts| ts.add(written(ts))),
                || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
                || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
                || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
                || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
                || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
            "definition #99",
            &ON_TRUST,
            &what,
            ("a recursive field's", with(one_unbound, bound)),
            ("a target's", with(bound, one_unbound)),
            (0, []) => vec![],
            (1, [n]) => payload(
            ),
            );
            );
            );
            );
            );
            );
            [] => (0, vec![]),
            [n, ..] => (1, vec![payload(n - 1)]),
            _ => panic!("constructor #{con} with {} fields", fields.len()),
            assert_eq!(
            body,
            body: type0,
            body: under_z,
            drop(worker);
            each_says(
            each_says(
            each_says(
            each_says(
            each_says(
            each_says(&ON_TRUST, Err(ErrorKind::IllSorted), "turned", new, def);
            ErrorKind::UnknownDefinition,
            g.bind_native_literals(ext, SortRef { data: nat, sort: 0 })
            Globals::on(antt_terms::StackBudget::UNLIMITED)
            let (arg, face) = (Tm::App(ty, phi), Tm::LamP(phi, ty));
            let (ext, _) = NativeRegistry::new(&EXTENSIONS).get("nat").expect("nat");
            let (first_unbound, last_bound) = (index(part.binds + 1), index(part.binds));
            let (x, (t, r)) = (ts.name("x"), [(1, 0), (0, 1)][usize::from(near_is_a_term)]);
            let (x, ty) = (ts.name("x"), universe(ts, zero()));
            let again = ts.add(if as_a_face { face } else { arg });
            let body = Tm::App(ts.add(Tm::CLam(x, ts.add(arg))), ts.add(other(x, again)));
            let body = ts.add(body);
            let body = ts.add(Tm::App(right, under(other, shared)));
            let c = ConSig {
            let checking = g.begin_checking(&[&item]);
            let d = SortSig {
            let data = triple_of(g, sort(g.terms(), nat, &[], &[]));
            let def = |g: &mut Globals| {
            let external = |name: &str| FieldSig::Ext {
            let field = ts.add(Tm::Proj(var(ts, t), x));
            let grant = TrustedAdmission::granted_by_the_user;
            let index = |i: u32| move |g: &mut Globals| under_z(g, part, within, |ts| var(ts, i));
            let item = written.prepare(g);
            let literals = payloads.map(|bytes| {
            let mut worker = checking.worker(StackBudget::UNLIMITED);
            let n = FieldSig::Rec {
            let nat = g.add_data(&plain("ℕ", vec![constant("zero"), suc]));
            let nat = nat.expect("ℕ");
            let new = || judged(Globals::on(StackBudget::UNLIMITED));
            let no_shape = Err(ErrorKind::InvalidSignature);
            let own = [[term, dim], [dim, term]][usize::from(near_is_a_term)];
            let phi = (0..50).fold(var(ts, 0), |it, _| ts.add(Tm::CofAnd(it, it)));
            let place = format!("{}, in {within:?}", part.name);
            let r = FieldSig::Rec {
            let refused = Err(ErrorKind::UnboundVariable);
            let right = under(own, ts.add(Tm::App(shared, shared)));
            let shared = ts.add(Tm::ExtApp(ts.args(&[field, var(ts, r)])));
            let suc = ConSig {
            let ts = g.terms();
            let ts = g.terms();
            let ts = g.terms();
            let ts = g.terms();
            let two = sort(ts, two, &[], &[]);
            let two = two(g);
            let ty = universe(ts, zero());
            let unbound = Err(ErrorKind::UnboundVariable);
            let under = |[a, b]: [Binder; 2], t| ts.add(a(x, ts.add(b(x, t))));
            let verdict = match how {
            let what = format!("the first index that is not bound in {place}");
            let what = format!("the first index that is not bound in {whose} {place} index");
            let what = format!("the last index that is bound in {place}");
            let what = format!("{fault} in {}", part.name);
            Ok(()),
            ty: type0,
            ty: under_z,
            ty: universe(ts, zero()),
            verdict
            Written::Data(DataSig {
            Written::Data(sig) => g.add_data(&sig).map(drop),
            Written::Data(sig) => PreparedItem::Data(g.prepare_data(sig)),
            Written::Definition {
            Written::Definition { ty, body }
            Written::Definition { ty, body }
            Written::Definition { ty, body } => g.add_definition("bad", &[], ty, body).map(drop),
            Written::Definition { ty, body } => {
            |g| under_z(g, part, In::TheBody, |ts| universe(ts, zero())),
            |ts| Tm::Def(DefId(99), levels(ts, &[])),
            || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
            }
            }
            })
            });
            };
            };
            };
            };
            };
            };
            };
            };
        "nat"
        "small naturals"
        "the last index that is bound, in all six index terms",
        "under a face",
        "{what}: what the doors say (left) is not what is due (right)"
        "ℕ"
        &[&[], &[antt_terms::native::Field::Own]]
        &DOORS,
        &ON_TRUST,
        (
        ("a hole", |_| Tm::Meta(MetaId(0)), ErrorKind::MetaInKernel),
        ("first", [not_canonical, five, five]),
        ("second", [five, not_canonical, five]),
        ("third", [five, five, not_canonical]),
        (door, says(&mut g, door, written))
        (Tm::CLam as Binder, false, Ok(())),
        (Tm::CLam, true, Err(ErrorKind::ResourceLimit)),
        (Tm::ILam, false, Err(ErrorKind::IllSorted)),
        (Tm::Lam, false, Err(ErrorKind::IllSorted)),
        )
        ),
        );
        ..constant("triple")
        ] {
        body: TmId,
        bytes.first().copied().unwrap_or(0).to_string()
        def,
        Door::Add => match written {
        Door::InALoad(how) => {
        due.collect::<Vec<_>>(),
        each_says(
        each_says(&DOORS, refused, &what, with_the_extension, written);
        each_says(&ON_TRUST, Err(ErrorKind::IllSorted), "other", new, def);
        each_says(&ON_TRUST, says, "a formula", new, written(other, as_a_face));
        Err(ErrorKind::IllSorted),
        fields: vec![field("l"), field("m"), field("n")],
        for (fault, written, kind) in faults {
        for (whose, written) in [
        for turned in 0..dims {
        for within in [In::TheType, In::TheBody] {
        In::TheBody => Written::Definition {
        In::TheType => Written::Definition {
        judged(
        let (con, fields) = match bytes {
        let (right, turned) = (Tm::Lam(x, around()), Tm::ILam(x, around()));
        let (right, turned) = (ts.add(Tm::Lam(x, t)), ts.add(Tm::ILam(x, t)));
        let (ts, gap) = (g.terms(), 1 << 14);
        let (ts, levels) = (g.terms(), 50);
        let (x, ty) = (ts.name("x"), universe(ts, zero()));
        let (x, ty) = (ts.name("x"), universe(ts, zero()));
        let around = || under(59, ts.add(Tm::ILam(x, ts.add(Tm::App(shared, shared)))));
        let body = ts.add(Tm::App(first, if wrong { turned } else { right }));
        let body = ts.add(Tm::App(line, ts.add(Tm::CLam(x, y))));
        let body = ts.add(Tm::App(ts.add(right), ts.add(turned)));
        let body = ts.add(Tm::App(ts.add(Tm::Lam(x, right)), turned));
        let body = ts.add(Tm::ILam(x, apps(ts, stated(), &[stated(), shared])));
        let both = |t, _| ts.add(Tm::App(ts.add(Tm::Lam(x, t)), ts.add(Tm::ILam(x, t))));
        let bytes = NativeRegistry::new(&EXTENSIONS).select("nat");
        let def = |g: &mut Globals| {
        let face = at_end(ts, 0, Tm::I0);
        let field = ts.add(Tm::Proj(var(ts, gap + 1), x));
        let first = ts.add(Tm::App(right, ts.add(Tm::Lam(x, t))));
        let line = ts.add(Tm::ILam(x, ts.add(Tm::App(y, y))));
        let mut g = new();
        let mut one_unbound = bound;
        let new = || judged(Globals::on(StackBudget::UNLIMITED));
        let past = |t| [vec![(x, ty); gap as usize], vec![(x, t)]].concat();
        let past = |t| ts.add(Tm::RecTy(ts.fields(&past(t))));
        let right = ts.add(Tm::ILam(x, past(ts.add(Tm::App(shared, shared)))));
        let shared = ts.add(Tm::ExtApp(ts.args(&[field, var(ts, gap)])));
        let shared = ts.add(Tm::Sys(ts.args(&[face, ts.add(Tm::SubTy(ty, face, ty))])));
        let shared = under(10, var(ts, 70));
        let stated = || ts.add(Tm::The(shared, ty));
        let t = (0..levels).fold(var(ts, levels), both);
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let turned = ts.add(Tm::ILam(x, ts.add(Tm::Lam(x, past(shared)))));
        let ty = universe(ts, zero());
        let ty = universe(ts, zero());
        let under = |n, t| (0..n).fold(t, |t, _| ts.add(Tm::Lam(x, t)));
        let what = format!("the payload 5, 0 in the {field} field");
        let what = format!("Type 0 in {}", part.name);
        let written = triple_of_literals(payloads);
        let written = write(&mut g);
        let x = ts.name("x");
        let x = ts.name("x");
        let x = ts.name("x");
        let y = ts.add(Tm::ExtApp(ts.args(&[universe(ts, zero()), var(ts, 0)])));
        match (con, fields) {
        match self {
        matches!(bytes, [] | [1..=255])
        move |g: &mut Globals| {
        move |g: &mut Globals| {
        move |g: &mut Globals| {
        name: name.into(),
        new,
        Ok(()),
        one_unbound[nth] = first_unbound;
        Peeled { con, fields }
        said.collect::<Vec<_>>(),
        Some(self)
        text.parse().ok().map(payload)
        Tm::Let(ts.name("v"), o, o, x)
        Tm::Let(ts.name("v"), o, x, o)
        Tm::Let(ts.name("v"), x, o, o)
        Tm::Proj(x, ts.name("f"))
        Tm::Rec(f_g_h(ts, [o, o, x]))
        Tm::Rec(f_g_h(ts, [o, x, o]))
        Tm::Rec(f_g_h(ts, [x, o, o]))
        Tm::RecTy(f_g_h(ts, [o, o, x]))
        Tm::RecTy(f_g_h(ts, [o, x, o]))
        Tm::RecTy(f_g_h(ts, [x, o, o]))
        triple(ts, d, [o, o, x])
        triple(ts, d, [o, x, o])
        triple(ts, d, [x, o, o])
        ty: of,
        ty: TmId,
        vec![]
        with(bound, bound),
        Written::Definition {
        Written::Definition { ty, body }
        Written::Definition { ty, body }
        Written::Definition { ty, body }
        Written::Definition { ty, body }
        || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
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
        },
        },
        },
        };
        };
    );
    );
    );
    /// `add_definition`, `add_data`.
    /// `bad : ty = body`.
    /// After `prepare_…` and `begin_checking`, and before `finish_checking`.
    /// How many variables the form itself binds at this part.
    /// The form, with `x` at this part and `o` at its others. (It is given `Triple` too.)
    ] {
    ] {
    ];
    Add,
    assert_eq!(
    binds: u32,
    Checked,
    Data(DataSig),
    Definition {
    doors: &[Door],
    due: Result<(), ErrorKind>,
    each_says(
    each_says(
    each_says(&DOORS, Ok(()), what, with_the_extension, all_five);
    each_says(&ON_TRUST, Err(ErrorKind::IllSorted), "far", new, def);
    each_says(&ON_TRUST, Err(ErrorKind::IllSorted), "far", new, def);
    each_says(&ON_TRUST, Err(ErrorKind::IllSorted), "pretype", new, def);
    each_says(&ON_TRUST, Ok(()), "right", new, |g| graph(g, false));
    each_says(&ON_TRUST, refused, "turned", new, |g| graph(g, true));
    fn construct(&self, con: u32, fields: &[&[u8]]) -> Vec<u8> {
    fn is_canonical(&self, bytes: &[u8]) -> bool {
    fn name(&self) -> &'static str {
    fn parse(&self, text: &str) -> Option<Vec<u8>> {
    fn peel(&self, bytes: &[u8]) -> Peeled {
    fn prepare(self, g: &mut Globals) -> PreparedItem {
    fn print(&self, bytes: &[u8]) -> String {
    fn scalar(&self) -> Option<&dyn ScalarLiterals> {
    fn shape(&self) -> &'static [&'static [antt_terms::native::Field]] {
    fn sort(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn witness(&self) -> Vec<u8> {
    for (dims, gap) in [(4, 0), (5, 0), (6, 0), (1, 64)] {
    for (field, payloads) in [
    for (near_is_a_term, other) in [(false, [dim, term]), (true, [dim, dim])] {
    for (nth, place) in ["first", "second", "third"].into_iter().enumerate() {
    for (other, as_a_face, says) in [
    for part in FIELDS {
    for part in FIELDS.into_iter().chain(OTHERS) {
    form: fn(&Terms, DataId, [TmId; 2]) -> Tm,
    g.add_data(&plain("Triple", vec![triple])).expect("Triple")
    if n == 0 { vec![] } else { vec![n] }
    InALoad(How),
    let (five, not_canonical): (&[u8], &[u8]) = (&[5], &[5, 0]);
    let (last_bound, first_unbound) = (2, 3);
    let (term, dim): (Binder, Binder) = (Tm::Lam, Tm::ILam);
    let all_five = triple_of_literals([five; 3]);
    let bound = [last_bound; 3];
    let def = |g: &mut Globals| {
    let def = |g: &mut Globals| {
    let def = |g: &mut Globals| {
    let def = |g: &mut Globals| {
    let due = doors.iter().map(|&door| (door, due));
    let faults: [Fault; 2] = [
    let field = |name: &str| FieldSig::Ext {
    let form = ts.add((part.form)(ts, triple, [x(ts), type0]));
    let graph = |g: &mut Globals, wrong: bool| {
    let new = || judged(Globals::on(StackBudget::UNLIMITED));
    let new = || judged(Globals::on(StackBudget::UNLIMITED));
    let new = || judged(Globals::on(StackBudget::UNLIMITED));
    let new = || judged(Globals::on(StackBudget::UNLIMITED));
    let new = || judged(Globals::on(StackBudget::UNLIMITED));
    let new = || judged(Globals::on(StackBudget::UNLIMITED));
    let refused = Err(ErrorKind::IllSorted);
    let refused = Err(ErrorKind::InvalidLiteral);
    let said = doors.iter().map(|&door| {
    let triple = ConSig {
    let triple = triple_of(g, sort(g.terms(), two, &[], &[]));
    let triple_of_literals = |payloads: [&'static [u8]; 3]| {
    let ts = g.terms();
    let two = two(g);
    let type0 = universe(ts, zero());
    let under_z = ts.add(Tm::Lam(ts.name("z"), form));
    let verdict = match door {
    let what = "the payload 5 in all three fields";
    let with = |instance: [u32; 3], target: [u32; 3]| {
    let with_the_extension = || {
    let written = |other: Binder, as_a_face: bool| {
    match within {
    name: &'static str,
    new: fn() -> Globals,
    OnTrust,
    Part { name, form, binds }
    part("a codomain", 1, |ts, _, [x, o]| Tm::Pi(ts.name("v"), o, x)),
    part("a constructor's first field", 0, |ts, d, [x, o]| {
    part("a constructor's second field", 0, |ts, d, [x, o]| {
    part("a constructor's third field", 0, |ts, d, [x, o]| {
    part("a domain", 0, |ts, _, [x, o]| Tm::Pi(ts.name("v"), x, o)),
    part("a function applied", 0, |_, _, [x, o]| Tm::App(x, o)),
    part("a let's body", 1, |ts, _, [x, o]| {
    part("a let's definiens", 0, |ts, _, [x, o]| {
    part("a let's type", 0, |ts, _, [x, o]| {
    part("a record type's first field", 0, |ts, _, [x, o]| {
    part("a record type's second field", 1, |ts, _, [x, o]| {
    part("a record type's third field", 2, |ts, _, [x, o]| {
    part("a record's first field", 0, |ts, _, [x, o]| {
    part("a record's second field", 0, |ts, _, [x, o]| {
    part("a record's third field", 0, |ts, _, [x, o]| {
    part("a λ's body", 1, |ts, _, [x, _]| Tm::Lam(ts.name("v"), x)),
    part("an argument", 0, |_, _, [x, o]| Tm::App(o, x)),
    part("an ascription's term", 0, |_, _, [x, o]| Tm::The(o, x)),
    part("an ascription's type", 0, |_, _, [x, o]| Tm::The(x, o)),
    part("what is projected from", 0, |ts, _, [x, _]| {
    TheBody,
    TheType,
    Tm::Con(ConRef { data, con: 0 }, ts.args(&fields))
    ts.fields(&[(ts.name("f"), f), (ts.name("g"), g), (ts.name("h"), h)])
    type Binder = fn(antt_terms::syntax::Name, TmId) -> Tm;
    type Binder = fn(antt_terms::syntax::Name, TmId) -> Tm;
    type Fault = (&'static str, fn(&Terms) -> Tm, ErrorKind);
    verdict.map_err(|e| e.kind)
    what: &str,
    write: impl Fn(&mut Globals) -> Written,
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
    }
    }
    }
    }
    }
    }),
    }),
    }),
    }),
    }),
    }),
    }),
    }),
    }),
    }),
    }),
    }),
    }),
    });
    },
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, PartialEq, Debug)]
#[derive(Clone, Copy, PartialEq, Debug)]
#[derive(Debug)]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
) {
// ---- a literal ----
// ---- the doors ----
// ---- the index terms of a signature ----
// ---- the parts ----
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!   "`scope_check` refuses any other literal, and a non-canonical payload, before typing" (I12).
//! "No door types or evaluates a term it is given before it has walked that term, whole"
//! (`docs/kernel/interface.md`, "The walk"). That walk alone judges two things:
//! - At EVERY door, whether a native literal's payload is canonical. No typing rule reads one:
//! - The terms of a definition admitted on trust (`docs/soundness-ledger.md`, I13).
//! a caller in Rust can ask this: no text is admitted on trust, and a front end turns a numeral
//! are bound there).
//! into a canonical payload. Here are the forms that are not cubical, and the index terms of a
//! on trust, and a second spelling of a number at a door that checks. Only bytes (a cache file) or
//! signature. `api_refusals.rs` has the cubical forms (`on_trust_beneath_each_cubical_form`) and
//! So a part that the walk passed over, or read under a binder too many, would let in an open term
//! The scope pass reads every part of a term, and each part at its own depth (how many variables
//! the types in a signature.
///   c (x : Two) (r : (y : Two) → D p _ _ _) (z : Two) : D p _ _ _
/// ```
/// ```text
/// `bad : Triple = triple l m n`, well typed, for `Triple` of three `ℕ` and three literals. The
/// `data Triple : Type 0 = triple (l : of) (m : of) (n : of)`, all three fields external.
/// `new` opens. (Every door, though today they all make one walk: a door that came to make a walk
/// `triple l m n`.
/// `Type 0`.
/// `λz. form` for the type or for the body of `bad`, with what `x` makes at the part. `Type 0`
/// A door: a call, or a run of calls, that admits an item.
/// A formula that is an argument is walked as a graph, under each class of its variables. As a face it counts as a tree.
/// A graph under binders of mixed classes, of which it names none, is not walked once for each path.
/// A node that names a term and a dimension is walked again where either has another class.
/// A node that names several dimensions is walked again where any one of them has another class, also from past a long run of fields.
/// A part of a form.
/// A variable that is past the 64 nearest where it is written counts as named where it comes among them.
/// and `z`: a recursive field is not bound there. In each of the six in turn, the first index that
/// Asserts what each of `doors` says of what `write` makes, each in a session of its own, which
/// bound there is refused at every door: the pass comes first, so that no door gets as far as the
/// data D (p : Two) : (k l m : Two) → Type 0
/// Definition #99 and a hole, in each field of a constructor: two faults that are closed terms. (A
/// Each part stands under `z` and under what its own form binds there. The first index that is not
/// every door, those that check among them, where this walk is all that reads it. The twin, at
/// every door: `5` in all three.
/// Every part of the other forms that are not cubical and have parts. A form added to `Tm` that is
/// is not bound. A door that checks refuses it as an unbound variable. On trust it is an invalid
/// may panic. The twin, at every door: the last index that is bound, which is `p`, and well typed.
/// meant to be.
/// Naturals below 256 as literals of the sort `ℕ`: no byte for 0, else the number. The kernel knows it by its name.
/// not cubical owes this table a row for each part.
/// of its own would be held from its first day.)
/// payload `5, 0`, which the extension does not call canonical, in each field in turn: refused at
/// signature, since scope is a condition of the shape from which the eliminator is derived. No door
/// stands at the form's other parts, and for the definition's other term. It is not well typed, nor
/// that stopped after two would be seen.
/// The fields `f`, `g`, `h` of a record or a record type.
/// The fields of a constructor. Three, as of every list that a fault here stands in, so that a walk
/// The index terms in `r`'s type stand under `p`, `x` and `y`. The target's stand under `p`, `x`
/// Two variables that are too far to be listed are told apart all the same.
/// types. The twin, on trust alone: the last index that is bound there, which is `z`.
/// walk that passed over a closed field would pass the test above.) The twin, on trust alone:
/// What `door` says of `written`.
/// What a door is given.
/// What names a dimension and passed as a pretype is walked again where a term is wanted.
/// What passed under a dimension is walked again under a cofibration.
/// Which term of a definition a form stands in.
];
];
const DOORS: [Door; 3] = [ON_TRUST[0], THAT_CHECK[0], THAT_CHECK[1]];
const FIELDS: [Part; 3] = [
const fn part(name: &'static str, binds: u32, form: fn(&Terms, DataId, [TmId; 2]) -> Tm) -> Part {
const ON_TRUST: [Door; 1] = [Door::InALoad(How::OnTrust)];
const OTHERS: [Part; 17] = [
const THAT_CHECK: [Door; 2] = [Door::Add, Door::InALoad(How::Checked)];
enum Door {
enum How {
enum In {
enum Written {
fn a_constructors_fields_are_read() {
fn a_far_variable_is_named_where_it_comes_near() {
fn a_formula_that_is_an_argument_is_walked_as_a_graph() {
fn a_literal_that_is_not_canonical_in_a_constructors_field() {
fn a_node_is_walked_again_under_a_sibling_of_another_class() {
fn a_pretype_under_a_dimension_is_no_term() {
fn a_shared_graph_goes_by_the_variables_that_it_names() {
fn an_index_term_of_a_signature_is_read_at_its_depth() {
fn each_of_several_named_variables_counts() {
fn each_part_is_read_at_its_depth() {
fn each_says(
fn each_variable_that_is_named_counts_at_its_index() {
fn f_g_h(ts: &Terms, [f, g, h]: [TmId; 3]) -> antt_terms::syntax::Fields {
fn payload(n: u8) -> Vec<u8> {
fn says(g: &mut Globals, door: Door, written: Written) -> Result<(), ErrorKind> {
fn triple(ts: &Terms, data: DataId, fields: [TmId; 3]) -> Tm {
fn triple_of(g: &mut Globals, of: TmId) -> DataId {
fn under_z(g: &mut Globals, part: Part, within: In, x: impl Fn(&Terms) -> TmId) -> Written {
fn very_far_variables_are_told_apart() {
impl NativeExtension for Bytes {
impl ScalarLiterals for Bytes {
impl Written {
static EXTENSIONS: [ExtensionRef; 1] = [&Bytes];
struct Bytes;
struct Part {
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::PreparedItem;
use antt_terms::native::{ExtensionRef, NativeExtension, NativeRegistry, Peeled, ScalarLiterals};
use antt_terms::syntax::{ConRef, DataId, DefId, Lit, MetaId, SortRef, Terms, Tm, TmId};
use antt_terms::trust::TrustedAdmission;
use antt_terms::{ErrorKind, Globals, StackBudget};
use common::*;
use crate::common;
use crate::judged::judged;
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
