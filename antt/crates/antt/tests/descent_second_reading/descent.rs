// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The deciding part: whether the recursive calls of a group of functions descend, from their
//! clauses as written and the data declarations alone. The header of main.rs states the property,
//! the reading and why it is sound; the words used here are defined there.
//!
//! The order of the file: what a constructor's fields are ([`Fields`]); a clause's patterns as
//! numbered places ([`Point`]); a call's arguments as far as they can be seen ([`Sym`], [`Walk`]);
//! one call against one clause as a size-change graph ([`Group::graph`]); the closure and the
//! test of its idempotent graphs ([`close`]); the verdicts ([`Group::decide`]); mutants of a group's
//! calls ([`Group::mutants`]).

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use antt_elab::ast::{
    Arg, ArgPat, BinderId, Dim, GlobalId, Head, LamBinder, LetPat, Pat, PatHead, Tm, TmRef,
    TuplePat,
};
use antt_elab::scope::{ClauseLhs, GlobalKind};
use antt_elab::span::Span;
use antt_elab::token::TokIx;

use crate::decide::{Home, Place as Written, Program, Takes, telescope};
use crate::read::Function;

pub mod indices;
pub mod search;

// ------------------------------------------------------------------------------ constructors

/// Which argument of a function or constructor: the k-th one written without braces, or the
/// implicit one of that name that stands after k of those. antt takes `{x = …}` only where the
/// implicit stands among the explicit arguments in the signature, in patterns and in calls alike.
/// ([`told_apart`] has what that leaves open.)
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Slot {
    Explicit(usize),
    Named(usize, String),
}

/// The places of a written telescope that what is written is sure to stand at.
/// - An implicit place, unless another of its name stands with no explicit place between them. antt
///   looks for the name forward from where it stands, as far as the next explicit place, so which of
///   two is meant hangs on what is written before it. Nothing is laid against either, nor against an
///   implicit that the written telescope does not show.
/// - An explicit place, unless a `[φ]` stands just before it. ([`Walk::slots`] has what that is for.)
fn told_apart(places: &[Written]) -> BTreeSet<Slot> {
    let (mut explicit, mut after_a_proof, mut met) = (0, false, BTreeMap::new());
    for place in places {
        match (place.takes, &place.spelled) {
            (Takes::Positional, _) => {
                met.insert(Slot::Explicit(explicit), if after_a_proof { 2 } else { 1 });
                (explicit, after_a_proof) = (explicit + 1, false);
            }
            (Takes::ByName, Some(name)) => {
                *met.entry(Slot::Named(explicit, name.clone())).or_insert(0) += 1;
            }
            (Takes::ByName, None) => {}
            (Takes::Nothing, _) => after_a_proof = true,
        }
    }
    let once = met.into_iter().filter(|(_, times)| *times == 1);
    once.map(|(slot, _)| slot).collect()
}

/// What the reading knows of a constructor's fields.
#[derive(PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Fields {
    /// The fields that count toward a value's size: those whose type is, or is a function type
    /// that ends in, a data type of the constructor's own declaration.
    recursive: BTreeSet<Slot>,
    /// how many fields are written without braces
    explicit: usize,
    /// the fields that what is written is sure to stand at ([`told_apart`])
    named: BTreeSet<Slot>,
    /// It takes a dimension, or its type ends in something other than its data type (a path type by
    /// a library's name): applied, it may compute to something else at an end of the dimension.
    path: bool,
    /// its data type has indices (or, of several that share the name, one of them has)
    indexed: bool,
}

/// The fields of the constructor that `named` stands for. One written name may stand for constructors
/// of several data types; which one is meant takes a type to say, so the answer is given only
/// where it is the same for all of them.
fn fields_of(prog: &Program, named: &[GlobalId]) -> Option<Rc<Fields>> {
    let mut all = named.iter().map(|c| fields_of_one(prog, *c));
    let mut merged = all.next()??;
    for other in all {
        let other = other?;
        let explicit = |s: &&Slot| matches!(s, Slot::Explicit(_));
        let same = merged.explicit == other.explicit
            && merged.path == other.path
            && merged
                .recursive
                .iter()
                .filter(explicit)
                .eq(other.recursive.iter().filter(explicit));
        // (an implicit field that only one of them has can be written only where that one is meant;
        // one that both have must count alike)
        let (a, b) = (&merged.implicit, &other.implicit);
        if !same
            || a.iter()
                .any(|(slot, counts)| b.get(slot).is_some_and(|c| c != counts))
        {
            return None;
        }
        merged.recursive.extend(other.recursive);
        merged.implicit.extend(other.implicit);
        merged.doubtful.extend(other.doubtful);
        merged.indexed |= other.indexed;
    }
    // (told apart in one and not in another: the field would count here and not there)
    if (merged.implicit.keys()).any(|slot| merged.doubtful.contains(slot)) {
        return None;
    }
    Some(Rc::new(Fields {
        recursive: merged.recursive,
        explicit: merged.explicit,
        named: (merged.implicit.into_keys())
            .chain((0..merged.explicit).map(Slot::Explicit))
            .collect(),
        path: merged.path,
        indexed: merged.indexed,
    }))
}

/// [`Fields`] of one constructor, of each implicit field that is told apart whether it counts, and
/// the implicit fields that are not.
struct OneConstructor {
    recursive: BTreeSet<Slot>,
    implicit: BTreeMap<Slot, bool>,
    doubtful: BTreeSet<Slot>,
    explicit: usize,
    path: bool,
    indexed: bool,
}

fn fields_of_one(prog: &Program, c: GlobalId) -> Option<OneConstructor> {
    let con = prog.cons.get(&c)?;
    let sort = prog.sorts.get(&con.sort)?;
    let home = &sort.home;
    // Inside a data declaration the scope checker marks the data types being declared apart from
    // those admitted before: they are the "siblings".
    let own_sort = |mut t: TmRef| loop {
        match home.ast.get(t) {
            Tm::App(f, _) => t = *f,
            Tm::Sub(inner, _) => t = *inner,
            Tm::Head(Head::Sibling(tok))
            | Tm::OpApp {
                op: Head::Sibling(tok),
                ..
            } => {
                let declared = home.text.declared.get(tok);
                return declared.is_some_and(|g| prog.table.get(*g).kind == GlobalKind::Sort);
            }
            _ => return false,
        }
    };
    let mut one = OneConstructor {
        recursive: BTreeSet::new(),
        implicit: BTreeMap::new(),
        doubtful: BTreeSet::new(),
        explicit: 0,
        path: !own_sort(con.target),
        indexed: !sort.indices.is_empty(),
    };
    let apart = told_apart(&con.fields);
    for field in &con.fields {
        let counts = field.ty.is_some_and(|ty| own_sort(telescope(home, ty).1));
        let slot = match (field.takes, &field.spelled) {
            (Takes::Positional, _) => {
                one.path |= field.ty.is_none();
                one.explicit += 1;
                Slot::Explicit(one.explicit - 1)
            }
            (Takes::ByName, Some(name)) => {
                let slot = Slot::Named(one.explicit, name.clone());
                if !apart.contains(&slot) {
                    one.doubtful.insert(slot);
                    continue;
                }
                one.implicit.insert(slot.clone(), counts);
                slot
            }
            (Takes::ByName, None) => continue,
            // (a proof among the fields: it is not read as a constructor in a call, like one that computes)
            (Takes::Nothing, _) => {
                one.path = true;
                continue;
            }
        };
        if counts {
            one.recursive.insert(slot);
        }
    }
    Some(one)
}

// ------------------------------------------------------------------------------ why not

/// Why the reading cannot decide. Each is counted on its own.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Why {
    NamesAHypothesis,
    HypothesisAtAnIndexedType,
    Conversion,
    Numeral,
    Blank,
    ImplicitLeftOut,
    PathConstructor,
    OtherTerm,
    ConstructorNotRead,
    ImplicitNotToldApart,
    FieldsLeftOut,
    IndicesNotRead,
    TooManyGraphs,
}

impl Why {
    pub fn words(self) -> &'static str {
        match self {
            Why::NamesAHypothesis => "a clause's pattern names an induction hypothesis, (x → h)",
            Why::HypothesisAtAnIndexedType => {
                "a case of a body elim [ … ] names a hypothesis at an indexed data type: at which earlier arguments it stands is not read"
            }
            Why::Conversion => {
                "an argument of a call is a definition applied: what it is takes conversion to say"
            }
            Why::Numeral => "an argument of a call holds a numeral",
            Why::Blank => "an argument of a call holds a blank or a hole",
            Why::ImplicitLeftOut => {
                "a call leaves out an implicit argument that the called clause matches on; antt works it out by type checking the call, which this check does not do"
            }
            Why::PathConstructor => {
                "an argument of a call holds a path constructor applied, which may compute at an end of its dimension"
            }
            Why::OtherTerm => {
                "an argument of a call holds some other term (λ, projection, section, update of a record, composition)"
            }
            Why::ConstructorNotRead => {
                "a constructor's name stands for several whose fields differ, or its declaration was not found"
            }
            Why::ImplicitNotToldApart => {
                "{x = …} is written where the signature, or the constructor's declaration, has two implicits of that name with no explicit argument between them, or shows none"
            }
            Why::FieldsLeftOut => {
                "a record's pattern ends in .., and this reading does not look up the fields that it leaves out"
            }
            Why::IndicesNotRead => {
                "a clause matches on an indexed data type, and this reading does not read all that the match makes equal (for instance a type or term that it would have to evaluate, a variable of the clause around a where block, a path constructor, a constructor's name that stands for several, or more than 128 values): antt may know more"
            }
            Why::TooManyGraphs => "the closure gave up after 100,000 graphs",
        }
    }
}

// ------------------------------------------------------------------------------ points and places

/// A function of the text being read: an index into its list of functions.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct FunctionId(pub usize);

/// A point of a group: an index into [`Group::points`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct PointId(usize);

/// A call of a group: an index into [`Group::calls`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct CallId(usize);

/// A position in the patterns of one point: an index into [`Point::places`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct PlaceId(usize);

#[derive(Clone)]
pub struct Place {
    /// the place it stands directly beneath, and whether as a field that counts toward its size
    parent: Option<(PlaceId, bool)>,
    shape: Shape,
}

/// What the pattern at a place asks of the value there.
#[derive(Clone)]
pub enum Shape {
    /// a variable or `_`
    Any,
    Con {
        /// the constructors that the written name may stand for, sorted
        named: Vec<GlobalId>,
        fields: Option<Rc<Fields>>,
        /// the places of the fields that the pattern writes
        written: BTreeMap<Slot, PlaceId>,
    },
    Tuple(Vec<PlaceId>),
}

/// A case `c (x → h) ↦ e` of an `elim [ … ]` taken apart has in `h` what the function gives at `x`.
#[derive(Clone)]
struct Unwritten {
    /// the argument that the `elim` matches, and the place of `x`
    slot: Slot,
    field: PlaceId,
    /// The arguments before that one, which the hypothesis keeps; `None` at an indexed data type,
    /// where one of them may be an index, at which the hypothesis has `x`'s own.
    kept: Option<BTreeMap<Slot, PlaceId>>,
}

/// A program point: a clause, or one case of a clause whose whole body is `elim [ … ]` (which
/// matches the function's next argument, so that each case is a clause with one more pattern).
#[derive(Clone)]
pub struct Point {
    /// which function of the group's text
    pub function: FunctionId,
    /// which of its clauses, from 1
    pub clause: usize,
    args: BTreeMap<Slot, PlaceId>,
    /// how many of `args` are explicit
    explicit: usize,
    places: Vec<Place>,
    /// what the pattern variables stand for
    env: BTreeMap<BinderId, Sym>,
    /// the terms in which its calls stand: its body, and the motives of the `elim`s taken apart
    roots: Vec<TmRef>,
    /// the calls it makes without writing them
    unwritten: Vec<Unwritten>,
    /// a pattern names a hypothesis that is not followed: in the clause's own patterns, or deeper in a
    /// case than the case's own fields
    names_a_hypothesis: bool,
    /// why some of its patterns are not read: a constructor's fields are not known, or a name is not
    /// told apart
    not_read: Option<Why>,
    /// What its matches on indexed data types make equal, as the text gives it; none where nothing is made
    /// of them ([`Point::refine`]).
    equations: indices::Equations,
    /// its patterns as those equations refine them
    refined: indices::Refined,
}

impl std::ops::Index<PlaceId> for Point {
    type Output = Place;
    fn index(&self, place: PlaceId) -> &Place {
        &self.places[place.0]
    }
}

impl FunctionId {
    pub fn of(self, functions: &[Function]) -> &Function {
        &functions[self.0]
    }
}

impl Point {
    fn place_ids(&self) -> impl Iterator<Item = PlaceId> + use<> {
        (0..self.places.len()).map(PlaceId)
    }

    /// A new place, of which nothing is asked yet.
    fn new_place(&mut self, parent: Option<(PlaceId, bool)>) -> PlaceId {
        self.places.push(Place {
            parent,
            shape: Shape::Any,
        });
        PlaceId(self.places.len() - 1)
    }

    /// Number the places of `pat`, which stands beneath `parent`; the fields whose hypothesis it names
    /// are added to `hypotheses`.
    fn lay(
        &mut self,
        prog: &Program,
        home: &Home,
        pat: &Pat,
        parent: Option<(PlaceId, bool)>,
        hypotheses: &mut Vec<PlaceId>,
    ) -> PlaceId {
        let here = self.new_place(parent);
        let is_here = Sym::Var {
            place: here,
            rel: Rel::Is,
        };
        match pat {
            Pat::Anon(_) => {}
            Pat::Var(x) => {
                self.env.insert(binder(home, *x), is_here);
            }
            // (the hypothesis's own name is bound to nothing: a value of which nothing is known)
            Pat::Hyp(x, _) => {
                self.env.insert(binder(home, *x), is_here);
                hypotheses.push(here);
            }
            Pat::Tuple(parts) => {
                let parts = (parts.iter())
                    .map(|p| self.lay(prog, home, p, Some((here, false)), hypotheses))
                    .collect();
                self.places[here.0].shape = Shape::Tuple(parts);
            }
            Pat::Record(_, labels, parts) => {
                if labels.rest {
                    self.not_read = Some(Why::FieldsLeftOut);
                }
                let parts = (by_label(home, labels.iter().copied().zip(parts)).into_iter())
                    .map(|p| self.lay(prog, home, p, Some((here, false)), hypotheses))
                    .collect();
                self.places[here.0].shape = Shape::Tuple(parts);
            }
            Pat::Con { con, pats, .. } => {
                let named = constructors(home, con);
                let fields = fields_of(prog, &named);
                if fields.is_none() {
                    self.not_read = Some(Why::ConstructorNotRead);
                }
                let (mut written, none) = (BTreeMap::new(), BTreeSet::new());
                let apart = fields.as_ref().map_or(&none, |f| &f.named);
                for (slot, p) in by_slot(home, pats, apart) {
                    let counts =
                        |f: &Rc<Fields>| slot.as_ref().is_some_and(|s| f.recursive.contains(s));
                    let counts = fields.as_ref().is_some_and(counts);
                    let place = self.lay(prog, home, p, Some((here, counts)), hypotheses);
                    if slot.is_none() && fields.is_some() {
                        self.not_read = Some(Why::ImplicitNotToldApart);
                    }
                    written.extend(slot.map(|slot| (slot, place)));
                }
                self.places[here.0].shape = Shape::Con {
                    named,
                    fields,
                    written,
                };
            }
        }
        here
    }

    /// The pattern at `place` as the term of the same spelling.
    fn as_term(&self, place: PlaceId) -> Sym {
        match &self[place].shape {
            Shape::Con {
                named,
                fields: Some(fields),
                written,
            } if !fields.path => Sym::Con {
                named: named.clone(),
                fields: Rc::clone(fields),
                args: (written.iter())
                    .map(|(slot, field)| (slot.clone(), self.as_term(*field)))
                    .collect(),
            },
            Shape::Tuple(parts) => Sym::Tuple(parts.iter().map(|p| self.as_term(*p)).collect()),
            _ => Sym::Var {
                place,
                rel: Rel::Is,
            },
        }
    }

    /// Read its index equations and refine its patterns by them; `f` and `apart` as for [`points`].
    fn refine(&mut self, prog: &Program, f: &Function, apart: &BTreeSet<Slot>) {
        self.equations = indices::read(prog, f, apart, self);
        if self.equations.equations.is_empty() {
            self.refined = indices::as_they_are(self);
            return;
        }
        match indices::solve(self, &self.equations) {
            indices::Solved::Refined(refined, passed_over) => {
                self.refined = refined;
                self.equations.not_whole |= passed_over;
            }
            // no value satisfies them, or there are too many values: nothing is made of them
            given_up => {
                self.equations.not_whole |= matches!(given_up, indices::Solved::TooMany);
                self.equations.equations.clear();
                self.refined = indices::as_they_are(self);
            }
        }
    }

    /// Why antt may know of more that its matches make equal than this reading does, if it may.
    fn indices_not_read(&self) -> Option<Why> {
        self.equations.not_whole.then_some(Why::IndicesNotRead)
    }
}

/// The patterns `pats`, each with the argument that it stands at; `None` for a name that is not among
/// `apart`, the places that what is written is sure to stand at ([`told_apart`]).
fn by_slot<'p>(
    home: &Home,
    pats: &'p [ArgPat],
    apart: &BTreeSet<Slot>,
) -> Vec<(Option<Slot>, &'p Pat)> {
    let mut explicit = 0;
    let slot = |p: &'p ArgPat| match p {
        ArgPat::Explicit(p) => {
            explicit += 1;
            (Slot::Explicit(explicit - 1), p)
        }
        ArgPat::Named(n, p) => (
            Slot::Named(explicit, home.text.spelled(n.tok).to_string()),
            p,
        ),
    };
    let known = |slot: &Slot| matches!(slot, Slot::Explicit(_)) || apart.contains(slot);
    (pats.iter().map(slot))
        .map(|(slot, p)| (Some(slot).filter(known), p))
        .collect()
}

/// A record's parts as a tuple: numerals first, by their value, then the other labels by their spelling. All patterns and values of one type have the same labels.
fn by_label<X>(home: &Home, parts: impl Iterator<Item = (TokIx, X)>) -> Vec<X> {
    let mut parts: Vec<(TokIx, X)> = parts.collect();
    parts.sort_by_key(|(label, _)| {
        let spelled = home.text.spelled(*label);
        (antt_text::atoms::as_a_place(spelled).ok_or(()), spelled)
    });
    parts.into_iter().map(|(_, part)| part).collect()
}

fn binder(home: &Home, name: TokIx) -> BinderId {
    BinderId::at(home.text.toks.span(name))
}

/// The constructors that a pattern's head may stand for, sorted.
fn constructors(home: &Home, head: &PatHead) -> Vec<GlobalId> {
    let mut named = match head {
        PatHead::Con(named) => named.clone(),
        PatHead::Def(_) | PatHead::As(..) | PatHead::Rest => {
            unreachable!("the reader has written it out")
        }
        PatHead::Sibling(tok) => home.text.declared.get(tok).copied().into_iter().collect(),
    };
    named.sort();
    named
}

/// The points of function number `function`, whose written patterns are sure to stand at the places
/// `apart` ([`told_apart`]); `refined`: by their index equations.
fn points(
    prog: &Program,
    function: FunctionId,
    f: &Function,
    apart: &BTreeSet<Slot>,
    refined: bool,
    out: &mut Vec<Point>,
) {
    for (k, clause) in f.clauses.iter().enumerate() {
        let mut point = Point {
            function,
            clause: k + 1,
            args: BTreeMap::new(),
            explicit: 0,
            places: Vec::new(),
            env: BTreeMap::new(),
            roots: Vec::new(),
            unwritten: Vec::new(),
            names_a_hypothesis: false,
            not_read: None,
            equations: indices::Equations::default(),
            refined: indices::Refined::default(),
        };
        let pats = match &clause.lhs {
            ClauseLhs::Patterns { pats, .. } => pats.as_slice(),
            ClauseLhs::Alias => &[],
        };
        let mut hypotheses = Vec::new();
        for (slot, p) in by_slot(&f.home, pats, apart) {
            point.explicit += usize::from(matches!(slot, Some(Slot::Explicit(_))));
            let place = point.lay(prog, &f.home, p, None, &mut hypotheses);
            if slot.is_none() {
                point.not_read = Some(Why::ImplicitNotToldApart);
            }
            point.args.extend(slot.map(|slot| (slot, place)));
        }
        point.names_a_hypothesis = !hypotheses.is_empty();
        let first = out.len();
        unfold(prog, f, apart, point, clause.body, out);
        for point in &mut out[first..] {
            match refined {
                true => point.refine(prog, f, apart),
                false => point.refined = indices::as_they_are(point),
            }
        }
    }
}

/// `point` with the body `body`: itself, or a point for each case if the body is `elim [ … ]`. A
/// `λ {x}.` at the head of a body answers an implicit argument of the signature, as a pattern `{x}`
/// would: unless the λ has a binder of another kind, or a name that is answered already. A name
/// that is not told apart gets a place that stands at no argument, as in [`by_slot`].
fn unfold(
    prog: &Program,
    f: &Function,
    apart: &BTreeSet<Slot>,
    mut point: Point,
    body: TmRef,
    out: &mut Vec<Point>,
) {
    if let Tm::Lam(binders, inner) = f.home.ast.get(body) {
        let named = |b: &LamBinder| match b {
            LamBinder::Implicit { field, name } => {
                let slot = Slot::Named(point.explicit, f.home.text.spelled(field.tok).to_string());
                (!point.args.contains_key(&slot)).then_some((slot, *name))
            }
            _ => None,
        };
        let answered = binders.iter().map(named).collect::<Option<Vec<_>>>();
        // (a name that is told apart, twice in one λ: like one already answered, it ends the rule)
        let once = |all: &Vec<(Slot, TokIx)>| {
            let told = all.iter().filter(|(slot, _)| apart.contains(slot));
            told.clone()
                .all(|(slot, _)| told.clone().filter(|(s, _)| s == slot).count() == 1)
        };
        if let Some(answered) = answered.filter(once) {
            for (slot, name) in answered {
                let place = point.new_place(None);
                if apart.contains(&slot) {
                    point.args.insert(slot, place);
                } else {
                    point.not_read = Some(Why::ImplicitNotToldApart);
                }
                let is_here = Sym::Var {
                    place,
                    rel: Rel::Is,
                };
                point.env.insert(binder(&f.home, name), is_here);
            }
            return unfold(prog, f, apart, point, *inner, out);
        }
    }
    let Tm::Elim {
        scrut: None,
        motives,
        cases,
    } = f.home.ast.get(body)
    else {
        point.roots.push(body);
        out.push(point);
        return;
    };
    point.roots.extend(motives);
    if cases.is_empty() {
        out.push(point);
        return;
    }
    for case in cases {
        let (mut point, mut hypotheses) = (point.clone(), Vec::new());
        let pat = case.pattern();
        let slot = Slot::Explicit(point.explicit);
        let before = point.args.clone();
        let place = point.lay(prog, &f.home, &pat, None, &mut hypotheses);
        point.args.insert(slot.clone(), place);
        point.explicit += 1;
        // (what a hypothesis named deeper than the case's own fields would stand for is not read)
        let direct = |field: &PlaceId| point[*field].parent.map(|(above, _)| above) == Some(place);
        point.names_a_hypothesis |= !hypotheses.iter().all(direct);
        let plain = matches!(&point[place].shape, Shape::Con { fields: Some(f), .. } if !f.indexed);
        let at_this_argument = hypotheses.into_iter().map(|field| Unwritten {
            slot: slot.clone(),
            field,
            kept: plain.then(|| before.clone()),
        });
        point.unwritten.extend(at_this_argument);
        unfold(prog, f, apart, point, case.body, out);
    }
}

// ------------------------------------------------------------------------------ calls

/// How a value stands to the value at a place of the calling point.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rel {
    /// it is that value
    Is,
    /// its size is at most that value's
    AtMost,
    /// its size is strictly smaller
    Below,
}

/// A written term, as far as it can be seen without evaluating anything.
#[derive(Clone, PartialEq, Debug)]
pub enum Sym {
    Var {
        place: PlaceId,
        rel: Rel,
    },
    /// a constructor that is no path constructor, on all its explicit fields
    Con {
        named: Vec<GlobalId>,
        fields: Rc<Fields>,
        args: BTreeMap<Slot, Sym>,
    },
    Tuple(Vec<Sym>),
    /// Read, and any value at all for what the text says: a variable bound by a λ, an argument
    /// left out, a field that does not count of something taken apart by an `elim`, a variable of
    /// the clause around a `where` block.
    Arbitrary,
    /// not read: antt, which evaluates, may know more of it than this reading does
    Unread(Why),
}

impl Sym {
    /// The first part of it that was not read.
    fn unread(&self) -> Option<Why> {
        match self {
            Sym::Unread(why) => Some(*why),
            Sym::Con { args, .. } => args.values().find_map(Sym::unread),
            Sym::Tuple(parts) => parts.iter().find_map(Sym::unread),
            Sym::Var { .. } | Sym::Arbitrary => None,
        }
    }
}

/// A call of a function of the group, from a point.
#[derive(Clone)]
pub struct Call {
    /// the calling point, as an index into [`Group::points`]
    pub from: PointId,
    /// the function called
    pub to: FunctionId,
    /// the arguments written, and what the written types show for one left out or written `_` ([`Walk::left_out`]); any other one left
    /// out is [`Sym::Arbitrary`]
    pub args: BTreeMap<Slot, Sym>,
    /// why some argument was not read, if one was not
    pub unread: Option<Why>,
    /// where it is written; `None` for a hypothesis of an `elim [ … ]` taken apart
    pub written: Option<Span>,
    /// It is a call of a function of a `where` block, from the block's clause or from a later function
    /// of the block. Such a function sees neither the function that its block belongs to nor those
    /// declared with it, so this is no recursion; it is followed all the same.
    pub of_a_helper: bool,
}

/// The data type that the written type `t` of `home` is visibly an application of, with its explicit arguments. Nothing is unfolded.
fn applied_data_type(prog: &Program, home: &Home, t: TmRef) -> Option<(GlobalId, Vec<TmRef>)> {
    let (mut at, mut after) = (t, Vec::new());
    while let Tm::App(f, a) = home.ast.get(at) {
        if let Arg::Explicit(e) = a {
            after.push(*e);
        }
        at = *f;
    }
    after.reverse();
    let (head, holes) = match home.ast.get(at) {
        Tm::Head(head) => (head, Vec::new()),
        Tm::OpApp { op, args, .. } => (op, args.iter().copied().collect::<Option<Vec<_>>>()?),
        _ => return None,
    };
    let sort = match head {
        Head::Global(g, _) => *g,
        Head::Sibling(tok) => *home.text.declared.get(tok)?,
        _ => return None,
    };
    let is_one = prog.table.get(sort).kind == GlobalKind::Sort;
    is_one.then(|| (sort, holes.into_iter().chain(after).collect()))
}

/// The walk over one point's terms that finds its calls.
struct Walk<'a> {
    prog: &'a Program,
    home: &'a Home,
    /// the functions that a call may be of, by the token that declares each
    functions: &'a BTreeMap<TokIx, FunctionId>,
    /// the text's functions, and which of them a global name is
    list: &'a [Function],
    by_global: &'a BTreeMap<GlobalId, FunctionId>,
    /// per function, the places that what is written is sure to stand at ([`told_apart`])
    apart: &'a [BTreeSet<Slot>],
    point: &'a Point,
    from: PointId,
    /// What the variables in scope stand for; one that is not here is `free`. No two
    /// binders of a declaration share an id, so nothing is ever taken out again.
    env: BTreeMap<BinderId, Sym>,
    /// What a variable that is not in `env` stands for: [`Sym::Arbitrary`] in the point's own text, where a λ or the like binds it;
    /// [`Sym::Unread`] in a declaration's text that is read by [`Walk::read_in`].
    free: Sym,
    calls: Vec<Call>,
    /// the nodes at the heads of `calls`
    heads: BTreeSet<u32>,
}

/// The head of an application and what it is applied to.
struct Spine<'a> {
    head: &'a Tm,
    head_node: TmRef,
    /// an operator's holes, `None` where a section leaves one open
    holes: &'a [Option<TmRef>],
    /// the arguments applied after those, in order
    args: Vec<&'a Arg>,
}

impl<'a> Walk<'a> {
    fn spine(&self, t: TmRef) -> Spine<'a> {
        let (mut at, mut args) = (t, Vec::new());
        while let Tm::App(f, a) = self.home.ast.get(at) {
            args.push(a);
            at = *f;
        }
        args.reverse();
        let head = self.home.ast.get(at);
        let holes = match head {
            Tm::OpApp { args, .. } => args.as_slice(),
            _ => &[],
        };
        Spine {
            head,
            head_node: at,
            holes,
            args,
        }
    }

    /// The arguments of `spine` by slot, each with its node, and why some were not read: it is a section
    /// that is applied further, so that it is not read which hole an argument fills (none is given
    /// then); or a name is not among `apart`, as in [`by_slot`] (that one is left out); or an argument is
    /// `_` where `apart` has no explicit place: after a `[φ]`, or past the written telescope. It and the
    /// rest are left out, so that the reading holds however antt counts a `_` there.
    fn slots(
        &self,
        spine: &Spine<'a>,
        apart: &BTreeSet<Slot>,
    ) -> (BTreeMap<Slot, TmRef>, Option<Why>) {
        let (mut out, mut explicit, mut why) = (BTreeMap::new(), 0, None);
        let doubtful = |e: TmRef, k: usize| {
            matches!(self.home.ast.get(e), Tm::Head(Head::Placeholder))
                && !apart.contains(&Slot::Explicit(k))
        };
        for hole in spine.holes {
            match hole {
                Some(e) if doubtful(*e, explicit) => return (out, Some(Why::Blank)),
                Some(e) => {
                    out.insert(Slot::Explicit(explicit), *e);
                }
                None => {}
            }
            explicit += 1;
        }
        let section = spine.holes.iter().any(Option::is_none);
        for arg in &spine.args {
            match arg {
                Arg::Explicit(_) if section => return (BTreeMap::new(), Some(Why::OtherTerm)),
                Arg::Explicit(e) if doubtful(*e, explicit) => return (out, Some(Why::Blank)),
                Arg::Explicit(e) => {
                    out.insert(Slot::Explicit(explicit), *e);
                    explicit += 1;
                }
                Arg::Named(n, e) => {
                    let slot = Slot::Named(explicit, self.home.text.spelled(n.tok).to_string());
                    if apart.contains(&slot) {
                        out.insert(slot, *e);
                    } else {
                        why = Some(Why::ImplicitNotToldApart);
                    }
                }
                Arg::Levels(_) => {}
            }
        }
        (out, why)
    }

    /// The written term `t`.
    fn read(&mut self, t: TmRef) -> Sym {
        match self.home.ast.get(t) {
            Tm::Head(_) | Tm::App(..) | Tm::OpApp { .. } => {}
            Tm::Tuple(parts) => return Sym::Tuple(parts.iter().map(|p| self.read(*p)).collect()),
            Tm::RecordLit(fields) => {
                let parts = by_label(self.home, fields.iter().copied());
                return Sym::Tuple(parts.into_iter().map(|p| self.read(p)).collect());
            }
            Tm::Let { pat, val, body, .. } => {
                self.bind_let(pat, *val);
                return self.read(*body);
            }
            Tm::Dim(Dim::Var(i)) => return self.env.get(i).cloned().unwrap_or(self.free.clone()),
            Tm::Dim(_) | Tm::Numeral(_) => return Sym::Unread(Why::Numeral),
            _ => return Sym::Unread(Why::OtherTerm),
        }
        let spine = self.spine(t);
        let head = match spine.head {
            Tm::Head(h) | Tm::OpApp { op: h, .. } => h,
            _ => return Sym::Unread(Why::OtherTerm),
        };
        let applied = !spine.args.is_empty() || !spine.holes.is_empty();
        let kind = |g: &GlobalId| self.prog.table.get(*g).kind;
        match head {
            Head::Local(x) => match (self.env.get(x), applied) {
                (None, _) => self.free.clone(),
                (Some(value), false) => value.clone(),
                // A field that counts, or what the index equations make equal to one, and is a
                // function: its size is the least bound of its values' sizes.
                (Some(Sym::Var { place, rel }), true) => {
                    let counts = self.point.refined.counts(*place);
                    match rel {
                        Rel::Is if !counts => Sym::Arbitrary,
                        Rel::Is | Rel::AtMost => Sym::Var {
                            place: *place,
                            rel: Rel::AtMost,
                        },
                        Rel::Below => Sym::Var {
                            place: *place,
                            rel: Rel::Below,
                        },
                    }
                }
                (Some(Sym::Arbitrary), true) => Sym::Arbitrary,
                (Some(Sym::Unread(why)), true) => Sym::Unread(*why),
                (Some(_), true) => Sym::Unread(Why::OtherTerm),
            },
            Head::Con(named) => self.constructor(named.clone(), &spine),
            Head::Global(g, _) if matches!(kind(g), GlobalKind::Con { .. }) => {
                self.constructor(vec![*g], &spine)
            }
            // a `pattern abbrev`, applied to all its arguments, is what its clause writes
            Head::Global(g, _)
                if self.prog.table.patterns.contains(g)
                    && let Some(def) = self.prog.defs.get(g)
                    && let Some((names, body)) = def.under_its_binders()
                    && let (given, None) = self.slots(&spine, &BTreeSet::new())
                    && given.len() == names.len() =>
            {
                let names = names.into_iter().map(|x| binder(&def.home, x));
                let env = names
                    .zip(given.into_values().map(|e| self.read(e)))
                    .collect();
                self.read_in(&def.home, env, body)
            }
            Head::Sibling(tok) => match self.home.text.declared.get(tok) {
                Some(g) if matches!(kind(g), GlobalKind::Con { .. }) => {
                    self.constructor(vec![*g], &spine)
                }
                _ => Sym::Unread(Why::Conversion),
            },
            Head::Hole { .. } | Head::Placeholder => Sym::Unread(Why::Blank),
            Head::Global(..) | Head::FromOutside(_) | Head::Where(_) | Head::Derived(_) => {
                Sym::Unread(Why::Conversion)
            }
            Head::Opened { .. } | Head::ProjOf { .. } => Sym::Unread(Why::OtherTerm),
        }
    }

    fn constructor(&mut self, mut named: Vec<GlobalId>, spine: &Spine<'a>) -> Sym {
        named.sort();
        let Some(fields) = fields_of(self.prog, &named) else {
            return Sym::Unread(Why::ConstructorNotRead);
        };
        if fields.path {
            return Sym::Unread(Why::PathConstructor);
        }
        let (slots, why) = self.slots(spine, &fields.named);
        if let Some(why) = why {
            return Sym::Unread(why);
        }
        // (applied to fewer it is a function, and to more it is ill-typed)
        let explicit = |s: &&Slot| matches!(s, Slot::Explicit(_));
        if slots.keys().filter(explicit).count() != fields.explicit {
            return Sym::Unread(Why::OtherTerm);
        }
        let args = (slots.into_iter())
            .map(|(slot, e)| (slot, self.read(e)))
            .collect();
        Sym::Con {
            named,
            fields,
            args,
        }
    }

    fn bind_let(&mut self, pat: &LetPat, val: TmRef) {
        let value = self.read(val);
        match pat {
            LetPat::Name(x) | LetPat::Instance(x) | LetPat::Arguments(x) => {
                self.env.insert(binder(self.home, *x), value);
            }
            LetPat::Tuple(parts) => self.bind_tuple(parts, value),
            // (a projection by a label, which is not read)
            LetPat::Record(_, parts) => self.bind_tuple(parts, Sym::Unread(Why::OtherTerm)),
        }
    }

    fn bind_tuple(&mut self, parts: &[TuplePat], value: Sym) {
        // (a component of something that is no written tuple: a projection, which is not read)
        let component = |k: usize| match &value {
            Sym::Tuple(values) if values.len() == parts.len() => values[k].clone(),
            Sym::Unread(why) => Sym::Unread(*why),
            _ => Sym::Unread(Why::OtherTerm),
        };
        for (k, part) in parts.iter().enumerate() {
            match part {
                TuplePat::Name(x) => {
                    self.env.insert(binder(self.home, *x), component(k));
                }
                TuplePat::Anon(_) => {}
                TuplePat::Tuple(inner) => self.bind_tuple(inner, component(k)),
                TuplePat::Record(_, inner) => {
                    self.bind_tuple(inner, Sym::Unread(Why::OtherTerm));
                }
            }
        }
    }

    /// Bind the variables of a pattern of a case of an `elim` expression. `whole` is what is known of the
    /// value that the pattern matches. An `elim` whose cases name hypotheses runs its cases on every
    /// value reached from the scrutinee through fields that count, so what is said here holds of all
    /// of those: such a field is below whatever the scrutinee is bounded by, and of any other field
    /// nothing is known.
    fn bind_case(&mut self, pat: &Pat, whole: Sym) {
        match pat {
            Pat::Anon(_) => {}
            Pat::Var(x) | Pat::Hyp(x, _) => {
                self.env.insert(binder(self.home, *x), whole);
            }
            Pat::Tuple(parts) | Pat::Record(.., parts) => {
                parts.iter().for_each(|p| self.bind_case(p, Sym::Arbitrary));
            }
            Pat::Con { con, pats, .. } => {
                let fields = fields_of(self.prog, &constructors(self.home, con));
                let none = BTreeSet::new();
                let apart = fields.as_ref().map_or(&none, |f| &f.named);
                for (slot, p) in by_slot(self.home, pats, apart) {
                    let counts =
                        |f: &Rc<Fields>| slot.as_ref().is_some_and(|s| f.recursive.contains(s));
                    let counts = fields.as_ref().is_some_and(counts);
                    let field = match &whole {
                        Sym::Var { place, .. } if counts => Sym::Var {
                            place: *place,
                            rel: Rel::Below,
                        },
                        _ => Sym::Arbitrary,
                    };
                    self.bind_case(p, field);
                }
            }
        }
    }

    /// The written term `t` of another text, `home`, whose variables stand for `env`.
    fn read_in(&self, home: &Home, env: BTreeMap<BinderId, Sym>, t: TmRef) -> Sym {
        let mut there = Walk {
            home,
            env,
            free: Sym::Unread(Why::ImplicitLeftOut),
            calls: Vec::new(),
            heads: BTreeSet::new(),
            ..*self
        };
        there.read(t)
    }

    /// The written type `ty` of `home`, whose variables stand for `env`, if it is visibly a data type applied: the data type, and its
    /// explicit arguments.
    fn data_type_in(
        &self,
        home: &Home,
        env: &BTreeMap<BinderId, Sym>,
        ty: TmRef,
    ) -> Option<(GlobalId, Vec<Sym>)> {
        let (sort, written) = applied_data_type(self.prog, home, ty)?;
        let values = written
            .into_iter()
            .map(|t| self.read_in(home, env.clone(), t));
        Some((sort, values.collect()))
    }

    /// What the places of the telescope `places` of `home` stand for, where `given` are the terms of this walk's text that are written at
    /// its slots. A place at which nothing is written is not bound: antt has filled it in, and it is not read.
    fn bound_to(
        &mut self,
        home: &Home,
        places: &[Written],
        apart: &BTreeSet<Slot>,
        given: &BTreeMap<Slot, TmRef>,
    ) -> BTreeMap<BinderId, Sym> {
        let mut env = BTreeMap::new();
