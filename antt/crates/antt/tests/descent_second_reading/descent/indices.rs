// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a match on an indexed data type makes equal: the index equations of a point, as the text gives
//! them ([`read`]), and what follows from them for the sizes at its places ([`solve`]). The header of
//! main.rs states the equations, what is derived from them and why that is sound.
//!
//! Nothing here is evaluated, but in a type: a definition of one clause whose patterns are all variables is
//! replaced by its body (up to eight, one inside another), as `coverage_second_reading` does. A written term is read as far as
//! it is visibly a variable, a constructor that is no path constructor on all its explicit fields, or a
//! tuple. Anything else is a value of which nothing is known, each occurrence its own.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use antt_elab::ast::{Arg, ArgPat, Binder, BinderId, GlobalId, Head, Pat, Tm, TmRef};
use antt_elab::scope::GlobalKind;

use super::{Arc, Fields, PlaceId, Point, Shape, Slot, binder, fields_of};
use crate::decide::{Home, Place as Written, Program, Takes, telescope};
use crate::read::Function;

// ------------------------------------------------------------------------------ the equations

/// A side of an index equation, or a part of one.
#[derive(Clone, Debug)]
pub enum Ix {
    /// the value at a place of the point
    Place(PlaceId),
    /// A value that the patterns do not show, by its number: an argument or a field for which no pattern
    /// is written, a variable bound outside the function, a term that is not read.
    Hidden(usize),
    /// a constructor that is no path constructor, on all its explicit fields
    Con {
        con: GlobalId,
        fields: Rc<Fields>,
        args: BTreeMap<Slot, Ix>,
    },
    Tuple(Vec<Ix>),
}

/// The index equations of one point.
#[derive(Clone, Default)]
pub struct Equations {
    pub equations: Vec<(Ix, Ix)>,
    /// how many hidden values they speak of
    pub hidden: usize,
    /// Which constructor the pattern at a place means, where its declared type says so or the name
    /// stands for one only.
    pub chosen: BTreeMap<PlaceId, GlobalId>,
    /// Some equation of the point is not read, or not whole: antt, which evaluates, may know of more
    /// that the match makes equal.
    pub not_whole: bool,
}

/// What the variables of one declaration's written types stand for.
#[derive(Clone)]
struct Scope {
    home: Rc<Home>,
    env: BTreeMap<BinderId, Ix>,
    /// It is the signature of the function being read, where a variable that is bound outside stands
    /// for one value. In a data declaration such a variable is a parameter of a `mod _` block, which
    /// each use from outside gives anew.
    of_the_function: bool,
}

impl Scope {
    fn bind(&mut self, name: Option<antt_elab::token::TokIx>, value: Ix) {
        if let Some(name) = name {
            self.env.insert(binder(&self.home, name), value);
        }
    }
}

/// A written type, as far as it is read.
enum Ty {
    /// a data type applied: a value for each of its own parameters and for each index
    Data {
        sort: GlobalId,
        params: Vec<Ix>,
        indices: Vec<Ix>,
        /// How many explicit arguments stand before those: the parameters of a `mod _` block that
        /// the data type is declared in, seen from outside the block.
        before: usize,
    },
    /// a `×` type; each component's type is read when a tuple pattern takes it apart
    Product(Scope, Vec<Binder>),
    Unknown,
}

/// The places of a written telescope, each with the slot that a pattern written for it stands at; `None`
/// for a proof, and for an implicit place that has no name or is not among `apart` ([`super::told_apart`]).
pub(super) fn slotted<'p>(
    places: &'p [Written],
    apart: &BTreeSet<Slot>,
) -> Vec<(Option<Slot>, &'p Written)> {
    let mut explicit = 0;
    let slot = |place: &'p Written| {
        let slot = match (place.takes, &place.spelled) {
            (Takes::Positional, _) => {
                explicit += 1;
                Some(Slot::Explicit(explicit - 1))
            }
            (Takes::ByName, Some(name)) => {
                Some(Slot::Named(explicit, name.clone())).filter(|slot| apart.contains(slot))
            }
            (Takes::ByName, None) | (Takes::Nothing, _) => None,
        };
        (slot, place)
    };
    places.iter().map(slot).collect()
}

/// The head of an application and what it is applied to: an operator's holes, then the arguments.
struct Applied<'a> {
    head: &'a Head,
    holes: &'a [Option<TmRef>],
    args: Vec<&'a Arg>,
}

fn applied(home: &Home, t: TmRef) -> Option<Applied<'_>> {
    let (mut at, mut args) = (t, Vec::new());
    while let Tm::App(f, a) = home.ast.get(at) {
        args.push(a);
        at = *f;
    }
    args.reverse();
    let none: &[Option<TmRef>] = &[];
    let (head, holes) = match home.ast.get(at) {
        Tm::Head(head) => (head, none),
        Tm::OpApp { op, args, .. } => (op, args.as_slice()),
        _ => return None,
    };
    Some(Applied { head, holes, args })
}

impl Applied<'_> {
    /// The explicit arguments in order; `None` for a section.
    fn explicit(&self) -> Option<Vec<TmRef>> {
        let holes = self.holes.iter().copied().collect::<Option<Vec<TmRef>>>()?;
        let after = self.args.iter().filter_map(|a| match a {
            Arg::Explicit(e) => Some(*e),
            Arg::Named(..) | Arg::Levels(_) => None,
        });
        Some(holes.into_iter().chain(after).collect())
    }
}

/// The reading of one point's equations.
struct Reading<'a> {
    prog: &'a Program,
    point: &'a Point,
    /// the parameters of the `mod _` blocks that the function stands in
    module_parameters: BTreeSet<BinderId>,
    /// the variables bound outside the function that its signature mentions
    outer: BTreeMap<BinderId, usize>,
    /// the hidden values of which antt may know more than that they are some value
    unread: BTreeSet<usize>,
    /// the places whose pattern has been met
    met: BTreeSet<PlaceId>,
    out: Equations,
}

impl Reading<'_> {
    /// A value of which the text says nothing and antt knows nothing either: it is what the
    /// equations make it.
    fn free(&mut self) -> Ix {
        self.out.hidden += 1;
        Ix::Hidden(self.out.hidden - 1)
    }

    /// A value that the text gives and this reading does not read.
    fn unread(&mut self) -> Ix {
        self.unread.insert(self.out.hidden);
        self.free()
    }

    fn kind(&self, g: GlobalId) -> GlobalKind {
        self.prog.table.get(g).kind
    }

    /// The global that `head` names, if it names one.
    fn global(&self, home: &Home, head: &Head) -> Option<GlobalId> {
        match head {
            Head::Global(g, _) => Some(*g),
            Head::Sibling(tok) => home.text.declared.get(tok).copied(),
            _ => None,
        }
    }

    /// The data type at the head of the written type `t`.
    fn sort_at_the_head(&self, home: &Home, t: TmRef) -> Option<GlobalId> {
        let g = self.global(home, applied(home, t)?.head)?;
        (self.kind(g) == GlobalKind::Sort).then_some(g)
    }

    /// Which of the constructors `named` is meant at a type whose data type is `want`; where that is not
    /// read, the only one there is.
    fn choose(&self, named: &[GlobalId], want: Option<GlobalId>) -> Option<GlobalId> {
        let of = |c: &&GlobalId| self.prog.cons.get(c).map(|k| k.sort) == want;
        match (want, named) {
            (Some(_), _) => named.iter().find(of).copied(),
            (None, [one]) => Some(*one),
            (None, _) => None,
        }
    }

    /// The written term `t`, which stands at a type whose data type is `want`, if that is read.
    fn term(&mut self, scope: &Scope, t: TmRef, want: Option<GlobalId>) -> Ix {
        let (prog, home) = (self.prog, Rc::clone(&scope.home));
        if let Tm::Tuple(parts) = home.ast.get(t) {
            let parts = parts.iter().map(|p| self.term(scope, *p, None));
            return Ix::Tuple(parts.collect());
        }
        let Some(spine) = applied(&home, t) else {
            return self.unread();
        };
        let named = match spine.head {
            Head::Local(x) if spine.holes.is_empty() && spine.args.is_empty() => {
                return self.variable(scope, *x);
            }
            Head::Con(named) => named.clone(),
            head => match self.global(&home, head) {
                Some(g) if matches!(self.kind(g), GlobalKind::Con { .. }) => vec![g],
                _ => return self.unread(),
            },
        };
        let read = self.choose(&named, want).and_then(|con| {
            let fields = fields_of(prog, &[con]).filter(|f| !f.path)?;
            let explicit = spine.explicit().filter(|e| e.len() == fields.explicit)?;
            Some((con, prog.cons.get(&con)?, fields, explicit))
        });
        let Some((con, decl, fields, explicit)) = read else {
            return self.unread();
        };
        // the implicit fields that are written, each by the slot at which it is written
        let (mut by_name, mut before) = (BTreeMap::new(), spine.holes.len());
        for arg in &spine.args {
            match arg {
                Arg::Explicit(_) => before += 1,
                Arg::Named(n, e) => {
                    let slot = Slot::Named(before, home.text.spelled(n.tok).to_string());
                    if !fields.named.contains(&slot) {
                        return self.unread();
                    }
                    by_name.insert(slot, *e);
                }
                Arg::Levels(_) => {}
            }
        }
        let sort_home = Rc::clone(&prog.sorts[&decl.sort].home);
        let mut args = BTreeMap::new();
        for (slot, field) in slotted(&decl.fields, &fields.named) {
            let Some(slot) = slot else { continue };
            let want = field
                .ty
                .and_then(|ty| self.sort_at_the_head(&sort_home, ty));
            let written = match &slot {
                Slot::Explicit(k) => Some(explicit[*k]),
                Slot::Named(..) => by_name.get(&slot).copied(),
            };
            // (an implicit field left out of a TERM is something that antt has filled in)
            let value = match written {
                Some(e) => self.term(scope, e, want),
                None => self.unread(),
            };
            args.insert(slot, value);
        }
        Ix::Con { con, fields, args }
    }

    fn variable(&mut self, scope: &Scope, x: BinderId) -> Ix {
        if let Some(value) = scope.env.get(&x) {
            return value.clone();
        }
        if !scope.of_the_function {
            return self.unread();
        }
        if let Some(known) = self.outer.get(&x) {
            return Ix::Hidden(*known);
        }
        // (a variable of the clause around a `where` block: that clause's matches may have determined it)
        let value = match self.module_parameters.contains(&x) {
            true => self.free(),
            false => self.unread(),
        };
        if let Ix::Hidden(k) = value {
            self.outer.insert(x, k);
        }
        value
    }

    /// The written type `t`.
    fn ty(&mut self, scope: &Scope, t: TmRef) -> Ty {
        self.ty_within(scope, t, 8)
    }

    /// … through at most `unfoldings` definitions, one inside another.
    fn ty_within(&mut self, scope: &Scope, t: TmRef, unfoldings: u8) -> Ty {
        let (prog, home) = (self.prog, Rc::clone(&scope.home));
        if let Tm::Times(binders) = home.ast.get(t) {
            return Ty::Product(scope.clone(), binders.clone());
        }
        let named = applied(&home, t).and_then(|spine| {
            let explicit = spine.explicit()?;
            Some((self.global(&home, spine.head)?, spine, explicit))
        });
        let Some((sort, spine, explicit)) = named else {
            return Ty::Unknown;
        };
        // A definition of one clause whose patterns are all variables, applied to exactly what the clause
        // takes, is its body. (An implicit argument of it is not looked for.)
        if let (Some(def), Some(left)) = (prog.defs.get(&sort), unfoldings.checked_sub(1)) {
            let mut body = Scope {
                home: Rc::clone(&def.home),
                env: BTreeMap::new(),
                of_the_function: false,
            };
            let mut given = explicit.iter();
            for pat in &def.pats {
                let (value, pat) = match pat {
                    ArgPat::Explicit(pat) => match given.next() {
                        Some(e) => (self.term(scope, *e, None), pat),
                        None => return Ty::Unknown,
                    },
                    ArgPat::Named(_, pat) => (self.unread(), pat),
                };
                match pat {
                    Pat::Var(x) => body.bind(Some(*x), value),
                    Pat::Anon(_) => {}
                    Pat::Hyp(..) | Pat::Tuple(_) | Pat::Record(..) | Pat::Con { .. } => {
                        return Ty::Unknown;
                    }
                }
            }
            return match given.next() {
                Some(_) => Ty::Unknown,
                None => self.ty_within(&body, def.body, left),
            };
        }
        let Some(decl) = prog.sorts.get(&sort) else {
            return Ty::Unknown;
        };
        let positional = |p: &&Written| p.takes == Takes::Positional;
        let own = decl.params.iter().filter(positional).count();
        let Some(before) = explicit.len().checked_sub(own + decl.indices.len()) else {
            return Ty::Unknown;
        };
        if decl.indices.iter().filter(positional).count() != decl.indices.len() {
            return Ty::Unknown;
        }
        let mut written = explicit[before..].iter();
        let mut values = Vec::new();
        for place in decl.params.iter().chain(&decl.indices) {
            let want = place
                .ty
                .and_then(|ty| self.sort_at_the_head(&decl.home, ty));
            let given = match (place.takes, &place.spelled) {
                (Takes::Positional, _) => written.next().copied(),
                (Takes::ByName, Some(name)) => spine.args.iter().find_map(|a| match a {
                    Arg::Named(n, e) if home.text.spelled(n.tok) == name => Some(*e),
                    _ => None,
                }),
                _ => None,
            };
            values.push(match given {
                Some(e) => self.term(scope, e, want),
                None => self.unread(),
            });
        }
        let indices = values.split_off(decl.params.len());
        Ty::Data {
            sort,
            params: values,
            indices,
            before,
        }
    }

    /// The equations of the pattern at `place`, whose declared type is `ty`, and of the patterns beneath it.
    fn pattern(&mut self, place: PlaceId, ty: Ty) {
        let (prog, point) = (self.prog, self.point);
        self.met.insert(place);
        let (named, fields, written) = match &point[place].shape {
            Shape::Any => return,
            Shape::Tuple(parts) => {
                match ty {
                    Ty::Product(mut scope, binders) if binders.len() == parts.len() => {
                        for (part, b) in parts.iter().zip(&binders) {
                            let of_the_part = self.ty(&scope, b.ty);
                            self.pattern(*part, of_the_part);
                            scope.bind(b.name, Ix::Place(*part));
                        }
                    }
                    _ => parts.iter().for_each(|p| self.pattern(*p, Ty::Unknown)),
                }
                return;
            }
            Shape::Con {
                named,
                fields,
                written,
            } => (named, fields, written),
        };
        let (want, wanted) = match ty {
            Ty::Data {
                sort,
                params,
                indices,
                ..
            } => (Some(sort), Some((params, indices))),
            Ty::Product(..) | Ty::Unknown => (None, None),
        };
        let read = self.choose(named, want).and_then(|con| {
            let own = fields_of(prog, &[con]).filter(|f| !f.path)?;
            Some((con, prog.cons.get(&con)?, own))
        });
        let Some((con, decl, own)) = read else {
            // (which constructor it is, or what a path constructor's indices say, is not read)
            self.out.not_whole |= fields.as_ref().is_none_or(|f| f.indexed);
            (written.values()).for_each(|p| self.pattern(*p, Ty::Unknown));
            return;
        };
        self.out.chosen.insert(place, con);
        let sort = &prog.sorts[&decl.sort];
        let mut scope = Scope {
            home: Rc::clone(&sort.home),
            env: BTreeMap::new(),
            of_the_function: false,
        };
        let (params, wanted) = match wanted {
            Some((params, indices)) => (params, Some(indices)),
            None => (sort.params.iter().map(|_| self.unread()).collect(), None),
        };
        for (param, value) in sort.params.iter().zip(params) {
            scope.bind(param.name, value);
        }
        let mut beneath = Vec::new();
        for (slot, field) in slotted(&decl.fields, &own.named) {
            let at = slot.and_then(|slot| written.get(&slot)).copied();
            if let Some(at) = at {
                let plain = matches!(point[at].shape, Shape::Any);
                let of_the_field = match field.ty.filter(|_| !plain) {
                    Some(ty) => self.ty(&scope, ty),
                    None => Ty::Unknown,
                };
                beneath.push((at, of_the_field));
            }
            let value = at.map_or_else(|| self.free(), Ix::Place);
            scope.bind(field.name, value);
        }
        if !sort.indices.is_empty() {
            match (self.ty(&scope, decl.target), wanted) {
                (
                    Ty::Data {
                        sort: same,
                        indices: declared,
                        before: 0,
                        ..
                    },
                    Some(wanted),
                ) if same == decl.sort && declared.len() == wanted.len() => {
                    self.out.equations.extend(declared.into_iter().zip(wanted));
                }
                _ => self.out.not_whole = true,
            }
        }
        for (at, of_the_field) in beneath {
            self.pattern(at, of_the_field);
        }
        // (a field written by a name that another constructor of the same spelling has)
        for at in written
            .values()
            .filter(|at| !self.met.contains(at))
            .collect::<Vec<_>>()
        {
            self.pattern(*at, Ty::Unknown);
        }
    }
}

/// Whether `ix` holds one of the hidden values `among`.
fn holds(ix: &Ix, among: &BTreeSet<usize>) -> bool {
    match ix {
        Ix::Place(_) => false,
        Ix::Hidden(k) => among.contains(k),
        Ix::Con { args, .. } => args.values().any(|a| holds(a, among)),
        Ix::Tuple(parts) => parts.iter().any(|p| holds(p, among)),
    }
}

/// The index equations of `point`, a point of `f`, whose written patterns are sure to stand at the places
/// `apart` of its signature ([`super::told_apart`]).
