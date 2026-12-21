// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proofs as they are noted: a graph that outlasts the cases, and is written as a term only once the goal is proved (write.rs).

use super::Search;
use super::sets::Sets;
use super::terms::N;
use crate::omega::kit::K;
use crate::omega::write::Ex;
use antt_values::{ConId, Labels, Map, Name, Tm, Val};
use std::rc::Rc;

/// A proof, or any other term.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct P(pub u32);

/// A variable that the search has bound.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct V(pub u32);

/// A place where variables are bound: a case, or a run of the goal's binders. An inner one has the greater number.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Under(pub u32);

/// The places whose variables a term names: the number of a set (sets.rs). 0 is the empty one.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Needs(u32);

pub struct Var {
    pub level: u32,
    pub val: Val,
    pub ty: Val,
    pub name: Name,
    pub is: Bound,
    pub needs: Needs,
}

#[derive(Clone, Copy)]
pub enum Bound {
    Binder,
    /// It stands for this term, of which the search knows the type alone.
    For(P),
}

/// The type of a term, as far as it is at hand.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Of {
    /// a path at the type of its ends
    Path(N, N),
    Type(Val),
    Untold,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Pf {
    Term(N),
    /// a value with its type, which is `NONE` if the value tells it or is itself a type
    Val(Val, Val),
    /// a term of the context in which the search began
    Tm(Tm),
    App(P, Rc<[P]>),
    Proj(P, Name),
    Rec(Labels, Rc<[P]>),
    Con(ConId, Rc<[P]>),
    Lam(Under, Rc<[V]>, P),
    Refl(N),
    /// a path, noted with its ends
    At(P, N, N),
    Sym(P),
    Trans(Rc<[P]>),
    /// A path from the first term, which has these paths in place of its parts at these places. Each begins at its part, and the whole
    /// ends in what converts with the second term.
    Along(N, Rc<[(u32, P)]>, N),
    /// A path by its body, a term of the context of this depth, then a variable for each path, then the dimension; with the search's
    /// variables that it names.
    Line(Tm, u32, Rc<[V]>, Rc<[P]>),
    /// From a path between two values of one constructor: the path between their fields at this position.
    Field(P, u32),
    /// From a path between values of two constructors, or two numerals: ⊥.
    Apart(P),
    /// An element moved along a path of types.
    Moved(P, P),
    /// From an element of this empty type, one of that type.
    Absurd(P, Val, Val),
    Cases(Rc<Cases>),
    /// ⊥, from these facts and the refutation that numbers.rs keeps under this number
    Refuted(u32, Rc<[P]>),
    /// two numbers that are equal once both are multiplied out
    Same(Ex, Ex),
}

/// The eliminator of `ty` at `on`, into a goal that does not name it.
#[derive(PartialEq, Eq, Hash, Debug)]
pub struct Cases {
    pub on: P,
    pub ty: Val,
    pub goal: Val,
    /// one for each constructor of the sort
    pub each: Vec<Case>,
}

#[derive(PartialEq, Eq, Hash, Debug)]
pub struct Case {
    pub under: Under,
    pub fields: Vec<V>,
    /// proofs that the indices are the constructor's, if the type has any and the case knows of them
    pub indices: Vec<V>,
    /// the proof that `on` is the constructor at the fields
    pub is: Option<V>,
    pub body: P,
}

impl Pf {
    /// How many parts it lists.
    fn size(&self) -> u64 {
        let it = match self {
            Pf::App(_, all) | Pf::Rec(_, all) | Pf::Con(_, all) => all.len(),
            Pf::Trans(all) | Pf::Refuted(_, all) | Pf::Line(.., all) => all.len(),
            Pf::Lam(_, all, _) => all.len(),
            Pf::Along(_, all, _) => all.len(),
            Pf::Cases(it) => it.each.iter().map(|it| 4 + it.fields.len()).sum(),
            _ => 0,
        };
        it as u64
    }
}

pub struct Row {
    pub is: Pf,
    pub of: Of,
    pub needs: Needs,
}

#[derive(Default)]
pub struct Proofs {
    pub rows: Vec<Row>,
    known: Map<Pf, P>,
    pub vars: Vec<Var>,
    /// by level and binder
    pub var_at: Map<(u32, u32), V>,
    named: Map<P, V>,
    /// the values of rows that the text could write: its terms, their fields and their calls
    valued: Map<P, Val>,
    places: u32,
    pub sets: Sets,
    /// a depth above the levels of all variables
    pub deepest: u32,
}

impl Proofs {
    pub fn bytes(&self) -> usize {
        self.rows.len() * 200 + self.vars.len() * 100 + self.sets.bytes()
    }

    pub fn row(&self, p: P) -> &Row {
        &self.rows[p.0 as usize]
    }

    pub fn var(&self, x: V) -> &Var {
        &self.vars[x.0 as usize]
    }

    /// The innermost first.
    pub fn places(&self, it: Needs) -> impl Iterator<Item = Under> {
        self.sets.members(it.0).map(Under)
    }

    pub fn has(&self, it: Needs, place: Under) -> bool {
        self.places(it).find(|&it| it <= place) == Some(place)
    }

    pub fn names(&self, p: P, place: Under) -> bool {
        self.has(self.row(p).needs, place)
    }

    pub fn both(&mut self, a: Needs, b: Needs) -> Needs {
        Needs(self.sets.both(a.0, b.0))
    }

    fn without(&mut self, a: Needs, place: Under) -> Needs {
        Needs(self.sets.without(a.0, place.0))
    }
}

impl Search<'_, '_, '_> {
    /// Notes a proof. Equal ones share a row, and the type that was first given stands, unless the term may have several.
    pub fn pf(&mut self, mut is: Pf, of: Of) -> P {
        let size = is.size();
        while let Some(&known) = self.proofs.known.get(&is)
            && (!matches!(is, Pf::Rec(..) | Pf::Con(..)) || self.proofs.row(known).of == of)
        {
            self.toil(1 + size / 8);
            // (a path that was noted without these ends is noted again with them)
            match of {
                Of::Path(a, b) if self.proofs.row(known).of != of => is = Pf::At(known, a, b),
                _ => return known,
            }
        }
        self.toil(8 + size);
        let needs = self.needed_by(&is);
        let needs = match of {
            Of::Path(a, b) => self.with_terms(needs, &[a, b]),
            Of::Type(ty) => self.with_values(needs, &[ty]),
            Of::Untold => needs,
        };
        let it = P(self.proofs.rows.len() as u32);
        self.proofs.known.insert(is.clone(), it);
        self.proofs.rows.push(Row { is, of, needs });
        it
    }

    fn with_terms(&mut self, needs: Needs, all: &[N]) -> Needs {
        (all.iter()).fold(needs, |it, &n| {
            let more = self.needs(n);
            self.proofs.both(it, more)
        })
    }

    fn with_values(&mut self, needs: Needs, all: &[Val]) -> Needs {
        (all.iter()).fold(needs, |it, &v| {
            let more = self.needs_of(v);
            self.proofs.both(it, more)
        })
    }

    fn with_proofs(&mut self, needs: Needs, all: impl IntoIterator<Item = P>) -> Needs {
        let proofs = &mut self.proofs;
        (all.into_iter()).fold(needs, |it, p| proofs.both(it, proofs.row(p).needs))
    }

    fn needed_by(&mut self, is: &Pf) -> Needs {
        let none = Needs::default();
        let own = match is {
            Pf::Term(n) | Pf::Refl(n) => self.needs(*n),
            Pf::Val(a, b) | Pf::Absurd(_, a, b) => self.with_values(none, &[*a, *b]),
            Pf::Lam(under, vars, body) => return self.bound(*under, vars, *body),
            Pf::Along(a, _, b) => self.with_terms(none, &[*a, *b]),
            Pf::Line(_, _, named, _) => {
