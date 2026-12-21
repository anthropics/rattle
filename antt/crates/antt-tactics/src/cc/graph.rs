// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The terms in sight, each at its type, with their parts.
//!
//! All are terms of one context, well typed and with no names of binders, so that two which are written alike are one node of the store.

use super::Cc;
use super::shares::Bound;
use antt_values::{ConId, FIELDS, Labels, Lenv, Levels, Map, Name, Node, Set, Tag, Tm, Val, View};

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Id(pub u32);

impl Id {
    /// in the place of a part that is still being read
    pub const NONE: Id = Id(u32::MAX);

    pub fn ix(self) -> usize {
        self.0 as usize
    }
}

/// The steps for a type while the cheap means last.
const AT_A_GLANCE: u64 = 2_000;

/// How a term is built of its parts.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    /// a function and one argument
    App,
    Proj(Name),
    Con(ConId),
    Rec(Labels),
    /// An eliminator at its parameters, motives and methods. The λs that bind what it hands over belong to the shape, which has stars for the others.
    Cases(Tm),
    /// no parts
    Whole,
}

impl Shape {
    /// Two words that terms share if they have one shape.
    pub fn words(self, term: Tm) -> [u32; 2] {
        match self {
            Shape::App => [0, 0],
            Shape::Proj(label) => [1, label.0],
            Shape::Con(c) => [2, c.0],
            Shape::Rec(labels) => [3, labels.0],
            Shape::Cases(it) => [4, it.0],
            Shape::Whole => [5, term.0],
        }
    }
}

/// What is applied or projected, under all.
#[derive(Clone, Copy, PartialEq)]
pub enum Root {
    /// a definition that unfolds, or a native operation
    Call,
    Match,
    Rigid,
}

/// Where a term stands, which gives the type of one that does not tell it.
#[derive(Clone, Copy)]
pub enum Place {
    At(Val),
    /// the argument of this function
    ArgumentOf(Id),
    /// the part of this number
    PartOf(Id, u32),
    /// applied or projected
    Head,
}

#[derive(Clone)]
pub struct Term {
    pub term: Tm,
    pub shape: Shape,
    parts: [u32; 2],
    /// its type follows from the term
    pub tells: bool,
    place: Place,
    /// `NONE`: not asked yet; `DEAD`: not to be had
    ty: Val,
    val: Val,
    /// the type of one that does not tell it, as a term in sight, once it was wanted
    pub of: Option<Id>,
    /// it stands as a side, an argument or a field
    pub whole: bool,
    /// its normal form, once that was read
    pub normal: Option<Id>,
    /// it was met in a type alone, and is not computed
    aside: bool,
    /// a definition may unfold in it
    pub may_compute: bool,
    /// The variables, as a term's mask has them, that it names where congruence does not reach; `None` if it has no such place.
    pub hides: Option<u64>,
    pub root: Root,
}

#[derive(Clone, Default)]
pub struct Graph {
    terms: Vec<Term>,
    parts: Vec<Id>,
    /// the first term of each spelling, and the others by their types
    spelled: Map<Tm, Id>,
    at_types: Map<(Tm, Id), Id>,
    /// the types that were read, by their values
    types: Map<Val, Id>,
    /// of pairs of them, whether they convert
    compared: Map<[Id; 2], bool>,
    /// those whose normal forms are too long to read
    pub too_long: Set<Id>,
    /// pairs of terms that are built alike, at types that were not seen to be one
    pub at_two_types: Vec<[Id; 2]>,
    /// pairs of terms whose types took long to read, and these types
    long_types: Vec<[Id; 2]>,
    glanced_at: Set<[Id; 2]>,
    /// the terms that may be computed, each after its parts
    pub order: Vec<Id>,
}

impl std::ops::Index<Id> for Graph {
    type Output = Term;

    fn index(&self, n: Id) -> &Term {
        &self.terms[n.ix()]
    }
}

impl std::ops::IndexMut<Id> for Graph {
    fn index_mut(&mut self, n: Id) -> &mut Term {
        &mut self.terms[n.ix()]
    }
}

impl Graph {
    pub fn ids(&self) -> impl Iterator<Item = Id> + use<> {
        (0..self.terms.len() as u32).map(Id)
    }

    pub fn len(&self) -> usize {
        self.terms.len()
    }

    pub fn parts(&self, n: Id) -> &[Id] {
        let [from, to] = self[n].parts;
        &self.parts[from as usize..to as usize]
    }

    /// Whether a term of this spelling is in sight.
    pub fn has(&self, t: Tm) -> bool {
        self.spelled.contains_key(&t)
    }

    /// A constructor's application, a literal or a record value.
    pub fn is_built(&self, n: Id) -> bool {
        matches!(self[n].shape, Shape::Con(_) | Shape::Rec(_)) || self.is_literal(n)
    }

    pub fn is_literal(&self, n: Id) -> bool {
        self[n].shape == Shape::Whole && antt_values::Machine::is_literal(self[n].val)
    }
}

/// How a term is taken in.
#[derive(Clone, Copy, PartialEq)]
pub enum Met {
    /// as it is written, or as far as it has been computed
    Written,
    /// it is a normal form, and so are its parts
    Normal,
    /// in a type
    InAType,
}

impl Cc<'_, '_, '_> {
    /// The value, of this type, as it is written, with its calls folded.
    pub fn written(&mut self, v: Val, ty: Val) -> Tm {
        self.tc.normal(self.cx, v, ty, false).unwrap_or_else(|| {
            let t = self.tc.m.quote_at(self.cx, v, ty);
            self.tc.unnamed(t)
        })
    }

    /// The same, taken into sight.
    pub fn read(&mut self, v: Val, ty: Val) -> Id {
        let named = self.tc.evaluated(self.cx, v, ty);
        let named = named.unwrap_or_else(|| self.tc.m.quote_at(self.cx, v, ty));
        let t = self.tc.unnamed(named);
        self.named.extend((t != named).then_some([t, named]));
        self.take(t, Place::At(ty), Met::Written)
    }

    /// Takes a term into sight, with its parts. It has to be well typed, and to have no names of binders.
    pub fn take(&mut self, t: Tm, place: Place, met: Met) -> Id {
        self.tc.m.meter.probe();
        let mut open = match self.begin(t, place, met) {
            Ok(known) => return known,
            Err(new) => vec![(new, 0)],
        };
        loop {
            let &(n, k) = open.last().expect("a term");
            let done = if k < self.s.graph.parts(n).len() {
                let (part, place) = self.part(n, k);
                match self.begin(part, place, met) {
                    Ok(known) => known,
                    Err(new) => {
                        open.push((new, 0));
                        continue;
                    }
                }
            } else {
                self.end(n);
                open.pop();
                n
            };
            let Some((above, k)) = open.last_mut() else {
                return done;
            };
            let at = self.s.graph[*above].parts[0] as usize + *k;
            self.s.graph.parts[at] = done;
            *k += 1;
        }
    }

    fn shape_of(&mut self, t: Tm) -> (Shape, usize) {
        let m = &mut *self.tc.m;
        match m.node(t) {
            Node::App(f, args)
                if let Node::Elim(d, .., shared, _) = m.node(f)
                    && args.len() == shared as usize =>
            {
                let (terms, data) = (m.terms, m.data(d));
                let star = m.out().mk(Node::Star);
                let binds = (data.params.iter().map(|_| false))
                    .chain(data.sorts.iter().map(|_| true))
                    .chain(data.cons.iter().map(|it| !it.fields.is_empty()));
                let kept = |(&it, binds)| {
                    if binds && terms.lams(it).0 > 0 {
                        it
                    } else {
                        star
                    }
                };
                let args = Vec::from_iter(args.iter().zip(binds).map(kept));
                let parts = args.iter().filter(|&&it| it == star).count();
                (Shape::Cases(m.out().app(f, &args)), parts)
            }
            Node::App(..) => (Shape::App, 2),
            Node::Proj(_, label) => (Shape::Proj(label), 1),
            Node::Con(c, fields) => (Shape::Con(c), fields.len()),
            Node::Rec(labels, fields) => (Shape::Rec(labels), fields.len()),
            _ => (Shape::Whole, 0),
        }
    }

    /// Of an eliminator at its cases, the place of part `k` among the arguments.
    fn among_cases(&self, cases: Tm, k: usize) -> usize {
        let terms = self.tc.m.terms;
        let stars =
            (terms.children(cases)[1..].iter().zip(0..)).filter(|it| terms.lams(*it.0).0 == 0);
        stars.map(|it| it.1).nth(k).expect("a part")
    }

    fn part(&mut self, n: Id, k: usize) -> (Tm, Place) {
        let (t, within) = (self.s.graph[n].term, Place::PartOf(n, k as u32));
        let all = self.tc.m.terms.children(t);
        match self.s.graph[n].shape {
            Shape::App if k == 0 => (self.tc.app(all[0], &all[1..all.len() - 1]), Place::Head),
            Shape::App => (
                all[all.len() - 1],
                Place::ArgumentOf(self.s.graph.parts(n)[0]),
            ),
            Shape::Proj(_) => (all[0], Place::Head),
            Shape::Cases(cases) => (all[1 + self.among_cases(cases, k)], within),
            _ => (all[k], within),
        }
    }

    /// The term over other parts, all under `depth` more variables.
    pub fn remade(&mut self, shape: Shape, parts: &[Tm], depth: u32) -> Tm {
        match shape {
            Shape::App => self.tc.app(parts[0], &parts[1..]),
            Shape::Proj(label) => self.tc.mk(Node::Proj(parts[0], label)),
            Shape::Con(c) => self.tc.mk(Node::Con(c, parts)),
            Shape::Rec(labels) => self.tc.mk(Node::Rec(labels, parts)),
            Shape::Cases(cases) => {
                let (cases, mut parts) = (self.tc.m.shift(cases, depth), parts.iter());
                let (terms, all) = (self.tc.m.terms, self.tc.m.terms.children(cases));
                let put = |&it: &Tm| match terms.lams(it).0 {
                    0 => *parts.next().expect("a part"),
                    _ => it,
                };
                let args = Vec::from_iter(all[1..].iter().map(put));
                self.tc.app(all[0], &args)
            }
            Shape::Whole => unreachable!("no parts"),
        }
    }

    /// Whether the constructor builds one type alone.
    fn has_one_type(&mut self, c: ConId) -> bool {
        let (_, data, con, _) = self.tc.m.con_of(c);
        data.levels == 0
            && data.params.is_empty()
            && data.sorts[con.sort as usize].indices.is_empty()
    }

    /// `Ok`: it is in sight. `Err`: it is new, and its parts are to be read.
    fn begin(&mut self, t: Tm, place: Place, met: Met) -> Result<Id, Id> {
        let tells = match self.tc.m.node(t) {
            Node::Con(c, _) => self.has_one_type(c),
            _ => self.tc.m.infers(t),
        };
        let (whole, mut ty, mut of) = (!matches!(place, Place::Head), Val::NONE, None);
        let found = match self.s.graph.spelled.get(&t).copied() {
            Some(first) if !tells => {
                ty = self.type_at(place);
                (self.ty(first) == ty).then_some(first).or_else(|| {
                    of = self.type_in_sight(ty);
                    let first = (self.type_of(first) == Some(of?)).then_some(first);
                    first.or(self.s.graph.at_types.get(&(t, of?)).copied())
                })
            }
            found => found,
        };
        if let Some(n) = found {
            self.met_again(n, whole, met);
            return Ok(n);
        }
        self.tc.spend(1);
        let ((shape, parts), m) = (self.shape_of(t), &mut *self.tc.m);
        let val = match m.node(t) {
            Node::Nat(_) | Node::Big(_) | Node::Char(_) | Node::Str(_) => m.eval_in(self.cx.env, t),
            _ => Val::NONE,
        };
        let graph = &mut self.s.graph;
        let (n, from) = (Id(graph.len() as u32), graph.parts.len());
        graph.parts.resize(from + parts, Id::NONE);
        graph.terms.push(Term {
            term: t,
            shape,
            parts: [from as u32, (from + parts) as u32],
            tells,
            place,
            ty,
            val,
            of,
            whole,
            normal: (met == Met::Normal).then_some(n),
            aside: met == Met::InAType,
            may_compute: false,
            hides: None,
            root: Root::Rigid,
        });
        graph.spelled.entry(t).or_insert(n);
        graph.at_types.extend(of.map(|of| ((t, of), n)));
        self.s.classes.add(graph, n);
        if parts > 0 {
            return Err(n);
        }
        self.end(n);
        Ok(n)
    }

    fn end(&mut self, n: Id) {
        let (graph, m) = (&self.s.graph, &mut *self.tc.m);
        let itself = match (graph[n].shape, m.node(graph[n].term)) {
            (Shape::Whole, Node::Def(..)) => {
                let it = m.eval_in(self.cx.env, graph[n].term);
                it.waits() || m.is_operation(it)
            }
            (Shape::Whole, Node::Elim(..)) | (Shape::Cases(_), _) => true,
            (Shape::Whole, _) => !m.terms.children(graph[n].term).is_empty(),
            _ => false,
        };
