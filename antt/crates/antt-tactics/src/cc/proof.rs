// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A proof, read off the classes.
//!
//! A *way* leads from a term to an equal one by *steps*, each of which uses one equation in one direction, at any number of places.
//! The parts of two terms that are built alike go their ways side by side: parts whose next step is the same take it together, and a
//! part waits whose step another has still to come to. The type of a term that does not tell it counts as a part, though it is not
//! written. So an argument moves with what its type names. A step is a line, the term with `e i` at those places; computing takes
//! none. The lines are put together by compositions, which can go along a line either way.

use super::classes::Why;
use super::graph::{Id, Shape};
use super::{By, Cc};
use antt_values::{Map, Node, Set, Tm};
use std::collections::VecDeque;
use std::rc::Rc;

/// Which of the proofs from the same equations is read.
#[derive(Clone, Copy, PartialEq)]
pub struct Manner {
    /// Two terms that are built alike of equal parts go by their parts, also if an equation has them for its sides.
    pub by_parts: bool,
    /// Steps in one direction that do not wait for each other are taken on one line.
    pub at_once: bool,
    /// Parts are brought into step from the end of their ways.
    pub from_the_end: bool,
    /// The terms on a short way are compared, so that it goes round by no step between two that convert.
    pub compares: bool,
    /// A part that waits goes along with the steps of the others, if they lead it back: their types may go away and return.
    /// Not together with `at_once`.
    pub carries: bool,
}

impl Manner {
    pub const FIRST: Manner = Manner {
        by_parts: false,
        at_once: true,
        from_the_end: false,
        compares: false,
        carries: false,
    };
}

/// How many terms such a way has at most, and the steps of one comparison.
const COMPARED: (usize, u64) = (16, 2_000);

/// One line: the equations by which it goes, and whether from left to right.
#[derive(Clone)]
pub struct Line {
    pub by: Vec<u32>,
    pub forward: bool,
}

pub struct Proof {
    /// under one dimension
    pub body: Tm,
    pub lines: Vec<Line>,
    /// the equations that laws gave, each after those that its proof takes, with the lines of that proof
    pub laws: Vec<(u32, Vec<Line>)>,
}

impl Proof {
    /// The equations that it takes, each once, the first first; with those of the laws' proofs.
    pub fn takes(&self) -> Vec<u32> {
        let (laws, mut seen) = (self.laws.iter().flat_map(|it| &it.1), Set::default());
        let all = self.lines.iter().chain(laws).flat_map(|it| &it.by);
        all.copied().filter(|&e| seen.insert(e)).collect()
    }
}

/// How many lines one nest of compositions takes at most.
const GROUP: usize = 24;

/// An equation, and whether it is taken from left to right.
type Key = (u32, bool);

#[derive(Default)]
struct Steps {
    keys: Vec<Key>,
    /// of each step, how many have to be over before it begins
    after: Vec<u32>,
}

enum Hop {
    By(u32),
    /// a term, at each place of which the side that the step leaves goes by the equation
    Along(Tm, Key),
    /// the step of this number on another way
    Of(usize, u32),
    /// The way of each part, with the steps of this hop at which it takes its own; `None`: at all. The last may be the type's.
    Parts(Id, Vec<(usize, Option<Vec<u32>>)>),
}

struct Way {
    /// those that take steps, each with the number of steps before it
    hops: Vec<(Hop, u32)>,
    /// the term before each hop and after the last: as it stands, and where its type has to be inferred
    rests: Vec<[(Tm, Id); 2]>,
    steps: Rc<Steps>,
}

/// The way asks for itself.
struct Round;

struct Reader<'r, 't, 'a, 'h> {
    cc: &'r mut Cc<'t, 'a, 'h>,
    manner: Manner,
    ways: Vec<Way>,
    known: Map<[Id; 2], usize>,
    under_way: Set<[Id; 2]>,
    /// pairs that are built alike, whose parts are equal only because they are
    not_by_parts: Set<[Id; 2]>,
    written: Map<(usize, [u32; 3], bool), Tm>,
    laws: Vec<(u32, Vec<Line>)>,
    by_laws: Map<(u32, u32), Tm>,
}

impl Cc<'_, '_, '_> {
    /// A path between two terms of one class, at the type `ty`.
    pub fn read_off(&mut self, [from, to]: [Id; 2], ty: Tm, manner: Manner) -> Proof {
        let mut reader = Reader {
            cc: self,
            manner,
            ways: Vec::new(),
            known: Map::default(),
            under_way: Set::default(),
            not_by_parts: Set::default(),
            written: Map::default(),
            laws: Vec::new(),
            by_laws: Map::default(),
        };
        let way = reader
            .way(from, to)
            .ok()
            .expect("the unions come one after another");
        let (body, lines) = reader.composed(way, ty, 1);
        let laws = reader.laws;
        Proof { body, lines, laws }
    }
}

impl Reader<'_, '_, '_, '_> {
    fn way(&mut self, from: Id, to: Id) -> Result<usize, Round> {
        self.cc.tc.m.deeper();
        if let Some(&known) = self.known.get(&[from, to]) {
            return Ok(known);
        }
        let both = [from.min(to), from.max(to)];
        if !self.under_way.insert(both) {
            return Err(Round);
        }
        let made = self.new_way(from, to);
        self.under_way.remove(&both);
        self.ways.push(made?);
        self.known.insert([from, to], self.ways.len() - 1);
        Ok(self.ways.len() - 1)
    }

    fn new_way(&mut self, from: Id, to: Id) -> Result<Way, Round> {
        let path = self.cc.s.classes.way(from, to);
        self.cc.tc.spend(path.len() as u64 / 2);
        let s = &self.cc.s;
        let likeness = Vec::from_iter(path.iter().map(|it| s.classes.likeness(&s.graph, it.0)));
        let (mut last, mut place, mut form) = (Map::default(), Map::default(), Map::default());
        for (k, it) in likeness.iter().enumerate() {
            last.extend(it.as_ref().map(|it| (it, k)));
            place.insert(path[k].0, k);
            form.insert(s.by_computing.root(path[k].0), k);
        }
        let forms_of = |r: &Self, n: Id| {
            [n, r.cc.s.by_computing.shortest(n)].map(|it| (r.cc.s.graph[it].term, it))
        };
        let (mut hops, mut steps) = (Vec::new(), Vec::new());
        let mut forms = vec![forms_of(self, from).to_vec()];
        // how many unions up to each term are by more than computing, and how many by equations
        let upto = Vec::from_iter(path.iter().scan([0, 0], |n, it| {
            n[0] += u32::from(it.1 != Why::Computes);
            n[1] += u32::from(matches!(it.1, Why::By(_)));
            Some(*n)
        }));
        let mut k = 0;
        while k + 1 < path.len() {
            let here = path[k].0;
            let computes = |to: usize| upto[to][0] == upto[k][0];
            let alike = (likeness[k].as_ref().map(|it| last[&it]))
                .filter(|&to| to > k && !computes(to))
                .filter(|&to| self.manner.by_parts || to > k + 1 && upto[to][1] == upto[k][1])
                .filter(|&to| !self.not_by_parts.contains(&[here, path[to].0]));
            let other = |&e: &u32| {
                let (s, it) = (&self.cc.s, &self.cc.s.equations[e as usize]);
                let sides = it.is_given(s.left_out, s.plain).then_some(it.sides)?;
                Some((*place.get(&sides[usize::from(sides[0] == here)])?, e))
            };
            let all = self
                .cc
                .s
                .sides_of
                .get(&here)
                .filter(|_| !self.manner.by_parts);
            let written = (all.into_iter().flatten().rev().filter_map(other))
                .filter(|it| it.0 > k && it.0 >= alike.unwrap_or(0) && !computes(it.0))
                .max_by_key(|it| it.0);
            let compared = self.manner.compares && path.len() <= COMPARED.0;
            let mut later = (k + 1..path.len())
                .rev()
                .filter(|&to| compared && !computes(to));
            let converts = (later.find(|&to| self.cc.convert([here, path[to].0], COMPARED.1)))
                .unwrap_or(form[&self.cc.s.by_computing.root(here)]);
            let (next, why) = match (written, alike) {
                _ if converts > k => (converts, Why::Computes),
                (Some((to, e)), _) => (to, Why::By(e)),
                (None, Some(to)) => (to, Why::Parts),
                (None, None) => (k + 1, path[k + 1].1),
            };
            let there = path[next].0;
            let hop = match why {
                Why::Computes => None,
                Why::By(e) => Some(self.by(e, here)?),
                Why::Parts => match self.parts(here, there) {
                    Err(Round) if (next, why) != (k + 1, path[k + 1].1) => {
                        self.not_by_parts.insert([here, there]);
                        continue;
                    }
                    it => Some(it?),
                },
            };
            match hop {
                Some((Hop::Parts(n, parts), it)) if it.keys.is_empty() => {
                    let parts = Vec::from_iter(parts.iter().map(|it| (it.0, [0; 2])));
                    let of_short_parts = self.of_parts(n, &parts, 0, false);
                    (forms.last_mut().expect("a rest")).push((of_short_parts, n));
                }
                Some(it) => {
                    hops.push(it.0);
                    steps.push(it.1);
                    forms.push(Vec::new());
                }
                None => {}
            }
            (forms.last_mut().expect("a rest")).extend(forms_of(self, there));
            k = next;
        }
        let all = steps.iter().map(|it| it.keys.len() as u64);
        self.cc
            .tc
            .spend(if steps.len() > 1 { all.sum() } else { 0 });
        // (where it has to compare two forms, a short one spares the kernel the comparison of two long ones)
        let m = &*self.cc.tc.m;
        let rest = |all: &Vec<(Tm, Id)>| {
            [false, true].map(|head| {
                let length = |t| if all.len() > 2 { m.terms.weight(t) } else { 0 };
                let price = |it: &&(Tm, Id)| (head && !m.infers(it.0), length(it.0));
                *all.iter().min_by_key(price).expect("a term")
            })
        };
        let starts = steps.iter().scan(0, |n, it| {
            *n += it.keys.len() as u32;
            Some(*n - it.keys.len() as u32)
        });
        Ok(Way {
            hops: hops.into_iter().zip(starts).collect(),
            rests: forms.iter().map(rest).collect(),
            steps: one_after_another(steps),
        })
    }

    fn by(&mut self, e: u32, from: Id) -> Result<(Hop, Rc<Steps>), Round> {
        let it = &self.cc.s.equations[e as usize];
        let keys = vec![(e, it.sides[0] == from)];
        if let By::Law { from: [a, b], .. } = it.by {
            self.way(a, b)?;
        }
        let after = vec![0];
        Ok((Hop::By(e), Rc::new(Steps { keys, after })))
    }

    fn parts(&mut self, from: Id, to: Id) -> Result<(Hop, Rc<Steps>), Round> {
        let graph = &self.cc.s.graph;
        let types = graph[from]
            .of
            .zip(graph[to].of)
            .filter(|_| !graph[from].tells);
        let both = graph
            .parts(from)
            .iter()
            .copied()
            .zip(graph.parts(to).iter().copied());
        let both = Vec::from_iter(both.chain(types));
        let mut ways = Vec::new();
        for (a, b) in both {
            ways.push(self.way(a, b)?);
        }
        let all = Vec::from_iter(ways.iter().map(|&w| &self.ways[w].steps));
        let (steps, mut at) = side_by_side(&all, self.manner.from_the_end);
        let applied = matches!(self.cc.s.graph[from].shape, Shape::App | Shape::Proj(_));
        for (k, (way, at)) in ways.iter_mut().zip(&mut at).enumerate() {
            if let Some(own) = at.as_mut().filter(|_| self.manner.carries) {
                (*way, *own) = self.carried((*way, own), &steps.keys, applied && k == 0);
            }
        }
        let placed = at.iter().flatten().map(Vec::len).sum::<usize>();
        self.cc.tc.spend(placed as u64);
        Ok((Hop::Parts(from, ways.into_iter().zip(at).collect()), steps))
    }

    /// The side that the step leaves, and the other.
    fn sides(&self, (e, forward): Key) -> [Tm; 2] {
        let sides = self.cc.s.equations[e as usize].sides;
        [!forward, forward].map(|it| self.cc.s.graph[sides[usize::from(it)]].term)
    }

    fn replaced(&mut self, t: Tm, old: Tm, new: Tm) -> Tm {
        (self.cc.tc.m).rewrite(t, &mut |m, it, under| {
            (it == m.shift(old, under)).then(|| m.shift(new, under))
        })
