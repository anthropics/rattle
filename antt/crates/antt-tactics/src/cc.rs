// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `cc` (s4 §4.13): an equation from ground equations by congruence closure, with computation, η and the laws of constructors.
//!
//! `graph` holds the terms in sight, `classes` which of them are equal and why, and `proof` reads a path off that. The other files
//! bring in more terms and equations, by means that `means` tries in order, the cheap ones first.

mod ahead;
mod classes;
mod forms;
mod graph;
mod hidden;
mod late;
mod laws;
mod means;
mod open;
mod proof;
mod shares;
mod told;

use crate::list::Opened;
use crate::no::{Class, Part};
use crate::{Given, Made, No, Res, Tc};
use antt_tree::finding::Kind;
use antt_values::{Binder, Cx, Level, Map, Name, Node, Set, Sort, Tm, Val, View};
use classes::{Classes, Why};
use graph::{Graph, Id};
use means::Came;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

/// Where an equation comes from.
#[derive(Clone, Copy)]
enum By {
    /// the entry of this number
    Entry(usize),
    Hypothesis,
    /// a field of a hypothesis, or of the listed term of this number
    Field(Option<usize>),
    /// a term that `search` lists
    Listed(usize),
    /// of the entry of this number, which waits; if it is no copy, its term is the entry's
    Instance {
        entry: usize,
        copied: bool,
    },
    /// `from` are equal, and the law concludes
    Law {
        law: laws::Law,
        from: [Id; 2],
    },
}

#[derive(Clone)]
struct Equation {
    sides: [Id; 2],
    /// the path, whose type the kernel infers; of a law's, nothing
    term: Tm,
    by: By,
}

impl Equation {
    /// It rests on no law, and is not left out.
    fn is_given(&self, left_out: Option<Tm>, plain: bool) -> bool {
        match self.by {
            By::Law { .. } => false,
            By::Field(_) if plain => false,
            _ => left_out != Some(self.term),
        }
    }
}

/// All that a try may change. A copy of it undoes the try.
#[derive(Clone, Default)]
struct State {
    graph: Graph,
    classes: Classes,
    equations: Vec<Equation>,
    /// pairs of terms that convert
    computed: Vec<[Id; 2]>,
    by_computing: classes::Forms,
    /// the paths that were taken, and of each term those that have it for a side, instances apart
    taken: Set<Tm>,
    sides_of: Map<Id, Vec<u32>>,
    /// the equation without which a further proof is sought
    left_out: Option<Tm>,
    /// and without those of fields
    plain: bool,
    forms: forms::Forms,
    laws: laws::Laws,
    late: late::Late,
    instances: open::Instances,
    /// pairs of types with constructors put in that were compared
    tried_types: antt_values::Set<[Tm; 2]>,
    /// the fields have given their equations
    has_fields: bool,
}

struct Goal {
    /// the path type, its ends, and theirs
    path: Val,
    ends: [Val; 2],
    ty: Val,
    sides: [Id; 2],
}

struct Cc<'t, 'a, 'h> {
    tc: &'t mut Tc<'a, 'h>,
    /// where the goal stands, under its binders
    cx: Cx,
    goal: Goal,
    /// the call's list, in the call's context
    entries: Vec<Opened>,
    /// those that leave something open
    waiting: Vec<std::rc::Rc<open::Waits>>,
    /// records whose fields count as those of hypotheses do
    listed: Vec<(Tm, Val)>,
    for_search: bool,
    s: State,
    shares: shares::Shares,
    in_vain: forms::InVain,
    /// the paths among the fields, once these were walked, and what the walk did not look into
    fields: Option<Vec<(Tm, Val, Option<usize>)>>,
    missed: crate::fields::Missed,
    /// for words: terms that were read, each with the names of its binders
    named: Vec<[Tm; 2]>,
    names: antt_values::Map<Tm, Tm>,
}

/// Of a path whose line of types does not vary: its ends and their type.
fn equation(tc: &mut Tc, cx: Cx, ty: Val) -> Option<([Val; 2], Val)> {
    let (from, to, at) = tc.ends(ty)?;
    let path = tc.m.force(ty);
    let View::Ext(_, family, _) = tc.m.view(path) else {
        return None;
    };
    let constant = !tc.m.terms.mentions(family, 0, 1) || {
        let i = tc.m.new_dims(cx.depth, path);
        let along = tc.m.family(path, i);
        tc.m.conv_ty(cx.depth as usize + 1, along, at)
    };
    constant.then_some(([from, to], at))
}

impl<'t, 'a, 'h> Cc<'t, 'a, 'h> {
    fn new(tc: &'t mut Tc<'a, 'h>, cx: Cx, path: Val, (ends, ty): ([Val; 2], Val)) -> Self {
        let sides = [Id::NONE; 2];
        Cc {
            tc,
            cx,
            goal: Goal {
                path,
                ends,
                ty,
                sides,
            },
            entries: Vec::new(),
            waiting: Vec::new(),
            listed: Vec::new(),
            for_search: false,
            s: State::default(),
            shares: Default::default(),
            in_vain: Default::default(),
            fields: None,
            missed: Default::default(),
            named: Vec::new(),
            names: Default::default(),
        }
    }

    fn reads_the_goal(&mut self) {
        self.goal.sides = self.goal.ends.map(|it| self.read(it, self.goal.ty));
    }

    /// Takes the path for an equation, unless it has been taken.
    fn takes(&mut self, term: Tm, (ends, ty): ([Val; 2], Val), by: By) {
        if !(self.s.taken.insert(term) || matches!(by, By::Entry(_) | By::Instance { .. })) {
            return;
        }
        let (sides, e) = (
            ends.map(|it| self.read(it, ty)),
            self.s.equations.len() as u32,
        );
        self.s.equations.push(Equation { sides, term, by });
        for &n in sides.iter().filter(|_| !matches!(by, By::Instance { .. })) {
            self.s.sides_of.entry(n).or_default().push(e);
        }
        self.s.classes.join(sides[0], sides[1], Why::By(e));
    }

    /// Of a hypothesis or a field: the equation that it is, if nothing is open in it.
    fn stated(&mut self, ty: Val) -> Option<([Val; 2], Val)> {
        equation(self.tc, self.cx, ty).filter(|_| !self.tc.is_open(self.cx, ty))
    }

    /// The hypotheses, each with its type.
    fn hypotheses(&mut self) -> Vec<(Tm, Val)> {
        let (cx, mut all) = (self.cx, Vec::new());
        for l in self.tc.reach.clone() {
            let ty = self.tc.m.type_at(cx, l);
            if self.tc.in_sight(l) {
                all.push((self.tc.var(cx, l), ty));
            }
        }
        all
    }

    /// The two terms convert.
    fn computes(&mut self, a: Id, b: Id) {
        if a != b {
            self.s.computed.push([a, b]);
            let (graph, terms) = (&self.s.graph, self.tc.m.terms);
            (self.s.by_computing).join([a, b], |n| terms.weight(graph[n].term));
            self.s.classes.join(a, b, Why::Computes);
