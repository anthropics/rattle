

























                        .with("a_function", Part::Flag(a_function)),
                        .with("entry", told::quoted(it.text))
                        .with("its_type", Part::Val(self.tc.cx, it.ty))
                    No::new(Kind::RewriteNeedsPath, Class::EntryUnusable, code, at)
                    used[k] = true;
                );
                [Node::Zero, Node::One, Node::Rec(none, &[])].map(|it| tc.mk(it));
                _ => None,
                all.push((self.tc.var(cx, l), ty));
                ends,
                if let By::Listed(k) | By::Field(Some(k)) = it.s.equations[e as usize].by {
                let a_function = self.tc.m.force(it.ty).tag() == antt_values::Tag::Pi;
                let at_fault = self.an_entry_is_at_fault();
                let code = "cc-entry-is-no-equation";
                let term = self.tc.m.shift(it.term, under);
                path,
                return Err(
                return Err(at_fault.unwrap_or_else(|| self.sides_apart()));
                return false;
                return true;
                self.takes(term, ends, By::Entry(k));
                self.takes(term, ends, By::Hypothesis);
                sides,
                Sort::Kan(level) => from_the_unit(tc, cx, goal, level),
                ty,
                || it.missed.cut != crate::fields::Cut::No,
                || it.shares.met_any()
                }
            "cc-goal-is-no-equation",
            && !self.an_entry_has_no_instance()
            (path, equation(tc, cx, path).expect("a path"), true)
            (self.s.by_computing).join([a, b], |n| terms.weight(graph[n].term));
            (tc.m.out()).named(Node::Coe([zero, one, proof, unit]), &[i])
            _ => left_out != Some(self.term),
            at,
            By::Field(_) if plain => false,
            By::Law { .. } => false,
            Came::Apart => {
            Came::IllTyped(first, tried) => return Err(self.ill_typed(&first, tried)),
            Came::No(no) => return Err(no),
            Came::Proof(it) => it,
            Class::NothingFound,
            Closed::Proof(it.tc.path(proof.body), used)
            cut_short: it.shares.ran_out
            cx,
            ends.map(|it| self.read(it, ty)),
            entries: Vec::new(),
            equation(it.tc, cx, ty).map(|ends| (it.inferred(term, ty), ends, By::Listed(k))),
            false => no,
            fields: None,
            for e in proof.takes() {
            for_search: false,
            goal: Goal {
            if !(self.joins_by_eta() || self.reads_types() || self.uses_laws()) {
            if !self.waits(k, ends)? {
            if let Some(ends) = self.stated(ty) {
            if self.joined() {
            if self.tc.in_sight(l) {
            in_vain: Default::default(),
            Kind::RewriteNeedsPath,
            let (graph, terms) = (&self.s.graph, self.tc.m.terms);
            let [zero, one, unit] =
            let at = self.tc.tree.at(it.text);
            let i = tc.m.name("i");
            let it = open::opened(self.tc, it)?;
            let level = match tc.m.sort_of(cx.depth, goal) {
            let mut used = vec![false; listed.len()];
            let none = tc.m.out().labels(&[]);
            let path = level.ok_or_else(|| no_equation(Part::Absent))?;
            let Some(ends) = equation(self.tc, self.cx, it.ty) else {
            let ty = self.tc.m.type_at(cx, l);
            listed: Vec::new(),
            missed: Default::default(),
            named: Vec::new(),
            names: Default::default(),
            return;
            s: State::default(),
            self.entries.push(it.clone());
            self.s.classes.close(&self.s.graph);
            self.s.classes.join(a, b, Why::Computes);
            self.s.computed.push([a, b]);
            self.s.equations.len() as u32,
            self.s.sides_of.entry(n).or_default().push(e);
            self.tc.spend(std::mem::take(&mut self.s.classes.work) / 2);
            shares: Default::default(),
            tc,
            true => no_equation(Part::No(no)),
            waiting: Vec::new(),
            }
            }
            }
            }
            }
            }
            }
            },
            };
            };
        (cx, goal) = (inner, tc.m.pi_cod(pi, x));
        )
        );
        );
        .map_err(|no| match carried && no.looked() {
        .proves(&given)
        .with("@vain", shown.clone())
        .with("from_the_unit", inner)
        .with("goal", shown.clone())
        all
        Came::Apart => Closed::Apart {
        Came::IllTyped(..) | Came::No(_) => Closed::IllTyped,
        Came::Proof(proof) => {
        Cc {
        copied: bool,
        entry: usize,
        equation(self.tc, self.cx, ty).filter(|_| !self.tc.is_open(self.cx, ty))
        false => tc.path(proof),
        for &n in sides.iter().filter(|_| !matches!(by, By::Instance { .. })) {
        for (k, it) in given.list.iter().flatten().enumerate() {
        for (term, ty) in self.hypotheses() {
        for l in self.tc.reach.clone() {
        from: [Id; 2],
        if !(self.s.taken.insert(term) || matches!(by, By::Entry(_) | By::Instance { .. })) {
        if a != b {
        law: laws::Law,
        let (cx, mut all) = (self.cx, Vec::new());
        let (inner, x) = tc.m.assume(cx, dom);
        let (sides, e) = (
        let along = tc.m.family(path, i);
        let i = tc.m.new_dims(cx.depth, path);
        let name = name.unwrap_or_else(|| tc.m.name("x"));
        let name = Some(tc.m.terms.binder(tc.m.text_in(pi))).filter(|&it| it != Name(0));
        let name = tc.name_at(l);
        let proof = match self.tries_the_means() {
        let shown = Part::Val(tc.cx, tc.goal);
        let sides = [Id::NONE; 2];
        let under = self.cx.depth - self.tc.cx.depth;
        loop {
        match self.by {
        No::new(
        None => {
        Ok(proof.body)
        paths.extend(
        paths.extend(it.stated(ty).map(|ends| (term, ends, By::Hypothesis)));
        return Closed::NothingToGoBy;
        return Closed::NothingToGoBy;
        return Err(told::not_determined(tc.at, "TheGoal", shown).about(open));
        return None;
        self.goal.sides = self.goal.ends.map(|it| self.read(it, self.goal.ty));
        self.reads_the_goal();
        self.s.classes.join(sides[0], sides[1], Why::By(e));
        self.s.classes.same(self.goal.sides[0], self.goal.sides[1])
        self.s.equations.push(Equation { sides, term, by });
        self.seeks_instances();
        self.takes_the_hypotheses();
        self.tells_of(&proof);
        Some(ends) => (goal, ends, false),
        tc.m.conv_ty(cx.depth as usize + 1, along, at)
        tc.names.push(name);
        tc.names.truncate(cx.depth as usize);
        tc.reach.push(cx.depth);
        term = tc.m.out().lam(name, Binder::Term, term);
        true => {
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
        })?;
        },
        };
    (cx, goal)
    (it.for_search, it.listed) = (true, listed.to_vec());
    (paths.into_iter()).for_each(|(term, ends, by)| it.takes(term, ends, by));
    // (whoever called may go on, also if the work is broken off; the names stay for the words of a refusal)
    /// `cut_short`: a bound has left something out, to which `cc` may come
    /// `from` are equal, and the law concludes
    /// a field of a hypothesis, or of the listed term of this number
    /// a term that `search` lists
    /// and without those of fields
    /// Draws what follows, the dearer only while the sides are apart. Whether they are joined.
    /// each proof that was read off is refused
    /// for words: terms that were read, each with the names of its binders
    /// It rests on no law, and is not left out.
    /// Of a hypothesis or a field: the equation that it is, if nothing is open in it.
    /// of the entry of this number, which waits; if it is no copy, its term is the entry's
    /// pairs of terms that convert
    /// pairs of types with constructors put in that were compared
    /// records whose fields count as those of hypotheses do
    /// Takes the path for an equation, unless it has been taken.
    /// the call's list, in the call's context
    /// The call's proof, under a dimension.
    /// the entry of this number
    /// the equation without which a further proof is sought
    /// the fields have given their equations
    /// the goal is no equation or is open, or there is no equation to prove it from
    /// The hypotheses, each with its type.
    /// the path type, its ends, and theirs
    /// the path, whose type the kernel infers; of a law's, nothing
    /// the paths among the fields, once these were walked, and what the walk did not look into
    /// the paths that were taken, and of each term those that have it for a side, instances apart
    /// the proof, which has been checked, and of each listed term whether it served, itself or by a field
    /// The sides are joined, and nothing more is wanted.
    /// The two terms convert.
    /// those that leave something open
    /// where the goal stands, under its binders
    Apart { cut_short: bool },
    by: By,
    by_computing: classes::Forms,
    classes: Classes,
    computed: Vec<[Id; 2]>,
    constant.then_some(([from, to], at))
    cx: Cx,
    done.unwrap_or_else(|it| resume_unwind(it))
    ends: [Val; 2],
    entries: Vec<Opened>,
    Entry(usize),
    equations: Vec<Equation>,
    Field(Option<usize>),
    fields: Option<Vec<(Tm, Val, Option<usize>)>>,
    fn close(&mut self) -> bool {
    fn computes(&mut self, a: Id, b: Id) {
    fn hypotheses(&mut self) -> Vec<(Tm, Val)> {
    fn is_given(&self, left_out: Option<Tm>, plain: bool) -> bool {
    fn joined(&self) -> bool {
    fn new(tc: &'t mut Tc<'a, 'h>, cx: Cx, path: Val, (ends, ty): ([Val; 2], Val)) -> Self {
    fn proves(&mut self, given: &Given) -> Res<Tm> {
    fn reads_the_goal(&mut self) {
    fn stated(&mut self, ty: Val) -> Option<([Val; 2], Val)> {
    fn takes(&mut self, term: Tm, (ends, ty): ([Val; 2], Val), by: By) {
    fn takes_the_hypotheses(&mut self) {
    for (k, &(term, ty)) in listed.iter().enumerate() {
    for (term, ty) in it.hypotheses() {
    for l in (outer.depth..cx.depth).rev() {
    for_search: bool,
    forms: forms::Forms,
    goal: Goal,
    graph: Graph,
    has_fields: bool,
    Hypothesis,
    if let Some(open) = tc.first_open(tc.cx, tc.goal) {
    if paths.is_empty() && it.paths_among_fields().is_empty() {
    IllTyped,
    in_vain: forms::InVain,
    Instance {
    instances: open::Instances,
    it.reads_the_goal();
    late: late::Late,
    Law {
    laws: laws::Laws,
    left_out: Option<Tm>,
    let (at, shown) = (tc.at, Part::Val(cx, goal));
    let (from, to, at) = tc.ends(ty)?;
    let (mut cx, mut goal) = (tc.cx, tc.goal);
    let (outer, (cx, goal)) = (tc.cx, enter(tc));
    let (path, ends, carried) = match equation(tc, cx, goal) {
    let (reach, entered) = (tc.reach.len(), tc.entered);
    let (unit, levels) = (tc.m.record_id(tc.looks.prim()?.unit), tc.m.levels(&[level]));
    let (universe, goal) = (tc.mk(Node::Type(level)), tc.m.quote(cx, goal));
    let constant = !tc.m.terms.mentions(family, 0, 1) || {
    let done = catch_unwind(AssertUnwindSafe(|| under_its_binders(tc, given)));
    let ends = (!tc.is_open(cx, goal)).then(|| equation(tc, cx, goal));
    let mut it = Cc::new(tc, cx, goal, ends);
    let mut it = Cc::new(tc, cx, path, ends);
    let mut paths = Vec::new();
    let mut term = match carried {
    let no_equation = |inner: Part| {
    let path = tc.m.force(ty);
    let path = tc.path_type(universe, unit, goal);
    let proof = it
    let Some(ends) = ends.flatten() else {
    let unit = tc.m.reference(Node::Record(unit, levels));
    let View::Ext(_, family, _) = tc.m.view(path) else {
    Listed(usize),
    listed: Vec<(Tm, Val)>,
    match it.tries_the_means() {
    missed: crate::fields::Missed,
    named: Vec<[Tm; 2]>,
    names: antt_values::Map<Tm, Tm>,
    NothingToGoBy,
    Ok(Made::of(term))
    path: Val,
    plain: bool,
    Proof(Tm, Vec<bool>),
    s: State,
    shares: shares::Shares,
    sides: [Id; 2],
    sides: [Id; 2],
    sides_of: Map<Id, Vec<u32>>,
    Some(tc.m.eval_in(cx.env, path))
    taken: Set<Tm>,
    tc.entered = cx.depth;
    tc.entered = entered;
    tc.reach.truncate(reach);
    tc: &'t mut Tc<'a, 'h>,
    term: Tm,
    tried_types: antt_values::Set<[Tm; 2]>,
    ty: Val,
    waiting: Vec<std::rc::Rc<open::Waits>>,
    while let Some((dom, pi)) = tc.term_pi(goal) {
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
    },
    },
    };
    };
    };
    };
    };
    };
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! `cc` (s4 §4.13): an equation from ground equations by congruence closure, with computation, η and the laws of constructors.
//! `graph` holds the terms in sight, `classes` which of them are equal and why, and `proof` reads a path off that. The other files
//! bring in more terms and equations, by means that `means` tries in order, the cheap ones first.
/// All that a try may change. A copy of it undoes the try.
/// Nothing is noted or refused.
/// Of a path whose line of types does not vary: its ends and their type.
/// The goal under its leading binders over terms, which become hypotheses.
/// The path from `Unit` to a type of this level.
/// The tactic.
/// What the closure has come to for `search`.
/// Where an equation comes from.
/// Whether `goal`, a type of `cx`, follows by the cheap means from the hypotheses in reach, the listed terms, and the fields of both.
enum By {
fn enter(tc: &mut Tc) -> (Cx, Val) {
fn equation(tc: &mut Tc, cx: Cx, ty: Val) -> Option<([Val; 2], Val)> {
fn from_the_unit(tc: &mut Tc, cx: Cx, goal: Val, level: Level) -> Option<Val> {
fn under_its_binders(tc: &mut Tc, given: Given) -> Res<Made> {
impl Cc<'_, '_, '_> {
impl Equation {
impl<'t, 'a, 'h> Cc<'t, 'a, 'h> {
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
pub enum Closed {
pub fn cc(tc: &mut Tc, given: Given) -> Res<Made> {
pub fn closes(tc: &mut Tc, (cx, goal): (Cx, Val), listed: &[(Tm, Val)]) -> Closed {
struct Cc<'t, 'a, 'h> {
struct Equation {
struct Goal {
struct State {
use antt_tree::finding::Kind;
use antt_values::{Binder, Cx, Level, Map, Name, Node, Set, Sort, Tm, Val, View};
use classes::{Classes, Why};
use crate::list::Opened;
use crate::no::{Class, Part};
use crate::{Given, Made, No, Res, Tc};
use graph::{Graph, Id};
use means::Came;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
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
