
















                            *proved.entry(e).or_insert(holds)
                            let holds = cc.are_shown_equal(from);
                        break;
                        from => from.is_none(),
                        Some(from) if short == [true; 2] => {
                        }
                    "ByALaw",
                    "FieldDependsOnAnEarlierOne"
                    "InstanceNotCopied",
                    "PathConstructor"
                    fields.push(("data_type", Part::Tm(self.cx, former)));
                    fields.push(("field", self.both(field)));
                    if room == 0 {
                    Law::Apart => "Apart",
                    Law::EqualFields(_) => "EqualFields",
                    Law::Injective(_) => "Injective",
                    let field = from.map(|it| self.s.graph.parts(it)[k as usize]);
                    let former = self.tc.m.terms.head_of(ty);
                    let named = match cc.premise(e) {
                    let short = sides.map(|n| cc.tc.m.terms.weight(cc.s.graph[n].term) <= SHORT);
                    let sides = cc.s.equations[e as usize].sides;
                    let ty = self.ty(from[0]);
                    let ty = self.written(ty, Val::NONE);
                    room -= usize::from(named);
                    vec![("sides", sides), ("law", Part::Word(law)), ("from", from)],
                    vec![entry, ("sides", self.both(it.sides))],
                    }
                    };
                "cc-met-a-bound-before-the-sides-were-joined",
                "instances_at_most",
                && !self.has_waited(k)
                && like.any(|&(path, under)| self.tc.m.shift(term, under) == path);
                (
                (
                ("Hypothesis", vec![("name", name), ("sides", sides)])
                ("numbers", Part::Flag(numbers)),
                ("sides", self.both(it)),
                (Not::PathConstructor, Shape::Con(c)) => [0, self.tc.m.con_ref(c).data.0],
                )
                )
                // (the text cannot name what the goal binds)
                _ => shape.words(Tm(0)),
                Class::BoundMet,
                continue;
                continue;
                copied.insert(entry);
                for &e in &all {
                let (form, fields) = self.taken(e);
                let [sides, from] = [it.sides, from].map(|it| self.both(it));
                let both = terms.children(plain).iter().zip(terms.children(named));
                let bound = self.tc.m.terms.mentions(it.term, 0, entered);
                let by = Part::List(it.by.iter().map(number).collect());
                let entered = self.cx.depth - self.tc.cx.depth;
                let entry = ("entry", quoted(self.entries[entry].text));
                let law = match law {
                let like = paths.entry(key(path, under)).or_default();
                let mut room = NAMED[0];
                let name = if bound { Part::Absent } else { term };
                let sides = self.both(it.sides);
                like.push((path, under));
                None::<()>
                Not::Dependent(k) => {
                Not::IllTyped => "ProofIsNotWellTyped",
                Not::OpenEntry => "ProofTakesAnOpenEntry",
                Not::PathConstructor => {
                Part::Number(super::open::AT_MOST as i128),
                Part::Row(vec![("by", by), ("forward", Part::Flag(it.forward))])
                self.named.extend(both.map(|(&a, &b)| [a, b]));
                self.s.laws.not_concluded.push((from, Not::IllTyped));
                self.tc.dropped(it.text, it.term, it.ty);
                told.push(Part::Form(form, fields));
                }
                }
                }
                };
            "went-by",
            (
            ("bounds_met", self.shares.told()),
            ("fields", self.missed.told(cx)),
            ("left", Part::Val(cx, left)),
            ("literals", literals),
            ("more_instances_fitted", self.more_fitted()),
            ("not_concluded", Part::List(not_concluded)),
            ("not_concluded_in_all", Part::Number(in_all as i128)),
            ("right", Part::Val(cx, right)),
            ("taken", Part::List(taken)),
            ("taken_in_all", Part::Number(all as i128)),
            ),
            ),
            .filter(|e| proof.laws.iter().all(|it| it.0 != *e));
            .first()
            .hover("cc-went", |_| vec![("went_by", went), ("bounds_met", met)]);
            .into_iter()
            .is_some_and(|&it| graph.is_literal(it));
            .parts(n)
            .takes()
            .with("@more", crate::rw::one_more(cx, goal, goal))
            .with("@vain-at", Part::Row(vain))
            .with("tried_again", Part::Word(tried))
            .with("went_by", went)
            ])
            _ => None,
            By::Entry(k) => ("Entry", vec![("entry", quoted(self.entries[k].text))]),
            By::Field(_) | By::Listed(_) => ("Field", vec![("field", term)]),
            By::Hypothesis => {
            By::Instance { copied: true, .. } => ("Instance", vec![("instance", term)]),
            By::Instance { entry, .. } => {
            By::Law { from, .. } => Some(from),
            By::Law { law, from } => {
            Class::KernelRefusedWhatWasBuilt,
            false => (Class::NothingFound, "cc-equations-do-not-join-the-sides"),
            fields.extend(own.map(|it| ("went_by", steps(&it.1))));
            idle.extend((!took).then(|| quoted(it.text)));
            if !stands {
            if let (Some(from), Some(false)) = (from, holds) {
            if let By::Instance { entry, .. } = it.by {
            if let Node::ExtApp(path, _) = terms.node(t) {
            if plain != named && self.names.insert(plain, named).is_none() {
            if seen.contains(&about) {
            if told.len() < NAMED[0] && (from.is_none() || holds.is_some()) {
            in_all += 1;
            Kind::RewriteMotiveIllTyped,
            let (form, mut fields) = self.taken(e);
            let (from, holds) = (self.premise(e), proved.get(&e).copied());
            let about = match (why, shape) {
            let entries = vec![("entries", Part::List(idle))];
            let fields = vec![("went_by", went.clone()), signature];
            let form = match why {
            let it = &self.s.equations[e as usize];
            let mut fields = vec![("from", self.both(from))];
            let mut like = paths.get(&key(term, 0)).into_iter().flatten();
            let number = |e: &u32| Part::Number(numbers[e]);
            let numbers = matches!(self.tc.m.view(v), View::Nat(_) | View::Big);
            let own = proof.laws.iter().find(|it| it.0 == e);
            let parts = terms.kids(t).map(|(it, more)| (it, under + more));
            let shape = self.s.graph[from[0]].shape;
            let signature = ("signature", Part::Flag(self.tc.stands.signature));
            let stands = took
            let step = |it: &Line| {
            let term = self.tc.m.shift(it.term, entered);
            let took = taken.contains(&term) || copied.contains(&k);
            let until = self.tc.steps() + self.tc.for_a_step(FOR_PROOFS);
            let v = self.val(it[0]);
            Part::Form(form, fields)
            Part::List(lines.iter().map(step).collect())
            Part::Row(vec![
            return Part::Val(self.cx, self.val(n));
            return t;
            seen.push(about);
            self.aside(until, |cc| {
            self.tc.note(self.tc.at, "cc-others-read-the-proof", fields);
            self.tc.note(self.tc.at, "cc-took-no-step-by", entries);
            taken.insert(it.term);
            todo.extend(parts.filter(|&it| seen.insert(it)));
            told.extend((seen.len() <= NAMED[1]).then_some(Part::Form(form, fields)));
            true => (
            vec![("steps", steps(&proof.lines)), ("equations", equations)],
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
            });
            };
            };
            };
        "cc-not-determined",
        "the goal"
        "this entry"
        (self.tc.m).rewrite(t, &mut |_, t, _| self.names.get(&t).copied())
        (told, in_all)
        (told, seen.len())
        )
        );
        // (what a term shares with its copies under more variables)
        ];
        all.sort_by_key(|it| !self.has_waited(it.0));
        at,
        Class::NotDeterminedYet,
        for (from, why) in self.s.laws.not_concluded.clone() {
        for (k, it) in all {
        for e in all {
        for e in proof.takes() {
        if !idle.is_empty() {
        if all.iter().any(|&e| self.premise(e).is_some()) {
        if matches!(graph[n].shape, Shape::Con(_)) && literals {
        if self.names.is_empty() {
        if self.tc.read_by_others() {
        Kind::RewriteUndetermined,
        let (class, code) = match self.shares.met_any() {
        let (classes, refused) = (&self.s.classes, &self.s.laws.refused);
        let (cx, [left, right]) = (self.cx, self.goal.ends);
        let (entered, mut idle) = (self.cx.depth - self.tc.cx.depth, Vec::new());
        let (goal, shown) = (self.goal.path, self.shown(self.goal.sides[0]));
        let (kind, class) = (
        let (mut paths, mut todo) = (Map::<_, Vec<_>>::default(), vec![(proof.body, 1)]);
        let (mut seen, mut told) = (Vec::new(), Vec::new());
        let (mut taken, mut copied) = (Set::default(), Set::default());
        let (mut told, mut in_all) = (Vec::new(), 0);
        let (not_concluded, in_all) = self.not_concluded_told();
        let (taken, all) = self.taken_told();
        let (terms, mut seen) = (self.tc.m.terms, Set::default());
        let (went, term) = (self.went_by(first), self.tc.path(first.body));
        let all = 0..self.s.equations.len() as u32;
        let all = Vec::from_iter(all.filter(|&e| self.premise(e).is_none_or(stands)));
        let all = Vec::from_iter(plain.chain(laws));
        let both = vec![("left", self.shown(left)), ("right", self.shown(right))];
        let equation = |&e: &u32| {
        let equations = Part::List(all.iter().map(equation).collect());
        let graph = &self.s.graph;
        let it = self.s.equations[e as usize].clone();
        let key = |t: Tm, under: u32| (terms.weight(t), terms.loose(t).saturating_sub(under));
        let laws = proof.laws.iter().map(|it| it.0);
        let literals = graph
        let literals = literals.map_or(Part::Absent, |it| {
        let literals = self.s.laws.literals.filter(|_| self.s.laws.broken_off);
        let met = self.shares.told();
        let mut all = Vec::from_iter(self.entries.clone().into_iter().enumerate());
        let mut proved = Map::default();
        let no = No::new(kind, class, "cc-proof-is-ill-typed", self.tc.at);
        let no = No::new(Kind::NoProofFound, class, code, self.tc.at);
        let numbers = Map::from_iter(all.iter().copied().zip(0..));
        let plain = proof
        let stands = |[a, b]: [Id; 2]| classes.same(a, b) && !refused.contains(&[a, b]);
        let steps = |lines: &[Line]| {
        let t = graph[n].term;
        let term = Part::Tm(self.cx, it.term);
        let terms = self.tc.m.terms;
        let vain = vec![("searched", Part::Val(cx, goal)), ("shown", shown)];
        let went = self.went_by(proof);
        let what = vec![
        match it.by {
        match self.s.equations[e as usize].by {
        no.with("refusal", Part::Kernel(self.cx, term, self.goal.path))
        no.with("what", Part::Form("apart", what))
        Part::Form(
        Part::Form("sides", both)
        Part::Tm(self.cx, self.with_names(t))
        self.tc
        self.tc.has_refused(&no);
        self.tc.has_refused(&no);
        self.tells_of_the_entries(proof);
        while let Some((t, under)) = todo.pop().filter(|_| !self.entries.is_empty()) {
        while let Some([plain, named]) = self.named.pop() {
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
        });
        };
        };
        };
    )
    .with("refusal", Part::Open(shown.into(), words))
    .with("what", Part::Word(what))
    /// A literal whose outermost constructor was written out is shown as the literal.
    /// By which steps the proof went.
    /// Hands the kernel the entries that the proof does not hold, and notes those by which no step went.
    /// Of an equation that a law gave, the terms from which it was concluded.
    /// The first equations that were taken, and how many there are. One that a law gave is named if it is short and has a proof.
    /// What is told of a proof that has checked.
    /// With the names that the text gave its binders, where it stems from a text.
    fn both(&mut self, [left, right]: [Id; 2]) -> Part {
    fn not_concluded_told(&mut self) -> (Vec<Part>, usize) {
    fn premise(&self, e: u32) -> Option<[Id; 2]> {
    fn shown(&mut self, n: Id) -> Part {
    fn taken_told(&mut self) -> (Vec<Part>, usize) {
    fn tells_of_the_entries(&mut self, proof: &Proof) {
    fn with_names(&mut self, t: Tm) -> Tm {
    let words = if what == "TheGoal" {
    No::new(
    Part::Clipped(Part::Text(text).into(), 120)
    pub fn ill_typed(&mut self, first: &Proof, tried: &'static str) -> Box<No> {
    pub fn sides_apart(&mut self) -> Box<No> {
    pub fn taken(&mut self, e: u32) -> (&'static str, Fields) {
    pub fn tells_of(&mut self, proof: &Proof) {
    pub fn went_by(&mut self, proof: &Proof) -> Part {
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
    } else {
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What is told: refusals, notes and hover.
/// An entry as it is written.
/// How many equations a refusal names, and how many things that were not concluded.
/// No side that is shown whole has more nodes.
/// The steps for the proofs of the laws' equations that a refusal names.
const FOR_PROOFS: u64 = 250_000;
const NAMED: [usize; 2] = [24, 6];
const SHORT: u8 = 60;
impl Cc<'_, '_, '_> {
pub fn not_determined(at: antt_tree::Place, what: &'static str, shown: Part) -> Box<No> {
pub fn quoted(text: TmId) -> Part {
use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_values::{Map, Node, Set, Tm, Val, View};
use crate::no::{Class, Fields, Part};
use crate::No;
use super::graph::{Id, Shape};
use super::laws::{Law, Not};
use super::proof::{Line, Proof};
use super::{By, Cc};
}
}
}
