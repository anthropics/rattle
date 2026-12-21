// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is told: refusals, notes and hover.

use super::graph::{Id, Shape};
use super::laws::{Law, Not};
use super::proof::{Line, Proof};
use super::{By, Cc};
use crate::No;
use crate::no::{Class, Fields, Part};
use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_values::{Map, Node, Set, Tm, Val, View};

/// How many equations a refusal names, and how many things that were not concluded.
const NAMED: [usize; 2] = [24, 6];
/// No side that is shown whole has more nodes.
const SHORT: u8 = 60;
/// The steps for the proofs of the laws' equations that a refusal names.
const FOR_PROOFS: u64 = 250_000;

/// An entry as it is written.
pub fn quoted(text: TmId) -> Part {
    Part::Clipped(Part::Text(text).into(), 120)
}

pub fn not_determined(at: antt_tree::Place, what: &'static str, shown: Part) -> Box<No> {
    let words = if what == "TheGoal" {
        "the goal"
    } else {
        "this entry"
    };
    No::new(
        Kind::RewriteUndetermined,
        Class::NotDeterminedYet,
        "cc-not-determined",
        at,
    )
    .with("what", Part::Word(what))
    .with("refusal", Part::Open(shown.into(), words))
}

impl Cc<'_, '_, '_> {
    /// A literal whose outermost constructor was written out is shown as the literal.
    fn shown(&mut self, n: Id) -> Part {
        let graph = &self.s.graph;
        let literals = graph
            .parts(n)
            .first()
            .is_some_and(|&it| graph.is_literal(it));
        if matches!(graph[n].shape, Shape::Con(_)) && literals {
            return Part::Val(self.cx, self.val(n));
        }
        let t = graph[n].term;
        Part::Tm(self.cx, self.with_names(t))
    }

    /// With the names that the text gave its binders, where it stems from a text.
    fn with_names(&mut self, t: Tm) -> Tm {
        let terms = self.tc.m.terms;
        while let Some([plain, named]) = self.named.pop() {
            if plain != named && self.names.insert(plain, named).is_none() {
                let both = terms.children(plain).iter().zip(terms.children(named));
                self.named.extend(both.map(|(&a, &b)| [a, b]));
            }
        }
        if self.names.is_empty() {
            return t;
        }
        (self.tc.m).rewrite(t, &mut |_, t, _| self.names.get(&t).copied())
    }

    fn both(&mut self, [left, right]: [Id; 2]) -> Part {
        let both = vec![("left", self.shown(left)), ("right", self.shown(right))];
        Part::Form("sides", both)
    }

    pub fn taken(&mut self, e: u32) -> (&'static str, Fields) {
        let it = self.s.equations[e as usize].clone();
        let term = Part::Tm(self.cx, it.term);
        match it.by {
            By::Entry(k) => ("Entry", vec![("entry", quoted(self.entries[k].text))]),
            By::Instance { copied: true, .. } => ("Instance", vec![("instance", term)]),
            By::Instance { entry, .. } => {
                let entry = ("entry", quoted(self.entries[entry].text));
                (
                    "InstanceNotCopied",
                    vec![entry, ("sides", self.both(it.sides))],
                )
            }
            By::Hypothesis => {
                // (the text cannot name what the goal binds)
                let entered = self.cx.depth - self.tc.cx.depth;
                let bound = self.tc.m.terms.mentions(it.term, 0, entered);
                let name = if bound { Part::Absent } else { term };
                let sides = self.both(it.sides);
                ("Hypothesis", vec![("name", name), ("sides", sides)])
            }
            By::Field(_) | By::Listed(_) => ("Field", vec![("field", term)]),
            By::Law { law, from } => {
                let law = match law {
                    Law::Injective(_) => "Injective",
                    Law::Apart => "Apart",
                    Law::EqualFields(_) => "EqualFields",
                };
                let [sides, from] = [it.sides, from].map(|it| self.both(it));
                (
                    "ByALaw",
                    vec![("sides", sides), ("law", Part::Word(law)), ("from", from)],
                )
            }
        }
    }

    /// By which steps the proof went.
    pub fn went_by(&mut self, proof: &Proof) -> Part {
        let laws = proof.laws.iter().map(|it| it.0);
        let plain = proof
            .takes()
            .into_iter()
            .filter(|e| proof.laws.iter().all(|it| it.0 != *e));
        let all = Vec::from_iter(plain.chain(laws));
        let numbers = Map::from_iter(all.iter().copied().zip(0..));
        let steps = |lines: &[Line]| {
            let number = |e: &u32| Part::Number(numbers[e]);
            let step = |it: &Line| {
                let by = Part::List(it.by.iter().map(number).collect());
                Part::Row(vec![("by", by), ("forward", Part::Flag(it.forward))])
            };
            Part::List(lines.iter().map(step).collect())
        };
        let equation = |&e: &u32| {
            let (form, mut fields) = self.taken(e);
            let own = proof.laws.iter().find(|it| it.0 == e);
            fields.extend(own.map(|it| ("went_by", steps(&it.1))));
            Part::Form(form, fields)
        };
        let equations = Part::List(all.iter().map(equation).collect());
        Part::Form(
            "went-by",
            vec![("steps", steps(&proof.lines)), ("equations", equations)],
        )
    }

    /// Hands the kernel the entries that the proof does not hold, and notes those by which no step went.
    fn tells_of_the_entries(&mut self, proof: &Proof) {
        let (terms, mut seen) = (self.tc.m.terms, Set::default());
        // (what a term shares with its copies under more variables)
        let key = |t: Tm, under: u32| (terms.weight(t), terms.loose(t).saturating_sub(under));
        let (mut paths, mut todo) = (Map::<_, Vec<_>>::default(), vec![(proof.body, 1)]);
        while let Some((t, under)) = todo.pop().filter(|_| !self.entries.is_empty()) {
            if let Node::ExtApp(path, _) = terms.node(t) {
                let like = paths.entry(key(path, under)).or_default();
                like.push((path, under));
            }
            let parts = terms.kids(t).map(|(it, more)| (it, under + more));
            todo.extend(parts.filter(|&it| seen.insert(it)));
        }
        let (mut taken, mut copied) = (Set::default(), Set::default());
        for e in proof.takes() {
            let it = &self.s.equations[e as usize];
            taken.insert(it.term);
            if let By::Instance { entry, .. } = it.by {
                copied.insert(entry);
            }
        }
        let (entered, mut idle) = (self.cx.depth - self.tc.cx.depth, Vec::new());
        let mut all = Vec::from_iter(self.entries.clone().into_iter().enumerate());
        all.sort_by_key(|it| !self.has_waited(it.0));
        for (k, it) in all {
            let term = self.tc.m.shift(it.term, entered);
            let took = taken.contains(&term) || copied.contains(&k);
            let mut like = paths.get(&key(term, 0)).into_iter().flatten();
