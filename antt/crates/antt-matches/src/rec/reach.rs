// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a node generalizes (11.5).

use super::descent::{self, InClause};

use crate::depend::{self, Leaves};
use crate::deriv::NodeAt;
use crate::judge;
use crate::sem::{Ask, Asked, At, Client, Declared, Premise, Rule, Sem, Typed, Types, V, Var};
use crate::state::{Down, Entry, NodeRecord, Served, Standing, State, TargetPlace, TargetStep};
use crate::text::{Function, Pat, PatPlace};
use crate::tree::Alive;
use crate::why::{CallAt, FailedOf, Fault, Invariant, Made, ReachStart, Undesigned, Why};

/// Which of the two forms a node takes (11.4).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Form {
    /// `ind y`.
    Ind,
    /// `rec y`.
    Rec,
}

/// A node that 11.3 and 11.4 have placed, before 11.5 is asked.
pub(super) struct Node<'a, 'f, T: Types> {
    /// y's position in Δ.
    pub y: usize,
    /// `ind` or `rec`.
    pub form: Form,
    /// X's declaration.
    pub declared: &'a Declared<T>,
    /// ps.
    pub ps: &'a [Typed<T::V>],
    /// ē.
    pub indices: &'a [Typed<T::V>],
    /// The calls that the node serves, each with its steps and with how many arguments an
    /// infinitary part has.
    pub served: Vec<(InClause<'f, T>, Vec<Down<T>>, usize)>,
    /// The calls that it leaves in S.
    pub left: Vec<InClause<'f, T>>,
    /// Where y is later than a split above at a type with a path constructor, so that S is the pool of the outermost
    /// such (11.3): the records of ALL such splits.
    pub beneath: Vec<&'a NodeRecord<T>>,
    /// In a block of functions declared together the reach is all of Δ₁ but the parameter columns, which stand
    /// first, whatever the calls write (11.9.4): the position at which it begins.
    pub whole: Option<usize>,
    /// The text on whose account the node stands.
    pub at: T::At,
}

/// The places at which an entry stands: a variable's, or each of a cube's dimensions'.
fn places<T: Types>(entry: &Entry<T>) -> Vec<&PatPlace<T>> {
    match entry {
        Entry::Variable(v) => v.place.iter().collect(),
        Entry::Cube(c) => c.places.iter().flatten().collect(),
    }
}

/// *The calls that count* (11.5): those that the node serves, together with those that it leaves in S
/// and that stand beneath one of its hypotheses. For `rec y` that is all that it leaves. For `ind y`
/// it is those in clauses beneath a case whose constructor is declared with a recursive field.
///
/// Which case a clause stands beneath is read off its open constraint at y's slot, since 4.7 can send a
/// pattern of another column there. A call of a pool (11.3) can stand in a clause that is not alive at
/// this node, being a neighboring case's: there it is read off the clause's own pattern at y's place,
/// so that every case of the split above counts the same calls.
fn that_count<'f, S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &State<S::T>,
    alive: &[Alive<S::T>],
    node: &Node<'_, 'f, S::T>,
) -> Made<S, Vec<InClause<'f, S::T>>> {
    let mut count: Vec<InClause<'f, S::T>> = node.served.iter().map(|(c, ..)| *c).collect();
    if node.form == Form::Rec {
        count.extend(&node.left);
        return Ok(count);
    }
    let y = &st.delta[node.y];
    let slot = st.label.slot_of(y.key());
    let has_a_hypothesis = |pattern: &Pat<S::T>| match pattern {
        Pat::Con { cons, .. } => node
            .declared
            .pick(cons)
            .is_some_and(|(_, _, decl)| decl.fields.iter().any(|f| f.recursive.is_some())),
        // No constructor is written against y: the clause stands beneath every case.
        _ => true,
    };
    for c in &node.left {
        let counts = match alive.iter().find(|a| a.clause == c.clause.id) {
            Some(clause) => match slot.and_then(|slot| clause.open_at(slot).next()) {
                Some(pattern) => has_a_hypothesis(pattern),
                None => true,
            },
            None => {
                let written = match y.as_variable().and_then(|y| y.place.as_ref()) {
                    Some(place) => {
                        let pattern = descent::pattern_at(s, f, c.clause, place, c.call.at);
                        st.asked(
                            pattern,
                            s,
                            Asked::new(Rule::Reach, Premise::Declared),
                            &[],
                            node.at,
                        )?
                    }
                    None => None,
                };
                match written {
                    Some(descent::Written::Pat(pattern)) => has_a_hypothesis(pattern),
                    _ => true,
                }
            }
        };
        if counts {
            count.push(*c);
        }
    }
    Ok(count)
}

/// 11.5, "By the indices": what the reading of y's indices has in hand. A leaf may be a live entry before y, which
/// is thereby named; any other leaf is step 5's refusal.
struct Indices<'a, T: Types> {
    st: &'a State<T>,
    /// All of Δ: step 1's copy takes it whole, also the entries that would stay under a rule that binds again.
    /// Nothing is bound on its answer, and a whole telescope always has a copy, so 6.1's premise on what stays is
    /// not wanted.
    all: judge::AllStay<T>,
    /// y's position.
    y: usize,
    at: T::At,
    /// Where the walk stands.
    path: TargetPlace<T>,
    /// The earliest entry that a leaf has named so far, with the path to that leaf.
    earliest: Option<(usize, TargetPlace<T>)>,
    /// Every entry that a leaf has named ([`crate::state::Recursion::pinned`]).
    named: Vec<T::Var>,
}

impl<S: Sem> Leaves<S> for Indices<'_, S::T> {
    type No = Why<S::T>;
    type Stopped = FailedOf<S>;

    fn asked<R>(
        &self,
        s: &mut S,
        answer: Ask<R>,
        premise: Premise,
        t: Typed<V<S>>,
    ) -> Result<R, FailedOf<S>> {
        (self.st).asked(answer, s, Asked::new(Rule::Reach, premise), &[t], self.at)
    }

    /// t lives before Δ's first entry.
    fn names_nothing(&mut self, s: &mut S, t: Typed<V<S>>) -> Result<bool, FailedOf<S>> {
        let before = judge::holds_before(s, t, self.st.delta[0].key(), &self.all);
        Ok(self.asked(s, before, Premise::Index, t)?.is_some())
    }

    fn may_name(&mut self, x: Var<S>) -> bool {
        let Some(i) = self.st.position(x).filter(|&i| i < self.y) else {
            return false;
        };
        if self.earliest.as_ref().is_none_or(|(j, _)| i < *j) {
            self.earliest = Some((i, self.path.clone()));
        }
        self.named.push(x);
        true
    }

    fn no(&mut self, _: &mut S, leaf: Typed<V<S>>) -> Result<Option<Why<S::T>>, FailedOf<S>> {
        Ok(Some(Why::IndexLeaf {
            y: self.st.tell(&self.st.delta[self.y]),
            path: self.path.clone(),
            leaf,
        }))
    }

    fn enter(&mut self, step: TargetStep<S::T>) {
        self.path.path = self.path.path.then(step);
    }

    fn leave(&mut self) {
        self.path.path = self.path.path.before();
    }
}

/// Why the reach starts at e₀, for a refusal that is certain. Where a call's text starts it, the words can say more if
/// e₀'s type has one element: what the call writes there converts with e₀, so to write e₀ itself is the remedy. That is
/// sought in the second run alone (18.2), and only the words of the refusal depend on it.
fn told<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    mut start: ReachStart<S::T>,
    e0: &Entry<S::T>,
    at: At<S>,
) -> Made<S, ReachStart<S::T>> {
    if let ReachStart::Call { one_element, .. } = &mut start
        && let Some(e) = e0.as_variable()
        && s.seeking()
    {
        let by = Asked::new(Rule::Reach, Premise::TypeHead);
        let one = judge::elements(s, e.bound.ty);
        *one_element = st.asked(one, s, by, &[e.bound.typed()], at)?.is_ok();
    }
