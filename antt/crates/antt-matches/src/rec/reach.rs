

























                            &[],
                            Asked::new(Rule::Reach, Premise::Declared),
                            call,
                            node.at,
                            one_element: false,
                            pattern,
                            place,
                            s,
                        )?
                        // (`one_element` is for the words, and is sought where a refusal is certain: `told`.)
                        break 'entries;
                        first_of_the_reach: st.tell(e0),
                        invariant: Invariant::Telescope,
                        let by_a_call = ReachStart::Call {
                        let call = CallAt::of(c.call);
                        let pattern = descent::pattern_at(s, f, c.clause, place, c.call.at);
                        let place = place.clone();
                        not_before: Box::new(no.told(st)),
                        parameter: k as u32,
                        st.asked(
                        start = Some((i, by_a_call));
                        starts_there_for: told(s, st, start.clone(), e0, at)?,
                        state: st.told(),
                        y: st.tell(y),
                        };
                    // y's own type would be typed over y or over what follows it.
                    _ => true,
                    if !st.asked(repeats, s, by_declared, &[], at)? {
                    let repeats = descent::repeats(s, f, *c, super::read_at(alive, c, place));
                    None => None,
                    None => Why::Internal(Fault::StateBroken {
                    repeats.push(column);
                    Some((_, start)) => Why::ParametersInTheReach {
                    Some(descent::Written::Pat(pattern)) => has_a_hypothesis(pattern),
                    Some(place) => {
                    }
                    }
                    }),
                    },
                .clone()
                .expect("an entry stands from e₀ to y, so something has named e₀");
                entry: entry.expect("what stays is live"),
                entry: st.tell(entry),
                first_of_the_reach: st.tell(e0),
                for c in count.iter().filter(|c| all_are_read || of_this_case(c)) {
                if st.asked(again, s, by_declared, &[], at)? && !repeats.contains(&column) {
                let again = descent::repeats(s, f, c, super::read_at(alive, &c, place));
                let all_are_read = node.beneath.iter().all(|n| super::later(n, place));
                let column = place.column as u32;
                let why = match &start {
                let written = match y.as_variable().and_then(|y| y.place.as_ref()) {
                match written {
                None => true,
                not_before: Box::new(no.told(st)),
                return Err(st.refused(s, why, at).into());
                Some(pattern) => has_a_hypothesis(pattern),
                starts_there_for: told(s, st, starts_there_for, e0, at)?,
                y: st.tell(y),
                }
                }
                }
                };
                };
            &[*p],
            .declared
            .find(|&i| st.delta[i].brought_in().is_some() && st.standing(i) == Standing::Stays)
            .is_some_and(|(_, _, decl)| decl.fields.iter().any(|f| f.recursive.is_some())),
            .pick(cons)
            // `judge::what_stays` was given `st` and a copy taken from it, so the entry that it names is live.
            applied,
            Asked::new(Rule::Reach, Premise::Witness),
            at,
            call: c.call.id,
            count.push(*c);
            entry: Some(st.tell(&st.delta[i])),
            Err(fault) => return Err(st.refused(s, Why::Internal(fault), at).into()),
            Err(no) => {
            for place in places(entry) {
            for place in sigma.iter().flat_map(places) {
            leaf,
            let (_, starts_there_for) = start
            let entry = st.position(entry.var).map(|i| st.tell(&st.delta[i]));
            let why = Why::ReachNotMovable {
            let why = Why::StaysOver {
            None => {
            of: c.call.of.0 as usize,
            Ok(witnessed) => parameters.push(witnessed),
            Ok(yes) => yes,
            path: self.path.clone(),
            repeats,
            return Err(st.refused(s, why, at).into());
            return Err(st.refused(s, why, at).into());
            return Err(st.refused(s, why, at).into());
            return false;
            s,
            self.earliest = Some((i, self.path.clone()));
            Some(clause) => match slot.and_then(|slot| clause.open_at(slot).next()) {
            steps,
            what: Undesigned::BroughtInThatStays,
            witness,
            y: self.st.tell(&self.st.delta[self.y]),
            }
            }
            }
            }
            },
            };
            };
        && let Some(e) = e0.as_variable()
        && let Some(i) = (0..st.delta.len())
        && s.seeking()
        && start.as_ref().is_none_or(|(j, _)| i < *j)
        &from,
        &self,
        'entries: for (i, entry) in st.delta[..node.y].iter().enumerate() {
        (self.st).asked(answer, s, Asked::new(Rule::Reach, premise), &[t], self.at)
        )? {
        *one_element = st.asked(one, s, by, &[e.bound.typed()], at)?.is_ok();
        .filter(|first| *first < node.y)
        .map(|first| (first, ReachStart::Block));
        // "Repeats" is said of a function's calls of itself alone (11.9.1).
        // No constructor is written against y: the clause stands beneath every case.
        _ => true,
        all: judge::whole_from(st, st.delta[0].key()),
        answer: Ask<R>,
        Asked::new(Rule::Reach, Premise::Stays),
        at,
        block: None,
        count.extend(&node.left);
        e0.key(),
        earliest: None,
        Entry::Cube(c) => c.places.iter().flatten().collect(),
        Entry::Variable(v) => v.place.iter().collect(),
        Err((entry, no)) => {
        if counts {
        if has_a_face || st.standing(i) == Standing::Stays {
        if let Some(why) = depend::read_down(s, &mut reading, *t, at)? {
        if of_itself {
        if self.earliest.as_ref().is_none_or(|(j, _)| i < *j) {
        let before = judge::holds_before(s, t, self.st.delta[0].key(), &self.all);
        let before = judge::lives_before(s, *p, e0.key(), by, &stays);
        let by = Asked::new(Rule::Reach, Premise::Parameters);
        let by = Asked::new(Rule::Reach, Premise::TypeHead);
        let counts = match alive.iter().find(|a| a.clause == c.clause.id) {
        let has_a_face = entry.as_cube().is_some_and(|cube| !cube.faces.is_empty());
        let mut repeats: Vec<u32> = Vec::new();
        let of_itself = c.call.of == f.id;
        let one = judge::elements(s, e.bound.ty);
        let Some(i) = self.st.position(x).filter(|&i| i < self.y) else {
        let why = Why::NotDesigned {
        let witness = judge::witness(s, yes, Client::Parameters);
        let yes = match st.asked(before, s, by, &[*p], at)? {
        match st.asked(
        named: Vec::new(),
        Ok(self.asked(s, before, Premise::Index, t)?.is_some())
        Ok(Some(Why::IndexLeaf {
        Ok(stays) => stays,
        parameters,
        Pat::Con { cons, .. } => node
        path: TargetPlace::index(0),
        pinned,
        premise: Premise,
        reach: sigma.iter().map(Entry::key).collect(),
        reading.path = TargetPlace::index(k);
        return Err(st.refused(s, why, c.call.at).into());
        return Ok(count);
        s,
        s: &mut S,
        self.named.push(x);
        self.path.path = self.path.path.before();
        self.path.path = self.path.path.then(step);
        serves,
        serves.push(Served {
        st,
        st,
        start = Some((i, ReachStart::Index(path)));
        stays,
        t: Typed<V<S>>,
        true
        y: node.y,
        }
        }
        }
        }
        }
        }
        }
        }
        }))
        });
        };
        };
        };
        };
    ) -> Result<R, FailedOf<S>> {
    );
    //
    // (in the order of the calls' numbers, by which they are looked up: [`crate::state::served_among`])
    // 15.6, with 11.8, 4: `f r̄` is a function of all of Δᵍ, and the hypothesis is one of what the node binds again. So a
    // A block does not read the calls' text: its reach starts as above, whatever they write (11.9.4).
    // before what it bound again, y among that. (A block has none: 11.9.3, 4.)
    // By the calls' text: every entry that stands at a place at which some call that counts does not
    // By the indices. Every index is read to its end, whatever the text has named: step 5 refuses.
    // here are read. A neighboring case's clause writes another constructor in such a split's column, so read at a
    // node that serves a call has no entry of Δᵍ that stays, wherever it stands: an earlier split has put what stays
    // place beneath this case's constructor its call would name this case's field and draw the reach back across
    // positions, and is held first: with it the copy from e₀ is well typed up to y.
    // Premise 1: ps lives before e₀. Its witness is what the node's term spells (11.6, 17.3).
    // Premise 2: nothing stays from e₀ to y, and no cube there has a face. It is a matter of sorts and
    // Premise 3, which 6.1 has asked before any other use of that copy.
    // read only at the places that `super::later` accepts for EACH of them; elsewhere only the calls of clauses alive
    // repeat. Only the earliest matters.
    // the cube. That holds of an inner such split as of the outermost: neither restricts the pool (11.3 (a)).
    // What the copy from e₀ takes (6.1): e₀ and every movable entry after it.
    // What the node keeps for its calls (11.8).
    // Where the node stands beneath splits that y is later than (`Node::beneath`, 11.3), every call that counts is
    // With an empty reach, read y for e₀.
    /// `ind y`.
    /// `ind` or `rec`.
    /// `rec y`.
    /// All of Δ: step 1's copy takes it whole, also the entries that would stay under a rule that binds again.
    /// Every entry that a leaf has named ([`crate::state::Recursion::pinned`]).
    /// first, whatever the calls write (11.9.4): the position at which it begins.
    /// In a block of functions declared together the reach is all of Δ₁ but the parameter columns, which stand
    /// infinitary part has.
    /// not wanted.
    /// Nothing is bound on its answer, and a whole telescope always has a copy, so 6.1's premise on what stays is
    /// ps.
    /// such (11.3): the records of ALL such splits.
    /// t lives before Δ's first entry.
    /// The calls that it leaves in S.
    /// The calls that the node serves, each with its steps and with how many arguments an
    /// The earliest entry that a leaf has named so far, with the path to that leaf.
    /// The text on whose account the node stands.
    /// Where the walk stands.
    /// Where y is later than a split above at a type with a path constructor, so that S is the pool of the outermost
    /// X's declaration.
    /// y's position in Δ.
    /// y's position.
    /// ē.
    alive: &[Alive<S::T>],
    alive: &[Alive<S::T>],
    all: judge::AllStay<T>,
    at: At<S>,
    at: T::At,
    e0: &Entry<S::T>,
    earliest: Option<(usize, TargetPlace<T>)>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    fn asked<R>(
    fn enter(&mut self, step: TargetStep<S::T>) {
    fn leave(&mut self) {
    fn may_name(&mut self, x: Var<S>) -> bool {
    fn names_nothing(&mut self, s: &mut S, t: Typed<V<S>>) -> Result<bool, FailedOf<S>> {
    fn no(&mut self, _: &mut S, leaf: Typed<V<S>>) -> Result<Option<Why<S::T>>, FailedOf<S>> {
    for (c, steps, applied) in node.served {
    for (i, entry) in st.delta.iter().enumerate().take(node.y).skip(first) {
    for (k, p) in node.ps.iter().enumerate() {
    for (k, t) in node.indices.iter().enumerate() {
    for c in &node.left {
    if let ReachStart::Call { one_element, .. } = &mut start
    if let Some((c, ..)) = node.served.first()
    if let Some((i, path)) = reading.earliest
    if node.form == Form::Rec {
    if node.whole.is_none() {
    Ind,
    let at: At<S> = node.at;
    let by_declared = Asked::new(Rule::Reach, Premise::Declared);
    let count = that_count(s, f, st, alive, &node)?;
    let e0 = &st.delta[first];
    let first = start.as_ref().map_or(node.y, |(i, _)| *i);
    let from = st.copy_from(e0.key(), None, &[]);
    let has_a_hypothesis = |pattern: &Pat<S::T>| match pattern {
    let mut count: Vec<InClause<'f, S::T>> = node.served.iter().map(|(c, ..)| *c).collect();
    let mut parameters = Vec::new();
    let mut reading = Indices {
    let mut serves = Vec::new();
    let mut start: Option<(usize, ReachStart<S::T>)> = (node.whole)
    let of_this_case = |c: &InClause<'_, S::T>| alive.iter().any(|a| a.clause == c.clause.id);
    let pinned = std::mem::take(&mut reading.named);
    let sigma = &st.delta[first..node.y];
    let slot = st.label.slot_of(y.key());
    let stays = judge::what_stays(
    let stays = match st.asked(stays, s, Asked::new(Rule::Reach, Premise::Stays), &[], at)? {
    let y = &st.delta[node.y];
    let y = &st.delta[node.y];
    match entry {
    mut start: ReachStart<S::T>,
    named: Vec<T::Var>,
    node: &Node<'_, 'f, S::T>,
    node: Node<'_, '_, S::T>,
    Ok(count)
    Ok(NodeAt {
    Ok(start)
    path: TargetPlace<T>,
    pub at: T::At,
    pub beneath: Vec<&'a NodeRecord<T>>,
    pub declared: &'a Declared<T>,
    pub form: Form,
    pub indices: &'a [Typed<T::V>],
    pub left: Vec<InClause<'f, T>>,
    pub ps: &'a [Typed<T::V>],
    pub served: Vec<(InClause<'f, T>, Vec<Down<T>>, usize)>,
    pub whole: Option<usize>,
    pub y: usize,
    Rec,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    serves.sort_by_key(|served| served.call);
    st: &'a State<T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    type No = Why<S::T>;
    type Stopped = FailedOf<S>;
    y: usize,
    {
    {
    {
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
    })
    };
    };
    };
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
) -> Made<S, NodeAt<S::T>> {
) -> Made<S, ReachStart<S::T>> {
) -> Made<S, Vec<InClause<'f, S::T>>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a node generalizes (11.5).
///
/// *The calls that count* (11.5): those that the node serves, together with those that it leaves in S
/// 11.5 whole: where the reach starts, its three premises, and what the node keeps for its calls.
/// 11.5, "By the indices": what the reading of y's indices has in hand. A leaf may be a live entry before y, which
/// A node that 11.3 and 11.4 have placed, before 11.5 is asked.
/// and that stand beneath one of its hypotheses. For `rec y` that is all that it leaves. For `ind y`
/// e₀'s type has one element: what the call writes there converts with e₀, so to write e₀ itself is the remedy. That is
/// is thereby named; any other leaf is step 5's refusal.
/// it is those in clauses beneath a case whose constructor is declared with a recursive field.
/// pattern of another column there. A call of a pool (11.3) can stand in a clause that is not alive at
/// so that every case of the split above counts the same calls.
/// sought in the second run alone (18.2), and only the words of the refusal depend on it.
/// The places at which an entry stands: a variable's, or each of a cube's dimensions'.
/// this node, being a neighboring case's: there it is read off the clause's own pattern at y's place,
/// Which case a clause stands beneath is read off its open constraint at y's slot, since 4.7 can send a
/// Which of the two forms a node takes (11.4).
/// Why the reach starts at e₀, for a refusal that is certain. Where a call's text starts it, the words can say more if
fn places<T: Types>(entry: &Entry<T>) -> Vec<&PatPlace<T>> {
fn that_count<'f, S: Sem>(
fn told<S: Sem>(
impl<S: Sem> Leaves<S> for Indices<'_, S::T> {
pub(super) enum Form {
pub(super) fn find<S: Sem>(
pub(super) struct Node<'a, 'f, T: Types> {
struct Indices<'a, T: Types> {
use crate::depend::{self, Leaves};
use crate::deriv::NodeAt;
use crate::judge;
use crate::sem::{Ask, Asked, At, Client, Declared, Premise, Rule, Sem, Typed, Types, V, Var};
use crate::state::{Down, Entry, NodeRecord, Served, Standing, State, TargetPlace, TargetStep};
use crate::text::{Function, Pat, PatPlace};
use crate::tree::Alive;
use crate::why::{CallAt, FailedOf, Fault, Invariant, Made, ReachStart, Undesigned, Why};
use super::descent::{self, InClause};
}
}
}
}
}
}
}
}
