// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A check of the reading by other means: a search for a counterexample among small values.
//!
//! Where the reading says that a group's calls descend, no arguments can lead by calls back to
//! themselves. This search takes the same points and calls, makes every small vector of arguments
//! that the group's own constructors can build, follows every call from each, and looks for a way
//! round. It shares with the reading how patterns and calls are read ([`Point`], [`Sym`]) and nothing
//! of the graphs, their composition or the test on them. A way round refutes the reading. Finding none proves
//! nothing: a chain that only ever grows is not a way round, and the values are few.
//!
//! An argument of which a call says nothing is tried at every small value; one that it bounds by a
//! place, at every small value within the bound.
//!
//! The values are untyped, and what the reading derives from a point's index equations holds of well-typed
//! arguments only. So a point is entered only with values of which its equations can hold
//! ([`can_hold`]). That is decided here on the values themselves, by other code than the reading's: the two
//! share the equations as they are read from the text ([`super::indices::read`]), and nothing of what the
//! reading makes of them.

use std::collections::BTreeMap;
use std::rc::Rc;

use antt_elab::ast::GlobalId;

use super::indices::Ix;
use super::{Call, Fields, FunctionId, Group, PlaceId, Point, Rel, Shape, Slot, Sym};

/// A value, as far as patterns can tell values apart.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Val {
    /// a constructor on the fields that some pattern or call of the group writes, or that count
    Con(Vec<GlobalId>, Vec<(Slot, Val)>, Rc<Fields>),
    Tuple(Vec<Val>),
    /// a value that no constructor pattern of the group matches; its size is the least there is
    Atom,
}

impl Val {
    fn size(&self) -> usize {
        match self {
            Val::Con(_, args, fields) => {
                let counting = args
                    .iter()
                    .filter(|(slot, _)| fields.recursive.contains(slot));
                1 + counting.map(|(_, v)| v.size()).max().unwrap_or(0)
            }
            Val::Tuple(_) | Val::Atom => 0,
        }
    }

    /// How many tuples stand directly inside one another at its head.
    fn tuples(&self) -> usize {
        match self {
            Val::Tuple(parts) => 1 + parts.iter().map(Val::tuples).max().unwrap_or(0),
            Val::Con(..) | Val::Atom => 0,
        }
    }

    fn depth(&self) -> usize {
        match self {
            Val::Con(_, args, _) => 1 + args.iter().map(|(_, v)| v.depth()).max().unwrap_or(0),
            Val::Tuple(parts) => parts.iter().map(Val::depth).max().unwrap_or(0),
            Val::Atom => 0,
        }
    }
}

/// A constructor's fields, and what is built at each of those that do not count.
type Built = (Rc<Fields>, BTreeMap<Slot, Sketch>);

/// What the group's texts build at one argument, or at one field that does not count: the
/// constructors, each with such a sketch for each of its fields that do not count. A field that
/// counts is built like the whole.
#[derive(Default)]
struct Sketch {
    cons: BTreeMap<Vec<GlobalId>, Built>,
    tuple: Vec<Sketch>,
}

impl Sketch {
    fn field(&mut self, named: &[GlobalId], fields: &Rc<Fields>, slot: &Slot) -> &mut Sketch {
        if fields.recursive.contains(slot) {
            self.cons
                .entry(named.to_vec())
                .or_insert_with(|| (Rc::clone(fields), BTreeMap::new()));
            return self;
        }
        let entry = self.cons.entry(named.to_vec());
        let (_, others) = entry.or_insert_with(|| (Rc::clone(fields), BTreeMap::new()));
        others.entry(slot.clone()).or_default()
    }

    fn part(&mut self, k: usize) -> &mut Sketch {
        while self.tuple.len() <= k {
            self.tuple.push(Sketch::default());
        }
        &mut self.tuple[k]
    }

    fn add_pattern(&mut self, point: &Point, place: PlaceId) {
        match &point[place].shape {
            Shape::Con {
                named,
                fields: Some(fields),
                written,
            } => {
                self.cons
                    .entry(named.clone())
                    .or_insert_with(|| (Rc::clone(fields), BTreeMap::new()));
                for (slot, field) in written {
                    self.field(named, fields, slot).add_pattern(point, *field);
                }
            }
            Shape::Tuple(parts) => {
                for (k, part) in parts.iter().enumerate() {
                    self.part(k).add_pattern(point, *part);
                }
            }
            // what an index equation says outright that the value is
            Shape::Any => {
                for (a, b) in &point.equations.equations {
                    for (this, other) in [(a, b), (b, a)] {
                        if matches!(this, Ix::Place(p) if *p == place) {
                            self.add_side(point, other);
                        }
                    }
                }
            }
            Shape::Con { fields: None, .. } => {}
        }
    }

    fn add_side(&mut self, point: &Point, side: &Ix) {
        match side {
            Ix::Con { con, fields, args } => {
                self.cons
                    .entry(vec![*con])
                    .or_insert_with(|| (Rc::clone(fields), BTreeMap::new()));
                for (slot, arg) in args {
                    self.field(&[*con], fields, slot).add_side(point, arg);
                }
            }
            Ix::Tuple(parts) => {
                for (k, part) in parts.iter().enumerate() {
                    self.part(k).add_side(point, part);
                }
            }
            Ix::Place(p) if !matches!(point[*p].shape, Shape::Any) => self.add_pattern(point, *p),
            Ix::Place(_) | Ix::Hidden(_) => {}
        }
    }

    fn add_term(&mut self, term: &Sym) {
        match term {
            Sym::Con {
                named,
                fields,
                args,
            } => {
                self.cons
                    .entry(named.clone())
                    .or_insert_with(|| (Rc::clone(fields), BTreeMap::new()));
                for (slot, arg) in args {
                    self.field(named, fields, slot).add_term(arg);
                }
            }
            Sym::Tuple(parts) => {
                for (k, part) in parts.iter().enumerate() {
                    self.part(k).add_term(part);
                }
            }
            Sym::Var { .. } | Sym::Arbitrary | Sym::Unread(_) => {}
        }
    }

    /// Every value it builds with at most `depth` constructors on top of one another; `None` if
    /// they are more than `MANY`.
    fn values(&self, depth: usize) -> Option<Vec<Val>> {
        if !self.tuple.is_empty() {
            let parts: Option<Vec<Vec<Val>>> = self.tuple.iter().map(|s| s.values(depth)).collect();
            return Some(product(&parts?)?.into_iter().map(Val::Tuple).collect());
        }
        let mut all = vec![Val::Atom];
        let Some(inner) = depth.checked_sub(1) else {
            return Some(all);
        };
        for (named, (fields, others)) in &self.cons {
            let mut slots: Vec<&Slot> = fields.recursive.iter().chain(others.keys()).collect();
            slots.sort();
            let choices: Option<Vec<Vec<Val>>> = (slots.iter())
                .map(|slot| others.get(*slot).unwrap_or(self).values(inner))
                .collect();
            for args in product(&choices?)? {
                let args = slots.iter().map(|s| (*s).clone()).zip(args).collect();
                all.push(Val::Con(named.clone(), args, Rc::clone(fields)));
            }
            if all.len() > MANY {
                return None;
            }
        }
        Some(all)
    }
}

/// The most values, vectors or targets of one call that the search will make.
const MANY: usize = 3_000;

/// Every way of taking one of each.
fn product(choices: &[Vec<Val>]) -> Option<Vec<Vec<Val>>> {
    let mut all = vec![Vec::new()];
    for choice in choices {
        if all.len() * choice.len() > MANY {
            return None;
        }
        all = (all.iter())
            .flat_map(|so_far| {
                choice
                    .iter()
                    .map(move |v| [so_far.as_slice(), std::slice::from_ref(v)].concat())
            })
            .collect();
    }
    Some(all)
}

/// A function of the group entered with arguments, one for each of its slots in order.
type Node = (FunctionId, Vec<Val>);

struct Search<'a> {
    group: &'a Group,
    calls: &'a [Call],
    /// per function: its slots, each with what is built there
    slots: BTreeMap<FunctionId, BTreeMap<Slot, Sketch>>,
    depth: usize,
    /// `false` while the node is on the way being followed, `true` once everything from it has been
    done: BTreeMap<Node, bool>,
    /// something was left out for being too much
    cut_short: bool,
}

/// What the search came to.
pub enum Found {
    /// arguments that lead by calls back to themselves, in words
    WayRound(String),
    /// none; `true` if the search left something out for being too much
    Nothing(bool),
}

/// Search the group, its calls being `calls`.
pub fn search(group: &Group, calls: &[Call]) -> Found {
    let mut slots: BTreeMap<FunctionId, BTreeMap<Slot, Sketch>> = BTreeMap::new();
    for point in &group.points {
        let of_function = slots.entry(point.function).or_default();
        for (slot, place) in &point.args {
            of_function
                .entry(slot.clone())
                .or_default()
                .add_pattern(point, *place);
        }
    }
    for call in calls {
        let of_function = slots.entry(call.to).or_default();
        for (slot, arg) in &call.args {
            // (an argument beyond every pattern of the function called bears on nothing)
            if let Some(sketch) = of_function.get_mut(slot) {
                sketch.add_term(arg);
