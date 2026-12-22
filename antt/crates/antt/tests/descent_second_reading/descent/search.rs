






























                            self.add_side(point, other);
                        .all(|(slot, arg)| field(&xs, &slot).is_none_or(|x| agree(x, arg, found))))
                        .find(|(s, _)| s == slot)
                        .into_iter()
                        .iter()
                        .map_or(&Val::Atom, |(_, v)| v);
                        continue;
                        field(&ys, slot).is_none_or(|y| agree(Open::Known(x.clone()), y, found))
                        if matches!(this, Ix::Place(p) if *p == place) {
                        let arg = args.get(*slot).unwrap_or(&Sym::Arbitrary);
                        return Some(way);
                        self.values_of(arg, others.get(*slot).unwrap_or(sketch), at)
                        self.values_of(call.args.get(slot).unwrap_or(&Sym::Arbitrary), sketch, &at)
                        }
                    && args
                    && xs.iter().all(|(slot, x)| {
                    .all(|(part, v)| matches(point, *part, v, at))
                    .all(|(slot, x)| ys.remove(&slot).is_none_or(|y| agree(x, y, found)))
                    .args
                    .collect();
                    .collect();
                    .collect();
                    .entry(named.clone())
                    .entry(named.clone())
                    .entry(vec![*con])
                    .filter(|(slot, _)| fields.recursive.contains(slot));
                    .get(slot)
                    .into_iter()
                    .is_none_or(|place| matches(point, *place, value, &mut at))
                    .iter()
                    .iter()
                    .iter()
                    .map(move |v| [so_far.as_slice(), std::slice::from_ref(v)].concat())
                    .map(|(part, sketch)| self.values_of(part, sketch, at))
                    .map(|(slot, sketch)| {
                    .map(|slot| {
                    .or_insert_with(|| (Rc::clone(fields), BTreeMap::new()));
                    .or_insert_with(|| (Rc::clone(fields), BTreeMap::new()));
                    .or_insert_with(|| (Rc::clone(fields), BTreeMap::new()));
                    .zip(values)
                    // (a chain that grows for ever is not what this search can find)
                    continue;
                    for (this, other) in [(a, b), (b, a)] {
                    if let Some(way) = self.follow((call.to, target)) {
                    if target.iter().any(grown) {
                    let arg = args
                    let args = slots.iter().map(|s| (*s).clone()).zip(args).collect();
                    let grown = |v: &Val| v.depth() > self.depth + 1 || v.tuples() > 8;
                    matches(point, *field, arg, at)
                    self.cut_short = true;
                    self.field(&[*con], fields, slot).add_side(point, arg);
                    self.field(named, fields, slot).add_pattern(point, *field);
                    self.field(named, fields, slot).add_term(arg);
                    self.part(k).add_pattern(point, *part);
                    self.part(k).add_side(point, part);
                    self.part(k).add_term(part);
                    Val::Con(named.clone(), args, Rc::clone(fields))
                    }
                    }
                    }
                    })
                    })
                    }))
                && parts
                && written.iter().all(|(slot, field)| {
                && xs
                .add_pattern(point, *place);
                .collect();
                .entry(named.to_vec())
                .entry(slot.clone())
                .map(|slot| others.get(*slot).unwrap_or(self).values(inner))
                .or_default()
                .or_insert_with(|| (Rc::clone(fields), BTreeMap::new()));
                1 + counting.map(|(_, v)| v.size()).max().unwrap_or(0)
                all.push(Val::Con(named.clone(), args, Rc::clone(fields)));
                args,
                args,
                choice
                continue;
                fields,
                fields,
                fields: Some(fields),
                for (a, b) in &point.equations.equations {
                for (k, part) in parts.iter().enumerate() {
                for (k, part) in parts.iter().enumerate() {
                for (k, part) in parts.iter().enumerate() {
                for (slot, arg) in args {
                for (slot, arg) in args {
                for (slot, field) in written {
                for target in targets {
                let (_, others) = sketch.cons.get(named)?;
                let all = product(&choices?)?.into_iter().map(|args| {
                let args = slots.iter().map(|s| (*s).clone()).zip(args).collect();
                let choices: Option<Vec<Vec<Val>>> = (parts.iter().zip(&sketch.tuple))
                let choices: Option<Vec<Vec<Val>>> = (self.slots[&call.to].iter())
                let choices: Option<Vec<Vec<Val>>> = (slots.iter())
                let counting = args
                let mut slots: Vec<&Slot> = fields.recursive.iter().chain(others.keys()).collect();
                let Some(targets) = choices.and_then(|c| product(&c)) else {
                named,
                named,
                named,
                None => Some(Vec::new()),
                place,
                place,
                place,
                point
                rel: Rel::AtMost,
                rel: Rel::Below,
                rel: Rel::Is,
                return Found::WayRound(way);
                return None;
                self.cons
                self.cons
                self.cons
                sketch.add_term(arg);
                slots.sort();
                Some(all.collect())
                Some(bound) => within(bound),
                Some(product(&choices?)?.into_iter().map(Val::Tuple).collect())
                written,
                || (!apart
                || (!apart && named != other)
                || (named.contains(&c)
                || others.path
                }
                }
                }
                }
                }
                }
                }
                }
                })
                });
                };
            !holds(&other, k, found) && found.insert(k, other).is_none()
            .collect();
            .flat_map(|so_far| {
            // (an argument beyond every pattern of the function called bears on nothing)
            // what an index equation says outright that the value is
            c == d
            fields.path
            fields.path
            for args in product(&choices?)? {
            for call in calls.iter().filter(|c| c.from == p) {
            if !entered || !can_hold(point, &at) {
            if all.len() > MANY {
            if let Some(sketch) = of_function.get_mut(slot) {
            if let Some(way) = search.follow((f, vector)) {
            Ix::Con { con, fields, args } => {
            Ix::Place(_) | Ix::Hidden(_) => {}
            Ix::Place(p) if !matches!(point[*p].shape, Shape::Any) => self.add_pattern(point, *p),
            Ix::Tuple(parts) => {
            known.len() == ys.len() && known.zip(ys).all(|(x, y)| agree(x, y, found))
            let all = sketch.values(self.depth)?;
            let apart = !named.iter().any(|c| other.contains(c));
            let args = args.iter().map(|(slot, a)| (slot.clone(), open(a, at)));
            let choices: Option<Vec<Vec<Val>>> = (slots.iter())
            let entered = slots.into_iter().all(|(slot, value)| {
            let known = xs.into_iter().map(Open::Known);
            let known = |v: Vec<Val>| v.into_iter().map(Open::Known);
            let mut at = vec![Val::Atom; point.places.len()];
            let mut slots: Vec<&Slot> = fields.recursive.iter().chain(others.keys()).collect();
            let parts: Option<Vec<Vec<Val>>> = self.tuple.iter().map(|s| s.values(depth)).collect();
            let point = &group[p];
            let slots = self.slots[&node.0].keys().zip(&node.1);
            named == other
            None => {}
            of_function
            Open::Con(*con, args.collect())
            parts.len() == values.len()
            return None;
            return None;
            return self;
            return Some(all);
            return Some(product(&parts?)?.into_iter().map(Val::Tuple).collect());
            s.slots[&f].values().map(|k| k.values(depth)).collect();
            self.cons
            self.cut_short = true;
            self.tuple.push(Sketch::default());
            Shape::Any => {
            Shape::Con {
            Shape::Con { fields: None, .. } => {}
            Shape::Tuple(parts) => {
            slots.sort();
            Some(all.into_iter().filter(|v| v.size() <= bound).collect())
            Some(false) => return Some(format!("{node:?}")),
            Some(true) => return None,
            Sym::Con {
            Sym::Con {
            Sym::Tuple(_) | Sym::Arbitrary | Sym::Unread(_) => sketch.values(self.depth),
            Sym::Tuple(parts) => {
            Sym::Tuple(parts) if parts.len() == sketch.tuple.len() => {
            Sym::Var {
            Sym::Var {
            Sym::Var {
            Sym::Var { .. } | Sym::Arbitrary | Sym::Unread(_) => {}
            Val::Atom => 0,
            Val::Con(..) | Val::Atom => 0,
            Val::Con(_, args, _) => 1 + args.iter().map(|(_, v)| v.depth()).max().unwrap_or(0),
            Val::Con(_, args, fields) => {
            Val::Tuple(_) | Val::Atom => 0,
            Val::Tuple(parts) => 1 + parts.iter().map(Val::tuples).max().unwrap_or(0),
            Val::Tuple(parts) => parts.iter().map(Val::depth).max().unwrap_or(0),
            xs.len() == ys.len() && known(xs).zip(known(ys)).all(|(x, y)| agree(x, y, found))
            xs.len() == ys.len() && xs.into_iter().zip(ys).all(|(x, y)| agree(x, y, found))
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
            } => match at[place.0].size().checked_sub(1) {
            } => Some(vec![at[place.0].clone()]),
            } => within(at[place.0].size()),
            } => {
            } => {
            } => {
            })
            });
            },
        && let Some(value) = found.get(k)
        &mut self.tuple[k]
        (Open::Con(c, xs), Open::Con(d, mut ys)) => {
        (Open::Hidden(j), Open::Hidden(k)) if j == k => true,
        (Open::Hidden(k), other) | (other, Open::Hidden(k)) => {
        (Open::Known(Val::Atom), Open::Known(Val::Atom)) => true,
        (Open::Known(Val::Con(named, xs, fields)), Open::Con(c, args))
        (Open::Known(Val::Con(named, xs, fields)), Open::Known(Val::Con(other, ys, others))) => {
        (Open::Known(Val::Tuple(xs)), Open::Known(Val::Tuple(ys))) => {
        (Open::Known(Val::Tuple(xs)), Open::Tuple(ys))
        (Open::Tuple(xs), Open::Tuple(ys)) => {
        (Shape::Any, _) => true,
        (Shape::Con { .. } | Shape::Tuple(_), _) => false,
        (Shape::Con { named, written, .. }, Val::Con(other, args, _)) => {
        (Shape::Tuple(parts), Val::Tuple(values)) => {
        _ => false,
        all = (all.iter())
        calls,
        carried.map(|(_, v)| Open::Known(v.clone()))
        cut_short: false,
        depth: 0,
        done: BTreeMap::new(),
        for (named, (fields, others)) in &self.cons {
        for (slot, arg) in &call.args {
        for (slot, place) in &point.args {
        for p in group.points_of(node.0) {
        for vector in vectors(&search, f, depth).expect("it fits") {
        group,
        if !self.tuple.is_empty() {
        if all.len() * choice.len() > MANY {
        if fields.recursive.contains(slot) {
        if self.done.len() > 20 * MANY {
        Ix::Con { con, args, .. } => {
        Ix::Hidden(k) => Open::Hidden(*k),
        Ix::Place(place) => Open::Known(at[place.0].clone()),
        Ix::Tuple(parts) => Open::Tuple(parts.iter().map(|p| open(p, at)).collect()),
        let (_, others) = entry.or_insert_with(|| (Rc::clone(fields), BTreeMap::new()));
        let (group, calls) = (self.group, self.calls);
        let carried = args.iter().find(|(s, _)| s == slot);
        let choices: Option<Vec<Vec<Val>>> =
        let entry = self.cons.entry(named.to_vec());
        let mut all = vec![Val::Atom];
        let of_function = slots.entry(call.to).or_default();
        let of_function = slots.entry(point.function).or_default();
        let Some(inner) = depth.checked_sub(1) else {
        let within = |bound: usize| {
        match &point[place].shape {
        match self {
        match self {
        match self {
        match self.done.get(&node) {
        match side {
        match term {
        match term {
        None
        Open::Con(_, args) => args.values().any(|a| holds(a, hidden, found)),
        Open::Hidden(k) => k == hidden,
        Open::Known(_) => false,
        Open::Tuple(parts) => parts.iter().any(|p| holds(p, hidden, found)),
        others.entry(slot.clone()).or_default()
        product(&choices?)
        return Found::Nothing(true);
        self.done.insert(node, true);
        self.done.insert(node.clone(), false);
        slots,
        Some(all)
        while self.tuple.len() <= k {
        x = value.clone();
        | (Open::Con(c, args), Open::Known(Val::Con(named, xs, fields))) => {
        | (Open::Tuple(ys), Open::Known(Val::Tuple(xs))) => {
        |s: &Search<'_>, depth: usize| functions.iter().all(|f| vectors(s, *f, depth).is_some());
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
        };
        };
    // the deepest values of which there are not too many
    /// `false` while the node is on the way being followed, `true` once everything from it has been
    /// a constructor on the fields that some pattern or call of the group writes, or that count
    /// a value that no constructor pattern of the group matches; its size is the least there is
    /// arguments that lead by calls back to themselves, in words
    /// Every value it builds with at most `depth` constructors on top of one another; `None` if
    /// Follow every call from `node`; a way round, if one is met.
    /// How many tuples stand directly inside one another at its head.
    /// is built where it stands.
    /// none; `true` if the search left something out for being too much
    /// per function: its slots, each with what is built there
    /// something was left out for being too much
    /// The small values that `term` may have where the caller's places hold `at`; `sketch` says what
    /// they are more than `MANY`.
    at[place.0] = value.clone();
    Atom,
    calls: &'a [Call],
    Con(GlobalId, BTreeMap<Slot, Open>),
    Con(Vec<GlobalId>, Vec<(Slot, Val)>, Rc<Fields>),
    cons: BTreeMap<Vec<GlobalId>, Built>,
    cut_short: bool,
    depth: usize,
    done: BTreeMap<Node, bool>,
    fn add_pattern(&mut self, point: &Point, place: PlaceId) {
    fn add_side(&mut self, point: &Point, side: &Ix) {
    fn add_term(&mut self, term: &Sym) {
    fn depth(&self) -> usize {
    fn field(&mut self, named: &[GlobalId], fields: &Rc<Fields>, slot: &Slot) -> &mut Sketch {
    fn follow(&mut self, node: Node) -> Option<String> {
    fn part(&mut self, k: usize) -> &mut Sketch {
    fn size(&self) -> usize {
    fn tuples(&self) -> usize {
    fn values(&self, depth: usize) -> Option<Vec<Val>> {
    fn values_of(&self, term: &Sym, sketch: &Sketch, at: &[Val]) -> Option<Vec<Val>> {
    for &f in &functions {
    for call in calls {
    for choice in choices {
    for point in &group.points {
    Found::Nothing(search.cut_short)
    group: &'a Group,
    Hidden(usize),
    Known(Val),
    let field = |args: &[(Slot, Val)], slot: &Slot| {
    let fits =
    let functions: Vec<FunctionId> = search.slots.keys().copied().collect();
    let mut all = vec![Vec::new()];
    let mut found = BTreeMap::new();
    let mut search = Search {
    let mut sides = point.equations.equations.iter();
    let mut slots: BTreeMap<FunctionId, BTreeMap<Slot, Sketch>> = BTreeMap::new();
    let Some(depth) = (1..=3).rev().find(|d| fits(&search, *d)) else {
    let vectors = |s: &Search<'_>, f: FunctionId, depth: usize| {
    match (&point[place].shape, value) {
    match (looked_up(a, found), looked_up(b, found)) {
    match looked_up(x.clone(), found) {
    match side {
    Nothing(bool),
    search.cut_short = depth < 3;
    search.depth = depth;
    sides.all(|(a, b)| agree(open(a, at), open(b, at), &mut found))
    slots: BTreeMap<FunctionId, BTreeMap<Slot, Sketch>>,
    Some(all)
    Tuple(Vec<Open>),
    Tuple(Vec<Val>),
    tuple: Vec<Sketch>,
    WayRound(String),
    while let Open::Hidden(k) = &x
    x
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
    }
    }
    }
    };
    };
    };
    };
#[derive(Clone)]
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! ([`can_hold`]). That is decided here on the values themselves, by other code than the reading's: the two
//! A check of the reading by other means: a search for a counterexample among small values.
//! An argument of which a call says nothing is tried at every small value; one that it bounds by a
//! arguments only. So a point is entered only with values of which its equations can hold
//! nothing: a chain that only ever grows is not a way round, and the values are few.
//! of the graphs, their composition or the test on them. A way round refutes the reading. Finding none proves
//! place, at every small value within the bound.
//! reading makes of them.
//! round. It shares with the reading how patterns and calls are read ([`Point`], [`Sym`]) and nothing
//! share the equations as they are read from the text ([`super::indices::read`]), and nothing of what the
//! that the group's own constructors can build, follows every call from each, and looks for a way
//! The values are untyped, and what the reading derives from a point's index equations holds of well-typed
//! themselves. This search takes the same points and calls, makes every small vector of arguments
//! Where the reading says that a group's calls descend, no arguments can lead by calls back to
/// `at`. Two values are the same if they are built alike; a field that a value does not carry (see [`Val`])
/// `x`, or what has been found for it if it is a hidden value.
/// A constructor's fields, and what is built at each of those that do not count.
/// A function of the group entered with arguments, one for each of its slots in order.
/// A side of an index equation where the places hold values: a value of which parts may be hidden.
/// A value, as far as patterns can tell values apart.
/// constructors, each with such a sketch for each of its fields that do not count. A field that
/// counts is built like the whole.
/// Every way of taking one of each.
/// is not compared, and nothing is asked of a path constructor, which may compute.
/// Make `a` and `b` the same by finding hidden values; `false` if that cannot be done.
/// Search the group, its calls being `calls`.
/// The most values, vectors or targets of one call that the search will make.
/// What the group's texts build at one argument, or at one field that does not count: the
/// What the search came to.
/// Whether `value` matches the pattern at `place`; what stands at each place beneath is entered in `at`.
/// Whether there are hidden values with which every index equation of `point` holds, its places holding
const MANY: usize = 3_000;
enum Open {
enum Val {
fn agree(a: Open, b: Open, found: &mut BTreeMap<usize, Open>) -> bool {
fn can_hold(point: &Point, at: &[Val]) -> bool {
fn holds(x: &Open, hidden: usize, found: &BTreeMap<usize, Open>) -> bool {
fn looked_up(mut x: Open, found: &BTreeMap<usize, Open>) -> Open {
fn matches(point: &Point, place: PlaceId, value: &Val, at: &mut [Val]) -> bool {
fn open(side: &Ix, at: &[Val]) -> Open {
fn product(choices: &[Vec<Val>]) -> Option<Vec<Vec<Val>>> {
impl Search<'_> {
impl Sketch {
impl Val {
pub enum Found {
pub fn search(group: &Group, calls: &[Call]) -> Found {
struct Search<'a> {
struct Sketch {
type Built = (Rc<Fields>, BTreeMap<Slot, Sketch>);
type Node = (FunctionId, Vec<Val>);
use antt_elab::ast::GlobalId;
use std::collections::BTreeMap;
use std::rc::Rc;
use super::indices::Ix;
use super::{Call, Fields, FunctionId, Group, PlaceId, Point, Rel, Shape, Slot, Sym};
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
