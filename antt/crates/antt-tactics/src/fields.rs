






























                        give_up_at = give_up_at.saturating_add(tc.steps() - from);
                        is
                        let from = tc.steps();
                        let is = is_a_structure(tc, depth, r, lv);
                        walked.asking += tc.steps() - from;
                    && *known.entry(r).or_insert_with(|| {
                    ("deep", Part::Number(DEPTH.into())),
                    ("first_not_entered", shown(self.not_entered)),
                    ("most", Part::Number(RECORDS.into())),
                    ..it
                    continue;
                    last.push_back((it, below, place, None));
                    Part::Clipped(Part::Val(cx, v).into(), 120)
                    ty,
                    value,
                    way,
                    }))
                "above_type_0",
                "Records",
                && !found.missed.seals.contains(&d)
                && !tc.looks_through(r, 0)
                && tc.is_sealed(d)
                && tc.m.terms.var(all.types[0]).is_some()
                (walked.stopped_at, found.missed.not_entered) = (it.way, Some(v));
                .declared
                .is_some_and(|r| tc.looks_through(r, left.next));
                // costly, so not asked of what the count keeps out anyway, and not at the walk's cost
                ],
                break;
                continue;
                continue;
                continue;
                continue;
                false => found.missed.cut = Cut::Steps,
                Field {
                found.fields.truncate(place.unwrap_or(0));
                found.links.len() as u32 - 1
                found.links.push((f, own));
                found.may_be_no_structure = true;
                found.missed.cut = Cut::Steps;
                found.missed.large.push(v);
                found.missed.seals.push(d);
                if how.large == Some(true) {
                let ty = tc.m.force(ty);
                queue.push_back((field, below + 1, at, None));
                queue.push_back((field, below, at, Some(parents + 1)));
                root,
                self.large.first().map_or(Part::Absent, |&v| {
                Some(found.fields.len()),
                stack.extend(tele(tc.m, ty).map(|its| (value, its, way, parents + 1)));
                true => found.missed.large.push(v),
                ty,
                value,
                vec![
                way,
                || (0..all.types.len() as u32).all(|k| tc.field_hidden(r, k))
                || (entered[0] < records || read.fields.len() == 1)
                || writes
                }
                }),
                },
            && !how.any_universe
            && (waits
            && let read = tc.m.record(r)
            && let writes = writes_a_type(tc.m, read)
            && opened.is_none()
            && place.is_some()
            && tc.m.terms.level_constant(read.universe) > 0
            (
            ("and_more_sealed", Part::Flag(self.seals.len() > NAMED)),
            ("bound", bound),
            ("sealed", Part::List(sealed.collect())),
            (at, depth) = (tc.m.push_on(at, x), depth + 1);
            (records, give_up_at) = (entered[0].max(entered[1]) + RECORDS, tc.steps() + STEPS);
            (under, ends) = (under + 1, tc.m.force(cod));
            ),
            ),
            );
            .declared
            .extend((0..roots.len() as u32).map(|k| (Name(0), k)));
            .is_some_and(|r| tc.looks_through(r, left.next));
            .links
            // what is handed over is what has been looked at
            0,
            all.types.len() == 1
            at = self.links[at].1 as usize;
            break;
            break;
            continue;
            continue;
            continue;
            continue;
            Cut::No => Part::Absent,
            Cut::Records => Part::Form(
            Cut::Steps => Part::Form("Steps", vec![("most", Part::Number(STEPS.into()))]),
            Field {
            found.fields.push(field);
            found.missed.cut = Cut::Records;
            found.missed.large.push(v);
            found.missed.large.push(v);
            holds_a_field |= !is_parent;
            if !at_last {
            if found.missed.not_entered.is_none() {
            if in_the_last {
            if is_parent && how.in_place {
            if is_parent && tc.steps() > give_up_at {
            if left.declared.is_some_and(|r| tc.field_hidden(r, left.next)) {
            if let View::Rigid(d, ..) = tc.m.view(ty)
            if roots.iter().any(|root| root.0 == v)
            if waits && !writes {
            labels.push(self.links[at].0);
            let (field, at) = (
            let cod = tc.m.pi_cod(ends, x);
            let dom = tc.m.pi_dom(ends);
            let is_parent = left
            let Some((f, ty)) = left.first(tc.m) else {
            let ty = tc.m.eval_in(at, ty);
            let value = tc.m.proj(v, f);
            let way = *found.ways.entry((own, f)).or_insert_with(|| {
            let x = tc.m.variable(depth, ty).1;
            let x = tc.m.variable(under, dom).1;
            match in_the_last {
            None,
            None,
            opened.is_none() && !(deep == DEPTH && all.declared.is_some_and(|r| wraps(tc, r)));
            params.push(x);
            return true;
            stack.push((v, left.past(tc.m, value), own, parents));
            tc.spend(1 + parents / 16 + u64::from(below.saturating_sub(DEPTH) / 4));
            ty = rest;
            walked.met_an_opened_field |= is_parent;
            {
            {
            || inner.is_some_and(|it| holds_a_type(tc, under, it))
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
            } else if is_parent {
            } else {
            });
            },
            };
        && let Some((it, below, place, opened)) = queue.pop_front().or_else(|| last.pop_front())
        (
        ("field", Part::Name(field)),
        ("record", Part::Writable(r.0)),
        (left, depth) = (left.past(tc.m, x), depth + 1);
        (self.path(it).into_iter()).fold(root, |of, f| tc.mk(Node::Proj(of, f)))
        )
        *entered += u32::from(holds_a_field && counts);
        ..how
        ..How::PLAIN
        ..How::PLAIN
        ..How::PLAIN
        .extend(more.into_iter().filter(|it| !had[it.way as usize]));
        .fields
        .filter(|_| !deep.entered.contains(&wide.stopped_at)));
        .filter(|_| !wide.entered.contains(&deep.stopped_at)))
        .find(|&k| tc.field_hidden(r, k as u32))
        .map(|k| labels[k])
        .not_entered
        .not_entered
        // the record, and above it what it opens
        // where no depth bounds a chain of wrappers, they count
        ])
        _ => None,
        any_universe,
        any_universe: false,
        at,
        counts: (RECORDS, DEPTH, STEPS),
        counts: (u32::MAX, u32::MAX, STEPS),
        counts: if bounded { How::PLAIN.counts } else { none },
        declared,
        for &ty in &tc.m.record(r).params {
        found
        holds_a_type(tc, depth, all)
        if all.types.is_empty() {
        if at_last && !in_the_last {
        if at_last && entered[0] == records {
        if let View::Record(r, lv, _) = tc.m.view(ty)
        if matches!(tc.m.view(ends), View::Type(_))
        if opened.is_none() && below == deep || counts && *entered == records {
        if tc.steps() > give_up_at {
        in_place: false,
        in_place: true,
        in_the_last |= at_last;
        labels
        labels.reverse();
        labels: m.terms.labels(labels),
        large: None,
        large: Some(large),
        let (at, next) = (m.push_on(self.at, v), self.next + 1);
        let (mut at, mut labels) = (it.way as usize, Vec::new());
        let (mut at, mut params) = (Scope::empty(lv), Vec::new());
        let (mut stack, mut holds_a_field) = (vec![(v, all, it.way, opened.unwrap_or(0))], false);
        let (mut under, mut ends) = (depth, tc.m.force(ty));
        let all = tele(tc.m, ty).expect("a record");
        let bound = match self.cut {
        let counts =
        let entered = &mut entered[usize::from(all.declared.is_none() && all.labels[0] != zero)];
        let inner = tele(tc.m, ends).filter(|it| under > depth || opened || it.declared.is_none());
        let k = self.next as usize;
        let opened = left
        let sealed = self.seals.iter().take(NAMED).map(|d| Part::Ref(d.0));
        let shown = |v: Option<Val>| v.map_or(Part::Absent, |v| Part::Val(cx, v));
        let Some(all) = tele(tc.m, ty) else {
        let ty = tc.m.force(it.ty);
        let ty = tc.m.record_type(r, lv, &params);
        let v = it.value;
        let waits = !at_last && how.large.is_some();
        let way = root as u32;
        let wraps = |tc: &mut Tc, r| {
        let x = tc.m.variable(depth, ty).1;
        matches!(m.node(ty), Node::Type(_))
        next: 0,
        now.large = was.large;
        Part::Row(vec![
        return found;
        roots.iter().enumerate().map(root).collect();
        Some((*self.labels.get(k)?, m.eval_in(self.at, self.types[k])))
        std::mem::take(&mut found.fields),
        std::mem::take(&mut found.missed),
        tc.m.deeper();
        Tele { at, next, ..self }
        types,
        View::Record(r, ..) => Some(r),
        walked.entered.push(it.way);
        while at != it.root {
        while let Node::Pi(_, rest) = m.node(ty) {
        while let Some((v, left, own, parents)) = stack.pop() {
        while let View::Pi(..) = tc.m.view(ends) {
        {
        {
        || !wide.met_an_opened_field
        || tc.steps() - from - wide.asking > STEPS / 4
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
    #[default]
    (0..labels.len())
    (large, known): (bool, &mut Structures),
    (roots, bounded): (&[(Val, Val)], bool),
    );
    .or(was
    // with each: how deep it is, its place among the fields; of an opened one, how many opened fields lead to it
    /// a field above Type 0 was met whose declaration does not show that it is a structure
    /// An opened field is gone through where it stands; else it waits for its turn, and counts for no bound.
    /// As a clause of a refusal (`NotLookedInto` in codes/types-fields.md); `cx` is the walk's.
    /// as of [`once`]; `None`: in its turn
    /// First one for each root. Of a field: its label, and the record that has it.
    /// for `Cut::Records`: the first record that was not entered
    /// its place in [`Fields::links`]
    /// records, depth, steps
    /// The field as projections from a term for its root.
    /// the fields above Type 0 that were not entered, but for roots and records with private fields alone
    /// The labels from its root to the field.
    /// the sealed definitions of which the type of a root or a field is a call
    /// the steps of [`is_a_structure`]
    ]))
    alone(tc, depth, roots, how, &mut Structures::default())
    alone(tc, depth, roots, how, known)
    any_universe: bool,
    asking: u64,
    at: Scope,
    both_ways(tc, depth, roots, false)
    both_ways(tc, depth, roots, true)
    const PLAIN: How = How {
    counts: (u32, u32, u64),
    declared.map(|r| m.record(r));
    declared: Option<RecId>,
    depth: u32,
    depth: u32,
    depth: u32,
    entered: Vec<u32>,
    false
    first.iter().for_each(|it| had[it.way as usize] = true);
    fn first(&self, m: &mut Machine) -> Option<(Name, Val)> {
    fn past(self, m: &mut Machine, v: Val) -> Self {
    found
    found
    found
    found: &mut Fields,
    how: How,
    how: How,
    if !was.large.is_empty() {
    if found.links.is_empty() {
    if found.missed.cut != Cut::Records
    in_place: bool,
    is.unwrap_or(true)
    known: &mut Structures,
    known: &mut Structures,
    labels: &'h [Name],
    large: Option<bool>,
    let (at, types, labels): (_, _, Labels) = m.record_fields(ty)?;
    let (first, was) = (
    let (from, mut found, known) = (tc.steps(), Fields::default(), &mut Structures::default());
    let (mut entered, mut give_up_at) = ([0, 0], tc.steps().saturating_add(steps));
    let (mut last, mut in_the_last) = (VecDeque::new(), false);
    let (mut records, deep, steps) = how.counts;
    let declared = declared_record(m, ty);
    let deep = walk(tc, depth, roots, in_turn, known, &mut found);
    let field = private_field(tc, r)?;
    let how = How {
    let how = How {
    let how = How {
    let in_turn = How {
    let is = tc.within(FOR_A_STRUCTURE, |tc| {
    let labels = tc.m.record(r).labels;
    let labels = tc.m.terms.labels(labels);
    let more = std::mem::replace(&mut found.fields, first);
    let mut found = Fields::default();
    let mut had = vec![false; found.links.len()];
    let mut queue: VecDeque<(Field, u32, Option<usize>, Option<u64>)> =
    let mut walked = Walked::default();
    let none = (u32::MAX, u32::MAX, u64::MAX);
    let now = &mut found.missed;
    let root = |(root, &(value, ty)): (usize, &(Val, Val))| {
    let wide = walk(tc, depth, roots, how, known, &mut found);
    let zero = tc.m.name("0");
    links: Vec<(Name, u32)>,
    match m.view(ty) {
    met_an_opened_field: bool,
    next: u32,
    No,
    now.not_entered = (now
    now.seals.retain(|d| !was.seals.contains(d));
    now.seals.splice(..0, was.seals);
    pub cut: Cut,
    pub fields: Vec<Field>,
    pub fn path(&self, it: &Field) -> Vec<Name> {
    pub fn projected(&self, tc: &mut Tc, it: &Field, root: Tm) -> Tm {
    pub fn told(&self, cx: antt_values::Cx) -> Part {
    pub large: Vec<Val>,
    pub may_be_no_structure: bool,
    pub missed: Missed,
    pub not_entered: Option<Val>,
    pub root: usize,
    pub seals: Vec<DefId>,
    pub ty: Val,
    pub value: Val,
    r.fields.iter().any(|&(mut ty)| {
    Records,
    roots: &[(Val, Val)],
    roots: &[(Val, Val)],
    Some(Part::Row(vec![
    Some(Tele {
    Steps,
    stopped_at: u32,
    tc: &mut Tc,
    tc: &mut Tc,
    tc: &mut Tc,
    types: &'h [Tm],
    walk(tc, depth, roots, how, known, &mut found);
    walked
    way: u32,
    ways: Map<(u32, Name), u32>,
    while let at_last = queue.is_empty()
    while let Some((_, ty)) = left.first(tc.m) {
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
    })
    })
    });
    };
    };
    };
    };
    };
    };
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq, Default)]
#[derive(Clone, Default)]
#[derive(Default)]
#[derive(Default)]
) -> Fields {
) -> Fields {
) -> Walked {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A field that the call's author could not write is not taken, nor is anything behind it. A field whose record is declared
//! above Type 0 and is a structure is taken and not entered. A field that its record opens is gone through where it stands;
//! if that meets a count, a second walk takes it up in its turn, and what that finds besides is added.
//! Of each root, a value with its type: each field, and the fields of a field that is a record again, breadth first.
//! The fields of a hypothesis that is a record (s4 §4.13, "A record's fields"): one walk for all tactics.
/// Bounded by [`STEPS`] alone.
/// How deep it goes.
/// How many records one walk enters, of those with a name or places, and again of those with labels alone.
/// How many sealed definitions are named.
/// Its steps.
/// of its own; else not at all.
/// Of the records asked about, whether each is a structure.
/// One walk, with no count unless `bounded`. `large`: what is above Type 0 and no structure is entered last, within counts
/// The bound for which a walk left fields out.
/// The declared record of which a type in head form is an instance.
/// The fields of a record type that are left.
/// The fields of the roots, whose variables are below `depth`.
/// The first field that is private to another module.
/// The same, with the fields above Type 0 entered too.
/// The steps in which to tell whether a record is a structure.
/// What walks did not look into.
/// Whether a field is a type, or a function into a type or into a record that holds one. Pairs and opened fields are looked through.
/// Whether a field's type ends in a universe as it is written.
/// Whether the record, at variables for its parameters, holds a type; yes if the steps do not tell.
/// Why the call cannot build the record from its fields (`Shut` in codes/types-fields.md).
const FOR_A_STRUCTURE: u64 = 20_000;
const NAMED: usize = 5;
fn alone(
fn both_ways(tc: &mut Tc, depth: u32, roots: &[(Val, Val)], any_universe: bool) -> Fields {
fn holds_a_type<'h>(tc: &mut Tc<'_, 'h>, mut depth: u32, mut left: Tele<'h>) -> bool {
fn is_a_structure(tc: &mut Tc, mut depth: u32, r: RecId, lv: Lenv) -> bool {
fn tele<'h>(m: &mut Machine<'h>, ty: Val) -> Option<Tele<'h>> {
fn walk(
fn writes_a_type(m: &Machine, r: &Record) -> bool {
impl Fields {
impl How {
impl Missed {
impl Tele<'_> {
pub const DEPTH: u32 = 64;
pub const RECORDS: u32 = 128;
pub const STEPS: u64 = 1_000_000;
pub enum Cut {
pub fn all_of(tc: &mut Tc, depth: u32, roots: &[(Val, Val)]) -> Fields {
pub fn declared_record(m: &Machine, ty: Val) -> Option<RecId> {
pub fn of(tc: &mut Tc, depth: u32, roots: &[(Val, Val)]) -> Fields {
pub fn of_any_universe(tc: &mut Tc, depth: u32, roots: &[(Val, Val)]) -> Fields {
pub fn once(
pub fn private_field(tc: &mut Tc, r: RecId) -> Option<Name> {
pub fn shut(tc: &mut Tc, r: RecId) -> Option<Part> {
pub struct Field {
pub struct Fields {
pub struct Missed {
pub type Structures = Map<RecId, bool>;
struct How {
struct Tele<'h> {
struct Walked {
use antt_values::globals::Record;
use antt_values::{DefId, Labels, Lenv, Machine, Map, Name, Node, RecId, Scope, Tm, Val, View};
use crate::no::Part;
use crate::tc::Tc;
use std::collections::VecDeque;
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
