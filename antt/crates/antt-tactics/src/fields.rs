// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The fields of a hypothesis that is a record (s4 §4.13, "A record's fields"): one walk for all tactics.
//!
//! Of each root, a value with its type: each field, and the fields of a field that is a record again, breadth first.
//! A field that the call's author could not write is not taken, nor is anything behind it. A field whose record is declared
//! above Type 0 and is a structure is taken and not entered. A field that its record opens is gone through where it stands;
//! if that meets a count, a second walk takes it up in its turn, and what that finds besides is added.

use crate::no::Part;
use crate::tc::Tc;
use antt_values::globals::Record;
use antt_values::{DefId, Labels, Lenv, Machine, Map, Name, Node, RecId, Scope, Tm, Val, View};
use std::collections::VecDeque;

/// How many records one walk enters, of those with a name or places, and again of those with labels alone.
pub const RECORDS: u32 = 128;
/// How deep it goes.
pub const DEPTH: u32 = 64;
/// Its steps.
pub const STEPS: u64 = 1_000_000;
/// The steps in which to tell whether a record is a structure.
const FOR_A_STRUCTURE: u64 = 20_000;
/// How many sealed definitions are named.
const NAMED: usize = 5;

/// The bound for which a walk left fields out.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub enum Cut {
    #[default]
    No,
    Records,
    Steps,
}

#[derive(Clone, Copy)]
pub struct Field {
    pub value: Val,
    pub ty: Val,
    pub root: usize,
    /// its place in [`Fields::links`]
    way: u32,
}

#[derive(Default)]
pub struct Fields {
    pub fields: Vec<Field>,
    /// First one for each root. Of a field: its label, and the record that has it.
    links: Vec<(Name, u32)>,
    ways: Map<(u32, Name), u32>,
    pub missed: Missed,
    /// a field above Type 0 was met whose declaration does not show that it is a structure
    pub may_be_no_structure: bool,
}

/// What walks did not look into.
#[derive(Clone, Default)]
pub struct Missed {
    pub cut: Cut,
    /// for `Cut::Records`: the first record that was not entered
    pub not_entered: Option<Val>,
    /// the fields above Type 0 that were not entered, but for roots and records with private fields alone
    pub large: Vec<Val>,
    /// the sealed definitions of which the type of a root or a field is a call
    pub seals: Vec<DefId>,
}

/// Of the records asked about, whether each is a structure.
pub type Structures = Map<RecId, bool>;

impl Fields {
    /// The labels from its root to the field.
    pub fn path(&self, it: &Field) -> Vec<Name> {
        let (mut at, mut labels) = (it.way as usize, Vec::new());
        while at != it.root {
            labels.push(self.links[at].0);
            at = self.links[at].1 as usize;
        }
        labels.reverse();
        labels
    }

    /// The field as projections from a term for its root.
    pub fn projected(&self, tc: &mut Tc, it: &Field, root: Tm) -> Tm {
        (self.path(it).into_iter()).fold(root, |of, f| tc.mk(Node::Proj(of, f)))
    }
}

impl Missed {
    /// As a clause of a refusal (`NotLookedInto` in codes/types-fields.md); `cx` is the walk's.
    pub fn told(&self, cx: antt_values::Cx) -> Part {
        let shown = |v: Option<Val>| v.map_or(Part::Absent, |v| Part::Val(cx, v));
        let bound = match self.cut {
            Cut::No => Part::Absent,
            Cut::Records => Part::Form(
                "Records",
                vec![
                    ("most", Part::Number(RECORDS.into())),
                    ("deep", Part::Number(DEPTH.into())),
                    ("first_not_entered", shown(self.not_entered)),
                ],
            ),
            Cut::Steps => Part::Form("Steps", vec![("most", Part::Number(STEPS.into()))]),
        };
        let sealed = self.seals.iter().take(NAMED).map(|d| Part::Ref(d.0));
        Part::Row(vec![
            ("bound", bound),
            (
                "above_type_0",
                self.large.first().map_or(Part::Absent, |&v| {
                    Part::Clipped(Part::Val(cx, v).into(), 120)
                }),
            ),
            ("sealed", Part::List(sealed.collect())),
            ("and_more_sealed", Part::Flag(self.seals.len() > NAMED)),
        ])
    }
}

/// The fields of the roots, whose variables are below `depth`.
pub fn of(tc: &mut Tc, depth: u32, roots: &[(Val, Val)]) -> Fields {
    both_ways(tc, depth, roots, false)
}

/// The same, with the fields above Type 0 entered too.
pub fn of_any_universe(tc: &mut Tc, depth: u32, roots: &[(Val, Val)]) -> Fields {
    both_ways(tc, depth, roots, true)
}

/// Bounded by [`STEPS`] alone.
pub fn all_of(tc: &mut Tc, depth: u32, roots: &[(Val, Val)]) -> Fields {
    let how = How {
        counts: (u32::MAX, u32::MAX, STEPS),
        ..How::PLAIN
    };
    alone(tc, depth, roots, how, &mut Structures::default())
}

/// One walk, with no count unless `bounded`. `large`: what is above Type 0 and no structure is entered last, within counts
/// of its own; else not at all.
pub fn once(
    tc: &mut Tc,
    depth: u32,
    (roots, bounded): (&[(Val, Val)], bool),
    (large, known): (bool, &mut Structures),
) -> Fields {
    let none = (u32::MAX, u32::MAX, u64::MAX);
    let how = How {
        counts: if bounded { How::PLAIN.counts } else { none },
        large: Some(large),
        ..How::PLAIN
    };
    alone(tc, depth, roots, how, known)
}

fn alone(
    tc: &mut Tc,
    depth: u32,
    roots: &[(Val, Val)],
    how: How,
    known: &mut Structures,
) -> Fields {
    let mut found = Fields::default();
    walk(tc, depth, roots, how, known, &mut found);
    found
}

fn both_ways(tc: &mut Tc, depth: u32, roots: &[(Val, Val)], any_universe: bool) -> Fields {
    let (from, mut found, known) = (tc.steps(), Fields::default(), &mut Structures::default());
    let how = How {
        any_universe,
        ..How::PLAIN
    };
    let wide = walk(tc, depth, roots, how, known, &mut found);
    if found.missed.cut != Cut::Records
        || !wide.met_an_opened_field
        || tc.steps() - from - wide.asking > STEPS / 4
    {
        return found;
    }
    let (first, was) = (
        std::mem::take(&mut found.fields),
        std::mem::take(&mut found.missed),
    );
    let in_turn = How {
        in_place: false,
        ..how
    };
    let deep = walk(tc, depth, roots, in_turn, known, &mut found);
    let mut had = vec![false; found.links.len()];
    first.iter().for_each(|it| had[it.way as usize] = true);
    let more = std::mem::replace(&mut found.fields, first);
    found
        .fields
        .extend(more.into_iter().filter(|it| !had[it.way as usize]));
    let now = &mut found.missed;
    now.not_entered = (now
        .not_entered
        .filter(|_| !wide.entered.contains(&deep.stopped_at)))
    .or(was
        .not_entered
        .filter(|_| !deep.entered.contains(&wide.stopped_at)));
    if !was.large.is_empty() {
        now.large = was.large;
    }
    now.seals.retain(|d| !was.seals.contains(d));
    now.seals.splice(..0, was.seals);
    found
}

#[derive(Clone, Copy)]
struct How {
    any_universe: bool,
    /// An opened field is gone through where it stands; else it waits for its turn, and counts for no bound.
    in_place: bool,
    /// as of [`once`]; `None`: in its turn
    large: Option<bool>,
    /// records, depth, steps
    counts: (u32, u32, u64),
}

impl How {
    const PLAIN: How = How {
        any_universe: false,
        in_place: true,
        large: None,
        counts: (RECORDS, DEPTH, STEPS),
    };
}

#[derive(Default)]
struct Walked {
    met_an_opened_field: bool,
    /// the steps of [`is_a_structure`]
    asking: u64,
    entered: Vec<u32>,
    stopped_at: u32,
}

/// The fields of a record type that are left.
#[derive(Clone, Copy)]
struct Tele<'h> {
    at: Scope,
    types: &'h [Tm],
    labels: &'h [Name],
    next: u32,
    declared: Option<RecId>,
}

fn tele<'h>(m: &mut Machine<'h>, ty: Val) -> Option<Tele<'h>> {
    let declared = declared_record(m, ty);
    declared.map(|r| m.record(r));
    let (at, types, labels): (_, _, Labels) = m.record_fields(ty)?;
    Some(Tele {
        at,
        types,
        labels: m.terms.labels(labels),
        next: 0,
        declared,
    })
}

impl Tele<'_> {
    fn first(&self, m: &mut Machine) -> Option<(Name, Val)> {
