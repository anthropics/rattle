// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The label as a clause's left-hand side (18.2's `Skeleton`).

use super::*;
use crate::ast::ImplicitBinder;
use crate::elab::shows::written_out::{Holds, names_that_cover};
use crate::elab::shows::{View, view};
use antt_matches::sem::MayWrite;
use antt_terms::syntax::TmId;

const MOST_NAMES: usize = 128;

/// What a clause to paste does not take apart, though the match has ([`Reads::written_whole`]).
#[derive(Default)]
struct Wholes {
    /// the records that are written whole, each with its name, and the private fields
    records: Vec<(Slot, Option<NamedItem>)>,
    /// a slot that is written, and the constructor's slot, in such a record or in a column that is left out, whose pattern is written there
    moves: Vec<(Slot, Slot)>,
    /// how many of the first columns are not written at all: the implicit binders that an `elim` with no motive opens (12.2)
    left_out: usize,
}

impl<'v> Reads<'_, '_, '_, '_, 'v> {
    /// The label's slots in preorder, by a work list: a pattern nests as deep as its author likes.
    ///
    /// `proposed`: the refusal proposes it as a clause to write, and shows no term beside it. Then a variable that nothing names is a blank, as an author would write it: `f zero j _`. Anywhere else it
    /// keeps the name that the message's terms show it by, so that a reader can tell where `x'` stands.
    pub(super) fn skeleton(&mut self, label: &Label<K>, proposed: bool) -> m::Skeleton {
        (self.skeleton_naming(label, (proposed, proposed), None, None)).0
    }

    /// The label as it stands, with a blank for each variable that nothing names.
    pub(super) fn skeleton_with_blanks(&mut self, label: &Label<K>) -> m::Skeleton {
        self.skeleton_naming(label, (true, false), None, None).0
    }

    /// [`Reads::skeleton`], in which `named` keeps its name whatever that is: the clause's body is to name it. `to_paste`: it must read as a clause ([`Reads::written_whole`]).
    ///
    /// `by_names`: a constructor is proposed by the definitions marked `pattern` that share out its values. At the first place where those are several, by the one of this number, and how many
    /// there are is written back; at a later such place by none. The third part is a slot that keeps a place of its own: no definition is proposed that would hide it.
    ///
    /// Also returns the slot of each place.
    pub(super) fn skeleton_naming(
        &mut self,
        label: &Label<K>,
        (proposed, to_paste): (bool, bool),
        named: Option<MVar>,
        mut by_names: Option<(usize, &mut usize, Option<Slot>)>,
    ) -> (m::Skeleton, Vec<Option<Slot>>) {
        let of = self.function();
        let head = match label.form {
            Form::LocalElim => None,
            _ if self.judge.local.is_some() => None,
            Form::Clauses | Form::Statement => Some(self.function_named(of.name)),
        };
        // (asked as every proposal asks it: no for a `where` function, a member of a block and a function of a `module _` block, whatever fixity lines they have)
        let operator = head.is_some() && {
            let el = &*self.judge.el;
            let name = self.spelled(el.name(of.name));
            !el.toks.minted
                && crate::fixity::is_operator_name(&name)
                && (el.seen).in_operator_form_at(&el.place(), &el.whole_name_at(of.name), &name)
        };
        // each slot that is still to be written, with its binder, if an implicit place is written by it; the next one last
        // (no slot: an argument of a definition marked `pattern` that lies beneath a variable, or a field at which no name may stand)
        let mut todo: Vec<(Option<Slot>, Option<ImplicitBinder>)> =
            (label.columns.iter().enumerate().rev())
                .map(|(k, &slot)| {
                    let binder = (of.columns.get(k))
                        .and_then(|&column| of.skeleton.get(column).cloned().flatten());
                    (Some(slot), binder)
                })
                .collect();
        let (mut places, mut first) = (Vec::new(), true);
        let whole = match to_paste {
            true => self.written_whole(label, named),
            false => Wholes::default(),
        };
        todo.truncate(todo.len() - whole.left_out);
        let (mut wholes, mut labeled, mut stood) = (Vec::new(), Vec::new(), Vec::new());
        while let Some((slot, binder)) = todo.pop() {
            stood.push(slot);
            let Some(mut slot) = slot else {
                let (implicit, holds) = (None, m::SkeletonHolds::Variable { name: None });
                places.push(m::SkeletonPlace { implicit, holds });
                continue;
            };
            let implicit = match (label.row(slot).implicit, binder) {
                (true, Some(binder)) => Some(self.judge.el.named_implicit(&binder)),
                _ => None,
            };
            if let Some((_, name)) = whole.records.iter().find(|(record, _)| *record == slot) {
                wholes.push(places.len());
                let holds = m::SkeletonHolds::Variable { name: name.clone() };
                places.push(m::SkeletonPlace { implicit, holds });
                continue;
            }
            if let Some((_, from)) = whole.moves.iter().find(|(to, _)| *to == slot) {
                slot = *from;
            }
            let row = label.row(slot).clone();
            // (a refusal's label is settled where the refusal is made)
            let (value, ty) = row.held.as_held();
            // (a definition marked `pattern` does not stand at or around a constructor that was moved)
            if let (Parts::Con(..), Some(ty), Some((nth, of, kept))) =
                (&row.parts, ty, &mut by_names)
                && whole.moves.is_empty()
            {
                let mut names = self.names_for(label, (slot, ty), named);
                let holds_it = |from: &Slot| {
                    let mut todo = vec![*from];
                    std::iter::from_fn(|| {
                        let next = todo.pop()?;
                        todo.extend(label.row(next).parts.steps().map(|it| it.1));
                        Some(next)
                    })
                    .any(|it| Some(it) == *kept)
                };
                if *kept != Some(slot)
                    && !names.is_empty()
                    && holds_it(&slot)
                    && !(names.iter()).all(|(_, args)| args.iter().flatten().any(holds_it))
                {
                    names.clear();
                }
                let nth = match names.len() {
                    0 | 1 => names.len().checked_sub(1),
                    several => std::mem::take(&mut first).then(|| {
                        **of = several;
                        *nth
                    }),
                };
                if let Some((holds, args)) = nth.map(|nth| names.swap_remove(nth)) {
                    todo.extend(args.into_iter().rev().map(|slot| (slot, None)));
                    places.push(m::SkeletonPlace { implicit, holds });
                    continue;
                }
            }
            let holds = match (&row.parts, row.own) {
                (Parts::Con(c, slots), _) => {
                    let fields = self.implicit_binders(*c);
                    todo.extend(
                        (slots.iter().enumerate().rev())
                            .map(|(k, &part)| (Some(part), fields.get(k).cloned().flatten())),
                    );
                    m::SkeletonHolds::Con {
                        constructor: self.con_in_a_pattern(*c),
                        parts: slots.len() as u32,
                        operator: self.con_in_operator_form(*c),
                    }
                }
                (Parts::Tuple(slots, _), _) if slots.is_empty() => {
                    m::SkeletonHolds::Variable { name: None }
                }
                (Parts::Tuple(slots, labels), _) => {
                    for (k, &part) in slots.iter().enumerate().rev() {
                        let whole = matches!(label.row(part).parts, Parts::Whole);
                        let no_name = whole && self.may_write(label, slot, k) != MayWrite::APattern;
                        todo.push(((!no_name).then_some(part), None));
                    }
                    let by_labels = self.takes_no_tuple(label, slot);
                    labeled.extend(slots.iter().filter(|_| by_labels));
                    match by_labels {
                        true => m::SkeletonHolds::Record {
                            labels: (0..slots.len())
                                .map(|k| self.a_label(labels.nth(k)))
                                .collect(),
                        },
                        false => m::SkeletonHolds::Tuple {
                            parts: slots.len() as u32,
                        },
                    }
                }
                (Parts::Whole, Some(own)) => {
                    let again = (self.bound_again.iter()).find(|(old, _)| *old == own);
                    let shown = match again.map(|(_, new)| *new) {
                        Some(new) => self.variable(new),
                        None => self.named_by_its_print(value),
                    };
                    let name = shown.filter(|name| {
                        let blank = proposed && named != Some(own);
                        // (no pattern binds `p.0`)
                        let projection = to_paste && name.spelled().contains('.');
                        // (a label is no name for a part: at a field with implicit arguments none may stand)
                        let label = labeled.contains(&slot) && !self.is_named_in_the_text(own);
                        !(blank
                            && (projection || label || self.is_made_up(own, name, ty.is_none())))
                    });
                    match ty {
                        None => m::SkeletonHolds::Dimension { name },
                        Some(_) => m::SkeletonHolds::Variable { name },
                    }
                }
                (Parts::Whole, None) => m::SkeletonHolds::Decided {
                    value: self.term(value),
                },
            };
            places.push(m::SkeletonPlace { implicit, holds });
        }
        // (One spelling names one place. A record that is written whole gives way, and so does the second place of a variable whose constructor was written twice.)
        if !wholes.is_empty() || !whole.moves.is_empty() {
            let others = (0..places.len()).filter(|at| !wholes.contains(at));
            let mut taken: Vec<String> = Vec::new();
            for at in Vec::from_iter(others.chain(wholes.iter().copied())) {
                if let m::SkeletonHolds::Variable { name } | m::SkeletonHolds::Dimension { name } =
                    &mut places[at].holds
                {
                    name.take_if(|name| taken.iter().any(|it| it == name.spelled()));
                    taken.extend(name.iter().map(|name| name.spelled().to_string()));
                }
            }
        }
        // A variable hides a module of its spelling in the patterns of its own clause: beside `lib.Low.pa` a variable `lib` is proposed as a blank. Not the one that the
        // proposal's right-hand side names.
        if proposed {
            let kept = named.and_then(|x| self.variable(x));
            let first_of_a_path = |place: &m::SkeletonPlace| match &place.holds {
                m::SkeletonHolds::Con {
                    constructor: con, ..
                } => (con.spelled().split_once('.')).map(|(first, _)| first.to_string()),
                _ => None,
            };
            let hidden: Vec<String> = places.iter().filter_map(first_of_a_path).collect();
            for place in &mut places {
                if let m::SkeletonHolds::Variable { name } | m::SkeletonHolds::Dimension { name } =
                    &mut place.holds
                    && let Some(written) = name
                    && hidden.iter().any(|first| first == written.spelled())
                    && kept
                        .as_ref()
