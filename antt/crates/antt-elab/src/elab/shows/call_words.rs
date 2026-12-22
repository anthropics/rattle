















                            and_more,
                            members: names.iter().map(|m| self.quoted_as_kept(m)).collect(),
                            set: self.quoted_as_kept(&set),
                        message.append(what_the_set_stands_for(&set, names.clone(), and_more))
                        Some(crate::matter::Added::WhatTheSetStandsFor {
                        })
                    "list the hypothesis that the call needs, or take `only` out".to_string(),
                    "under `only` the hypotheses are just those that the goal binds: ",
                    .iter()
                    .map(|m| self.as_a_call_writes(cx, *m)))
                    .take(SHOWN)
                    // (the task of an outer call may have added it already)
                    entries.extend(members.iter().map(|m| marked(*m, Some(*by))));
                    false => notes.push(note),
                    let words = note.words();
                    let words = words.trim_end_matches(REMARK).trim_end_matches('.');
                    note = Note::new(note.at, note.kind, format!("{words}{REMARK}"));
                    true => note.joins(notes),
                    |message| {
                    || {
                    },
                    },
                && ![call.at, call.name_at].contains(&refusal.span)
                && !super::matches_sem::a_records_pattern_is_at(self, at)
                && at_a_bound
                && code.shapes().iter().any(alone)
                && cx.made_for(self, l).is_none()
                && explicit(at)
                && matter.is_some_and(|it| !it.code().ends_with("-goal-has-too-many-parts"))
                && refusal.kind == crate::elab::shows::error::ElabErrorKind::TacticRefused
                && self.span(*by) == refusal.span
                (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
                ));
                );
                );
                .by_making
                .collect();
                .entry((0, call))
                .expect("no text is listed, so none is lost");
                .get_mut(k)
                .insert((0, k as u64), told);
                .map(std::mem::take)
                .or_default()
                .unwrap_or_default();
                // (not `search`'s depth, nor the size of the goal)
                _ => entries.push(marked(item, None)),
                break;
                if matches!(by.class(), Class::NothingFound | Class::BoundMet | Class::CallIllFormed)
                if told > 0 && told < cases.len() {
                let (set, and_more) = (self.source_of(*by), members.len() > SHOWN);
                let added = crate::matter::Added::AnEntryLeavesFieldsOpen { entry };
                let entry = self.quoted_as_kept(&self.source_of(it.1));
                let names: Vec<String> = (members
                let told = cases.values().filter(|told| told.contains(&note)).count();
                match note.kind == crate::report::NoteKind::TacticIdleEntry {
                refusal = refusal.advise_perhaps(
                refusal = refusal.advise_perhaps(format!("name the hypotheses that the call needs after `only`, `{name} only (…)`: it then reads no others"));
                refusal.message.adding(
                refusal.message.prepend(crate::message::words(
                Tm::Brought { by, members } => {
                }
                }
                }
            !matches!(at.placed(), crate::span::Placed::Ticket(_))
            "`{name}`{CHOSE_DATA_NOTE},{chosen} where another term would mean something else. Write the term yourself; or, if you meant a function named `{name}`, bring it in by a `use` line"
            ..
            .resize(self.by_making.len().max(making + 1), Vec::new());
            // (A host may give a call and all that stands in it one place. That place does not say that the refusal is about a member, and then nothing is added: in a text a
            // (what the text writes is put here already)
            // refusal at the call has no remark either.)
            _ => (false, item, item, by),
            _ => vec![*arg],
            _ => vec![list],
            args,
            args,
            at: self.span(call),
            before.is_some_and(|it| !it.trim_end().ends_with(['=', '{', '⦃']))
            ElabError,
            ElabError,
            for mut note in std::mem::take(notes) {
            format!(" `{}`,", shown.clipped(200).in_a_note())
            if alone(shape) && !at_a_bound {
            if let Some(it) = entries.find(|it| searched && in_part(it.1)) {
            if let Tm::Brought { by, members } = self.ast.get(entry)
            let _begun = self.printing_beginnings(2 * crate::tactic::A_BEGINNING);
            let alone = |s: &Shape| s.places.first() == Some(&crate::tactic::ONLY);
            let at_a_bound = by.is_some_and(|by| by.class() == crate::matter::Class::BoundMet);
            let before = self.src.get(..at.start as usize);
            let by = matter.and_then(|it| it.by_a_tactic());
            let by = refusal.message.matter().and_then(|it| it.by_a_tactic());
            let chosen = (self.as_shown_in(cx, st, chosen), &Default::default());
            let in_part = |it| self.leave_fields_open.contains(&(self.ast.tree(), it));
            let matter = refusal.message.matter();
            let mut entries = (call.args.iter()).flat_map(|list| self.entries_written(*list));
            let searched = by.is_some_and(|by| by.class() != Class::CallIllFormed);
            let shown = (self.show_tm_with_texts(cx, st, chosen, Some(&goal), [].into()))
            let told = self
            match self.ast.get(item) {
            name_at,
            name_at: *name_at,
            options,
            options,
            refusal.kind,
            refusal.message.matter(),
            refusal.message.matter(),
            return None;
            return;
            self.by_case
            self.compute_long_terms_later(cx, st, &printed, &refusal);
            self.compute_long_terms_later(cx, st, &printed, &refusal);
            self.compute_parts_later(cx, st, &printed, refusal.span);
            self.say_what_a_form_waits_for(cx, &mut refusal);
            self.say_what_the_call_could_not_compute(cx, wanting, &mut refusal);
            self.say_what_the_text_cannot_name(cx, &unnamed, &mut refusal);
            shape,
            shape: *shape,
            Some(crate::matter::Matter::ByATactic(by))
            Some(crate::matter::Matter::ByATactic(by)) if by.tactic().is_none()
            super::ElabErrorKind::NoProofFound | super::ElabErrorKind::TacticRefused
            super::Few<super::NotInScope>,
            super::Few<super::NotInScope>,
            super::Few<super::Printed>,
            super::Few<super::Printed>,
            tactic,
            tactic: *tactic,
            Tm::Back(e) => (true, *e, item, by),
            Tm::Tuple(items) => items.clone(),
            Tm::Tuple(items) => items.clone(),
            unreachable!("the session refuses a call of what is no tactic")
            {
            {
            }
            }
            }
            }
            }
            } else if !alone(shape)
        ". (`{set}` is a set: it stands here for `{}`.)",
        &mut self,
        &mut self,
        &mut self,
        &self,
        &self,
        (call, wanting): (&Written<'_>, Vec<DefId>),
        (chosen, goal): (TmId, Val),
        (code, Rc::from(row.name.as_str()), shape)
        (mut refusal, unnamed, printed): (
        (name, at): (&str, Span),
        (name, wanting): (&str, Vec<DefId>),
        ) && matches!(
        ),
        ),
        );
        );
        );
        // (`rw` looks for no place in this type, so a long one may be shown computed)
        // (as a tree the term may be of any size, and a print walks the tree)
        // (not where a tactic looks for a place in a term, which goes by how the term is written)
        // (what the elaborator or an inner call found is printed in a context of its own, and tells of its own variables)
        blanks.any(|(l, at)| {
        call: &Written<'_>,
        call: &Written<'_>,
        const LOOKED_AT: usize = 8;
        const REMARK: &str = ". The call serves several cases, and this note is about only some of them: another may need the entry";
        const SHOWN: usize = 6;
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        else {
        entries
        for (k, call) in calls.enumerate().filter_map(|(k, call)| Some((k, call?))) {
        for cases in self.by_case.into_values().filter(|cases| cases.len() > 1) {
        for entry in entries {
        for item in items {
        if its_own && !unnamed.is_empty() {
        if its_own && code == Some("rw-argument-is-not-settled") {
        if its_own && found_no_proof {
        if its_own && refusal.blames_the_text() && self.seen.something_stands_by_its_signature() {
        if its_own && refusal.blames_the_text() {
        if refusal.is_a_tactics_plain_no() && cx.k.lvl().0 > 0 {
        if self.by_making.iter().all(Vec::is_empty) {
        let (code, name, shape) = self.tactic_of(call.tactic, call.shape);
        let chosen = self.metas.zonk_to_show(self.terms(), st, chosen);
        let chosen = small.map_or(String::new(), |_| {
        let code = refusal.message.matter().map(|it| it.code());
        let code = self.seen.tactic(number);
        let entries = call.args.iter().flat_map(|arg| match self.ast.get(*arg) {
        let explicit = |at: Span| {
        let found_no_proof = matches!(
        let items = match self.ast.get(list) {
        let its_own = matches!(
        let KernelRef::Tactic(number) = row.kernel else {
        let marked = |item: TmRef, by| match self.ast.get(item) {
        let mut blanks = cx.bound_as_blanks(self.terms(), LOOKED_AT).into_iter();
        let mut entries = Vec::with_capacity(items.len());
        let mut refusal = self.refused_by_its_tactic(cx, st, call, (&name, wanting), refused);
        let mut refusal = self.with_what_its_set_stands_for(cx, call, refusal);
        let row = self.seen.row(tactic);
        let shape = &code.shapes()[shape as usize];
        let small = super::termmap::size_at_most(self.terms(), chosen, 500);
        let text = format!(
        let Tm::Tactic {
        members.join(", ")
        members.push("…".to_string());
        mut refusal: ElabError,
        refusal
        refusal
        refusal
        refusal.in_the_call_of(|| self.named_bare(name, None));
        refused: (
        self.by_making
        self.by_making[making].append(&mut self.now);
        self.note_once(Note::new(at, NoteKind::TacticChoseData, text));
        shape: u32,
        Some(Written {
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        tactic: GlobalId,
        use crate::matter::Class;
        use crate::report::{CHOSE_DATA_NOTE, Note, NoteKind};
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
        } = self.ast.get(call)
        })
        })
        });
        });
        };
        };
        };
        };
        };
    #[cold]
    #[cold]
    #[cold]
    #[expect(clippy::type_complexity)]
    #[inline(never)]
    #[inline(never)]
    )
    ) -> (std::sync::Arc<dyn Tactic>, Rc<str>, &'static Shape) {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) {
    /// `refusal`, a run's. If its place is that of a set's name in a list of the call, it is about a member, whose name stands in no
    /// a tactic's and has the shape, whoever built the call.)
    /// Adds a remark to each such note that not every case of its call has given.
    /// by the call's arena and node, then by the copy and the branch
    /// finding has been told already), with what a set stands for if it stands at a set's name, and with the variables that it shows and the text cannot name.
    /// of the call in hand and the calls in its text
    /// Tells what a call with lists alone has chosen at a goal that is plainly data.
    /// text: so it says besides what the set stands for.
    /// The entries of a list, in order: whether it stands under the mark `←`, what stands after the mark, and the whole entry.
    /// The error of a call whose tactic, the one called `name`, has refused with `refusal`. It is that refusal, told whose call it was if the tactic's own code found it (an inner call's
    /// The refusal of a call whose tactic has refused, with what is said of any call.
    /// The tactic behind the row `tactic`, its name there, and the shape numbered `shape`. (The session has checked that the row is
    /// What has been noted since is of that making of a call.
    /// Where a set's name is written its members stand ([`Tm::Brought`]), each with that name.
    /// Whether the text around `cx` binds an explicit argument as `_`. At a label a name may be refused, as at a field that takes implicit arguments; an instance argument is seen.
    and_more: bool,
    by_making: Vec<Vec<Note>>,
    fn refused_by_its_tactic(
    format!(
    if and_more {
    mut members: Vec<String>,
    pub args: &'c [TmRef],
    pub at: Span,
    pub name_at: Span,
    pub options: &'c [(u32, u64)],
    pub shape: u32,
    pub tactic: GlobalId,
    pub(super) by_case: BTreeMap<(u32, u32), BTreeMap<(u32, u64), Vec<Note>>>,
    pub(super) fn binds_a_blank(&self, cx: &Cx) -> bool {
    pub(super) fn call_as_written(&self, call: TmRef) -> Option<Written<'a>> {
    pub(super) fn entries_written(&self, list: TmRef) -> Vec<(bool, TmRef, TmRef, Option<TmRef>)> {
    pub(super) fn of_the_makings(&mut self, calls: impl Iterator<Item = Option<u32>>) {
    pub(super) fn tactic_of(
    pub(super) fn tell_what_holds_in_some_cases_only(self, notes: &mut Vec<Note>) {
    pub(super) fn tells_of_data(
    pub(super) fn told_in(&mut self, making: usize) {
    pub(super) fn told_of_a_call(
    pub(super) fn with_what_its_set_stands_for(
    pub(super) now: Vec<Note>,
    set: &str,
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
#[derive(Clone, Copy)]
#[derive(Default)]
) -> String {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What is said of any call of a tactic.
/// A call of a tactic as the AST has it ([`Tm::Tactic`]), and the whole call's place.
/// The notes on entries that a call did not use. A call may serve several cases ([`super::Run`]), and one case may use what another does not.
/// The remark on what the set `set` stands for in a list of a tactic's call ([`crate::matter::Added::WhatTheSetStandsFor`]): `members`, and more if `and_more`.
impl Idle {
impl<'a> Elab<'a> {
pub(crate) fn what_the_set_stands_for(
pub(super) struct Idle {
pub(super) struct Written<'c> {
use antt_terms::syntax::{DefId, TmId};
use crate::ast::{GlobalId, Tm, TmRef};
use crate::elab::shows::kcx::*;
use crate::report::Note;
use crate::span::Span;
use crate::tactic::{Shape, Tactic};
use std::collections::BTreeMap;
use std::rc::Rc;
use super::error::ElabError;
use super::{Cx, Elab, KernelRef};
}
}
}
}
}
