// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is said of any call of a tactic.

use super::error::ElabError;
use super::{Cx, Elab, KernelRef};
use crate::ast::{GlobalId, Tm, TmRef};
use crate::elab::shows::kcx::*;
use crate::report::Note;
use crate::span::Span;
use crate::tactic::{Shape, Tactic};
use antt_terms::syntax::{DefId, TmId};
use std::collections::BTreeMap;
use std::rc::Rc;

/// A call of a tactic as the AST has it ([`Tm::Tactic`]), and the whole call's place.
#[derive(Clone, Copy)]
pub(super) struct Written<'c> {
    pub tactic: GlobalId,
    pub shape: u32,
    pub name_at: Span,
    pub args: &'c [TmRef],
    pub options: &'c [(u32, u64)],
    pub at: Span,
}

/// The notes on entries that a call did not use. A call may serve several cases ([`super::Run`]), and one case may use what another does not.
#[derive(Default)]
pub(super) struct Idle {
    /// of the call in hand and the calls in its text
    pub(super) now: Vec<Note>,
    /// by the call's arena and node, then by the copy and the branch
    #[expect(clippy::type_complexity)]
    pub(super) by_case: BTreeMap<(u32, u32), BTreeMap<(u32, u64), Vec<Note>>>,
    by_making: Vec<Vec<Note>>,
}

impl Idle {
    /// What has been noted since is of that making of a call.
    pub(super) fn told_in(&mut self, making: usize) {
        self.by_making
            .resize(self.by_making.len().max(making + 1), Vec::new());
        self.by_making[making].append(&mut self.now);
    }

    pub(super) fn of_the_makings(&mut self, calls: impl Iterator<Item = Option<u32>>) {
        if self.by_making.iter().all(Vec::is_empty) {
            return;
        }
        for (k, call) in calls.enumerate().filter_map(|(k, call)| Some((k, call?))) {
            let told = self
                .by_making
                .get_mut(k)
                .map(std::mem::take)
                .unwrap_or_default();
            self.by_case
                .entry((0, call))
                .or_default()
                .insert((0, k as u64), told);
        }
    }

    /// Adds a remark to each such note that not every case of its call has given.
    pub(super) fn tell_what_holds_in_some_cases_only(self, notes: &mut Vec<Note>) {
        const REMARK: &str = ". The call serves several cases, and this note is about only some of them: another may need the entry";
        for cases in self.by_case.into_values().filter(|cases| cases.len() > 1) {
            for mut note in std::mem::take(notes) {
                let told = cases.values().filter(|told| told.contains(&note)).count();
                if told > 0 && told < cases.len() {
                    // (the task of an outer call may have added it already)
                    let words = note.words();
                    let words = words.trim_end_matches(REMARK).trim_end_matches('.');
                    note = Note::new(note.at, note.kind, format!("{words}{REMARK}"));
                }
                match note.kind == crate::report::NoteKind::TacticIdleEntry {
                    true => note.joins(notes),
                    false => notes.push(note),
                }
            }
        }
    }
}

/// The remark on what the set `set` stands for in a list of a tactic's call ([`crate::matter::Added::WhatTheSetStandsFor`]): `members`, and more if `and_more`.
pub(crate) fn what_the_set_stands_for(
    set: &str,
    mut members: Vec<String>,
    and_more: bool,
) -> String {
    if and_more {
        members.push("…".to_string());
    }
    format!(
        ". (`{set}` is a set: it stands here for `{}`.)",
        members.join(", ")
    )
}

impl<'a> Elab<'a> {
    /// The tactic behind the row `tactic`, its name there, and the shape numbered `shape`. (The session has checked that the row is
    /// a tactic's and has the shape, whoever built the call.)
    pub(super) fn tactic_of(
        &self,
        tactic: GlobalId,
        shape: u32,
    ) -> (std::sync::Arc<dyn Tactic>, Rc<str>, &'static Shape) {
        let row = self.seen.row(tactic);
        let KernelRef::Tactic(number) = row.kernel else {
            unreachable!("the session refuses a call of what is no tactic")
        };
        let code = self.seen.tactic(number);
        let shape = &code.shapes()[shape as usize];
        (code, Rc::from(row.name.as_str()), shape)
    }

    pub(super) fn call_as_written(&self, call: TmRef) -> Option<Written<'a>> {
        let Tm::Tactic {
            tactic,
            shape,
            name_at,
            args,
            options,
            ..
        } = self.ast.get(call)
        else {
            return None;
        };
        Some(Written {
            tactic: *tactic,
            shape: *shape,
            name_at: *name_at,
            args,
            options,
            at: self.span(call),
        })
    }

    /// The error of a call whose tactic, the one called `name`, has refused with `refusal`. It is that refusal, told whose call it was if the tactic's own code found it (an inner call's
    /// finding has been told already), with what a set stands for if it stands at a set's name, and with the variables that it shows and the text cannot name.
    #[cold]
    #[inline(never)]
    fn refused_by_its_tactic(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        call: &Written<'_>,
        (name, wanting): (&str, Vec<DefId>),
        (mut refusal, unnamed, printed): (
            ElabError,
            super::Few<super::NotInScope>,
            super::Few<super::Printed>,
        ),
    ) -> ElabError {
        // (what the elaborator or an inner call found is printed in a context of its own, and tells of its own variables)
        let its_own = matches!(
            refusal.message.matter(),
            Some(crate::matter::Matter::ByATactic(by)) if by.tactic().is_none()
        );
        refusal.in_the_call_of(|| self.named_bare(name, None));
        let mut refusal = self.with_what_its_set_stands_for(cx, call, refusal);
        // (not where a tactic looks for a place in a term, which goes by how the term is written)
        use crate::matter::Class;
        let found_no_proof = matches!(
            refusal.kind,
            super::ElabErrorKind::NoProofFound | super::ElabErrorKind::TacticRefused
        ) && matches!(
            refusal.message.matter(),
            Some(crate::matter::Matter::ByATactic(by))
                if matches!(by.class(), Class::NothingFound | Class::BoundMet | Class::CallIllFormed)
        );
        // (`rw` looks for no place in this type, so a long one may be shown computed)
        let code = refusal.message.matter().map(|it| it.code());
        if its_own && code == Some("rw-argument-is-not-settled") {
            self.compute_long_terms_later(cx, st, &printed, &refusal);
        }
