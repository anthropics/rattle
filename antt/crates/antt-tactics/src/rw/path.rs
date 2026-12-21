// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An equation's type, read as a path.

use super::Call;
use super::list::NO_IFF;
use super::open::{Opens, is_own};
use super::told::{STANDS, entry};
use crate::iff::{Converses, End};
use crate::no::{Class, Part};
use crate::written::{How, Written};
use crate::{No, Res, Tc};
use antt_tree::call::For;
use antt_tree::finding::Kind;
use antt_values::{BlankId, Cx, Tm, Val, View};

/// An equation at all its arguments, some of which may still be blanks.
#[derive(Clone, Copy)]
pub struct Path {
    pub term: Tm,
    /// the type of both ends
    pub at: Val,
    /// the end that is rewritten, and the other
    pub from: Val,
    pub to: Val,
    /// `from` is the right end
    pub right: bool,
    /// the first of several parts that fit was taken
    pub chosen: bool,
    /// a match has found an argument that is a constructor with fields; known only where advice is sought (`Path::was_found`)
    pub found: bool,
}

impl Path {
    /// `term : ty` is equation `k` at all its arguments. A refusal shows the type as the entry states it.
    pub fn of(tc: &mut Tc, call: &mut Call, k: usize, (term, ty): (Tm, Val)) -> Res<Path> {
        let (it, cx) = (&call.list.equations[k], tc.cx);
        let (at, stated) = (it.at, it.entry.ty);
        let mut head = tc.m.force(ty);
        if tc.undetermined(head) {
            tc.give_units();
            head = tc.m.force(ty);
        }
        let tactic = ("tactic", Part::Word(call.tactic));
        if tc.undetermined(head) {
            let (kind, code) = (Kind::RewriteUndetermined, "rw-equation-has-an-unknown-type");
            let mut no = No::new(kind, Class::NotDeterminedYet, code, at);
            no.fields = vec![tactic, ("its_type", Part::Val(cx, ty))];
            no.open = tc.m.blocker(head).map(Ok);
            return Err(no);
        }
        let no = |code| {
            let mut no = No::new(Kind::RewriteNeedsPath, Class::EntryUnusable, code, at);
            no.fields = vec![tactic.clone(), ("its_type", Part::Val(cx, stated))];
            no
        };
        let View::Ext(1, line, _) = tc.m.view(head) else {
            return Err(call.no_path(tc, k, head, no("rw-equation-is-no-path")));
        };
        call.is_determined(tc)?;
        super::kan_goal(tc, call.tactic, call.at_h, call.whole)?;
        let (left, right, at) =
            (tc.ends(head)).ok_or_else(|| no("rw-equation-shows-not-both-ends"))?;
        if tc.m.terms.mentions(line, 0, 1) {
            let (under, i) = tc.m.assume(cx, Val::INTERVAL);
            let dims = tc.m.run_of(&[i]);
            let family = tc.m.family(head, dims);
            if !tc.m.conv_ty(under.depth as usize, family, at) {
                return Err(match tc.first_open(under, family) {
                    Some(open) => call.path_is_open(tc, k, (under, family, "Type"), open),
                    None => no("rw-equation-lies-over-a-line-that-varies"),
                });
            }
        }
        let back = call.goes_back(k);
        let [from, to] = if back { [right, left] } else { [left, right] };
        Ok(Path {
            term,
            at,
            from,
            to,
