






                    None => no("rw-equation-lies-over-a-line-that-varies"),
                    Some(open) => call.path_is_open(tc, k, (under, family, "Type"), open),
                return Err(call.path_is_open(tc, k, (cx, it, part), open));
                return Err(match tc.first_open(under, family) {
                });
            "Type" => "the path's type",
            (tc.ends(head)).ok_or_else(|| no("rw-equation-shows-not-both-ends"))?;
            .with("an_end_is_open", Part::Flag(false));
            .with("part", Part::Word(part))
            _ => "the path's endpoint",
            _ => Part::Word("SomethingElse"),
            _ if a_function => Part::Word("AFunctionType"),
            at,
            chosen: false,
            found: false,
            from,
            head = tc.m.force(ty);
            id.map(|it| tc.sort_id(it)),
            if !tc.m.conv_ty(under.depth as usize, family, at) {
            if let Some(open) = tc.first_open(cx, it) {
            let (kind, code) = (Kind::RewriteUndetermined, "rw-equation-has-an-unknown-type");
            let (under, i) = tc.m.assume(cx, Val::INTERVAL);
            let dims = tc.m.run_of(&[i]);
            let family = tc.m.family(head, dims);
            let mut no = No::new(kind, Class::NotDeterminedYet, code, at);
            let mut no = No::new(Kind::RewriteNeedsPath, Class::EntryUnusable, code, at);
            let named = it.named.filter(|_| may_compute);
            let normal = Written::default().of(tc, cx, (self.from, self.at), How::Folded);
            no
            no.fields = vec![tactic, ("its_type", Part::Val(cx, ty))];
            no.fields = vec![tactic.clone(), ("its_type", Part::Val(cx, stated))];
            no.open = tc.m.blocker(head).map(Ok);
            Part::Form(NO_IFF, vec![entry(it.text)])
            return Err(call.no_path(tc, k, head, no("rw-equation-is-no-path")));
            return Err(no);
            return Ok(());
            right: back,
            self.from = tc.m.eval_in(cx.env, normal);
            super::to_compute_with(named.map(|d| (it.text, d)))
            tc.give_units();
            tc.term_pi(it.entry.ty).is_some(),
            term,
            to,
            View::Data(..) => Part::Word("ADataType"),
            View::Data(d, sort, ..) if Some((d, sort)) == id => Part::Word("TheIdentityFamily"),
            View::Ext(n, ..) => Part::Form("ACube", vec![("dimensions", Part::Number(n.into()))]),
            View::Pi(..) => Part::Word("SomethingElse"),
            }
            }
        &self,
        (cx, shown, part): (Cx, Val, &'static str),
        );
        call.is_determined(tc)?;
        for (it, part) in [(self.at, "Type"), (self.from, "Endpoint")] {
        if !(tc.is_open(cx, self.at) || tc.is_open(cx, self.from)) {
        if shown.iter().any(|&b| call.list.is_a_hole(tc, b)) {
        if tc.m.terms.mentions(line, 0, 1) {
        if tc.undetermined(head) {
        if tc.undetermined(head) {
        k: usize,
        let (at, stated) = (it.at, it.entry.ty);
        let (id, a_function) = (
        let (it, cx) = (&call.list.equations[k], tc.cx);
        let (it, id) = (&self.list.equations[k], tc.looks.prim().map(|it| it.id));
        let (it, mut all) = (&self.list.equations[k], Vec::new());
        let (left, right, at) =
        let (open, shown) = root.flatten().unwrap_or((open, shown));
        let [from, to] = if back { [right, left] } else { [left, right] };
        let advice = if tc.ends_in(tc.cx, it.entry.ty) == End::Iff {
        let back = call.goes_back(k);
        let code = "rw-path-is-not-determined";
        let cx = tc.cx;
        let it_is = match tc.m.view(end) {
        let may_compute = matches!(it_is, Part::Word("AFunctionType"));
        let mut head = tc.m.force(ty);
        let mut no = (self.not_determined(code, it.at, (cx, shown, what), open))
        let no = no.with("it_is", it_is);
        let no = |code| {
        let own = open.is_ok_and(|b| is_own(tc, b));
        let recurs = |b: &(BlankId, For)| b.1 == For::Recursion && all.contains(&Ok(b.0));
        let root = (!own && cx.depth == tc.cx.depth).then(|| tc.hangs_on(shown));
        let shown = tc.open_blanks(self.from);
        let stands = it.entry.blanks.iter().any(recurs);
        let tactic = ("tactic", Part::Word(call.tactic));
        let View::Ext(1, line, _) = tc.m.view(head) else {
        let what = match part {
        no
        no.says_little = stands.then_some(STANDS);
        no.with("@more", advice)
        Ok(())
        Ok(Path {
        open: Result<BlankId, u32>,
        super::kan_goal(tc, call.tactic, call.at_h, call.whole)?;
        tc.give_units();
        tc.has_refused(&no);
        tc.m.every_open(shown, &mut Default::default(), &mut all);
        tc: &mut Tc,
        }
        }
        }
        }
        }
        }
        } else {
        })
        };
        };
        };
        };
        };
    ) -> Box<No> {
    /// `from` is the right end
    /// `term : ty` is equation `k` at all its arguments. A refusal shows the type as the entry states it.
    /// a match has found an argument that is a constructor with fields; known only where advice is sought (`Path::was_found`)
    /// Refuses it if its type, or the end that is rewritten, is open. A hole in that end which computes away does not count.
    /// Says what the type is in place of a path; `end` is its head form under all arguments.
    /// the end that is rewritten, and the other
    /// the first of several parts that fit was taken
    /// the type of both ends
    /// What is open outside the call is named by the unknown on which it hangs. `first_of` stops at a refusal that shows a waiting recursive call.
    fn no_path(&self, tc: &mut Tc, k: usize, end: Val, no: Box<No>) -> Box<No> {
    pub at: Val,
    pub chosen: bool,
    pub fn is_determined(&mut self, tc: &mut Tc, call: &Call, k: usize) -> Res {
    pub fn of(tc: &mut Tc, call: &mut Call, k: usize, (term, ty): (Tm, Val)) -> Res<Path> {
    pub fn path_is_open(
    pub found: bool,
    pub from: Val,
    pub right: bool,
    pub term: Tm,
    pub to: Val,
    }
    }
    }
    }
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An equation's type, read as a path.
/// An equation at all its arguments, some of which may still be blanks.
impl Call {
impl Path {
pub struct Path {
use antt_tree::call::For;
use antt_tree::finding::Kind;
use antt_values::{BlankId, Cx, Tm, Val, View};
use crate::iff::{Converses, End};
use crate::no::{Class, Part};
use crate::written::{How, Written};
use crate::{No, Res, Tc};
use super::Call;
use super::list::NO_IFF;
use super::open::{Opens, is_own};
use super::told::{STANDS, entry};
}
}
}
