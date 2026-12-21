// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an equation leaves open, and the sources that settle it, the strongest first: givens at record types, the place, other givens,
//! units and instances, checks that waited, side conditions, givens by a late fit.

use super::Call;
use super::givens::goes_in;
use super::head::{implicit_name, shows_what_was_compared};
use super::open::{Open, as_a_blank, blank_at_the_head, is_own, marked, settle};
use super::path::Path;
use super::told::{STANDS, entry, is_tried};
use crate::added::*;
use crate::list::Opened;
use crate::matcher::{Binds, Key};
use crate::motive::Pattern;
use crate::no::{Class, Fields, Part};
use crate::written::{How, Written};
use crate::{No, Res, Tc};
use antt_tree::Place;
use antt_tree::call::For;
use antt_tree::finding::Kind;
use antt_values::{BlankId, Name, Set, Tm, Val};

/// The state of one equation until nothing in it is open.
pub struct Settling<'c> {
    pub call: &'c mut Call,
    pub k: usize,
    pub at: Place,
    /// the entry, applied to a blank for each argument that its text leaves off
    pub entry: Opened,
    /// those blanks, with their binders' names
    pub off: Vec<(BlankId, Name)>,
    pub path: Path,
    /// all that was open at first and that a place may show, in the order by which refusals count
    pub args: Vec<Open>,
    /// the values that the place shows for arguments whose types are open
    pub waiting: Vec<(Open, Val)>,
    /// the side as it was sought, and what the place has shown
    pub taken: Option<(Tm, Binds)>,
    /// `Machine::moves` when all givens were last tried: while it has not moved, trying them again finds nothing
    pub in_vain: Option<u32>,
    /// the givens that a late reading may fit
    pub may_fit_late: Vec<usize>,
    /// the notes on the place, which are told once it has served
    pub notes: Vec<(Place, &'static str, Fields)>,
    /// the side conditions that were sought in vain, each with the bound that cut the search short, if one did
    vain: Vec<(BlankId, Option<bool>)>,
}

pub const OF_ANOTHER_TYPE: (Kind, Class, &str) = (
    Kind::RewriteNoOccurrence,
    Class::NothingFound,
    "rw-part-is-not-of-the-arguments-type",
);

/// Equation `k` with all its arguments found.
pub fn settled(tc: &mut Tc, call: &mut Call, k: usize) -> Res<Path> {
    let (mut entry, at) = (
        call.list.equations[k].entry.clone(),
        call.list.equations[k].at,
    );
    let mut off = Vec::new();
    while let Some((dom, pi)) = tc.term_pi(entry.ty) {
        call.is_determined(tc)?;
        let (b, t, v) = tc.blank(dom, at);
        let stands = match entry.in_brackets.get(off.len()) {
            Some(true) => For::Instance,
            _ => For::Argument,
        };
        entry.blanks.push((b, stands));
        off.push((b, tc.m.terms.binder(tc.m.text_in(pi))));
        (entry.term, entry.ty) = (tc.app(entry.term, &[t]), tc.m.pi_cod(pi, v));
    }
    let mut path = Path::of(tc, call, k, (entry.term, entry.ty))?;
    if !tc.m.terms.hole(entry.term) {
        path.is_determined(tc, call, k)?;
        return Ok(path);
    }
    let mut it = Settling {
        call,
        k,
        at,
        entry,
        off,
        path,
        args: Vec::new(),
        waiting: Vec::new(),
        taken: None,
        in_vain: None,
        may_fit_late: Vec::new(),
        notes: Vec::new(),
        vain: Vec::new(),
    };
    it.run(tc)?;
    Ok(it.path)
}

impl Settling<'_> {
    fn run(&mut self, tc: &mut Tc) -> Res {
        let (path, head) = (self.path, blank_at_the_head(tc, self.entry.term));
        let [shown, in_its_type] = [path.from, path.at].map(|v| tc.open_blanks(v));
        self.args = tc.left_open(self.entry.term, &self.entry, &[path.from, path.at]);
        self.args.retain(|it| match it.stands {
            For::Check | For::Recursion => false,
            For::Guard => head != Some(it.blank),
            stands => !stands.is_a_hole() || shown.contains(&it.blank),
        });
        let checks = self.that_wait(tc, For::Check);
        let checked = |b: &BlankId| shown.contains(b) || in_its_type.contains(b);
        if self.args.is_empty() || checks.iter().any(checked) {
            self.goes_on(tc, true)?;
        }
        self.records(tc, false)?;
        let compared = shows_what_was_compared(tc, &self.entry, self.off.len(), path.right);
        if compared {
            self.takes_from_the_list(tc)?;
        }
        self.place(tc, compared)?;
        if !self.that_wait(tc, For::Recursion).is_empty() {
            self.goes_on(tc, false)?;
        }
        while self.fills(tc, None)? | self.decides(tc)? {}
        if let Some(&(arg, there)) = self.waiting.first() {
            let code = "rw-part-cannot-be-checked-yet";
            let no = (Kind::RewriteUndetermined, Class::NotDeterminedYet, code);
            return Err(self.looks_like(tc, no, arg.blank, there));
        }
        tc.notes.append(&mut self.notes);
        self.takes_from_the_list(tc)?;
        self.levels(tc)?;
        if !checks.is_empty() && self.checks(tc, false)? {
            self.takes_from_the_list(tc)?;
        }
        self.side_conditions(tc)?;
        if self.fills_late(tc)? {
            self.side_conditions(tc)?;
        }
        self.all_are_settled(tc)?;
        self.levels(tc)?;
        self.path.is_determined(tc, self.call, self.k)
    }

    fn takes_from_the_list(&mut self, tc: &mut Tc) -> Res {
        while self.fills(tc, None)? || self.units_and_instances(tc) {}
        Ok(())
    }

    /// The arguments that are still open.
    pub fn open(&self, tc: &Tc) -> Vec<Open> {
        let open = |it: &&Open| tc.m.solution(it.blank).is_none();
        self.args.iter().filter(open).copied().collect()
    }

    pub fn pattern(&self, tc: &mut Tc) -> Pattern {
        tc.pattern_of(&self.args, self.entry.term)
    }

    /// Has the core go on with what waits in the entry's text. Whether that has solved something.
    pub fn goes_on(&mut self, tc: &mut Tc, last: bool) -> Res<bool> {
        let moves = tc.m.moves();
        settle(tc, &self.call.list.equations[self.k].entry, last)?;
        Ok(tc.m.moves() != moves)
    }

    /// The blanks of the entry that stand so and are open.
    pub fn that_wait(&self, tc: &Tc, so: For) -> Vec<BlankId> {
        marked(tc, &self.entry, so)
    }

    /// Has the core make the comparisons that an argument waits for, after something has been solved. Whether that has solved more.
    pub fn compares(&mut self, tc: &mut Tc) -> Res<bool> {
        let waits = self.open(tc).iter().any(|it| it.stands == For::Guard);
        Ok(waits && self.goes_on(tc, false)?)
    }

    /// Solves what is noted, but for the notes that wait. `Err`: the first argument that does not take its note.
    /// After each value the core makes the comparisons that wait, so that these win over later notes; not while a noted instance is unsolved,
    /// since the core would look up another.
    pub fn commits(
        &mut self,
        tc: &mut Tc,
        open: &[Open],
        noted: &Binds,
    ) -> Res<Result<(), (BlankId, Val)>> {
        if self.args.iter().all(|it| it.stands != For::Guard) {
            return Ok(tc.commit(open, noted));
        }
        for &it in open {
            let moves = tc.m.moves();
            if let no @ Err(_) = tc.commit(&[it], noted) {
                return Ok(no);
            }
            let to_come = |it: &Open| it.is_an_instance() && noted.of(it.var.key).is_some();
            if tc.m.moves() != moves && !self.open(tc).iter().any(to_come) {
                self.compares(tc)?;
            }
        }
        Ok(Ok(()))
    }

    /// Each value that waits has its own type compared with its argument's, if it tells one, and is taken once that type is known.
    /// Whether something has been solved.
    fn decides(&mut self, tc: &mut Tc) -> Res<bool> {
        let (cx, moves, mut compared) = (tc.cx, tc.m.moves(), false);
        let instances = self.waiting.iter().any(|it| it.0.is_an_instance());
        for (arg, there) in self.waiting.clone() {
            let ty = arg.var.ty;
            let fits = tc
                .type_in(cx, there)
                .is_none_or(|its| tc.unify(None, ty, its));
            let open = tc.is_open(cx, ty);
            if open && (fits || arg.stands == For::Inner) {
                continue;
            }
            if !(fits && tc.held(cx, there, ty)) {
                return Err(self.looks_like(tc, OF_ANOTHER_TYPE, arg.blank, there));
            }
            if !tc.unify(Some(ty), arg.val, there) {
                // (a comparison in the entry may have chosen otherwise, and no `first_of` goes past that)
                let mut no = self.does_not_fit(tc, arg.blank, there);
                no.says_little = no.says_little.or(compared.then_some(STANDS));
                return Err(no);
            }
            self.waiting.retain(|it| it.0.blank != arg.blank);
            compared |= !instances && self.compares(tc)?;
        }
        Ok(tc.m.moves() != moves)
    }

    /// The levels that are still open are told by the types of the values that the place has shown, and then by the place itself.
    fn levels(&mut self, tc: &mut Tc) -> Res {
        let Some((side, taken)) = &self.taken else {
            return Ok(());
        };
        if tc.pattern_of(&[], self.entry.term).levels.is_empty() {
            return Ok(());
        }
        for arg in &self.args {
            if let Some(there) = taken.of(arg.var.key)
                && let Some(its) = tc.type_in(tc.cx, there)
