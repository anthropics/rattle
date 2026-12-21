




























                    (tc.matcher.cut_short).update(|was| was || bound.is_some());
                    self.vain.push((it.blank, bound));
                && !tc.unify(None, arg.var.ty, its)
                && let Some(found) = tc.look_up(tc.cx, it.var.ty)
                && let Some(its) = tc.type_in(tc.cx, there)
                && tc.m.solution(it.blank).is_none()
                ("argument", self.argument(tc, b)),
                ("side", Part::Val(tc.cx, self.path.from)),
                ("stands_there", Part::Val(tc.cx, there)),
                ("whole", Part::Val(tc.cx, self.call.whole)),
                .is_none_or(|its| tc.unify(None, ty, its));
                .type_in(cx, there)
                .with("argument", self.argument(tc, b))
                .with("stands_there", Part::Val(tc.cx, there))
                // (a comparison in the entry may have chosen otherwise, and no `first_of` goes past that)
                _ = tc.unify(Some(it.var.ty), it.val, found);
                continue;
                Err(bound) => {
                let mut no = self.does_not_fit(tc, arg.blank, there);
                let normal = written.of(tc, tc.cx, it, How::Folded);
                no.says_little = no.says_little.or(compared.then_some(STANDS));
                Ok(_) => self.vain.push((it.blank, None)),
                Ok(proof) if goes_in(tc, it, proof, true) => {}
                return Err(no);
                return Err(self.does_not_fit(tc, arg.blank, there));
                return Err(self.looks_like(tc, OF_ANOTHER_TYPE, arg.blank, there));
                return Ok(no);
                self.compares(tc)?;
                tc.m.open_blanks_of(normal, &mut all);
                }
            "tactic-waits-for-what-it-goes-by",
            && !is_tried(tc)
            && let Err(no) = tc.settle(&self.call.list.equations[self.k].entry, false)
            && tc.is_the_last_run()
            ("a_listed_term_could_fill_it", listed),
            ("among", Part::Number(self.args.len() as i128)),
            ("argument", self.argument(tc, arg.blank)),
            ("named", named.map_or(Part::Absent, Part::Name)),
            ("nth", Part::Number(nth as i128 + 1)),
            ("of_type", Part::says(cx, ty)),
            ("sought", sought),
            (parts.iter()).any(|b| is_own(tc, *b) && !written(b))
            (self.call.no(kind, Class::NothingFound, code, self.at))
            .call
            .chain(givens.map(|it| (Some(it.0), it.1)));
            .enumerate();
            .find(|it| it.0 == b)
            .find_map(|it| implicit_name(tc, head, it.0));
            .givens
            .into_iter()
            .iter()
            .iter()
            .list
            .map(|it| it.1)
            .map(|it| it.entry.ty)
            .off
            .or(omitted);
            .with("goes_by", Part::Form("ListedTerm", entry))
            .with("open_in", Part::Word("Type"))
            .with("refusal", refusal);
            .with("tactic", Part::Word(self.call.tactic))
            ]);
            _ => For::Argument,
            all.retain(|it| !(waits(&it.blank) || tc.open_blanks(it.var.ty).iter().any(waits)));
            compared |= !instances && self.compares(tc)?;
            For::Check | For::Recursion => false,
            For::Guard => head != Some(it.blank),
            if !(fits && tc.held(cx, there, ty)) {
            if !tc.unify(Some(ty), arg.val, there) {
            if !these.is_empty() && tc.open_blanks(it.0).iter().any(|b| these.contains(b)) {
            if it.is_an_instance()
            if let no @ Err(_) = tc.commit(&[it], noted) {
            if let Some(there) = taken.of(arg.var.key)
            if open && (fits || arg.stands == For::Inner) {
            if tc.m.moves() != moves && !self.open(tc).iter().any(to_come) {
            it.extend([
            Kind::RewriteUndetermined,
            let (kind, code) = (Kind::RewriteNoOccurrence, "rw-first-instance-does-not-fit");
            let bound = bound.unwrap_or(Part::Absent);
            let bound = it.1.map(|count| crate::simp::bounds(tc, count));
            let code = "rw-part-cannot-be-checked-yet";
            let fits = tc
            let moves = tc.m.moves();
            let mut it = self.call.who();
            let no = (Kind::RewriteUndetermined, Class::NotDeterminedYet, code);
            let open = tc.is_open(cx, ty);
            let part = (cx, arg.val, if shown { "Endpoint" } else { "Type" });
            let parts = tc.open_blanks(it.val);
            let shown = tc.open_blanks(self.path.from).contains(&arg.blank);
            let taken = ("taken", Part::Val(tc.cx, self.path.from));
            let to_come = |it: &Open| it.is_an_instance() && noted.of(it.var.key).is_some();
            let ty = arg.var.ty;
            let written = |b: &BlankId| tc.numbers.iter().any(|it| it.0 == *b);
            match (self.call.list.lent).side_condition(tc, it.var.ty, self.at)? {
            No::new(kind, class, code, self.at).with("looks_like", Part::Row(it))
            Part::Form("InVain", vec![("cut_short_by", bound)])
            return Err(no);
            return Err(no);
            return Err(self.call.path_is_open(tc, self.k, part, Ok(arg.blank)));
            return Err(self.looks_like(tc, no, arg.blank, there));
            return false;
            return no;
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(tc.commit(open, noted));
            self.call.advises(tc, "rw-after-a-choice", vec![taken]);
            self.goes_on(tc, false)?;
            self.goes_on(tc, true)?;
            self.side_conditions(tc)?;
            self.takes_from_the_list(tc)?;
            self.takes_from_the_list(tc)?;
            self.waiting.retain(|it| it.0.blank != arg.blank);
            Some(true) => For::Instance,
            stands => !stands.is_a_hole() || shown.contains(&it.blank),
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
        &mut self,
        &self,
        (entry.term, entry.ty) = (tc.app(entry.term, &[t]), tc.m.pi_cod(pi, v));
        (kind, class, code): (Kind, Class, &'static str),
        (self.waits_for_more(tc, None, &[self.as_read(), there])).unwrap_or_else(|| {
        (self.waits_for_more(tc, None, &[self.as_read()])).unwrap_or_else(|| {
        );
        // (the core learns the values so far, so that it can show them in the hole's type)
        ])
        ]);
        all
        all.retain(|it| !(tc.is_open(cx, it.var.ty) || tc.takes_no_given(it.var.ty)));
        all.retain(|it| !named.contains(&it.blank));
        all.retain(|it| self.off.iter().any(|off| off.0 == it.blank));
        args: Vec::new(),
        at,
        b: BlankId,
        call,
        call.is_determined(tc)?;
        call.list.equations[k].at,
        call.list.equations[k].entry.clone(),
        done
        entry,
        entry.blanks.push((b, stands));
        Err(no.with("what", Part::Row(what)))
        for &it in open {
        for (arg, there) in self.waiting.clone() {
        for arg in &self.args {
        for it in all {
        for it in all {
        for it in types.map(|ty| (ty, Val::NONE)).chain(ends) {
        if !checks.is_empty() && self.checks(tc, false)? {
        if !self.that_wait(tc, For::Recursion).is_empty() {
        if !self.waiting.is_empty() {
        if all.is_empty() {
        if arg.stands == For::Inner {
        if compared {
        if done.is_err() && checks && self.path.chosen {
        if let Some(&(arg, there)) = self.waiting.first() {
        if let Some(no) = all.find_map(|(of, ty)| self.waits_for_more(tc, of, &[ty])) {
        if let Some(no) = self.shows_a_recursion(tc, &all) {
        if self.args.is_empty() || checks.iter().any(checked) {
        if self.args.iter().all(|it| it.stands != For::Guard) {
        if self.args.iter().any(a_hole)
        if self.fills_late(tc)? {
        if tc.pattern_of(&[], self.entry.term).levels.is_empty() {
        in_vain: None,
        k,
        let (all, moves) = (self.unfilled(tc), tc.m.moves());
        let (b, t, v) = tc.blank(dom, at);
        let (cx, moves, mut compared) = (tc.cx, tc.m.moves(), false);
        let (cx, mut all) = (tc.cx, self.unfilled(tc));
        let (head, args) = tc.m.terms.applied(self.entry.term);
        let (kind, code) = (
        let (kind, code) = (Kind::RewriteUndetermined, "rw-argument-is-not-settled");
        let (open, shown) = all.iter().find_map(|&it| tc.hangs_on(it))?;
        let (path, head) = (self.path, blank_at_the_head(tc, self.entry.term));
        let (path, mut written, mut all) = (self.path, Written::default(), Vec::new());
        let [shown, in_its_type] = [path.from, path.at].map(|v| tc.open_blanks(v));
        let a_hole = |it: &Open| it.blank == b && it.stands.is_a_hole();
        let all = Vec::from_iter([self.path.from].into_iter().chain(types));
        let at = tc.tree.at(text);
        let b = (shown.flat_map(|&it| tc.open_blanks(it))).find(|b| calls.contains(b))?;
        let beside = self.that_wait(tc, For::BesideAHole).into_iter();
        let calls = self.that_wait(tc, For::Recursion);
        let checked = |b: &BlankId| shown.contains(b) || in_its_type.contains(b);
        let checks = !self.that_wait(tc, For::Check).is_empty();
        let checks = self.that_wait(tc, For::Check);
        let compared = shows_what_was_compared(tc, &self.entry, self.off.len(), path.right);
        let cx = tc.cx;
        let done = self.goes_on(tc, last);
        let ends = [path.from, path.to].map(|v| (v, path.at));
        let entry = vec![entry(text)];
        let givens = self
        let in_part = |it: &&Open| {
        let instances = self.waiting.iter().any(|it| it.0.is_an_instance());
        let its = |it: &(usize, &Tm)| as_a_blank(tc, tc.m.terms.head_of(*it.1)) == Some(b);
        let listed = Part::Flag(!tc.takes_no_given(ty));
        let moves = tc.m.moves();
        let mut all = [(None, ty)]
        let mut all = self.open(tc);
        let mut no = No::new(kind, Class::EntryUnusable, code, self.at);
        let mut what = self.call.who();
        let named = named.filter(|&it| !matches!(&*tc.m.text_of(it), "" | "_"));
        let named = self
        let named = self.named(tc, &all);
        let no = (No::new(kind, Class::NotDeterminedYet, code, at))
        let nth = self.args.iter().position(|it| it.blank == b).unwrap_or(0);
        let omitted = (args.iter().enumerate().rev().filter(its))
        let omitted = omitted.map(|it| tc.m.name(it));
        let open = |it: &&Open| tc.m.solution(it.blank).is_none();
        let owed = |it: &Open| !spared.contains(&it.blank);
        let refusal = Part::Open(Part::Val(tc.cx, shown).into(), "the type of this entry");
        let shown = (tc.cx, tc.m.row(b).own_value(), "Type");
        let shown = all.iter().filter(|_| !calls.is_empty());
        let Some((side, taken)) = &self.taken else {
        let Some(arg) = unsolved.or_else(|| self.args.iter().find(in_part).copied()) else {
        let sought = vain.map_or(Part::Word("No"), |it| {
        let spared = Vec::from_iter(beside.flat_map(|b| tc.open_blanks(tc.m.row(b).ty)));
        let stands = match entry.in_brackets.get(off.len()) {
        let text = of.map_or(self.entry.text, |g| self.call.list.givens[g].entry.text);
        let these = Set::from_iter(these.iter().map(|it| it.blank));
        let ty = arg.var.ty;
        let types = (self.args.iter().map(|it| it.var.ty)).chain([path.at]);
        let types = self.args.iter().map(|it| it.var.ty);
        let unsolved = self.open(tc).into_iter().find(owed);
        let vain = self.vain.iter().find(|it| it.0 == arg.blank);
        let waits = self.open(tc).iter().any(|it| it.stands == For::Guard);
        let waits = |b: &BlankId| self.waiting.iter().any(|it| it.0.blank == *b);
        marked(tc, &self.entry, so)
        may_fit_late: Vec::new(),
        no.says_little = unsolved.is_none().then_some(STANDS);
        noted: &Binds,
        notes: Vec::new(),
        off,
        off.push((b, tc.m.terms.binder(tc.m.text_in(pi))));
        Ok(())
        Ok(())
        Ok(Ok(()))
        Ok(tc.m.moves() != moves)
        Ok(tc.m.moves() != moves)
        Ok(waits && self.goes_on(tc, false)?)
        open: &[Open],
        Part::Row(vec![
        path,
        path.is_determined(tc, call, k)?;
        return Ok(path);
        self.all_are_settled(tc)?;
        self.args = tc.left_open(self.entry.term, &self.entry, &[path.from, path.at]);
        self.args.iter().filter(open).copied().collect()
        self.args.iter().find(|it| it.var.key == key).copied()
        self.args.retain(|it| match it.stands {
        self.call.list.equations[self.k].entry.ty
        self.checks(tc, true).map(drop)
        self.levels(tc)?;
        self.levels(tc)?;
        self.path.is_determined(tc, self.call, self.k)
        self.place(tc, compared)?;
        self.records(tc, false)?;
        self.side_conditions(tc)?;
        self.takes_from_the_list(tc)?;
        self.vain.clear();
        Set::from_iter(all)
        settle(tc, &self.call.list.equations[self.k].entry, last)?;
        Some(no.about(open))
        Some(self.call.path_is_open(tc, self.k, shown, Ok(b)))
        taken: None,
        tc.commit_levels(*side, &taken.levels);
        tc.give_units();
        tc.m.moves() != moves
        tc.notes.append(&mut self.notes);
        tc.pattern_of(&self.args, self.entry.term)
        tc: &mut Tc,
        tc: &mut Tc,
        there: Val,
        vain: Vec::new(),
        waiting: Vec::new(),
        what.extend([
        while self.fills(tc, None)? | self.decides(tc)? {}
        while self.fills(tc, None)? || self.units_and_instances(tc) {}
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
        }
        })
        })
        });
        });
        };
        };
        };
        };
    "rw-part-is-not-of-the-arguments-type",
    ) -> Box<No> {
    ) -> Res<Result<(), (BlankId, Val)>> {
    );
    // Refusals.
    /// `Machine::moves` when all givens were last tried: while it has not moved, trying them again finds nothing
    /// `of`: the given that is at fault, if it is not the equation.
    /// After each value the core makes the comparisons that wait, so that these win over later notes; not while a noted instance is unsolved,
    /// all that was open at first and that a place may show, in the order by which refusals count
    /// Each value that waits has its own type compared with its argument's, if it tells one, and is taken once that type is known.
    /// Has the core go on with what waits in the entry's text. Whether that has solved something.
    /// Has the core make the comparisons that an argument waits for, after something has been solved. Whether that has solved more.
    /// Holds each of `these` that an end, their type or an argument's type mentions once redexes are gone; it may hold other blanks too.
    /// One that a text beside a hole names is left to the author.
    /// Refuses the first argument that is open, or else the first that holds a part which a comparison has split off and left open.
    /// Seeks each argument that is left off, if its type is closed and nothing depends on it. Then a check that still waits is made or refused.
    /// since the core would look up another.
    /// Solves what is noted, but for the notes that wait. `Err`: the first argument that does not take its note.
    /// The arguments that are still open.
    /// The blanks of the entry that stand so and are open.
    /// The checks that have waited for the match. A refusal of one may come of the choice among places.
    /// the entry, applied to a blank for each argument that its text leaves off
    /// the givens that a late reading may fit
    /// The levels that are still open are told by the types of the values that the place has shown, and then by the place itself.
    /// the notes on the place, which are told once it has served
    /// The open arguments that are for the list and the context to fill: not one for which a value waits, or whose type names such a one.
    /// The refusal for a recursive call of the entry that waits, if one of these values shows it.
    /// The refusal that waits, if one of these values hangs on an unknown from outside. It replaces one that may not hold once that is known.
    /// the side as it was sought, and what the place has shown
    /// the side conditions that were sought in vain, each with the bound that cut the search short, if one did
    /// the values that the place shows for arguments whose types are open
    /// those blanks, with their binders' names
    /// Whether something has been solved.
    Class::NothingFound,
    fn all_are_settled(&self, tc: &mut Tc) -> Res {
    fn argument(&self, tc: &mut Tc, b: BlankId) -> Part {
    fn as_read(&self) -> Val {
    fn checks(&mut self, tc: &mut Tc, last: bool) -> Res<bool> {
    fn decides(&mut self, tc: &mut Tc) -> Res<bool> {
    fn levels(&mut self, tc: &mut Tc) -> Res {
    fn named(&self, tc: &mut Tc, these: &[Open]) -> Set<BlankId> {
    fn run(&mut self, tc: &mut Tc) -> Res {
    fn side_conditions(&mut self, tc: &mut Tc) -> Res {
    fn takes_from_the_list(&mut self, tc: &mut Tc) -> Res {
    fn units_and_instances(&mut self, tc: &mut Tc) -> bool {
    if !tc.m.terms.hole(entry.term) {
    it.run(tc)?;
    Kind::RewriteNoOccurrence,
    let (mut entry, at) = (
    let mut it = Settling {
    let mut off = Vec::new();
    let mut path = Path::of(tc, call, k, (entry.term, entry.ty))?;
    Ok(it.path)
    pub args: Vec<Open>,
    pub at: Place,
    pub call: &'c mut Call,
    pub entry: Opened,
    pub fn arg_of(&self, key: Key) -> Option<Open> {
    pub fn commits(
    pub fn compares(&mut self, tc: &mut Tc) -> Res<bool> {
    pub fn does_not_fit(&self, tc: &mut Tc, b: BlankId, there: Val) -> Box<No> {
    pub fn goes_on(&mut self, tc: &mut Tc, last: bool) -> Res<bool> {
    pub fn looks_like(
    pub fn open(&self, tc: &Tc) -> Vec<Open> {
    pub fn pattern(&self, tc: &mut Tc) -> Pattern {
    pub fn shows_a_recursion(&self, tc: &mut Tc, all: &[Val]) -> Option<Box<No>> {
    pub fn that_wait(&self, tc: &Tc, so: For) -> Vec<BlankId> {
    pub fn unfilled(&self, tc: &mut Tc) -> Vec<Open> {
    pub fn waits_for_more(&self, tc: &mut Tc, of: Option<usize>, all: &[Val]) -> Option<Box<No>> {
    pub in_vain: Option<u32>,
    pub k: usize,
    pub may_fit_late: Vec<usize>,
    pub notes: Vec<(Place, &'static str, Fields)>,
    pub off: Vec<(BlankId, Name)>,
    pub path: Path,
    pub taken: Option<(Tm, Binds)>,
    pub waiting: Vec<(Open, Val)>,
    vain: Vec<(BlankId, Option<bool>)>,
    while let Some((dom, pi)) = tc.term_pi(entry.ty) {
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
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! units and instances, checks that waited, side conditions, givens by a late fit.
//! What an equation leaves open, and the sources that settle it, the strongest first: givens at record types, the place, other givens,
/// Equation `k` with all its arguments found.
/// The state of one equation until nothing in it is open.
impl Settling<'_> {
pub const OF_ANOTHER_TYPE: (Kind, Class, &str) = (
pub fn settled(tc: &mut Tc, call: &mut Call, k: usize) -> Res<Path> {
pub struct Settling<'c> {
use antt_tree::call::For;
use antt_tree::finding::Kind;
use antt_tree::Place;
use antt_values::{BlankId, Name, Set, Tm, Val};
use crate::added::*;
use crate::list::Opened;
use crate::matcher::{Binds, Key};
use crate::motive::Pattern;
use crate::no::{Class, Fields, Part};
use crate::written::{How, Written};
use crate::{No, Res, Tc};
use super::Call;
use super::givens::goes_in;
use super::head::{implicit_name, shows_what_was_compared};
use super::open::{Open, as_a_blank, blank_at_the_head, is_own, marked, settle};
use super::path::Path;
use super::told::{STANDS, entry, is_tried};
}
}
}
