


































                    return Err(self.left_open(tc, &standing, left));
                    || standing.is_idle() && tc.refl(tc.cx, whole).is_none()
                "simp-what-it-rewrites-is-not-determined",
                (cx, ty) = (inner, tc.m.family(ty, i));
                *standing = made;
                ..self.plan()
                alone: standing.seen.begun_again_for_eta.clone(),
                break paths.peek().is_some() && paths.all(|it| it.fields.iter().all(plain));
                class,
                equations: Rc::new(Equations::new(tc, equations)),
                facts: read.facts.into(),
                givens: read.givens,
                kind,
                let (inner, i) = tc.m.assume(cx, Val::INTERVAL);
                let from = walk::settled(tc, tc.cx, whole, computed)?;
                let i = tc.m.run_of(&[i]);
                let last = |tc: &mut Tc| Some(self.last_try(tc, &standing)?.0);
                let left = written(tc, &mut self.kept);
                let mut paths = tc.m.data(d).cons.iter().filter(|it| it.dims > 0).peekable();
                let plain = |it: &Field| matches!(it, Field::Ext(_));
                let rest = tc.rest(text, Some(left));
                let Some(proof) = standing.seen.closed.or_else(|| last(tc)) else {
                Made::of(tc.carried_back(cx, turns, self.level, (proof, 0)))
                Made::of(tc.carried_back(cx, turns, self.level, (rest, 1)))
                only_element(tc, left).is_some()
                return Err(self.nothing_was_rewritten(tc, &standing));
                self.tells_later(tc, &standing, text);
                Some(self.attempt(tc, from, &plan, false))
                tc.at,
                term: tc.carried_on(turns, h),
                ty: Some(written(tc, &mut self.kept)),
                || (self.lists.givens.iter()).any(|it| tc.is_open(tc.cx, it.ty)))
                };
            && !(read || tc.may_wait() || tc.has_less_room())
            && !self.holds_data(tc)
            && ((self.subject).is_some_and(|h| tc.m.first_in_term(h).is_some())
            && let Some(left) = made.left().filter(|_| !made.is_idle() && may(tc))
            && nothing_is_open(tc)
            && self.serves(&it)
            && standing.seen.wanted.computed
            && tc.has_the_last_word()
            && tc.may_answer_last(Some(self.whole))
            && tc.may_try_again()
            (None, None) => {
            (None, Some(text)) => {
            (plan.held, plan.late) = (true, false);
            (plan.not_inside, plan.a_try_until) = (Some(began + A_LOOK), began + room / 5 * 2);
            (plan.not_inside, tc.refused_a_line, began) = (None, false, tc.steps());
            (Some(h), _) => Made {
            )
            *standing = it;
            ..Plan::default()
            ..self.plan()
            .about(open)
            .with("refusal", shown)
            .with("rewrites", Part::Word(rewrites))
            // (the ceiling breaks this off, and refuses the call by what it was doing)
            _ => break false,
            _ => None,
            came,
            closes: self.closes(),
            equations.retain(|it| it.gives != Gives::Proof || !is_itself(tc, it, h));
            Err(short) => return Err(self.cut_short(tc, &standing, short)),
            false => None,
            first_steps: 0,
            forward: self.subject.is_some(),
            if self.serves(&made) || tc.a_look(A_LOOK, stands) == Some(true) {
            in_vain = tc.steps() - began;
            kept: Kept::default(),
            late: true,
            let (kind, class) = (Kind::RewriteUndetermined, Class::NotDeterminedYet);
            let (rewrites, what) = names_of(subject.is_some());
            let (whole, plan) = (self.whole, self.plan());
            let a_path = vec![("a_path", Part::Flag(a_path))];
            let how = vec![("how", how.part(&made.rules))];
            let left = kept.written.of(tc, cx, (left, Val::NONE), How::Folded);
            let made = (!self.holds_data(tc)).then(|| self.attempt(tc, self.whole, &plan, false));
            let made = self.attempt(tc, whole, &plan, false);
            let made = self.later(tc, A_LOOK, &plan, false);
            let made = self.later(tc, ANOTHER_READING, &self.plan(), true);
            let made = self.later(tc, steps, &plan, false);
            let made = self.later(tc, steps, &plan, false);
            let made = tc.a_later_step(ANOTHER_READING, |tc| {
            let path = (after.is_idle() && !may_be_a_loop(tc, left)).then(|| tc.refl(tc.cx, left));
            let path = path.flatten().map(|it| (it, true));
            let plan = Plan {
            let shown = Part::Open(Part::Val(tc.cx, whole).into(), what);
            let side = tc.fold(side);
            let Some((proof, a_path)) = self.last_try(tc, &standing) else {
            let stands = |tc: &mut Tc| {
            level,
            listed: read.listed.into(),
            lists: Lists {
            made = self.below_the_ceiling(tc, &plan).transpose()?;
            made.is_at_rest() && standing.is_idle() && nothing_is_open(tc) && !tc.is_brief();
            made?.ok()
            marks,
            matches!(tc.m.view(side), View::Proj(..))
            No::new(
            None => Some(self.below_the_ceiling(tc, &plan)),
            None if !lacked => limit(Limit::Nesting),
            Ok((turns, left)) => (turns, *left),
            opened: read.opened.into(),
            parts: true,
            path.or_else(|| Some((only_element(tc, left)?, false)))
            plan.skips_cases = true;
            rest: given.rests.first().copied(),
            return made;
            return None;
            return Ok(made);
            return Ok(Made::of(proof));
            return standing;
            return standing;
            return standing;
            return;
            return;
            return;
            roles: read.roles,
            rules,
            seen,
            self.first_steps = tc.steps() - began;
            self.instead(&mut standing, made);
            self.instead(standing, made);
            self.instead(standing, made);
            self.instead(standing, made);
            self.instead(standing, made.flatten());
            self.settled[usize::from(computed)] = true;
            settled: [false; 2],
            Some(_) => not_too_deep(tc, |tc| tc, |tc| self.below_the_ceiling(tc, &plan)),
            Some(made) if !lacked => made.transpose()?,
            Some(Some(Ok(it))) => self.closed_soon(tc, it),
            subject: subject.map(|it| it.term),
            tc.counts_anew();
            tc.counts_anew();
            tc.gives_back(in_vain);
            tc.m.eval_in(cx.env, left)
            tc.m.price_terms_anew();
            tc.note(tc.at, "simp-function-parts-seemed-not-to-end", how);
            tc.note(tc.at, "simp-function-parts-took-too-many-steps", Vec::new());
            tc.note(tc.at, "simp-used-no-entry", a_path);
            tc.notes.truncate(notes);
            tc.put_back(marks);
            tc.spend(tc.room() + 1);
            true => Some(kan_goal(tc, "simp", subject.is_some(), whole)?),
            View::Data(d, ..) => {
            View::Ext(..) | View::Type(_) => break true,
            View::Ext(1, ..) => {
            whole,
            whole: names_of(self.subject.is_some()).1,
            }
            }
            }
            }
            }
            });
            },
            },
            };
            };
            };
        !nothing_is_open(tc)
        (!self.settled[usize::from(computed)]).then_some(())?;
        (!self.was_handed_what_is_open(tc)).then_some(())?;
        (!self.was_handed_what_is_open(tc)).then_some(computed)
        (computed || sides.any(|it| projects(tc, it.from))).then_some(())?;
        (cx, ty) = tc.under_its_arguments(cx, ty, &[]);
        (plan.held, plan.late, plan.not_inside) = (true, false, None);
        (rules.has.givens.iter()).for_each(|it| it.filled.set(false));
        (self.serves(&made) || unserved).then(|| std::mem::replace(standing, made))
        (standing.is_at_rest() && standing.seen.wanted.parts).then_some(())?;
        (standing.is_idle() && passed_over.iter().all(wants)).then_some(())?;
        (tc.refused_a_line && tc.may_try_again()).then_some(())?;
        // What others read is written out, so that what a rewrite has let fire under a binder is computed in the text too.
        at = tc.m.push_on(at, x);
        can_be_written(tc, depth + 1, field, seen)
        else {
        if !due || self.was_handed_what_is_open(tc) {
        if !self.closes() {
        if !self.serves(&standing) && standing.rules.at_what_fired.wanted.get() {
        if !self.serves(standing) && tc.refused_a_line && tc.may_try_again() && !self.holds_data(tc)
        if lacked && made.is_none() {
        if let Err(Short::Endless(how)) = &made.came {
        if let Some(computed) = self.writes_out(tc, standing) {
        if let Some(h) = given.subjects.first().map(|it| tc.function(it).term) {
        if let Some(made) = made.or_else(|| self.past_the_ceiling(tc, plan, room)) {
        if let Some(Ok(it)) = made
        if let Some(Ok(made)) = made
        if put_off || self.last_try(tc, &standing).is_some() {
        if self.lists.equations.iter().any(brackets)
        if self.serves(&standing) {
        if self.serves(standing) || !(stopped.cases || stopped.computed) {
        if self.serves(standing) || !self.closes() {
        if standing.is_at_rest() && !standing.seen.begun_again_for_eta.is_empty() {
        if stays { first } else { standing }
        if stopped.cases
        if turns.is_empty() {
        it.is_at_rest() && !it.is_idle() && (!self.closes() || it.seen.closed.is_some())
        it.seen.closed = Some(it.seen.closed.or_else(|| closed(tc))?);
        Lemma::Con(_) => false,
        Lemma::Def(_, d) => (tc.m.terms.def(tc.m.terms.head_of(h))).is_some_and(|it| it.0 == d),
        Lemma::Term(t) => Written::default().alike(tc, t, h),
        let (came, seen) = rules.rounds(tc, (tc.cx, from), plan)?;
        let (lists, listed) = (self.lists.clone(), self.listed.clone());
        let (marks, notes) = (tc.marks(), tc.notes.len());
        let (steps, whole) = (tc.room().saturating_sub(1), self.whole);
        let (stopped, steps) = (standing.seen.stopped, self.first_steps + A_LOOK);
        let (turns, left) = match &standing.came {
        let (whole, closes) = (self.whole, self.closes());
        let (whole, mut began, room) = (self.whole, tc.steps(), tc.room());
        let as_written = |tc: &mut Tc| {
        let before_the_parts = self.at_function_parts(tc, &mut standing);
        let brackets = |it: &Equation| !it.in_brackets.is_empty();
        let by_paths = read.equations.iter().any(|it| it.gives == Gives::Path);
        let closed = |tc: &mut Tc| tc.a_look(A_LOOK, |tc| tc.refl(tc.cx, left)).flatten();
        let cod = tc.m.pi_cod(ty, x);
        let computed = !passed_over.is_empty() || standing.rules.told.put_off;
        let cx = tc.cx;
        let dom = tc.m.pi_dom(ty);
        let due = !self.serves(standing) && tc.matcher.other_roads.wanted.get() && may(tc);
        let field = tc.m.eval_in(at, field);
        let items = Vec::from_iter(given.list.iter().flatten());
        let lacked = std::mem::take(&mut tc.matcher.lacked) > 0;
        let left = after.left().filter(|_| self.may_try_last(tc))?;
        let left = it.left().filter(|_| !it.is_idle())?;
        let level = match by_paths {
        let look = |tc: &mut Tc| antt_refiner::may_hold_data(tc.m, tc.cx, self.whole);
        let made = made.ok()?;
        let made = match (self.subject, self.rest) {
        let made = match plan.not_inside {
        let made = self.later(tc, self.first_steps + A_LOOK, &self.plan(), false);
        let made = tc.within(share, as_written).flatten();
        let marks = rules.marks();
        let may = |it: &&Equation| !matches!(it.heads.last, Last::Con(_) | Last::Lit);
        let may = |tc: &mut Tc| tc.may_try_again() && tc.may_answer_last(closes.then_some(whole));
        let mut equations = read.equations;
        let mut in_vain = 0;
        let mut made = match made {
        let mut plan = self.plan();
        let mut plan = self.plan();
        let mut rules = Rules::of(lists, self.opened.clone(), listed);
        let mut sides = self.lists.equations.iter().filter(may);
        let mut standing = first;
        let passed_over = &standing.rules.told.not_applied;
        let plan = Plan {
        let projects = |tc: &mut Tc, side| {
        let proof = |tc: &mut Tc| {
        let put_off = tc.puts_off_a_try() && !(standing.is_idle() && tc.refused_a_line);
        let read = tc.entries(&items, given.list_at, false, None)?;
        let read = tc.read_by_others() || tc.stands.unfoldable || tc.stands.in_a_type;
        let share = tc.allows_more(room / 100 * 2) / 2;
        let Some(made) = self.later(tc, 4 * self.first_steps + A_LOOK, &plan, false) else {
        let Some(mut first) = before_the_parts.filter(|_| self.closes() && !self.serves(&standing))
        let stays = !first.is_idle() || !standing.is_idle() && self.last_try(tc, &first).is_some();
        let subject = given.subjects.first().map(|it| tc.opened(it));
        let unserved =
        let wants = |it: &(usize, _)| matches!(it.1, Why::NotSupplied { .. });
        let whole = subject.as_ref().map_or(tc.goal, |it| it.ty);
        let whole = tc.determined(tc.cx, whole).map_err(|open| {
        let work = |tc: &mut Tc| self.attempt(tc, whole, plan, false);
        let written = |tc: &mut Tc, kept: &mut Kept| {
        let x = tc.m.variable(depth, dom).1;
        let x = tc.m.variable(depth, field).1;
        loop {
        made.filter(|it| self.serves(it))
        match tc.m.view(ty) {
        matches!(&self.came, Ok((turns, _)) if turns.is_empty())
        Ok(Attempt {
        Ok(Call {
        Ok(made)
        Plan {
        return can_be_written(tc, depth + 1, cod, seen);
        return false;
        return true;
        return true;
        rules.at_what_fired = Rc::new(HeldBack::new(fired));
        rules.kept = std::mem::take(&mut self.kept);
        rules.kept.forget_the_equations();
        self.by_other_roads(tc, &mut standing);
        self.came.as_ref().ok().map(|it| it.1)
        self.came.is_ok()
        self.closes()
        self.first_steps = in_vain + tc.steps() - began;
        self.kept = std::mem::take(&mut rules.kept);
        self.other_readings(tc, &mut first);
        self.other_readings(tc, &mut standing);
        self.subject.is_none() && self.rest.is_none()
        self.tells_of_the_rounds(tc, &standing);
        self.tells_what_is_shut(tc, &standing);
        self.tells_what_served(tc, &standing);
        Some(it)
        tc.a_later_step(A_LOOK, proof)?
        tc.a_later_step(steps, |tc| self.attempt(tc, self.whole, plan, fired))
        tc.a_look(A_LOOK, look).unwrap_or(true)
        tc.counts_anew();
        tc.matcher.other_roads.on = false;
        tc.matcher.other_roads.on = true;
        ty = tc.m.force(ty);
        up_to(tc, &|tc| tc, (steps, false), work)
        {
        {
        {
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
        })?;
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    (types.iter().zip(depth..)).all(|(&field, depth)| {
    /// `fired`: calls are also taken at what their clauses have computed to.
    /// `None`: the rounds have met the call's ceiling.
    /// After a refused line, rounds over the calls as they are written, on a hundredth of the call's `room` more.
    /// An attempt on steps of its own. `None`: it broke off.
    /// as they were when it ended
    /// At rest, with nothing rewritten.
    /// by which of the two rules of `walk::settled` the goal has been written out
    /// Gives the attempt that stood before, if this one takes its place.
    /// In the order of s4 §4.13, each only if what stands does not serve.
    /// It is a bare `simp L`.
    /// It takes the place of `standing` if it serves.
    /// Rounds that have left a place out stand only if what they leave, at rest or at the end of their share, is soon seen to be closed.
    /// Something is open in `h` or in the type of a given. An attempt that reads the goal more widely would then choose by what is not known yet.
    /// Something was rewritten, and a bare call is closed.
    /// The goal written out, an equation at one place alone, and the way past a stage that was stopped.
    /// The one element of what is left; if nothing was rewritten, first the constant path (`true`).
    /// the steps of the first rounds
    /// the term of `at h`
    /// Those of a bare call may at first leave out look-ups inside `⦃ ⦄`, and begin anew if that does not close the goal.
    /// what is rewritten, and its level if some equation is a path
    /// Whether a bare call may close by a last try.
    /// Whether the goal is to be written out, and by which rule of `walk::settled`.
    /// Whether what is rewritten may hold data; yes, if a look does not tell.
    call.answer(tc, standing)
    can_be_written(tc, tc.cx.depth, ty, &mut Set::default()).then_some(it)
    first_steps: u64,
    fn answer(&mut self, tc: &mut Tc, standing: Attempt) -> Res<Made> {
    fn at_function_parts(&mut self, tc: &mut Tc, standing: &mut Attempt) -> Option<Attempt> {
    fn below_the_ceiling(&mut self, tc: &mut Tc, plan: &Plan) -> Option<Res<Attempt>> {
    fn by_other_roads(&mut self, tc: &mut Tc, standing: &mut Attempt) {
    fn closed_soon(&self, tc: &mut Tc, mut it: Attempt) -> Option<Attempt> {
    fn closes(&self) -> bool {
    fn first_rounds(&mut self, tc: &mut Tc) -> Res<Attempt> {
    fn holds_data(&self, tc: &mut Tc) -> bool {
    fn instead(&self, standing: &mut Attempt, made: Option<Res<Attempt>>) {
    fn is_at_rest(&self) -> bool {
    fn is_idle(&self) -> bool {
    fn last_try(&self, tc: &mut Tc, after: &Attempt) -> Option<(Tm, bool)> {
    fn later(&mut self, tc: &mut Tc, steps: u64, plan: &Plan, fired: bool) -> Option<Res<Attempt>> {
    fn later_attempts(&mut self, tc: &mut Tc, first: Attempt) -> Attempt {
    fn left(&self) -> Option<Val> {
    fn other_readings(&mut self, tc: &mut Tc, standing: &mut Attempt) {
    fn past_the_ceiling(&mut self, tc: &mut Tc, mut plan: Plan, room: u64) -> Option<Attempt> {
    fn read(tc: &mut Tc, given: &Given) -> Res<Call> {
    fn serves(&self, it: &Attempt) -> bool {
    fn was_handed_what_is_open(&self, tc: &mut Tc) -> bool {
    fn writes_out(&mut self, tc: &mut Tc, standing: &Attempt) -> Option<bool> {
    if !seen.insert(ty) {
    if declared.is_some_and(|r| fields::private_field(tc, r).is_some()) {
    if let View::Pi(..) = tc.m.view(ty) {
    kept: Kept,
    let (mut cx, mut ty) = (tc.cx, goal);
    let declared = fields::declared_record(tc.m, ty);
    let first = call.first_rounds(tc)?;
    let it = tc.m.only_element(tc.cx.depth, ty)?;
    let may = loop {
    let mut call = Call::read(tc, &given)?;
    let Some((mut at, types, _)) = tc.m.record_fields(ty) else {
    let standing = call.later_attempts(tc, first);
    let ty = tc.m.force(ty);
    level: Option<Level>,
    match fact.of.lemma {
    may && !tc.is_a_statement(tc.cx, goal)
    opened: Rc<[DefId]>,
    pub came: Came,
    pub fn attempt(&mut self, tc: &mut Tc, from: Val, plan: &Plan, fired: bool) -> Res<Attempt> {
    pub fn may_try_last(&self, tc: &mut Tc) -> bool {
    pub fn plan(&self) -> Plan {
    pub listed: Rc<[Listed]>,
    pub lists: Lists,
    pub marks: Marks,
    pub roles: Vec<Role>,
    pub rules: Rules,
    pub seen: Seen,
    pub subject: Option<Tm>,
    pub whole: Val,
    rest: Option<TmId>,
    settled: [bool; 2],
    tc.m.deeper();
    tc.m.open_blanks() == [0; 2]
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
    })
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The call: its first rounds, the later attempts in their order, and the last tries.
/// a data type with path constructors, none of which has a recursive field. There the constant path is one choice among others.
/// Rounds from the start, with what they leave to be told.
/// The element of a type that has just one by η, if all its fields can be written here.
/// The steps of a short look, and of an attempt at another reading of the goal.
/// Whether the fact is the term `h` as it is written, or the name that `h` applies.
/// Whether the goal is no statement at sight and, under its binders and paths, lies in a universe, in a type of squares or cubes, or in
const ANOTHER_READING: u64 = 1_000_000;
fn can_be_written(tc: &mut Tc, depth: u32, ty: Val, seen: &mut Set<Val>) -> bool {
fn is_itself(tc: &mut Tc, fact: &Equation, h: Tm) -> bool {
fn nothing_is_open(tc: &Tc) -> bool {
fn only_element(tc: &mut Tc, ty: Val) -> Option<Tm> {
impl Attempt {
impl Call {
pub fn simp(tc: &mut Tc, given: Given) -> Res<Made> {
pub(super) const A_LOOK: u64 = 100_000;
pub(super) fn may_be_a_loop(tc: &mut Tc, goal: Val) -> bool {
pub(super) struct Attempt {
pub(super) struct Call {
use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_values::globals::Field;
use antt_values::limit::limit;
use antt_values::{DefId, Level, Limit, Set, Tm, Val, View};
use crate::added::*;
use crate::fields;
use crate::lemma::Lemma;
use crate::matcher::{HeldBack, Last};
use crate::no::{Class, Part};
use crate::rules::{Equation, Equations, Gives, Listed, Lists, Marks, Role, Rules};
use crate::rw::kan_goal;
use crate::tc::{not_too_deep, up_to};
use crate::written::{How, Written};
use crate::{Given, Made, No, Res, Tc, walk};
use std::rc::Rc;
use super::apply::Why;
use super::Kept;
use super::rounds::{Came, Plan, Seen, Short};
use super::told::names_of;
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
