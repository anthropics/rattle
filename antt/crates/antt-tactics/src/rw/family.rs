



















                    all.body = more.body;
                    all.out.count = all.out.count.saturating_add(more.out.count);
                    all.out.in_a_whole_record = record.or(more.out.in_a_whole_record);
                    all.out.occurrences.extend(more.out.occurrences);
                    all.skipped.extend(more.skipped);
                    all.untyped += more.untyped;
                    let (all, more) = (&mut one.found, two.found);
                    let record = all.out.in_a_whole_record.take();
                    one.level = two.level;
                    return Ok(one);
                    return Ok(one);
                if two.found.body.is_none() {
                if two.level.is_some() {
                let mut look = self.with(|it| it.only = Some(Turn::Second));
                let two = look.once(tc)?;
                let x = tc.m.value_at(self.start, tc.cx.depth);
                look.goal = tc.left(body, x);
                return Ok(one);
                }
                }
            && let level @ Some(_) = self.look.level(tc, body)
            && let Ok(mut one) = self.with(|it| it.only = Some(Turn::First)).once(tc)
            && let Some((body, left)) = self.look.search(tc).each_by_itself(tc, n as u32, priced)
            && let Some(body) = one.found.body
            (first, false)
            (self.found.body, self.level, self.left) = (Some(body), level, left);
            _ => None,
            found,
            further(tc, &look, first)
            goal,
            goal: self.goal,
            if !one.found.by_arguments {
            if one.level.is_some() {
            it.leaves_the_tied(tc, true);
            left: 0,
            level,
            look: self,
            Ok(Sort::Kan(l)) if tc.m.terms.level_constant(l) <= MAX_WRITTEN => Some(l),
            opened: &self.opened,
            opened: opened.to_vec(),
            pattern: None,
            return Some(it);
            root: tc.cx,
            searched,
            start: self.start,
            start: tc.m.assume(tc.cx, ty).0,
            target: self.target,
            target: sought(a, ty),
            }
            }
        (it, tc.steps() - searched)
        (n <= A_TRY).then_some(())?;
        .flatten()
        .or_else(|| in_a_record.then(|| tried(tc, A_TRY, |tc| whole.once(tc)))?)
        .or_else(|| tried(tc, IN_THE_CASES, |tc| held(false).once(tc)))
        .or_else(|| tried(tc, IN_THE_CASES, |tc| held(true).once(tc)));
        a,
        change(&mut it.target);
        gave_up
        held: false,
        if head.stuck()
        if it.level.is_none() {
        if it.level.is_some() {
        if n >= 2
        it
        it
        it.opened.extend(more);
        late: true,
        let done = tc.within(A_TRY, |tc| self.leaves_the_tied(tc, priced));
        let found = self.search(tc).run(tc)?;
        let gave_up = done.flatten().is_none();
        let head = tc.m.force(self.target.a);
        let ill_typed = first.found.body.is_some() && first.level.is_none();
        let it = if ill_typed {
        let level = found.body.and_then(|body| self.level(tc, body));
        let mut it = look.clone().once(tc).ok()?;
        let mut it = self.clone();
        let mut it = self.clone();
        let n = self.found.out.count;
        let searched = first.searched;
        let searched = tc.steps();
        level,
        line,
        look = look.opening(&new);
        Look {
        match tc.sort(self.start, body) {
        new = it.found.out.kept_around_a_record;
        new.retain(|d| !look.opened.contains(d));
        Ok(Family {
        only: None,
        plain: false,
        return (first, false);
        return (it, false);
        return (it, false);
        return Err(call.ill_typed(tc, (look.start, body), &family.found, gave_up));
        return Err(call.no_occurrence(tc, k, path, &look, &family.found));
        right: path.right,
        Search {
        self.once(tc)
        self.once(tc).is_ok_and(|it| it.level.is_some())
        Some(())
        tc.matcher.cut_short.update(|was| was || gave_up);
        ty,
        {
        {
        }
        }
        }
        }
        }
        }
        }
        } else {
        })
        };
    (first, gave_up)
    /// (`None`) on more occurrences than a try has steps.
    /// A stuck term is sought among the arguments of calls that have computed, and then in what these compute to; if that gives no
    /// family, and for any other term, the goal is read in the ordinary way.
    /// For `a : ty` in `goal`.
    /// how many occurrences the body leaves
    /// if it has a body that is well typed
    /// Leaves the occurrences that typing ties to the term, if that gives a well-typed family. It has no bound of its own, but gives up
    /// the call's context with the family's variable
    /// the count of steps at which the search ended
    /// The level of the family, if it is one of Kan types that a term can name.
    /// The same as a try of its own. Whether it gave up.
    /// Whether the ordinary reading gives a family that is well typed.
    call.may_be_open = tc.m.first_open(path.to).is_some();
    call.tells_of(tc, k, path, (&family, body), steps);
    call.whole = tc.left(body, path.to);
    fn first(self, tc: &mut Tc) -> Res<Family> {
    fn leaves_the_tied(&mut self, tc: &mut Tc, priced: bool) -> Option<()> {
    fn level(&self, tc: &mut Tc, body: Tm) -> Option<Level> {
    fn once(self, tc: &mut Tc) -> Res<Family> {
    fn tries_the_tied(&mut self, tc: &mut Tc, priced: bool) -> bool {
    fn with(&self, change: impl FnOnce(&mut Target)) -> Look {
    if first.level.is_some() {
    if let Some(it) = found {
    if let Some(it) = tried(tc, A_TRY, |tc| look.with(|it| it.plain = true).first(tc)) {
    it.level.is_some().then_some(it)
    let ((family, gave_up), steps) = found?;
    let (e, under) = (tc.mk(Node::ExtApp(e, &[i])), tc.m.shifted(body, 1, 1));
    let (mut look, mut new) = (plainly.clone(), first.to_vec());
    let (x, i) = (tc.m.name("x"), tc.m.out().var(0));
    let [at, e] = [at, path.term].map(|t| tc.m.shift(t, 1));
    let around = &first.found.out.kept_around_a_record;
    let at = tc.m.quote(tc.cx, path.at);
    let before = std::mem::replace(&mut tc.doing, call.doing(k));
    let found = (tc.within(A_TRY, |tc| around_records(tc, look, around)))
    let found = look.clone().first(tc).map(|first| {
    let gave_up = first.tries_the_tied(tc, true);
    let gave_up = gave_up && first.tries_the_tied(tc, false);
    let held = |plain| look.with(|it| (it.held, it.plain) = (true, plain));
    let in_a_record = first.found.out.in_a_whole_record.is_some();
    let it = tc.within(steps, read)?.ok()?;
    let line = tc.m.out().let_in(x, at, e, under);
    let look = Look::new(tc, call.whole, (path.from, path.at), &call.list.opened);
    let Some(body) = family.found.body else {
    let Some(level) = family.level else {
    let whole = look.opening(around).with(|it| it.only = Some(Turn::Whole));
    level: Option<Level>,
    None
    Ok(Step {
    pub fn new(tc: &mut Tc, goal: Val, (a, ty): (Val, Val), opened: &[DefId]) -> Look {
    pub fn opening(&self, more: &[DefId]) -> Look {
    pub fn search(&self, tc: &Tc) -> Search<'_> {
    pub fn serves(self, tc: &mut Tc) -> bool {
    pub found: Found,
    pub goal: Val,
    pub left: u64,
    pub look: Look,
    pub opened: Vec<DefId>,
    pub start: Cx,
    pub target: Target,
    searched: u64,
    Target {
    tc.doing = before;
    tc.reads_texts = call.list.is_the_last(k);
    tc.reads_texts = false;
    while !new.is_empty() {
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
    });
    };
    };
#[derive(Clone)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The family of types along which an equation carries what is rewritten, and the further tries if the first one is ill typed.
/// A search for the term, which can be varied.
/// occurrences from being found.
/// One more search, kept only if it gives a well-typed family within `steps`.
/// Rewrites `call.whole` by equation `k`.
/// The calls that take a record whole are opened, as long as that shows more of them.
/// The ordinary search for `a : ty`.
/// The steps of one further try.
/// The tries after an ill-typed family, the cheap ones first. If none serves: the first family as it was, and whether a bound kept tied
/// What a search has found.
const A_TRY: u64 = 1_000_000;
fn around_records(tc: &mut Tc, plainly: &Look, first: &[DefId]) -> Option<Family> {
fn further(tc: &mut Tc, look: &Look, mut first: Family) -> (Family, bool) {
fn tried(tc: &mut Tc, steps: u64, read: impl FnOnce(&mut Tc) -> Res<Family>) -> Option<Family> {
impl Family {
impl Look {
pub fn sought(a: Val, ty: Val) -> Target {
pub fn step(tc: &mut Tc, call: &mut Call, k: usize, path: &Path) -> Res<Step> {
pub struct Family {
pub struct Look {
use antt_values::level::MAX_WRITTEN;
use antt_values::{Cx, DefId, Level, Node, Sort, Tm, Val};
use crate::motive::{Found, Search, Target, Turn};
use crate::walk::IN_THE_CASES;
use crate::{Res, Tc};
use super::path::Path;
use super::{Call, Step};
}
}
}
}
}
}
}
}
}
