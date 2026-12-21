// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The end of a text, and work that is kept or dropped whole.

use super::*;
use crate::unify::Guess;
use antt_tree::syntax::DeclKind;
use antt_tree::syntax::Tm as Text;
use antt_values::conv;
use antt_values::{Set, View};

/// How much had been made at some point.
#[derive(Clone, Copy, Default, PartialEq)]
pub struct Mark {
    pub(super) jobs: u32,
    /// jobs that were posted since, and do not count
    but: (u32, u32),
    /// how many terms had been taken up
    pub(super) resumed: u32,
    pub blanks: u32,
    pub levels: u32,
}

/// What a horizon does with terms that still wait.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Ends {
    /// nothing later can decide them
    TheText,
    /// the same at the end of a signature, a body or a clause, from which no term goes on
    TheWhole,
    /// nothing later can decide those of an entry of a tactic's list, though the text around it goes on
    AnEntry(Ending),
    /// later text may, but what is asked here cannot wait
    ForNow,
    /// what is asked here can wait: only what the text itself has posted is given more means
    ItsOwn,
    /// later text may, and nothing is asked here: a signature that another follows
    ForLater,
    /// nothing later can decide them, and nothing is tried past the one element of a type: the signature of a `where` function
    ALocalSignature,
    /// a look-up's try, in which comparisons alone solve, and invert no eliminator
    ATry,
}

/// Why a term has its last word.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub enum Ending {
    /// its text has ended
    #[default]
    Text,
    /// its entry is to be bound over its blanks
    Bound,
    /// a term that has another in reserve has been read: what could only refuse waits on
    Tried,
    /// the entry's tactic is about to match it: what could only refuse waits for that
    Matching,
    /// as `Matching`, but only look-ups and forms wait, and no check
    Joining,
    /// the entry's tactic has found all that it will
    Matched,
    /// the entry's call is not made, or has given no term
    Dropped,
    /// another word, which cannot come first, may tell what it goes by
    TooSoon,
}

pub struct Trial {
    mark: Mark,
    frozen: Frozen,
    tried: [u32; 2],
    tries: u32,
    floor: u32,
    units: u32,
    failed: usize,
    run: Run,
    woken: [VecDeque<u32>; 2],
    told: crate::told::Mark,
    lifts: crate::lift::Mark,
    levels: [usize; 4],
    matches: [usize; 7],
    faces: usize,
    tasks: [usize; 5],
    read: [usize; 2],
    left: [usize; 2],
}

/// Whether a comparison or a term still waited in a trial when it was dropped. Then the trial's yes is no yes.
#[must_use]
pub struct Left(bool);

/// Why it does not count what a trial has left.
pub enum Because {
    /// nothing is taken from the trial but a refusal
    ItsNoAlone,
    /// the same text is read, or the same pair is compared, outside the trial
    AskedAgain,
    /// what is taken from it goes to the kernel
    TheKernelIsAsked,
}

impl Left {
    pub fn is_nothing(&self) -> bool {
        !self.0
    }

    pub fn does_not_count(self, _: Because) {}
}

impl El<'_, '_> {
    /// Whether the blank or level was made before the mark, or one that was has come to name it.
    pub fn is_older(&self, mark: Mark, on: On) -> bool {
        self.m.age(on.opening()) < mark.blanks + mark.levels
    }

    /// Whether it was made before the mark, or for a part of one that was: the text since the mark has not left it open.
    pub fn born_before(&self, mark: Mark, on: On) -> bool {
        match self.w.part_of.get(&on).copied().unwrap_or(on) {
            On::Blank(b) => b.0 < mark.blanks,
            On::Level(p) => p - FIRST_BLANK < mark.levels,
        }
    }

    /// `new` was made for a part of `old`.
    pub fn inherit_age(&mut self, new: On, old: On) {
        let first = self.w.part_of.get(&old).copied().unwrap_or(old);
        self.w.part_of.insert(new, first);
        let age = self.m.age(old.opening());
        self.m.is_as_old_as(new.opening(), age);
    }

    pub fn mark(&self) -> Mark {
        Mark {
            jobs: self.w.jobs.len() as u32,
            but: (0, 0),
            resumed: self.w.resumed.len() as u32,
            blanks: self.m.blanks_made()[0],
            levels: self.w.level_origins.len() as u32,
        }
    }

    /// The job was posted by text that has been read since the mark, and was not waiting then.
    fn covers(&self, mark: Mark, job: &Job) -> bool {
        let at = |k: u32| Some((k, self.w.resumed.get(k as usize)?));
        let mut resumed = std::iter::successors(at(job.resumed), |it| at(it.1.1));
        let since = resumed
            .clone()
            .map(|it| it.1.0)
            .filter(|&it| it >= mark.jobs);
        job.posted >= mark.jobs.max(self.w.floor)
            && !(mark.but.0..mark.but.1).contains(&since.min().unwrap_or(job.posted))
            && !resumed.any(|(k, it)| it.0 < mark.jobs && mark.resumed <= k)
    }

    /// The jobs among `all` that wait and that the mark covers, in the order of posting.
    fn jobs_under(&self, mark: Mark, all: impl Iterator<Item = u32>) -> Vec<u32> {
        let job = |k: u32| &self.w.jobs[k as usize];
        let waits = |&k: &u32| !matches!(job(k).work, Work::Done) && self.covers(mark, job(k));
        let mut found = Vec::from_iter(all.filter(waits));
        found.sort_unstable_by_key(|&k| (job(k).posted, k));
        found
    }

    fn waiting_since(&self, mark: Mark) -> Vec<u32> {
        self.jobs_under(mark, mark.jobs..self.w.jobs.len() as u32)
    }

    /// What waits is given the means of this stage. `true`: something was solved.
    fn offer(&mut self, stage: Stage, mark: Mark) -> Res<bool> {
        let before = self.progress();
        self.w.stage = stage;
        if stage == Stage::One {
            let new = replace(&mut self.w.units, self.m.blanks_made()[0])..self.w.units;
            let all = take(&mut self.w.frozen_units)
                .into_iter()
                .chain(new.map(BlankId));
            all.for_each(|b| self.its_one_element(b));
        }
        let mut all = take(&mut self.w.due[stage as usize]);
        let now = |k: &mut u32| self.covers(mark, &self.w.jobs[*k as usize]);
        let now = Vec::from_iter(all.extract_if(.., now));
        self.w.due[stage as usize] = all;
        for job in self.jobs_under(mark, now.into_iter()) {
            self.take_up(job, stage, When::Ready)?;
            self.settle()?;
        }
        self.settle()?;
        Ok(self.progress() != before)
    }

    /// For the words of a refusal: the comparisons that wait since the mark are given the first means of a horizon. No text is read.
    pub(crate) fn settle_for_words(&mut self, mark: Mark) {
        let outer = (
            take(&mut self.w.walks),
            replace(&mut self.w.stage, Stage::Horizon),
        );
        self.unless_it_stops(|el| {
            _ = el.run_woken();
            for job in el.waiting_since(mark) {
                if let Work::Unify(_) = el.w.jobs[job as usize].work {
                    _ = (el.take_up(job, Stage::Horizon, When::Ready))
                        .and_then(|()| el.run_woken());
                }
            }
        });
        (self.w.walks, self.w.stage) = outer;
    }

    /// A blank at a type with one element is solved; one whose type is open is asked again when that moves.
    pub(crate) fn its_one_element(&mut self, b: BlankId) {
        self.m.meter.walk(1);
        if self.is_open(b) && self.role(b) == Role::Frozen {
            self.w.frozen_units.push(b);
        }
        if self.is_open(b) && matches!(self.role(b), Role::Free | Role::Instance) {
            if let Some(on) = self.shows_a_level(b) {
                self.post(Work::Unit(b), NO_RUN, &[on], Blocked::TypeNotKnown);
                return;
            }
            let began = self.m.meter.steps();
            self.unwatched(|el| unify::give_unit(el, b));
            self.did(antt_tree::made::Doing::OneElement, Some(b), began, None);
            let (depth, ty) = (self.m.row(b).cx.depth, self.m.row(b).ty);
            if self.is_open(b)
                && ty.meta()
                // (η gives no element where an empty type stands)
                && self.m.by_spelling(|m| m.is_read(depth, ty)) != conv::Reads::Yes
                && let Some(on) = self.first_open(ty)
            {
                self.post(Work::Unit(b), NO_RUN, &[on], Blocked::TypeNotKnown);
            }
        }
    }

    /// All that is forced is solved. At the end of a text the terms that it has posted since the mark have their last words.
    pub fn horizon(&mut self, mark: Mark, ends: Ends) -> Res {
        let outer = (take(&mut self.w.walks), self.w.stage);
        let done = self.horizon_of(mark, ends);
        (self.w.walks, self.w.stage) = outer;
        done
    }

    /// Whether the comparisons since the mark hold with the means of a text that goes on. No blank is given its one element.
    pub fn hold_with_all_means(&mut self, mark: Mark) -> Res<bool> {
        let all = self.m.blanks_made()[0];
        let outer = (self.w.stage, replace(&mut self.w.units, all));
        let mut more: Res<bool> = Ok(true);
        while let Ok(true) = more {
            let mut stages = STAGES.into_iter().filter(|&s| s <= Stage::Invert);
            more = stages.try_fold(false, |more, stage| Ok(self.offer(stage, mark)? | more));
        }
        (self.w.stage, self.w.units) = outer;
        more?;
        self.take_failures()?;
        Ok(self.still_waiting(mark).is_empty())
    }

    /// In the run that finds what would fit the blanks that are left open: one guess. `true`: it has solved something.
    pub fn guess(&mut self) -> Res<bool> {
        let open = |b: &BlankId| self.guessing && self.is_open(*b);
        let open = Vec::from_iter((0..self.m.blanks_made()[0]).map(BlankId).filter(open));
        // (the arguments of two calls may be calls that wait in their turn)
        let (mut asked, deeper, mut wholes) = (0, [Guess::Calls; 8], Set::default());
        // (blanks that a rule has made and given up again are no progress)
        let progress = |el: &mut Self| {
            el.wake_solved();
            el.w.moved.len()
        };
        for how in deeper.into_iter().chain([Guess::Cases, Guess::Places]) {
            let (before, mut all) = (progress(self), self.waiting_since(Mark::default()));
            if let Guess::Calls = how {
                let from = replace(&mut asked, self.w.jobs.len() as u32);
                all.retain(|&job| job >= from);
            }
            for job in all {
                let Job {
                    work: Work::Unify(Problem::Pair(part)),
                    site,
                    ..
                } = self.w.jobs[job as usize]
                else {
                    continue;
                };
                // (the parts of one comparison ask for its calls once)
                let whole = unify::as_it_was_asked(self, part);
                if matches!(how, Guess::Calls) && !wholes.insert((whole.depth, whole.a, whole.b)) {
                    continue;
                }
                for pair in unify::guessed(self, part, how) {
                    let site = self.w.sites[site as usize].clone();
                    if !matches!(self.compare_pair(pair, site, false)?, Compared::Held) {
                        break;
                    }
                }
            }
            if progress(self) != before {
                self.told.guessed.extend(open);
                return Ok(true);
            }
        }
        // (no comparison waits for an argument that is not read)
        let before = progress(self);
        for (whole, site) in take(&mut self.told.compared) {
            for pair in unify::arguments_of_calls(self, whole) {
                if !matches!(
                    self.compare_pair(pair, site.clone(), false)?,
                    Compared::Held
                ) {
                    break;
                }
            }
        }
        let moved = progress(self) != before;
        self.told.guessed.extend(open.into_iter().filter(|_| moved));
        Ok(moved)
    }

    /// Takes the comparisons that have failed, as one refusal in the order of the text.
    pub(crate) fn take_failures(&mut self) -> Res {
        match self.w.failed.len() == self.w.failed_before {
            true => Ok(()),
            false => Err(self.in_their_places(Vec::new())),
        }
    }

    /// In the run for words comparisons that have failed in a body that nothing reads wait for those of the other bodies. So does, in any
    /// run, the first call that is refused `for_a_hole` in a case: the later cases' holes are met.
    pub(crate) fn reads_on_past(&mut self, no: Finding, unread: bool, for_a_hole: bool) -> Res {
        let late = no.is_late() && no.also.iter().all(Finding::is_late);
        if !((late && self.wording || for_a_hole) && unread && self.w.tries == 0) {
            return Err(no);
        }
        let before = &self.w.failed[self.w.failed_before..];
        if late || before.iter().all(Finding::is_late) {
            self.w.failed.push(no);
        }
        Ok(())
    }

    /// For words: it is told beside the refusal that is under way.
    pub(crate) fn fails_too(&mut self, no: Option<Finding>) {
        (self.w.failed).extend(no.filter(crate::drive::blames_the_text));
    }

    /// The refusal that ends the run, among the comparisons that have failed, or that fail if they are taken up now.
    pub(crate) fn with_what_failed(&mut self, no: Finding) -> Res {
        if self.wording && crate::drive::blames_the_text(&no) && !self.m.has_forgotten() {
            self.settle_for_words(Mark::default());
        }
        Err(self.in_their_places(no.each_alone()))
    }

    /// Merges the failures since `failed_before` into `all` in the order of the text, one for a place. A comparison that failed late is
    /// left out where its place overlaps a refusal's.
    fn in_their_places(&mut self, mut all: Vec<Finding>) -> Finding {
        let failed = self.w.failed.split_off(self.w.failed_before).into_iter();
        let mut failed = Vec::from_iter(failed.flat_map(Finding::each_alone));
        let refused = all.iter().chain(&failed).filter(|it| !it.is_late());
        let refused = Vec::from_iter(refused.map(|it| it.at));
        let apart = |a: Place, b: Place| a.end <= b.start || b.end <= a.start;
        failed.retain(|it| !it.is_late() || refused.iter().all(|&no| apart(it.at, no)));
        failed.sort_by_key(|it| it.at);
        for it in failed {
            let before = |no: &Finding| no.at.end <= it.at.start || no.at <= it.at;
            if !all.iter().any(|no| no.at == it.at) {
                all.insert(all.iter().rposition(before).map_or(0, |k| k + 1), it);
            }
        }
        let first = all.remove(0);
        first.and_also(all)
    }

    fn horizon_of(&mut self, mark: Mark, ends: Ends) -> Res {
        self.settle()?;
        let last = match ends {
            Ends::TheText | Ends::TheWhole | Ends::ALocalSignature => Some(Ending::Text),
            Ends::AnEntry(why) => Some(why),
            _ => None,
        };
        let whose = match ends {
            Ends::ItsOwn | Ends::AnEntry(_) => mark,
            _ => Mark::default(),
        };
        'again: loop {
            self.take_failures()?;
            if self.w.live == 0 && self.nothing_open() {
                unify::contract(self);
                return Ok(());
            }
            let stages = STAGES.into_iter();
            let upto = match ends {
                Ends::ATry => Stage::Horizon,
                Ends::ALocalSignature => Stage::One,
                Ends::ForLater | Ends::ItsOwn => Stage::Invert,
                _ => Stage::Last,
            };
            for stage in stages.filter(|&s| s <= upto) {
                if self.offer(stage, whose)? {
                    continue 'again;
                }
            }
            self.w.stage = Stage::Walk;
            self.take_failures()?;
            let laws = ends == Ends::TheWhole && self.unifier.spoke <= mark.jobs;
            if !last.map_or(Ok(false), |why| self.a_last_word(mark, why, laws))? {
                return Ok(());
            }
        }
    }

    /// A type in a `data` or `record` declaration or a block's parameters has been read: a term that waits in it has its last word, but in a call, a check, a
    /// `let` or a form, which go on.
    pub fn type_ends(&mut self, cx: Cx, mark: Mark) -> Res {
        let function = matches!(
            self.tree[self.has_the_levels(cx)].kind,
            DeclKind::Function { .. } | DeclKind::Open { .. }
        );
        let (here, goes_on) = (
            self.ambient(cx),
            self.now.around > 0 || self.now.began.is_some(),
        );
        if goes_on || (function || here.in_a_form) && here.header == 0 {
            return Ok(());
        }
        self.settle()?;
        if here.header != 0 && self.w.live > 0 {
            self.horizon(mark, Ends::ForNow)?;
        }
        while self.w.live > 0 && self.a_last_word(mark, Ending::Text, false)? {}
        self.take_failures()
    }

    pub fn what_stands_around(&self) -> Around {
        let now = self.now;
        (now.around, self.w.checks.len(), now.began.is_some())
    }

    /// A part of a type under a face that splits has been read: nothing later tells a term that waits its type, since each branch could
    /// tell another. `now`: it refuses at once.
    pub fn part_ends(&mut self, mark: Mark, now: bool) -> Res {
        let here = self.what_stands_around();
        let Some((at, before, _)) = self.now.branch.filter(|it| it.2 == here) else {
            return Ok(());
        };
        self.settle()?;
        while self.w.live > 0 {
            let all = self.jobs_under(mark, self.w.due[Stage::Walk as usize].iter().copied());
            let waits = |k: u32| {
                let job = &self.w.jobs[k as usize];
                let (Work::Term(it), on) = (&job.work, self.w.ons[job.on.0 as usize]) else {
                    return None;
                };
                let own = matches!(self.cause_of(on), On::Blank(b) if b.0 >= before);
                let speaks = if it.mute { Speaks::Refuses } else { it.speaks };
                let stands = self.role(it.stand_in) == Role::StandIn && it.overdue.is_none();
                (own && stands && !self.hangs_on_a_hole(on)).then_some((speaks, k))
            };
            match all.into_iter().filter_map(waits).min() {
                Some((Speaks::Refuses, k)) if !now => {
                    if let Work::Term(it) = &mut self.w.jobs[k as usize].work {
                        it.overdue = Some(at);
                    }
                }
                Some((speaks, _)) if speaks <= Speaks::Refuses => {
                    if !self.a_last_word(mark, Ending::Text, false)? {
                        break;
                    }
                }
                _ => break,
            }
        }
        self.take_failures()
    }

    /// Something older than the mark for which a form since then waits.
    pub fn a_form_waits_for(&self, mark: Mark) -> Option<On> {
        let all = self.jobs_under(mark, self.w.due[Stage::Walk as usize].iter().copied());
        all.into_iter()
            .find_map(|k| match &self.w.jobs[k as usize] {
                Job {
                    work: Work::Term(it),
                    on,
                    ..
                } if (self.lifts.forms_that_wait.iter()).any(|form| form.0 == it.stand_in) => {
                    Some(self.cause_of(self.w.ons[on.0 as usize]))
                        .filter(|&on| self.born_before(mark, on))
                }
                _ => None,
            })
    }

    /// The horizon of what was posted between the first two marks, or since the third.
    pub fn horizon_between(&mut self, [from, to, since]: [Mark; 3], ends: Ends) -> Res {
        let but = (to.jobs, since.jobs);
        self.horizon(Mark { but, ..from }, ends)
    }

    /// The first term that waits, of those posted since the mark, has its last word. `false`: there is none.
    /// `laws`: if there is none, or it is a look-up that still waits, which can only refuse, split blanks take their laws first.
    pub fn a_last_word(&mut self, mark: Mark, why: Ending, laws: bool) -> Res<bool> {
        let (jobs, terms) = (&self.w.jobs, &mut self.w.due[Stage::Walk as usize]);
        let from = terms.partition_point(|&k| k < mark.jobs);
        let done = |k: &mut u32| matches!(jobs[*k as usize].work, Work::Done);
        terms.extract_if(from.., done).for_each(drop);
        let frozen = |job: &Job| match self.w.ons[job.on.0 as usize] {
            On::Blank(b) => self.m.is_frozen(b),
            On::Level(p) => self.m.level_is_frozen(p),
        };
        // (what waits for what a trial has frozen waits until the trial is kept)
        let silent = |job: &Job, it: &Later| {
            let text = self.w.texts.get(job.site as usize).copied().flatten();
            let cx = self.w.sites[job.site as usize].cx;
            let older = |on| self.is_older(mark, self.cause_of(on));
            it.speaks == Speaks::Never
                || why == Ending::Matched
                    && it.speaks >= Speaks::Refuses
                    && older(self.w.ons[job.on.0 as usize])
                || why != Ending::Tried && frozen(job)
                || it.speaks != Speaks::AsThingsStand
                    && self.waits_in_vain(self.w.ons[job.on.0 as usize], text, Some(cx))
        };
        let each = |&k: &u32| match &jobs[k as usize] {
            job @ Job {
                work: Work::Term(it),
                ..
            } if !silent(job, it) && self.covers(mark, job) => {
                let at = self.w.sites[job.site as usize].at;
                let speaks = if it.mute { Speaks::Refuses } else { it.speaks };
                Some((speaks, at.start, job.posted, k))
            }
