



































































































































                        0 => part,
                        _ => unify::as_it_was_asked(self, part),
                    "a hole was solved"
                    (self.told.comparing).get_or_insert((cx, at, types, [p.a, p.b]));
                    ..later
                    // (the choice of a call inside holds more)
                    _ => None,
                    _ => w.jobs[k].chosen = chosen,
                    _ => {}
                    Compared::Differs(why) => Some(self.failed_late(problem, why)),
                    el.w.watched[k].2 |= el.has_moved_before(el.w.watched[k].0);
                    let p = match part.more {
                    let types = p.ty.is_none() && p.depth == cx.depth();
                    mute: false,
                    On::Blank(b) if !all.contains(&b) => all.push(b),
                    self.origin(b).what != BlankOrigin::Hole,
                    self.told.solved_at.entry(b.0).or_insert(at);
                    Some(inside) if inside.0.jobs > call.jobs => inside.1 = true,
                    };
                !matches!(w.jobs[job as usize].work, Work::Done) && add(&w.jobs[job as usize])
                && (on.iter()).all(|&it| matches!(it, On::Level(_)) && it != new)
                && matches!(it.work, Work::Levels(..) | Work::Unify(_))
                (on.iter_mut()).for_each(|it| *it = if *it == old { new } else { *it });
                (self.told.again, self.told.comparing) = (again, comparing);
                );
                ..
                ..
                0
                _ => None,
                _ => w.woken.push_back(job),
                _ => {}
                all.push((cx, at, whole.ty.is_none(), both));
                assert!(
                at(self.w.runs[run.0 as usize].jobs),
                BlankOrigin::StandIn,
                Compared::Differs(_) => Some(self.levels_failed_late(a, b)),
                Cx::EMPTY,
                done
                el.wake_solved();
                failed
                for k in calls {
                found.push((it.posted, job));
                if let News::Solved(b) = it {
                if let Problem::Pair(part) = problem {
                Later {
                let (&Site { cx, at, .. }, comparing) = (self.site(), self.told.comparing);
                let again = self.told.again.replace((cx, at));
                let began = self.m.meter.steps();
                let done = el.run_job(job, stage, when);
                let failed = found.map(|found| match found {
                let found = self.walking(|el| unify::resume(el, problem));
                let its = &mut w.level_origins[(p - FIRST_BLANK) as usize].2;
                let v = self.m.former(*v);
                match *on {
                match w.choices.get_mut(w.jobs[k].chosen as usize) {
                move |job| at(job.next),
                News::Level(p) => &mut self.w.level_origins[(p - FIRST_BLANK) as usize].2,
                News::Level(p) => Err(p),
                News::Solved(b) | News::Pruned(b) => &mut self.m.row_mut(b).waiting,
                News::Solved(b) | News::Pruned(b) => Ok(b),
                Ok(Compared::Differs(_)) => self.audit_comparison((cx, face), pair, false),
                Ok(Compared::Held) => self.audit_comparison((cx, face), pair, true),
                Ok(None)
                on,
                On::Blank(b) => &mut self.m.row_mut(b).waiting,
                On::Level(p) => &mut self.w.level_origins[(p - FIRST_BLANK) as usize].2,
                open: crate::told::meta(On::Blank(later.stand_in)),
                Place::default(),
                return Ok(());
                return Ok(());
                Role::Unknown,
                run,
                self.audit_what_is_left(site.cx.depth(), [ty.unwrap_or(Val::NONE), a, b]);
                self.did(Doing::Retrying, None, began, None);
                self.its_one_element(b);
                self.m.blocker(v).map(On::Blank)
                self.w.runs[run.0 as usize].stood.map(|it| it.0),
                self.wake(list, it);
                Some(*problem),
                through: None,
                times.saturating_add(1)
                w.links[link as usize].1 = replace(its, link);
                what: ForTheKernel::TypeInABranch,
                work: Work::Term(later),
                work: Work::Unify(problem),
                Work::Term(_) => w.woken_terms.push_back(job),
                Work::Unit(_) => w.due[Stage::One as usize].push(job),
                || (self.holes_met() + self.how_many_lifted()) as u32 > it.made
                || self.w.jobs[it.jobs as usize..].iter().any(left)
                }
                }
                }
                }
                }
                });
                },
            !job.queued
            #[cfg(antt_second_reading)]
            #[cfg(antt_second_reading)]
            && !leave
            && !self.m.is_frozen(b)
            && (Speaks::ByItsMatch..=Speaks::Refuses).contains(&it.speaks)
            && b.0 >= next
            && let Some(site) = w.sites.get(w.asked.id as usize)
            && matches!(why, Blocked::NotInvertible | Blocked::LevelNonUnitary)
            && on.iter().any(frozen)
            && pair.depth == cx.depth()
            && self.is_open(b)
            && self.nothing_open_in(pair)
            ([p.a, p.b].into_iter().chain(p.ty)).for_each(|v| self.open_in_value(v, &mut all));
            (self.told.dear, self.told.unfinished) = (Some(long), calls);
            (self.w.sites[job.site as usize].at, on.copied())
            )),
            ),
            );
            );
            *list = self.w.links.len() as u32 - 1;
            ..later.now
            ..Origin::new(cx, at, what, role)
            .map(|no| no.in_text(text))
            .map_err(|no| no.in_text(text))?
            // (its run lets nothing through, so the text can be read on for a fault of its own)
            // (something older names it, which the choice may not decide)
            [pair.a, pair.b],
            _ => cx.k,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => Ok(()),
            _ => Ok(self.in_a_run(Reads::EachPart, f)?.0),
            _ => w.stage as usize + 1,
            _ => w.tried,
            _ if !self.is_open(later.stand_in) => {}
            all.extend(&w.ons[job.on.0 as usize..job.on.1 as usize]);
            an_argument: matches!(what, Written | Implicit { .. } | Field { .. }),
            asked: Account::new(None, false),
            at,
            before.map_or(Ok(()), |(e, it)| el.no_subject_has_left(cx, e, it))?;
            behind.append(&mut self.w.woken_terms);
            blanks,
            branch: None,
            by,
            By::Job(job) => {
            By::Nothing => true,
            By::Run(run) => self.jobs_of(run).all(add),
            By::Run(run) => self.w.runs[run.0 as usize].stood.map(|it| it.1),
            checks: Vec::new(),
            choices: Vec::new(),
            chosen: NONE,
            chosen: w.chosen,
            Compared::Differs(why) => Err(refuse(self, why)),
            Compared::Held => Ok(true),
            Compared::Waits => Ok(false),
            cx,
            done = Some(self.watching(self.w.watched[k].0, run).0);
            due: Default::default(),
            el.still_serves(b, out)?;
            ending: Ending::Text,
            equations: Map::default(),
            failed: Vec::new(),
            failed_before: 0,
            false => (later.go)(el, when),
            false => ROOM_FOR_WORDS.min(self.m.meter.left() / 2),
            floor: 0,
            for it in self.m.news_so_far() {
            for on in &w.ons[job.on.0 as usize..job.on.1 as usize] {
            frozen_units: Vec::new(),
            given_up: 0,
            go,
            heard: 0,
            id,
            id: it.site,
            if all.iter().all(|it| (it.1, it.3) != (at, both)) {
            if cfg!(antt_audit_comparisons) {
            if let (Some([old, new @ On::Level(p)]), true) = (renamed, it.tried < Stage::Last)
            if let News::Solved(b) = it {
            if list != NONE {
            if then == now {
            if w.is_of(&w.jobs[k], from, to.jobs) {
            job if !on(job).contains(&wanted) => None,
            Job {
            Job {
            jobs: NONE,
            jobs: NONE,
            jobs: self.w.jobs.len() as u32,
            jobs: Vec::new(),
            later = !open.into_iter().any(|on| self.hangs_on_a_hole(on));
            let (&Site { cx, at, .. }, whole) = (self.site(), unify::from_its_start(self, whole));
            let (all, both) = (&mut self.told.all_dear, [whole.a, whole.b]);
            let (link, job) = (list, w.links[list as usize].0);
            let (on, speaks) = (On::Blank(later.stand_in), Speaks::Never);
            let (Site { cx, at, .. }, whole) = (self.site(), unify::from_its_start(self, whole));
            let age = self.m.age(match it {
            let at = self.origin(later.stand_in).at;
            let before = text.and_then(|e| Some((e, el.open_before_a_late_text(cx, e)?)));
            let it = &mut w.jobs[job as usize];
            let it = &w.jobs[k as usize];
            let it = CannotInfer::TermForTheKernelMentionsSomethingOpen {
            let job = self.post(Work::Levels(a, b), NO_RUN, on, Blocked::LevelNonUnitary);
            let left = |job: &Job| matches!(job.work, Work::Unify(_) | Work::Levels(..));
            let list = match it {
            let list = match it {
            let list = replace(list, NONE);
            let long = (*cx, *at, whole.ty.is_none(), [whole.a, whole.b]);
            let mut all = Vec::new();
            let mut open = Vec::new();
            let older = |&age: &u32| age < it.blanks + it.levels;
            let on = &mut w.ons[it.on.0 as usize..it.on.1 as usize];
            let on = self.w.ons[job.on.0 as usize..job.on.1 as usize].first();
            let origin = Origin::new(cx, at, BlankOrigin::StandIn, Role::Unknown);
            let out = go(el, when)?;
            let run = |el: &mut Self| {
            let Some(job) = self.w.woken.pop_front() else {
            let Some(job) = self.w.woken_terms.pop_front() else {
            let stage = self.w.jobs[job as usize].tried.min(self.w.stage);
            level_origins: Vec::new(),
            levels,
            links: Vec::new(),
            list = w.links[list as usize].1;
            live: 0,
            made: (self.holes_met() + self.how_many_lifted()) as u32,
            match found {
            match w.jobs[job as usize].work {
            matches!(it.work, Work::Levels(..)) && it.tried <= w.stage
            moved: self.w.moved.len() as u32,
            moved: Vec::new(),
            mute: false,
            narrowed,
            news: Vec::new(),
            next: replace(&mut row.jobs, job),
            None => &self.w.sites[self.w.asked.id as usize],
            None => self.fill(later.stand_in, out),
            NONE => self.m.frozen_below(),
            None => {}
            now,
            now,
            of_a_value: Origin::new(
            Ok(Compared::Held | Compared::Waits) => self.settle(),
            Ok(Some(out))
            oldest: NONE,
            on: (from, w.ons.len() as u32),
            On::Blank(b) => Ok(b),
            On::Blank(b) => self.m.is_frozen(b),
            On::Blank(b) => self.m.row(b).waiting,
            On::Blank(b) => self.m.solution(b).is_some(),
            On::Level(p) => !self.m.level_is_open(p),
            On::Level(p) => Err(p),
            On::Level(p) => self.m.level_is_frozen(p),
            On::Level(p) => self.w.level_origins[(p - FIRST_BLANK) as usize].2,
            ons: Vec::new(),
            origins: Vec::new(),
            outside,
            overdue: None,
            pair.ty.is_none(),
            part_of: Map::default(),
            posted,
            posted: it.posted,
            posted: w.asked.posted.min(job),
            queued: false,
            reads,
            reads,
            Reads::EachPart
            Reads::EachPart => f(self),
            Reads::Nothing
            repeated,
            repeated: it.repeated,
            repeated: w.asked.repeated,
            resumed: Vec::new(),
            resumed: w.resuming,
            resuming: NONE,
            return Err(CannotInfer::TypeDependsOnTheTermItself.at(at));
            return Err(it.at(at));
            return false;
            return false;
            return go(self, When::Ready);
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(Compared::Held);
            return out;
            return self.run_watched(job, stage, when);
            return self.settle().map(|()| Compared::Held);
            return t;
            return Vec::new();
            return;
            role => role,
            role,
            Role::Free => self.m.outer(cx.k, cx.k.bound),
            Role::Free | Role::Instance if self.m.is_frozen(b) => Role::Frozen,
            run,
            run: NO_RUN,
            runs: vec![run(Reads::EachPart)],
            sees: None,
            self.audit_comparison((cx, Val::TOP), pair, found == Asked::Yes);
            self.fill(b, out);
            self.horizon(mark, Ends::TheText)?;
            self.lifts.waited.insert(b, it);
            self.m.a_rule();
            self.m.holds_beside(2 * size_of::<Job>());
            self.m.meter.tick_steps(size_of::<Job>() as u64);
            self.m.row_mut(b).origin = self.w.origins.len() as u32;
            self.one_less(run);
            self.one_less(run);
            self.open_in_value(v, &mut open);
            self.post_later(
            self.post_later(Later { speaks, ..later }, on);
            self.run_woken()?;
            self.stay_in_their_copy(cx, levels);
            self.take_up(job, stage, When::Ready)?;
            self.take_up(job, Stage::Walk, When::Ready)?;
            self.told.around_the_dear = self.told.comparing.zip(self.told.again);
            self.told.chosen_at.insert(site.at);
            self.told.compared.push((pair, site.clone()));
            self.unifier.spoke = self.w.jobs.len() as u32;
            self.w.equations.extend(again.then_some((key, job)));
            self.w.links.push((job, *list));
            self.w.moved.push(age);
            self.w.moved[it.moved as usize..].iter().any(older)
            self.w.oldest = self.w.oldest.min(age);
            self.w.origins.push(origin);
            self.w.runs.pop();
            self.w.woken_terms = behind;
            self.wake_by(job, &all);
            self.wake_solved();
            site,
            site,
            site.at,
            site.cx,
            site: w.asked.id,
            sites: Vec::new(),
            Some(failed) => return Err(failed),
            Some(failed) if self.wording && self.w.tries == 0 => self.w.failed.push(failed),
            Some(run) => self.stands_until(later.stand_in, run, out),
            Some(site) => site,
            soon: [0; 2],
            speaks,
            stage: Stage::Walk,
            stand_in,
            stands_for_it: Vec::new(),
            std::iter::successors(
            stood: None,
            stood: None,
            take(&mut self.w.woken_terms)
            text,
            text,
            texts: Vec::new(),
            tried: [0; 2],
            tried: w.stage,
            tries: 0,
            true => el.until_it_ends(|el| (later.go)(el, when)),
            true => u64::MAX,
            turn(Flip::Waits, self.w.woken.make_contiguous());
            turn(Flip::Waits, self.w.woken_terms.make_contiguous());
            units: 0,
            unread,
            until,
            Until::Asked(ask) => ask(self),
            Until::Head(v) => {
            Until::Solved(On::Blank(b)) => self.is_open(*b).then_some(On::Blank(*b)),
            Until::Solved(On::Level(p)) => self.m.level_is_open(*p).then_some(On::Level(*p)),
            VecDeque::new()
            w.asked.id = w.sites.len() as u32;
            w.jobs[job as usize].queued = true;
            w.resumed.push((posted, resuming));
            w.resuming = w.resumed.len() as u32 - 1;
            w.sites.push(site);
            w.stands_for_it.push(later.stand_in);
            w.texts.push(self.told.in_hand);
            w.woken.push_back(job);
            waiting: 0,
            waiting: 0,
            walks: 0,
            watched: Vec::new(),
            watched_from: 0,
            what,
            why,
            woken: Default::default(),
            woken_terms: Default::default(),
            work,
            Work::Done => unreachable!(),
            Work::Levels(..) if w.stage == Stage::Walk => Stage::Horizon as usize,
            Work::Levels(..) | Work::Unit(_) => STAGES.len() + 1,
            Work::Levels(a, b) => Ok(match self.levels_equal(a, b) {
            Work::Term(_) => Stage::Walk as usize,
            Work::Term(later) => self.go_on(*later, when).map(|()| None),
            Work::Unify(problem) => Some((problem, &self.w.sites[job.site as usize])),
            Work::Unify(problem) => {
            Work::Unify(Problem::Pair(pair)) if waits(it) => Some(pair),
            Work::Unit(b) => {
            {
            |it: &Job| self.w.ons[it.on.0 as usize..it.on.1 as usize].contains(&On::Blank(b));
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
            } => Some((
            } => Some((None, Some(later.stand_in))),
            } else if !matches!(it.work, Work::Done) && !replace(&mut it.queued, true) {
            } else {
            }),
            });
            },
            };
            };
            };
            };
            };
            };
        !matches!(self.origin(g).by, By::Nothing)
        !replace(&mut self.origin_mut(g).narrowed, true)
        !self.in_a_row(cx) && !self.ambient(cx).declared_type
        #[cfg(antt_second_reading)]
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self.w.origins[self.m.row(b).origin as usize]
        (b, Out { tm, val })
        (b, out, level)
        (found, moved)
        (it.0, it.1) = (at, what);
        (it.at, it.what) = (at, what);
        (later, replace(&mut self.w.asked, asked))
        (origins.get(self.m.row(b).origin as usize)).unwrap_or(&self.w.of_a_value)
        (outer, below, self.m.freeze_below(floor))
        (self.m.first_open(v)).map(|it| it.map_or_else(On::Level, On::Blank))
        (self.now.began.replace(blanks), outer)
        (self.resuming, self.chosen, self.soon) = (NONE, NONE, [0; 2]);
        (self.run, self.asked, self.stage) = (new.run, new.asked, new.stage);
        (self.told.comparing).get_or_insert((
        (self.w.chosen, self.w.tried) = (chosen, tried);
        (self.w.oldest, self.w.watched_from) = before;
        (self.w.origins).push(Origin {
        (self.w.walks, self.w.resuming, self.now) = (walks, resuming, now);
        (self.walks, self.tries, self.floor) = (0, 0, 0);
        (speaks, unread): (Speaks, bool),
        (until, sees): (Until, Option<Sees>),
        (until, speaks): (Until, Speaks),
        (w.asked, w.run, w.stage, w.resuming) = outer;
        (w.run, w.stage, w.resuming) = (run, stage, resumed);
        ));
        // (a guess is told only if all has held)
        // (a let is its value to a blank that the unifier solves)
        // (in a form what is open is computed when the form is lifted, but for what a hole holds up)
        // (the copies of a text in the branches of a face go on in the order of the branches)
        // (what a tactic's choice lets through decides nothing older)
        // (what was solved after the walk had noted it wakes no one any more)
        // (while nothing moves it may come back without end, and each job is kept)
        // no stage is left to it, so all that it names wakes it
        [a, b]: [Val; 2],
        ];
        a: Val,
        Account {
        all
        all.filter(|job| !matches!(job.work, Work::Done))
        all.filter_map(each).collect()
        antt_values::view::within(self, |el| el.m, room, ask) == Some(Asked::No)
        around.filter(|it| b.0 < it.blanks).all(|it| {
        at: Place,
        at: Place,
        at: Place,
        at: Place,
        at: Place,
        at: Place,
        at: Place,
        b: BlankId,
        b: Val,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        done
        done
        done.unwrap_or_else(|| self.run_job(job, stage, when))
        f(self);
        f: impl FnOnce(&mut Self) -> Res<(Out, Val)>,
        f: impl FnOnce(&mut Self) -> Res<Out>,
        f: impl FnOnce(&mut Self) -> Res<Out>,
        f: impl FnOnce(&mut Self) -> Res<T>,
        f: impl FnOnce(&mut Self) -> Res<T>,
        for &it in on {
        for (_, job) in found {
        for it in news.drain(..) {
        for job in w.jobs.iter().filter(|job| job.site == w.asked.id) {
        for k in from.jobs as usize..w.jobs.len() {
        found
        found
        found
        found
        found
        found
        found.sort_unstable();
        from: BlankId,
        go: Go,
        go: impl FnOnce(&mut El<'_, '_>, When) -> Res<Option<Out>> + 'static,
        go: impl FnOnce(&mut El<'_, '_>, When) -> Res<Out> + 'static,
        go: impl FnOnce(&mut El<'_, '_>, When) -> Res<Out> + 'static,
        held
        if !later && let Some(t) = self.computed_for_a_form(cx, cx.k, v, ty) {
        if !w.equations.get(&key).is_some_and(waits) {
        if a == b {
        if cfg!(antt_audit_comparisons)
        if cfg!(antt_audit_comparisons) && a != b && self.nothing_open_in(pair) {
        if due != Stage::Walk as usize && on.iter().any(gone) {
        if held && !chose {
        if held && chose {
        if later && self.sketch {
        if let (Err(_), ..5, Some(whole)) = (equal, self.told.all_dear.len(), self.unifier.whole) {
        if let (Err(calls), None, Some(whole)) = (equal, self.told.dear, self.unifier.whole) {
        if let (None, Some(at)) = (open, later.overdue) {
        if let (Some(on), When::Ready) = (open, when) {
        if let (Stage::Last, Problem::Pair(p)) = (self.w.stage, problem) {
        if let (When::Last, Work::Term(it)) = (when, &self.w.jobs[job as usize].work)
        if let Node::Blank(b) = self.m.node(t)
        if let Some(&k) = calls.last() {
        if let Some((b, out)) = row.stood.filter(|_| row.waiting == 0)
        if let Some(at) = site.flatten().map(|it| it.at) {
        if let Some(site) = w.asked.site.take() {
        if let Work::Done = work {
        if posted != NONE {
        if repeated && closed && !self.wording && self.may_leave() {
        if replace(&mut self.w.heard, self.m.moves()) == self.w.heard {
        if self.ambient(cx).copied != 0 {
        if self.guessing && !closed {
        if self.is_open(later.stand_in) && self.m.is_frozen(later.stand_in) {
        if self.leads_to(out.tm, later.stand_in) {
        if self.m.row(b).guard && self.infers_by_value(here) {
        if self.w.jobs[job as usize].posted >= self.w.watched_from {
        if self.w.runs[run.0 as usize].jobs == NONE && self.w.runs.len() == run.0 as usize + 1 {
        if self.w.soon[1] > 64 {
        if self.w.walks > 0 {
        if split {
        if w.choices.get(w.chosen as usize).is_some_and(|it| it.1)
        if waits.is_some() {
        it
        job
        k: antt_values::Cx,
        known.then_some(all)
        let ((out, ty), waits) = self.in_a_run(Reads::EachPart, f)?;
        let ([blanks, levels], outer) = (self.m.blanks_made(), self.w.checks.len());
        let ([call, from, to], w) = (marks, &mut self.w);
        let ([then, times], now) = (self.w.soon, self.m.moves());
        let (all, wanted) = (std::iter::successors(link(first), |it| link(it.1)), it);
        let (at, late, now) = (self.origin(stand_in).at, Late::Types, self.now);
        let (b, out) = self.blank(cx, self.m.universe_at(level), at, what, role);
        let (b, out) = self.stand_in(cx, ty, at);
        let (b, val) = (self.m).new_blank(k, ty, self.w.origins.len() as u32 - 1);
        let (b, why) = (later.stand_in, Blocked::TypeNotKnown);
        let (by, narrowed, text) = (By::Nothing, false, None);
        let (cx, face) = (site.cx, site.face);
        let (cx, walks) = (self.site().cx, take(&mut self.w.walks));
        let (found, moved) = self.watching(self.w.watched[watched].0, f);
        let (found, waits) = self.in_a_run(Reads::EachPart, f)?;
        let (id, posted) = (NONE, NONE);
        let (later, outer) = self.later_on(cx, b, until, (speaks, false), Box::new(go));
        let (later, outer) = self.later_on(cx, b, until, (speaks, unread), go);
        let (leave, comparing) = (repeated && self.may_leave(), self.told.comparing);
        let (mut all, w) = (Vec::new(), &self.w);
        let (out, (b, stand_in)) = (self.valued(cx, out), self.stand_in(cx, ty, at));
        let (out, waits) = self.in_a_run(Reads::EachPart, f)?;
        let (outer, below) = (replace(&mut w.chosen, chosen), replace(&mut w.tried, tried));
        let (outside, now) = (self.w.checks.len() as u32, self.now);
        let (posted, resuming) = (replace(&mut w.asked.posted, NONE), w.resuming);
        let (renamed, w) = (self.only_renames(by), &mut self.w);
        let (resumed, chosen, site) = (it.resumed, it.chosen, None);
        let (Some(out), waits) = found? else {
        let (w, again) = (&self.w, key.1 != NONE);
        let (w, it) = (&self.w, &self.w.jobs[job as usize]);
        let (w, mut all) = (&self.w, Vec::new());
        let (work, run) = (replace(&mut it.work, Work::Done), it.run);
        let all =
        let around = around.filter_map(|k| self.w.stands_for_it.get(k as usize).copied());
        let around = self.w.checks[self.now.outside as usize..].iter();
        let around = std::iter::successors(Some(self.w.resuming), out);
        let ask = |el: &mut Self| unify::ask(el, pair);
        let asked = Account {
        let asked = Account::new(Some(Site::new(cx, at, late)), false);
        let at = |k: u32| self.w.jobs.get(k as usize);
        let at = |k: u32| Some((k, *self.resumed.get(k as usize)?));
        let before = (self.w.oldest, take(&mut self.w.watched_from));
        let By::Job(job) = self.origin(g).by else {
        let By::Run(run) = self.origin(g).by else {
        let By::Run(run) = self.origin(g).by else {
        let call = w.choices.get(chosen as usize);
        let calls = Vec::from_iter((0..w.watched.len()).filter(of));
        let choice = self.come_of(chosen);
        let chose = (self.w.choices.get(chosen as usize)).is_some_and(|it| it.1);
        let chosen = w.choices.len() as u32 - 1;
        let closed = !a.meta() && !b.meta() || self.nothing_open();
        let cx = self.with_values(own, k);
        let done = match work {
        let done = self.go_on(later, When::Ready);
        let done = self.run_watched(job, stage, when);
        let due = match work {
        let each = |it: &(u32, u32)| match &self.w.jobs[it.0 as usize] {
        let each = |job: &Job| match job.work {
        let elsewhere = self.told.dear.is_some_and(|it| it.1 != self.site().at);
        let ended = self.now.ends != 0 && !self.lifts.unended.contains(&self.now.ends);
        let equal = (self.m).within_or_unfinished(room, |m| m.conv(depth as usize, ty, a, b));
        let face = Val::TOP;
        let first = match it {
        let first = waits.and_then(|run| self.jobs_of(run).min_by_key(|job| job.posted));
        let floor = tried.map(|age| age.max(call.map_or(0, |it| it.0.blanks + it.0.levels)));
        let found = (self.if_closed(cx, pair)).unwrap_or_else(|| unify::ask(self, pair));
        let found = f(self);
        let found = f(self);
        let found = f(self);
        let found = f(self);
        let found = f(self);
        let found = self.in_a_run(reads, |el| match ended {
        let found = self.in_phase(antt_tree::made::Phase::Unification, f);
        let found = self.walking(|el| unify::compare(el, pair, leave));
        let from = replace(&mut self.w.watched_from, mark.jobs);
        let from = w.ons.len() as u32;
        let frozen = |&it: &On| match it {
        let go = Box::new(move |el: &mut El<'_, '_>, when| {
        let gone = |&it: &On| match it {
        let held = matches!(done, Ok(None));
        let held = self.run_woken();
        let here = self.origin(b).cx;
        let in_hand = replace(&mut self.told.in_hand, text);
        let it = &mut self.w.jobs[job as usize];
        let it = &mut self.w.level_origins[(p - FIRST_BLANK) as usize];
        let it = At { tm, cx: here.k };
        let it = self.blank(cx, ty, at, what, role);
        let it = self.origin_mut(b);
        let job = self.post(Work::Term(Box::new(later)), NO_RUN, &[on], why);
        let job = self.post(Work::Unify(problem), run, on, why);
        let job = self.post(Work::Unify(problem), self.w.run, &[], Blocked::FlexFlex);
        let job = w.jobs.len() as u32;
        let k = match role {
        let key = ([a, b].map(|l| self.m.solved_level(l)), self.w.asked.posted);
        let known = match self.origin(g).by {
        let later = Later {
        let level = self.level_blank(at, LevelOrigin::UniverseOf(next));
        let levels = self.mark().levels;
        let link = |k: u32| self.w.links.get(k as usize);
        let mark = self.mark();
        let may = may && !antt_matches::flip::acts(Flip::Leave);
        let may = self.leaves && self.reads() == Reads::Nothing && self.w.tries != 1;
        let moved = self.has_moved_before(mark);
        let mut add = |job: &Job| {
        let mut behind = if split {
        let mut done = None;
        let mut elsewhere = terms.filter(|it| it.0 >= from.resumed);
        let mut found = Vec::new();
        let mut later = self.infers_by_value(cx) && self.m.open_in(v) != Open::Nothing;
        let mut news = take(&mut self.w.news);
        let mut posted = terms.clone().map(|it| it.1.0).chain([it.posted]);
        let new = Waiting::default();
        let next = antt_tree::finding::Blank(self.m.blanks_made()[0]);
        let next = self.m.blanks_made()[0];
        let of = |k: &usize| !w.watched[*k].2 && w.is_of(it, w.watched[*k].0, w.watched[*k].1);
        let of_a_tactic = w.choices.get(w.chosen as usize).is_some_and(|it| it.1);
        let oldest = self.w.oldest;
        let on = |job: &Job| &self.w.ons[job.on.0 as usize..job.on.1 as usize];
        let open = self.open_in(&later.until);
        let Origin { cx, at, .. } = *self.origin(from);
        let origins = &self.w.origins;
        let out = self.guarded_part(cx, ty, at, f)?;
        let out = self.valued(cx, out);
        let out = |&k: &u32| Some(self.w.resumed.get(k as usize)?.1);
        let outer = (replace(&mut w.asked, asked), w.run, w.stage, w.resuming);
        let outer = replace(&mut self.w.asked, Account::new(Some(site), false));
        let outer = replace(&mut self.w.asked, Account::new(Some(site), repeated));
        let outer = replace(&mut self.w.oldest, NONE);
        let outer = self.come_of(chosen);
        let outer = self.come_of(self.w.choices.len() as u32 - 1);
        let outer = self.open_run(reads);
        let own = around.filter(|&b| self.is_open(b) && self.role(b) == Role::StandIn);
        let own = self.with_values(cx, self.m.row(from).cx);
        let pair = unify::Pair::at(cx, ty, a, b);
        let pair = unify::Pair::at(site.cx, ty, a, b);
        let pair = |it: &Job| match it.work {
        let posted = || self.w.sites.get(self.w.asked.id as usize);
        let posted = || self.w.sites.get(self.w.asked.id as usize);
        let reads = if later.unread {
        let repeated = repeated && self.is_all_put(site.cx);
        let room = (ROOM_FOR_WORDS / 32).min(self.m.meter.left() / 8);
        let room = match self.guessing {
        let row = &mut self.w.runs[run.0 as usize];
        let row = &mut w.runs[run.0 as usize];
        let run = if problem.guards() { self.w.run } else { NO_RUN };
        let run = replace(&mut self.w.run, outer);
        let run = Run(self.w.runs.len() as u32);
        let run = |reads| RunRow {
        let settled = match found {
        let site = (self.wording || self.sketch).then(site);
        let site = || self.w.asked.site.as_ref().or_else(posted);
        let Some(on) = self.open_in(&until) else {
        let Some(run) = waits else {
        let split = self.first_branch(cx).is_some();
        let stage = replace(&mut self.w.stage, Stage::Horizon);
        let t = self.m.quote_or_name(cx.k, v, ty, later);
        let terms = std::iter::successors(at(it.resumed), |it| at(it.1.1));
        let text = (self.told.in_hand).filter(|_| self.ambient(cx).compared > 0);
        let text = self.told.in_hand;
        let text = w.texts.get(w.asked.id as usize).copied().flatten();
        let tm = self.as_its_leaf_takes_it(here, by.tm);
        let tm = self.m.blank_node(b, cx.k);
        let told = |job: &Job| {
        let tried = match w.chosen {
        let tries = self.w.tries;
        let unread = self.reads() == Reads::Nothing;
        let w = &mut self.w;
        let w = &mut self.w;
        let w = &mut self.w;
        let w = &mut self.w;
        let w = &mut self.w;
        let w = &mut self.w;
        let w = &mut self.w;
        let waits =
        let waits = self.close_run(outer);
        let waits = self.w.runs[run.0 as usize].waiting > 0;
        let waits = |&k: &u32| {
        let when = if open.is_none() { When::Ready } else { when };
        loop {
        loop {
        match &self.w.asked.site {
        match done
        match self {
        match self.compare(site, ty, a, b, repeated)? {
        match self.origin(b).role {
        match self.origin(g).by {
        match self.reads() {
        match until {
        match waits.filter(|_| !later.unread) {
        matches!(&self.w.jobs[job as usize].work, Work::Term(it) if it.speaks == Speaks::OfItsType && !it.mute)
        matches!(equal, Ok(false))
        may
        Ok(())
        Ok(())
        Ok((found, first.map(told)))
        Ok((found?, waits))
        Ok((self.stood_for(cx, ty, at, out, waits), ty))
        Ok(out)
        Ok(self.in_a_run(Reads::Nothing, f)?.0)
        Ok(self.stood_for(cx, ty, at, out, waits))
        Ok(self.valued(cx, out))
        Origin {
        posted.any(|k| (from.jobs..to).contains(&k)) && !elsewhere.any(|it| it.1.0 < from.jobs)
        reads: Reads,
        refuse: impl FnOnce(&mut Self, Why) -> Finding,
        repeated: bool,
        repeated: bool,
        replace(&mut self.w.run, run)
        role: Role,
        role: Role,
        role: Role,
        room.0.clear();
        room.0.extend(self.runs.drain(..1));
        room.1.clear();
        room.2.clear();
        row.waiting += 1;
        row.waiting -= 1;
        self.began.is_some_and(|it| b < it)
        self.blank(cx, ty, at, BlankOrigin::StandIn, Role::StandIn)
        self.built_behind(g).map(|it| it.tm)
        self.check_begins();
        self.come_back(choice);
        self.come_back(outer);
        self.come_back(outer);
        self.compare_pair(pair, site, repeated)
        self.has_moved_outside(watched) || self.has_moved_before(self.w.watched[watched].0)
        self.inherit_age(On::Blank(it.0), On::Blank(from));
        self.jobs_of(run).filter_map(each).collect()
        self.m.a_rule();
        self.m.hand_ages_on();
        self.m.is_wanted(b)
        self.m.meter.probe();
        self.m.meter.walk(self.w.watched.len() as u64);
        self.m.moves()
        self.m.new_level().1
        self.m.news(&mut news);
        self.m.open_blanks() == [0; 2]
        self.m.row_mut(b).guard = role != Role::Free;
        self.m.solve(b, by.val, Some(it));
        self.m.thaw(frozen);
        self.note_where_solved();
        self.note_where_solved();
        self.nothing_open() || self.m.open_blanks() == [Set::from_iter(own).len() as u32, 0]
        self.now = Now {
        self.now.began = began;
        self.open_run(Reads::EachPart)
        self.origin_mut(b).by = By::Job(job);
        self.origin_mut(b).by = By::Run(run);
        self.post_later(Later { sees, ..later }, on);
        self.reads() == Reads::EachPart
        self.stands_until(b, run, out);
        self.told.comparing = comparing;
        self.told.in_hand = in_hand;
        self.told.more_are_dear |= elsewhere && equal.is_err();
        self.w.asked = outer;
        self.w.asked = outer;
        self.w.asked = outer;
        self.w.asked = outer;
        self.w.asked.repeated && self.may_leave()
        self.w.asked.site.as_ref().or_else(posted).map(|it| it.cx)
        self.w.checks.push(Began {
        self.w.checks.truncate(outer);
        self.w.checks.truncate(outside as usize);
        self.w.jobs.iter().filter_map(pair).collect()
        self.w.jobs[job as usize].queued = true;
        self.w.level_origins.push((at, what, NONE));
        self.w.news = news;
        self.w.oldest < mark.blanks + mark.levels
        self.w.oldest = oldest;
        self.w.oldest = self.w.oldest.min(outer);
        self.w.runs.push(RunRow {
        self.w.runs[run.0 as usize].stood = Some((b, out));
        self.w.runs[run.0 as usize].waiting as usize > self.jobs_of(run).count()
        self.w.runs[self.w.run.0 as usize].reads
        self.w.soon = [
        self.w.stage
        self.w.stage = stage;
        self.w.tries = if tries == 1 { 1 } else { 2 };
        self.w.tries = tries;
        self.w.walks += 1;
        self.w.walks -= 1;
        self.w.watched.len() - 1
        self.w.watched.push((call, NONE, false));
        self.w.watched[watched].1 = self.w.jobs.len() as u32;
        self.w.watched[watched].2
        self.w.watched[watched].2 |= moved;
        self.w.watched_from = from;
        self.w.woken.push_back(job);
        self.wait_seeing(cx, ty, at, (until, None), speaks, go)
        self.waits_unread(cx, out)?;
        self.wake_by(job, on);
        self.wake_solved();
        self.wake_solved();
        self.wake_solved();
        self.wake_solved();
        self.wake_solved();
        self.wake_solved();
        self.wake_solved();
        self.wake_solved();
        settled.and(found)
        Site { cx, at, late, face }
        site: Site,
        site: Site,
        speaks: Speaks,
        speaks: Speaks,
        stand_in
        stand_in: BlankId,
        std::mem::swap(&mut self.news, &mut room.2);
        std::mem::swap(&mut self.origins, &mut room.1);
        std::mem::swap(&mut self.runs, &mut room.0);
        t
        ty: Option<Val>,
        ty: Option<Val>,
        ty: Val,
        ty: Val,
        ty: Val,
        ty: Val,
        ty: Val,
        ty: Val,
        until: Until,
        until: Until,
        use BlankOrigin::{Field, Implicit, Written};
        w.choices.push((call, true));
        w.choices.push((mark, of_a_tactic));
        w.due[due].push(job);
        w.jobs.push(Job {
        w.live += u32::from(!matches!(work, Work::Unit(_)));
        w.live -= u32::from(!matches!(work, Work::Unit(_)));
        w.ons.extend(on);
        Waiting {
        waits.then_some(run)
        what: BlankOrigin,
        what: BlankOrigin,
        what: BlankOrigin,
        while list != NONE {
        {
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
        }
        }
        }
        }
        }
        }
        } else {
        } else {
        })
        });
        });
        });
        });
        });
        });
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
        };
        };
        };
        };
    #[inline]
    #[inline]
    ) -> (BlankId, Out) {
    ) -> (BlankId, Out) {
    ) -> (BlankId, Out, Level) {
    ) -> (Later, Account) {
    ) -> Res {
    ) -> Res<(Out, Val)> {
    ) -> Res<(T, Option<(Place, Option<On>)>)> {
    ) -> Res<(T, Option<Run>)> {
    ) -> Res<bool> {
    ) -> Res<Compared> {
    ) -> Res<Out> {
    ) -> Res<Out> {
    ) -> Res<Out> {
    ) -> Res<Out> {
    /// `a ≡ b` at `ty`, or as types. What waits guards the run in progress. `repeated`: the kernel makes the same comparison on the term
    /// `compare`, with the refusal that the rule gives if the two differ. Returns whether the comparison has held.
    /// `f` builds what is evaluated as it stands, as a type is: each check in it is guarded by itself.
    /// `f` builds what only the kernel reads: a definition's body. Comparisons with nothing open are left to it, unless this run words a
    /// `f` puts in what a tactic has chosen. That, and what still waits in the text between the last two marks, solves nothing older
    /// `f`'s comparisons in a run of their own. Beside its result: where the first was asked that waits when all means are spent, and for
    /// `go` is to fill the `Instance` blank `b` later. If a comparison solves `b` meanwhile, `go` compares what it finds with the solution.
    /// `guarded_part`, of a term whose type `f` finds.
    /// `guarded`, without the value.
    /// `run_woken` up to the first comparison that fails, also in the run for words.
    /// `wait`, of a term that goes by more than it waits for now.
    /// A blank of this type here.
    /// A blank that is a type, in a universe of its own.
    /// A blank that the unifier makes of another, in a context of values that extends or restates that one's.
    /// a call that can pass over what it waits for
    /// a call that cannot work on its text as it is
    /// a call, whose last term or result may decide what it waits for
    /// A check stands around that can wait for the blank.
    /// A comparison that is run again does not post an equation that already waits for it.
    /// A job of the run waits no more.
    /// a level blank, by its parameter
    /// A limit has ended all walks and trials.
    /// a range of `ons`
    /// A term of type `ty` cannot be built yet: returns a stand-in, and `go` builds the term later, in `cx`.
    /// A term or a look-up waits to fill it.
    /// a trial that was dropped left it open
    /// all that is open in what it goes by; none: what it waits for
    /// All that the comparison in hand has waited for, each once.
    /// an omitted `⦃x⦄`: solve it whole
    /// An open blank or level that the value names.
    /// an unknown of a test of the unifier's: never solved, never reported
    /// As they stand: nothing is solved or parked, and nothing is put off for its cost.
    /// blanks at a type with one element
    /// blanks that are asked again, since they were frozen then
    /// by the stage that is next offered to them; in the first place the terms that wait
    /// comparisons that failed after they had waited, in the run for words: told at the next horizon
    /// Each check around that is younger than the blank has solved something older than itself, left a comparison, or
    /// Fills an `Instance`, or a blank whose maker has found its term. What waited for it is queued.
    /// For the words of a refusal: the two differ whatever is solved, and a small room shows it.
    /// For the words of a refusal: what was left to the kernel is not computed again beyond a small room.
    /// From now on the work comes of this choice, so that what is older than its call is frozen.
    /// Gives the blank another origin.
    /// how it is told
    /// How many blanks and levels have been solved.
    /// how many blanks there were when the innermost check began (0 in a text with no check), and how many checks stand outside the term that was taken up
    /// how many calls stand around
    /// how many jobs wait, and how many were given up
    /// how many walks of the unifier are under way
    /// how often blanks had moved when a pair was last posted to be run at once, and how many were posted so since they did
    /// in a `let` whose type is inferred
    /// in a `let`, form or check that stands in a type, whose binders end no text
    /// In a declared type annotations are not put, and are asked about at the types that were found here. A form in the lists of a
    /// in its maker's words
    /// it has none: what it waits for is told as open
    /// it has nothing to say of what it waits for now, and can only refuse
    /// it is older than the trial in progress
    /// it refuses after the checks for which it may wait
    /// it says what the open type must be, as a tuple pattern does
    /// it stands for a term whose check waits
    /// it waits by choice, and is read as things stand
    /// it was made for a `_`, or for an argument or field that is left out
    /// Its last word is what its open type must be.
    /// its maker finds nothing more to wait for
    /// its place in the order of posting, which it keeps when it is parked again
    /// lists of jobs: job, next
    /// made a hole or a definition (s4 §4.5).
    /// No blank and no level of the group is open.
    /// not 0 where the first failure ends the work; 1 in a trial whose term may be dropped unchecked, so that nothing is left to the kernel
    /// Nothing else can decide it: it says its last word, or refuses. It does not wait again for the same thing.
    /// nothing evaluates the term
    /// nothing evaluates what is built in it: the kernel is the first to read it
    /// Nothing is open but what stands for the terms that had waited and in whose text this is read.
    /// of a blank that was made with its solution, to name a value
    /// of a stand-in: the run or the job that lets it through
    /// of a term's type and its goal
    /// of each call that may be gone past: where its text begins and ends, and whether it has moved something older
    /// of each in `resumed`, what stands for the term
    /// of each term that was taken up: when it was posted, and the place here of the text in which it stands
    /// of each, the innermost text that was being read
    /// of the innermost such type: its place, the blanks before it, and what stood around it
    /// of the job that is being run
    /// of what the unifier has made for a part of another: the one that was made for a text
    /// One of the comparisons for which it waited has failed.
    /// Opens a run for the comparisons up to `close_run`, and returns the run around.
    /// pairs that were parked for an open level or beneath an unfolding go on; records are split; normal forms are read
    /// pruned types read again, and repeated variables
    /// refusal.
    /// Returns the term of type `ty` that `f` builds, with its value, or a stand-in if a comparison that `f` posted still waits.
    /// Returns what `check_ends` is given.
    /// row's call may never be lifted.
    /// Runs all that solutions have woken; inside a walk, nothing.
    /// Runs the comparisons that solutions have woken. A walk may ask for it before it unfolds for want of a blank.
    /// so many of them are older than the trial in progress
    /// solve, prune or split it
    /// than the first, now or later.
    /// that is built: at its change of mode, at a constructor's indices, at a boundary, or where faces overlap.
    /// the age of each that has been solved or pruned
    /// The blank stands for the term until the run's comparisons have held.
    /// the blank's type may come to have one element
    /// the blanks below this have been asked whether their types have one element
    /// the choice of which it comes: a place in `choices`
    /// The comparisons for which it waits.
    /// The context of the comparison that is in hand.
    /// the face on which the rule asks, beyond those of the context
    /// The first comparison that needs more is noted.
    /// the first job of the text that is watched
    /// the head form of this value or type is not stuck on a blank
    /// the innermost text that was being read
    /// The job comes of the text that was read from the mark on, until so many jobs had been posted.
    /// the job for an equation of levels, by its sides as they were solved then and the posting of which it came
    /// the kernel repeats the comparison
    /// the least age of a blank or level that has moved
    /// the moves up to which the news has been heard
    /// the next of its run
    /// the next type is written on a binder, and ends when it has met the domain
    /// the number of the innermost text at whose end forms and calls stop waiting (seal.rs)
    /// The number under which the text of a call that begins at the mark is watched from now on.
    /// The problem is run when what has been woken has run.
    /// The reading of a value, or a blank that stands for it.
    /// The rule asks before it has done anything that `go` would do again.
    /// the rule under an eliminator
    /// The run, if something in it waits.
    /// The same, asked by work of that text.
    /// the same, at the end of a text alone
    /// the same, with an equation in which something is open
    /// the stage at which it was last run
    /// The term for which a stand-in stands, if it has been built.
    /// the term in whose text it was posted, if that had waited: a place in `resumed`
    /// The term that is to fill the blank, on whose account the posting now goes.
    /// the text is read as a type; as one under a face that splits
    /// The text, or what waited in it, has solved or pruned something that is older than its call.
    /// the type under a face that splits, in a part of which it has waited to the end
    /// The unifier's problem waits. A pair guards the run in progress.
    /// those in progress
    /// until it has a place in `sites`
    /// What `f` compares solves nothing older than the mark, now or later.
    /// What `f` gives, and whether it has solved or pruned something that is older than the mark.
    /// What `f` leaves waiting was asked there.
    /// What `f` moves counts as moved by that text.
    /// What `f` moves is no text's doing.
    /// What a stand-in waits for directly. None: anything, since something of it has been woken and has not run.
    /// what is built is evaluated, so each check has a run of its own, and the smallest term that waits is stood for
    /// what it waited for has come
    /// what it waits.
    /// What other text moves is not the watched text's.
    /// what stands for the run's term, and the term
    /// What waits for the blank: comparisons and terms, each with what stands for the term that is held up.
    /// what was posted before the trial in progress is not taken up
    /// where each call of a tactic that has chosen begins (`true`), and each form whose faces wait
    /// Where the comparison in progress was asked.
    /// Whether a check must have a run of its own, though its caller does not evaluate the term.
    /// Whether a comparison that the kernel repeats may be left to it, as far as nothing in it is open.
    /// Whether something older than `mark` has been solved so far.
    /// Whether the pair that is being taken up again may be left to the kernel.
    /// while the text is read
    /// while work comes of a choice: what is frozen without it
    /// With its value, which is not computed with.
    /// Work that is posted from now on is not that text's.
    AfterItsText,
    Asked(Asks),
    asked: Account,
    AsThingsStand,
    Blank(BlankId),
    blanks: u32,
    Boundary,
    by: By,
    ByAnOpenEquation,
    ByItsMatch,
    ByWhatIsKnown,
    checks: Vec<Began>,
    choices: Vec<(Mark, bool)>,
    chosen: u32,
    chosen: u32,
    Done,
    Dropped,
    due: [Vec<u32>; STAGES.len() + 2],
    EachPart,
    ending: Ending,
    equations: Map<([Level; 2], u32), u32>,
    failed: Vec<Finding>,
    failed_before: usize,
    floor: u32,
    fn come_back(&mut self, (chosen, tried, frozen): (u32, [u32; 2], Frozen)) {
    fn come_of(&mut self, chosen: u32) -> (u32, [u32; 2], Frozen) {
    fn compare_pair(&mut self, pair: unify::Pair, site: Site, repeated: bool) -> Res<Compared> {
    fn default() -> Waiting {
    fn go_on(&mut self, later: Later, when: When) -> Res {
    fn in_a_run<T>(
    fn is_of(&self, it: &Job, from: Mark, to: u32) -> bool {
    fn jobs_of(&self, run: Run) -> impl Iterator<Item = &Job> {
    fn later_on(
    fn new(cx: Cx, at: Place, what: BlankOrigin, role: Role) -> Origin {
    fn new(site: Option<Site>, repeated: bool) -> Account {
    fn note_where_solved(&mut self) {
    fn one_less(&mut self, run: Run) {
    fn open_run(&mut self, reads: Reads) -> Run {
    fn opening(self) -> Result<BlankId, u32> {
    fn origin_mut(&mut self, b: BlankId) -> &mut Origin {
    fn post(&mut self, work: Work, run: Run, on: &[On], why: Blocked) -> u32 {
    fn post_later(&mut self, later: Later, on: On) {
    fn reads(&self) -> Reads {
    fn run_job(&mut self, job: u32, stage: Stage, when: When) -> Res {
    fn run_watched(&mut self, job: u32, stage: Stage, when: When) -> Res {
    fn stand_in(&mut self, cx: Cx, ty: Val, at: Place) -> (BlankId, Out) {
    fn stands_until(&mut self, b: BlankId, run: Run, out: Out) {
    fn take_up(&mut self, job: u32, stage: Stage, when: When) -> Res {
    fn wake(&mut self, mut list: u32, by: News) {
    fn wake_by(&mut self, job: u32, on: &[On]) {
    fn wake_solved(&mut self) {
    fn walking(&mut self, f: impl FnOnce(&mut Self) -> Res<Compared>) -> Res<Compared> {
    fn watching<T>(&mut self, mark: Mark, f: impl FnOnce(&mut Self) -> T) -> (T, bool) {
    Free,
    Frozen,
    frozen_units: Vec<BlankId>,
    given_up: usize,
    go: Go,
    Head(Val),
    heard: u32,
    Hole,
    Horizon,
    id: u32,
    Instance,
    Invert,
    Job(u32),
    jobs: u32,
    jobs: u32,
    jobs: Vec<Job>,
    Last,
    Last,
    Level(u32),
    level_origins: Vec<(Place, LevelOrigin, u32)>,
    Levels(Level, Level),
    levels: u32,
    links: Vec<(u32, u32)>,
    live: u32,
    made: u32,
    moved: u32,
    moved: Vec<u32>,
    mute: bool,
    narrowed: bool,
    Never,
    news: Vec<News>,
    next: u32,
    Nothing,
    Nothing,
    now: Now,
    of_a_value: Origin,
    OfItsType,
    oldest: u32,
    on: (u32, u32),
    One,
    ons: Vec<On>,
    origins: Vec<Origin>,
    outside: u32,
    overdue: Option<Place>,
    part_of: Map<On, On>,
    posted: u32,
    posted: u32,
    pub an_argument: bool,
    pub annotates: bool,
    pub around: u32,
    pub at: Place,
    pub at: Place,
    pub began: Option<u32>,
    pub branch: Option<(Place, u32, Around)>,
    pub cx: Cx,
    pub cx: Cx,
    pub ends: u32,
    pub face: Val,
    pub fn all_held<T>(
    pub fn ask(&mut self, cx: Cx, ty: Option<Val>, a: Val, b: Val) -> Asked {
    pub fn asked_at<T>(&mut self, site: Site, f: impl FnOnce(&mut Self) -> T) -> T {
    pub fn behind(&self, g: BlankId) -> Option<Tm> {
    pub fn blank(
    pub fn blank_like(
    pub fn break_off(&mut self) {
    pub fn by_a_choice<T>(&mut self, marks: [Mark; 3], f: impl FnOnce(&mut Self) -> T) -> T {
    pub fn can_wait_for(self, b: u32) -> bool {
    pub fn check_begins(&mut self) -> (Option<u32>, usize) {
    pub fn check_ends(&mut self, (began, outer): (Option<u32>, usize)) {
    pub fn close_run(&mut self, outer: Run) -> Option<Run> {
    pub fn compare(
    pub fn compared_in(&self) -> Option<Cx> {
    pub fn fill(&mut self, b: BlankId, by: Out) {
    pub fn first_open(&mut self, v: Val) -> Option<On> {
    pub fn guarded(
    pub fn guarded_part(
    pub fn guarded_synth(
    pub fn has_failed(&self, g: BlankId) -> bool {
    pub fn has_moved_before(&self, mark: Mark) -> bool {
    pub fn has_moved_outside(&self, watched: usize) -> bool {
    pub fn has_waited_for(&self) -> Vec<BlankId> {
    pub fn is_all_put(&self, cx: Cx) -> bool {
    pub fn is_open(&self, b: BlankId) -> bool {
    pub fn is_read_to_its_end(&mut self, watched: usize) {
    pub fn level_blank(&mut self, at: Place, what: LevelOrigin) -> Level {
    pub fn may_leave(&self) -> bool {
    pub fn may_leave_again(&self) -> bool {
    pub fn moves_outside(&mut self, watched: usize) -> bool {
    pub fn new(cx: Cx, at: Place, late: Late) -> Site {
    pub fn no_check_can_wait(&mut self, b: BlankId) -> bool {
    pub fn nothing_else_is_open(&self) -> bool {
    pub fn nothing_open(&self) -> bool {
    pub fn open_a_guard(&mut self) -> Run {
    pub fn open_in(&mut self, until: &Until) -> Option<On> {
    pub fn origin(&self, b: BlankId) -> &Origin {
    pub fn park(&mut self, problem: Problem, on: &[On], why: Blocked) {
    pub fn park_soon(&mut self, problem: Problem) {
    pub fn part_by_part<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
    pub fn pending(&self, g: BlankId) -> Vec<(Problem, &Site)> {
    pub fn progress(&self) -> u32 {
    pub fn quote_or_name(&mut self, cx: Cx, v: Val, ty: Val, at: Place) -> Tm {
    pub fn role(&self, b: BlankId) -> Role {
    pub fn run_woken(&mut self) -> Res {
    pub fn same(
    pub fn settle(&mut self) -> Res {
    pub fn site(&self) -> &Site {
    pub fn solving_since<T>(&mut self, mark: Mark, f: impl FnOnce(&mut Self) -> T) -> T {
    pub fn stage(&self) -> Stage {
    pub fn stood_for(&mut self, cx: Cx, ty: Val, at: Place, out: Out, waits: Option<Run>) -> Out {
    pub fn tell_as(&mut self, b: BlankId, at: Place, what: BlankOrigin) {
    pub fn tell_level_as(&mut self, p: u32, at: Place, what: LevelOrigin) {
    pub fn tells_its_type(&self, g: BlankId) -> bool {
    pub fn trade(&mut self, room: &mut Room) {
    pub fn type_blank(
    pub fn unread<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
    pub fn wait(
    pub fn wait_seeing(
    pub fn wait_to_fill(
    pub fn waits_for(&self, g: BlankId) -> Option<Vec<On>> {
    pub fn watch(&mut self, call: Mark) -> usize {
    pub fn watch_too<T>(&mut self, watched: usize, f: impl FnOnce(&mut Self) -> T) -> T {
    pub fn will_be_filled(&self, g: BlankId) -> bool {
    pub fn woken_hold(&mut self) -> Res {
    pub in_a_branch: bool,
    pub in_a_let: bool,
    pub in_a_type: bool,
    pub inside: bool,
    pub late: Late,
    pub role: Role,
    pub text: Option<TmId>,
    pub what: BlankOrigin,
    pub(crate) fn built_behind(&self, g: BlankId) -> Option<Out> {
    pub(crate) fn differ_at_small_cost(&mut self, depth: u32, [ty, a, b]: [Val; 3]) -> bool {
    pub(crate) fn differ_for_words(&mut self, pair: unify::Pair) -> bool {
    pub(crate) fn each_part_is_read(&self) -> bool {
    pub(crate) fn first_narrowing(&mut self, g: BlankId) -> bool {
    pub(crate) fn pairs_that_wait_on(&self, b: BlankId) -> Vec<unify::Pair> {
    pub(crate) fn park_levels(&mut self, a: Level, b: Level, on: &[On]) {
    pub(crate) fn waiting_for(&self, it: On) -> Vec<(Option<Problem>, Option<BlankId>)> {
    pub(super) fn unwatched(&mut self, f: impl FnOnce(&mut Self)) {
    queued: bool,
    reads: Reads,
    Ready,
    Refuses,
    RefusesLast,
    repeated: bool,
    repeated: bool,
    Result,
    resumed: u32,
    resumed: Vec<(u32, u32)>,
    resuming: u32,
    Run(Run),
    run: Run,
    run: Run,
    runs: Vec<RunRow>,
    Says(Words),
    sees: Option<Sees>,
    site: Option<Site>,
    site: u32,
    sites: Vec<Site>,
    Solved(On),
    soon: [u32; 2],
    speaks: Speaks,
    stage: Stage,
    stand_in: BlankId,
    StandIn,
    stands_for_it: Vec<BlankId>,
    stood: Option<(BlankId, Out)>,
    Term(Box<Later>),
    texts: Vec<Option<TmId>>,
    tried: [u32; 2],
    tried: Stage,
    tries: u32,
    Types,
    Unify(Problem),
    Unit(BlankId),
    units: u32,
    Unknown,
    unread: bool,
    until: Until,
    waiting: u32,
    Walk,
    walks: u32,
    watched: Vec<(Mark, u32, bool)>,
    watched_from: u32,
    WhenAllHasEnded,
    why: Blocked,
    woken: VecDeque<u32>,
    woken_terms: VecDeque<u32>,
    work: Work,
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
#[cfg(antt_second_reading)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What waits, and what wakes it: problems, the runs that they guard, stand-ins, trials and the horizon.
/// A stretch of checking that answers for the comparisons posted in it.
/// All that is open in what a term goes by, and whether it can work on its text now.
/// How a comparison is told if it fails after it has waited.
/// How far the work on what waits has gone. Each stage allows what the earlier ones do. All that a stage solves is forced.
/// How many blanks, levels, moves, jobs, and holes or lifted definitions there were when a check began.
/// How many calls and checks stand around, and whether a check or `let` does.
/// Lists that are empty.
/// No run: a level equation or a universe guards no term.
/// None: the blank has been left to another wait.
/// On whose account jobs are posted.
/// The last word of a term that waits. The lesser is heard first.
/// What a comparison may do with a blank.
/// What a problem waits for.
/// What a term that waits is told when it is taken up.
/// When a term that waits is taken up.
/// Where a comparison was asked.
/// Where the reading of the text stands, beside its context. A term that has waited goes on as it stood.
const NO_RUN: Run = Run(0);
const NONE: u32 = u32::MAX;
const ROOM_FOR_WORDS: u64 = 1 << 21;
const STAGES: [Stage; 4] = [Stage::Horizon, Stage::One, Stage::Invert, Stage::Last];
enum By {
enum Reads {
enum Work {
impl Account {
impl Default for Waiting {
impl El<'_, '_> {
impl Now {
impl On {
impl Origin {
impl Site {
impl Waiting {
impl Waiting {
mod horizon;
pub enum Late {
pub enum On {
pub enum Role {
pub enum Speaks {
pub enum Stage {
pub enum Until {
pub enum When {
pub struct Now {
pub struct Origin {
pub struct Room(Vec<RunRow>, Vec<Origin>, Vec<News>);
pub struct Run(u32);
pub struct Site {
pub struct Waiting {
pub type Around = (u32, usize, bool);
pub type Sees = std::rc::Rc<dyn Fn(&mut El<'_, '_>) -> (Vec<On>, bool)>;
pub use horizon::{Because, Ending, Ends, Mark, Trial};
struct Account {
struct Began {
struct Job {
struct Later {
struct RunRow {
type Asks = Box<dyn Fn(&mut El<'_, '_>) -> Option<On>>;
type Go = Box<dyn FnOnce(&mut El<'_, '_>, When) -> Res<Option<Out>>>;
type Words = std::rc::Rc<dyn Fn(&mut El<'_, '_>, Why) -> Finding>;
use antt_matches::flip::{Flip, turn};
use antt_tree::finding::parts::ForTheKernel;
use antt_tree::finding::{BlankOrigin, Blocked, CannotInfer, LevelOrigin, Why};
use antt_tree::made::Doing;
use antt_tree::syntax::TmId;
use antt_tree::{Finding, Place};
use antt_values::{At, BlankId, FIRST_BLANK, Frozen, Level, Map, News, Node, Open, Set, Tm, Val};
use crate::unify::{self, Asked, Compared, Problem};
use crate::{Cx, El, Out, Res};
use std::collections::VecDeque;
use std::mem::{replace, take};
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
