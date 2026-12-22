
































































                            && !(con && on(job) == On::Blank(b))
                        (self.role(later.stand_in), self.role(b)) == (Role::Instance, Role::Free)
                        .and_then(|()| el.run_woken());
                        .filter(|&on| self.born_before(mark, on))
                        break;
                        break;
                        it.overdue = Some(at);
                    && it.speaks >= Speaks::Refuses
                    && older(self.w.ons[job.on.0 as usize])
                    && self.waits_in_vain(self.w.ons[job.on.0 as usize], text, Some(cx))
                    (Work::Term(later), On::Blank(b)) => {
                    ..
                    ..
                    _ = (el.take_up(job, Stage::Horizon, When::Ready))
                    _ => false,
                    break;
                    Compared::Held
                    continue 'again;
                    continue;
                    continue;
                    if !matches!(self.compare_pair(pair, site, false)?, Compared::Held) {
                    if !self.a_last_word(mark, Ending::Text, false)? {
                    if let Work::Term(it) = &mut self.w.jobs[k as usize].work {
                    let least = self.least_level(p);
                    let origin = &mut self.w.level_origins[(p - FIRST_BLANK) as usize];
                    let site = self.w.sites[site as usize].clone();
                    NONE
                    None => next = Some(k),
                    on,
                    replace(&mut origin.2, NONE)
                    replace(&mut self.m.row_mut(b).waiting, NONE)
                    return None;
                    self.compare_pair(pair, site.clone(), false)?,
                    self.drop_filling(b);
                    self.m.give_up_blank(b);
                    self.m.give_up_level(p, least);
                    self.w.origins[self.m.row(b).origin as usize].role = Role::Dropped;
                    self.w.origins[self.m.row(b).origin as usize].role = Role::Dropped;
                    site,
                    Some(place) => *least = place.min(*least),
                    Some(self.cause_of(self.w.ons[on.0 as usize]))
                    work.extend(el.waits_for(b).unwrap_or_default());
                    work: Work::Term(it),
                    work: Work::Unify(Problem::Pair(part)),
                    }
                    }
                    }
                    }
                && let Some(&cause) = self.waits_for(b).as_deref().and_then(<[On]>::first)
                && let Some(on) = self.first_open(ty)
                && self.is_open(b)
                && self.m.by_spelling(|m| m.is_read(depth, ty)) != conv::Reads::Yes
                && self.role(b) == Role::StandIn
                && ty.meta()
                (job, list) = self.w.links[list as usize];
                (job.run, job.next) = (outer, replace(&mut row.jobs, k));
                (left, works[at]) = tellers(self, at);
                (own && stands && !self.hangs_on_a_hole(on)).then_some((speaks, k))
                (stood, self.w.texts[job.site as usize]),
                ) {
                ..
                ..
                ..Mark::default()
                .chain(new.map(BlankId));
                .into_iter()
                // (the parts of one comparison ask for its calls once)
                // (η gives no element where an empty type stands)
                _ => break,
                _ => NONE,
                _ => None,
                _ => return None,
                _ => Stage::Last,
                all.insert(all.iter().rposition(before).map_or(0, |k| k + 1), it);
                all.retain(|&job| job >= from);
                blanks: self.m.age(Ok(b)),
                continue;
                continue;
                continue;
                el.m.meter.walk(1);
                else {
                Ends::ALocalSignature => Stage::One,
                Ends::ATry => Stage::Horizon,
                Ends::ForLater | Ends::ItsOwn => Stage::Invert,
                false => why,
                for pair in unify::guessed(self, part, how) {
                if !matches!(
                if let (true, On::Blank(b)) = (seen.insert(on), on) {
                if let Work::Unify(_) = el.w.jobs[job as usize].work {
                if matches!(how, Guess::Calls) && !wholes.insert((whole.depth, whole.a, whole.b)) {
                if self.offer(stage, whose)? {
                if self.role(it.stand_in) == Role::Instance && self.open_in(&it.until).is_some());
                it == job || matches!(self.w.jobs[it as usize].work, Work::Done)
                Job {
                job.why,
                jobs: self.w.jobs[job as usize].posted,
                left
                let (Work::Term(it), on) = (&job.work, self.w.ons[job.on.0 as usize]) else {
                let at = self.w.sites[job.site as usize].at;
                let from = replace(&mut asked, self.w.jobs.len() as u32);
                let goals = self.told.goals_since(trial.told);
                let job = &self.w.jobs[k as usize];
                let Job {
                let job;
                let left = self.drop_its_work(trial);
                let left;
                let own = matches!(self.cause_of(on), On::Blank(b) if b.0 >= before);
                let row = &mut self.w.runs[outer.0 as usize];
                let speaks = if it.mute { Speaks::Refuses } else { it.speaks };
                let speaks = if it.mute { Speaks::Refuses } else { it.speaks };
                let stands = self.role(it.stand_in) == Role::StandIn && it.overdue.is_none();
                let whole = unify::as_it_was_asked(self, part);
                match met[k] {
                met[at] = Some(open.len());
                on,
                On::Blank(b) => {
                On::Blank(b) if self.is_open(b) => {
                On::Level(p) if self.m.level_is_open(p) => {
                open.push(at);
                outer.2 = least.min(outer.2);
                resumed: NONE,
                return (it, ready[it].0 == Speaks::ByWhatIsKnown && speaks.len() > 1);
                return Ok(());
                return Ok(());
                return Ok(true);
                return;
                row.waiting += 1;
                self.give_job_up(job);
                self.open_in_value(self.m.row(b).ty, &mut all);
                self.origin_mut(b).role = Role::Dropped;
                self.post(Work::Unit(b), NO_RUN, &[on], Blocked::TypeNotKnown);
                self.post(Work::Unit(b), NO_RUN, &[on], Blocked::TypeNotKnown);
                self.told.guessed.extend(open);
                self.told.hovers.extend(goals);
                self.told.waited_for.insert(b.0, cause);
                self.w.woken.push_back(k);
                site,
                Some((speaks, _)) if speaks <= Speaks::Refuses => {
                Some((speaks, at.start, job.posted, k))
                Some((Speaks::Refuses, k)) if !now => {
                speaks = upto(Speaks::AfterItsText);
                speaks.retain(|&k| works[k] || ready[0].0 >= Speaks::ByWhatIsKnown);
                true => Ending::TooSoon,
                unify::contract(self);
                unreachable!("a term")
                way.push((left, open.len(), open.len()));
                what,
                work: Work::Term(it),
                work: Work::Term(term),
                Work::Levels(a, b) => Err([a, b]),
                Work::Unify(problem) => Ok(problem),
                |it: &&(Speaks, _, _, u32)| match (&self.w.jobs[it.3 as usize].work, on(it.3)) {
                || it.speaks != Speaks::AsThingsStand
                || why != Ending::Tried && frozen(job)
                || why == Ending::Matched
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
                } = self.w.jobs[job as usize]
                } if (self.lifts.forms_that_wait.iter()).any(|form| form.0 == it.stand_in) => {
                };
                };
                };
            && !(mark.but.0..mark.but.1).contains(&since.min().unwrap_or(job.posted))
            && !resumed.any(|(k, it)| it.0 < mark.jobs && mark.resumed <= k)
            && !self.is_an_applied_blank(ty)
            && let (Speaks::OfItsType, &Until::Head(ty)) = (speaks, &it.until)
            && let Some(text) = self.w.texts[it.site as usize]
            && let Work::Term(it) = &mut self.w.jobs[job as usize].work
            && matches!(self.origin(later.stand_in).what, BlankOrigin::StandIn)
            && self.call_behind(later.stand_in).is_none()
            && self.is_older(mark, on(it))
            && self.w.due[Stage::Walk as usize].iter().any(tells)
            && self.w.jobs[job as usize].posted >= self.w.floor
            && speaks != Speaks::WhenAllHasEnded;
            (before..self.mark().jobs).for_each(|job| self.drop_job(job));
            (el.m.meter).walk(tells.iter().map(|it| it.0.len() as u64).sum());
            (Vec::from_iter((0..tells.len()).rev().filter(told)), works)
            ))
            .clone()
            .collect()
            .filter(|&it| it >= mark.jobs);
            .filter_map(each)
            .find_map(|k| match &self.w.jobs[k as usize] {
            .into_iter()
            .map(|it| it.1.0)
            // (it may yet give a term, which a call that goes by the hypotheses is not to pass over)
            // (it says what that must be)
            // (of a type that is stuck on a blank a term says nothing)
            // (text that is dropped makes no other speak)
            _ = el.run_woken();
            _ => false,
            _ => false,
            _ => Mark::default(),
            _ => None,
            _ => None,
            _ => true,
            _ if it.0 == Speaks::WhenAllHasEnded => why == Ending::Text,
            all.extend((it.0 == Speaks::OfItsType).then_some(on));
            all.for_each(|b| self.its_one_element(b));
            assert!(matches!(it.work, Work::Done) || it.posted >= mark.jobs);
            blanks: self.m.blanks_made()[0],
            but: (0, 0),
            By::Job(job) => return self.give_job_up(job),
            By::Nothing => NONE,
            By::Run(run) => self.w.runs[run.0 as usize].jobs,
            DeclKind::Function { .. } | DeclKind::Open { .. }
            el.w.moved.len()
            el.wake_solved();
            Ending::Joining => it.0 <= Speaks::Refuses,
            Ending::Tried | Ending::Matching => it.0 < Speaks::AfterItsText,
            Ends::AnEntry(why) => Some(why),
            Ends::ItsOwn | Ends::AnEntry(_) => mark,
            Ends::TheText | Ends::TheWhole | Ends::ALocalSignature => Some(Ending::Text),
            faces: self.faces.mark(),
            failed: replace(&mut self.w.failed_before, self.w.failed.len()),
            false => Err(self.in_their_places(Vec::new())),
            false => why,
            floor: replace(&mut self.w.floor, self.w.jobs.len() as u32),
            for job in all {
            for job in el.waiting_since(mark) {
            for pair in unify::arguments_of_calls(self, whole) {
            for stage in stages.filter(|&s| s <= upto) {
            frozen: self.m.freeze(),
            if !all.iter().any(|no| no.at == it.at) {
            if !last.map_or(Ok(false), |why| self.a_last_word(mark, why, laws))? {
            if !text.is_some_and(|t| self.is_a_call_with_lists_alone(t)) {
            if again && !replace(&mut job.queued, true) {
            if job.run == inner {
            if let (Some(outer), true) = (way.last_mut(), least < own) {
            if let Guess::Calls = how {
            if let On::Blank(b) = on
            if let Some(at) = next.take() {
            if let Some(it) = speaks.iter().copied().min_by_key(last) {
            if let Some(k) = left.pop() {
            if let Some(on) = self.shows_a_level(b) {
            if let Work::Done = self.w.jobs[k as usize].work {
            if matches!(&self.w.jobs[job as usize].work, Work::Term(it) if it.speaks >= Speaks::Refuses))
            if progress(self) != before {
            if self.is_open(b)
            if self.is_open(b) {
            if self.w.live == 0 && self.nothing_open() {
            if speaks.is_empty() {
            it => it,
            it @ Job {
            it.mute = true;
            it.speaks == Speaks::Never
            job = ready.iter().filter(leads).min().map_or(job, |it| it.3);
            job @ Job {
            jobs: self.w.jobs.len() as u32,
            left: [self.unifier.left_apart.len(), self.unifier.calls.len()],
            let (all, works) = sees.map(|it| it(el)).unwrap_or_default();
            let (b, sees) = (later.stand_in, later.sees.clone());
            let (before, mut all) = (progress(self), self.waiting_since(Mark::default()));
            let (depth, ty) = (self.m.row(b).cx.depth, self.m.row(b).ty);
            let (left, own, least) = way.last_mut().expect("the first speaks");
            let (own, least) = (*own, *least);
            let again = !matches!(job.work, Work::Term(_));
            let all = self.jobs_under(mark, self.w.due[Stage::Walk as usize].iter().copied());
            let all = take(&mut self.w.frozen_units)
            let at = self.w.sites[self.w.jobs[job as usize].site as usize].at;
            let before = |no: &Finding| no.at.end <= it.at.start || no.at <= it.at;
            let began = self.m.meter.steps();
            let begun = Mark {
            let con = (0..self.tree.tms()).map(TmId::new).any(con);
            let con = |t| self.tree.at(t).start == at.start && matches!(self.tree[t], Text::Con(_));
            let cx = self.w.sites[job.site as usize].cx;
            let it = &self.w.jobs[job as usize];
            let job = &el.w.jobs[ready[at].3 as usize];
            let job = &mut self.w.jobs[k as usize];
            let job = &self.w.jobs[k as usize];
            let last = |&k: &usize| (passes(k), tells[k].1.is_none(), k);
            let laws = ends == Ends::TheWhole && self.unifier.spoke <= mark.jobs;
            let leads =
            let mut all = vec![On::Blank(b)];
            let mut list = match on {
            let mut seen = antt_values::Set::default();
            let mut speaks = upto(Speaks::ByWhatIsKnown);
            let mut stages = STAGES.into_iter().filter(|&s| s <= Stage::Invert);
            let mut work = el.w.ons[job.on.0 as usize..job.on.1 as usize].to_vec();
            let new = replace(&mut self.w.units, self.m.blanks_made()[0])..self.w.units;
            let older = |on| self.is_older(mark, self.cause_of(on));
            let on = self.w.ons[job.on.0 as usize..job.on.1 as usize].to_vec();
            let on = self.w.ons[self.w.jobs[it.3 as usize].on.0 as usize];
            let on = |k: u32| self.w.ons[self.w.jobs[k as usize].on.0 as usize];
            let passes = |k: usize| ready[k].0 >= Speaks::ByWhatIsKnown;
            let ring = open.split_off(own);
            let sees = tells[at].1.clone().filter(|_| job.chosen == NONE);
            let site = self.w.sites[job.site as usize].clone();
            let so = matches!(&work, Work::Term(it)
            let stages = STAGES.into_iter();
            let stood = self.w.runs[job.run.0 as usize].stood.map(|it| it.0);
            let text = self.w.texts.get(job.site as usize).copied().flatten();
            let text = self.w.texts[self.w.jobs[it.3 as usize].site as usize];
            let told = |&k: &usize| k != at && tells[k].0.iter().any(|on| seen.contains(on));
            let upto = match ends {
            let upto = |most| Vec::from_iter(ring.iter().copied().filter(|&k| ready[k].0 <= most));
            let waits = |k: u32| {
            let what = match job.work {
            let work = replace(&mut self.w.jobs[it.3 as usize].work, Work::Done);
            let Work::Term(later) = &self.w.jobs[it.3 as usize].work else {
            levels: self.levels.mark(),
            levels: self.w.level_origins.len() as u32,
            lifts: self.lifts_mark(),
            mark: self.mark(),
            match all.into_iter().filter_map(waits).min() {
            matches: self.matches.mark(),
            more = stages.try_fold(false, |more, stage| Ok(self.offer(stage, mark)? | more));
            next = self.w.jobs[next as usize].next;
            None => self.drop_trial(trial),
            On::Blank(b) => b.0 < mark.blanks,
            On::Blank(b) => self.m.is_frozen(b),
            On::Blank(b) if let By::Job(it) = self.origin(b).by => {
            On::Level(p) => p - FIRST_BLANK < mark.levels,
            On::Level(p) => self.m.level_is_frozen(p),
            read: self.read.mark(),
            replace(&mut self.w.stage, Stage::Horizon),
            resumed: self.w.resumed.len() as u32,
            return (0, false);
            return Err(no);
            return false;
            return Ok(());
            return Ok(());
            return Ok(false);
            return Ok(true);
            return Ok(true);
            return Ok(true);
            ring.iter().for_each(|&k| met[k] = Some(usize::MAX));
            run: self.open_run(Reads::EachPart),
            self.ambient(cx),
            self.did(antt_tree::made::Doing::OneElement, Some(b), began, None);
            self.drop_job(job);
            self.give_job_up(next);
            self.horizon(mark, Ends::ForNow)?;
            self.mark_lost(text);
            self.now.around > 0 || self.now.began.is_some(),
            self.settle()?;
            self.settle_for_words(Mark::default());
            self.take_failures()?;
            self.take_failures()?;
            self.take_up(job, stage, When::Ready)?;
            self.take_up(job, Stage::Walk, When::Last)?;
            self.tree[self.has_the_levels(cx)].kind,
            self.unifier.met.remove(&[met.a, met.b]);
            self.unwatched(|el| unify::give_unit(el, b));
            self.w.ending = match why == Ending::Text && self.older_text_may_tell(begun, job) {
            self.w.failed.push(no);
            self.w.frozen_units.push(b);
            self.w.jobs[it.3 as usize].work = work;
            self.w.stage = Stage::Walk;
            self.w.woken_terms.iter().copied().partition(own);
            so
            Some((
            Some(_) => {
            take(&mut self.w.walks),
            tasks: self.tasks.mark(),
            tells.push((all, sees));
            told: self.told.mark(),
            tried: replace(&mut self.w.tried, self.m.frozen_below()),
            tries: replace(&mut self.w.tries, 1),
            true => Ending::TooSoon,
            true => Ok(()),
            units: replace(&mut self.w.units, self.m.blanks_made()[0]),
            View::App(head, _) => self.m.view(head),
            way.pop();
            while let Some(on) = work.pop() {
            while list != NONE {
            woken: [&mut self.w.woken, &mut self.w.woken_terms].map(take),
            work.extend(all);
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
            } => term.speaks < Speaks::Refuses && !self.covers(mark, it) && !in_hand(on(it)),
            } if !silent(job, it) && self.covers(mark, job) => {
            })
            };
            };
            };
            };
            };
            };
            };
        !self.0
        &mut self,
        &self,
        'again: loop {
        (it.0, it.1)
        (now.around, self.w.checks.len(), now.began.is_some())
        (Option<BlankId>, Option<antt_tree::syntax::TmId>),
        (self.m.meter).walk(self.w.due[Stage::Walk as usize].len() as u64);
        (self.m.meter).walk(self.w.due[Stage::Walk as usize].len() as u64);
        (self.w.failed).extend(no.filter(crate::drive::blames_the_text));
        (self.w.runs[self.w.run.0 as usize].reads, self.w.tries) = (reads, trial.tries);
        (self.w.stage, self.w.units) = outer;
        (self.w.tries, self.w.floor, self.w.units) = (trial.tries, trial.floor, trial.units);
        (self.w.walks, self.w.stage) = outer;
        (self.w.walks, self.w.stage) = outer;
        );
        );
        );
        // (a look-up that waits for no check names what to write; so does a constructor that waits for the same)
        // (blanks that a rule has made and given up again are no progress)
        // (no comparison waits for an argument that is not read)
        // (the arguments of two calls may be calls that wait in their turn)
        // (the look at all that wait, here and for older text)
        // (the rings in the order in which they close: of each term on the way its tellers, and the earliest on the way that it leads to)
        // (what waits for what a trial has frozen waits until the trial is kept)
        [from, to]: [Mark; 2],
        all.any(|k| text(k).is_some_and(|t| self.calls_a_tactic(t)))
        all.into_iter()
        Blocked,
        done
        earlier.append(&mut self.w.woken_terms);
        Err(self.in_their_places(no.each_alone()))
        f: impl FnOnce(&mut Self) -> T,
        failed.retain(|it| !it.is_late() || refused.iter().all(|&no| apart(it.at, no)));
        failed.sort_by_key(|it| it.at);
        first.and_also(all)
        for &on in all {
        for &on in all.iter().filter(|_| self.wording) {
        for (met, _) in self.unifier.calls.drain(from..) {
        for (whole, site) in take(&mut self.told.compared) {
        for b in (mark.blanks..self.mark().blanks).map(BlankId) {
        for how in deeper.into_iter().chain([Guess::Cases, Guess::Places]) {
        for it in failed {
        for it in ready {
        for job in mark.jobs..self.mark().jobs {
        for job in self.jobs_under(mark, now.into_iter()) {
        for k in trial.mark.jobs..self.w.jobs.len() as u32 {
        found
        found
        found.map(drop)
        found.sort_unstable_by_key(|&k| (job(k).posted, k));
        if !((late && self.wording || for_a_hole) && unread && self.w.tries == 0) {
        if goes_on || (function || here.in_a_form) && here.header == 0 {
        if here.header != 0 && self.w.live > 0 {
        if late || before.iter().all(Finding::is_late) {
        if laws && ready.first().is_none_or(refuses) && unify::give_laws(self, mark, false)? {
        if let By::Job(job) = self.origin(b).by
        if let Work::Term(it) = &self.w.jobs[job as usize].work
        if let Work::Term(later) = &it.work
        if ready.is_empty() {
        if ready[0].0 >= Speaks::Refuses || ready.get(1).is_none_or(|it| it.0 >= Speaks::Refuses) {
        if self.guessing && !ready.first().is_some_and(says) && self.guess()? {
        if self.is_open(b) && matches!(self.role(b), Role::Free | Role::Instance) {
        if self.is_open(b) && self.role(b) == Role::Frozen {
        if self.progress() == moves {
        if self.wording && crate::drive::blames_the_text(&no) && !self.m.has_forgotten() {
        if self.wording && speaks == Speaks::Refuses && why == Ending::Text {
        if stage == Stage::One {
        its.unwrap_or(no)
        job.posted >= mark.jobs.max(self.w.floor)
        Left(self.w.live < live)
        left.does_not_count(Because::ItsNoAlone);
        let (before, run) = (self.mark().jobs, replace(&mut self.w.run, NO_RUN));
        let (first, ring) = self.is_told_by_none(&ready);
        let (here, goes_on) = (
        let (inner, outer) = (self.w.run, trial.run);
        let (jobs, terms) = (&self.w.jobs, &mut self.w.due[Stage::Walk as usize]);
        let (mark, live) = (trial.mark, self.w.live);
        let (moves, found) = (self.progress(), self.compare_pair(pair, site, false));
        let (mut asked, deeper, mut wholes) = (0, [Guess::Calls; 8], Set::default());
        let (mut next, mut works) = (Some(0), vec![false; ready.len()]);
        let (mut way, mut open, mut met) = (Vec::new(), Vec::new(), vec![None; ready.len()]);
        let (own, mut earlier): (VecDeque<_>, _) =
        let (reads, trial) = (self.reads(), self.begin_trial());
        let (speaks, .., mut job) = ready[first];
        let [mut woken, mut terms] = trial.woken;
        let age = self.m.age(old.opening());
        let all = self.jobs_under(mark, self.w.due[Stage::Walk as usize].iter().copied());
        let all = self.m.blanks_made()[0];
        let apart = |a: Place, b: Place| a.end <= b.start || b.end <= a.start;
        let at = |k: u32| Some((k, self.w.resumed.get(k as usize)?));
        let before = &self.w.failed[self.w.failed_before..];
        let before = progress(self);
        let before = self.progress();
        let but = (to.jobs, since.jobs);
        let By::Job(job) = self.origin(b).by else {
        let by_choice = |&k: &u32| matches!(&self.w.jobs[k as usize].work, Work::Term(it) if it.speaks == Speaks::AsThingsStand);
        let done = matches!(self.w.jobs[job as usize].work, Work::Done | Work::Unit(_));
        let done = self.horizon_of(mark, ends);
        let done = |k: &mut u32| matches!(jobs[*k as usize].work, Work::Done);
        let each = |&k: &u32| match &jobs[k as usize] {
        let each = |k: u32| {
        let failed = self.w.failed.split_off(self.w.failed_before).into_iter();
        let first = all.remove(0);
        let first = self.w.part_of.get(&old).copied().unwrap_or(old);
        let found = f(self);
        let from = terms.partition_point(|&k| k < mark.jobs);
        let from = trial.left[1].min(self.unifier.calls.len());
        let frozen = |job: &Job| match self.w.ons[job.on.0 as usize] {
        let function = matches!(
        let head = match self.m.view(ty) {
        let heard = |it: &(Speaks, _, _, _)| match why {
        let here = self.what_stands_around();
        let in_hand = |on| match on {
        let it = &self.w.jobs[job as usize];
        let it = &self.w.jobs[job as usize];
        let it = self.w.level_origins[(p - FIRST_BLANK) as usize];
        let job = |k: u32| &self.w.jobs[k as usize];
        let last = match ends {
        let late = no.is_late() && no.also.iter().all(Finding::is_late);
        let left = match its {
        let mark = trial.mark;
        let moved = progress(self) != before;
        let mut all = self.jobs_under(from, from.jobs..to.jobs).into_iter();
        let mut all = take(&mut self.w.due[stage as usize]);
        let mut failed = Vec::from_iter(failed.flat_map(Finding::each_alone));
        let mut found = Vec::from_iter(all.filter(waits));
        let mut more: Res<bool> = Ok(true);
        let mut next = match replace(&mut origin.by, By::Nothing) {
        let mut ready = Vec::from_iter(ready.into_iter().filter(heard));
        let mut resumed = std::iter::successors(at(job.resumed), |it| at(it.1.1));
        let mut tells = Vec::new();
        let now = self.now;
        let now = Vec::from_iter(all.extract_if(.., now));
        let now = |k: &mut u32| self.covers(mark, &self.w.jobs[*k as usize]);
        let on = |it: &Job| self.cause_of(self.w.ons[it.on.0 as usize]);
        let open = Vec::from_iter((0..self.m.blanks_made()[0]).map(BlankId).filter(open));
        let open = |b: &BlankId| self.guessing && self.is_open(*b);
        let origin = &mut self.w.origins[self.m.row(b).origin as usize];
        let outer = (
        let outer = (self.w.stage, replace(&mut self.w.units, all));
        let outer = (take(&mut self.w.walks), self.w.stage);
        let own = |&k: &u32| (from.jobs..to.jobs).contains(&self.w.jobs[k as usize].posted);
        let progress = |el: &mut Self| {
        let ready = Vec::from_iter(terms.iter().filter_map(each));
        let refused = all.iter().chain(&failed).filter(|it| !it.is_late());
        let refused = Vec::from_iter(refused.map(|it| it.at));
        let refuses = |it: &(Speaks, _, _, u32)| {
        let says = |it: &(Speaks, _, _, _)| it.0 == Speaks::OfItsType;
        let silent = |job: &Job, it: &Later| {
        let since = resumed
        let Some((at, before, _)) = self.now.branch.filter(|it| it.2 == here) else {
        let stands = !matches!(why, Ending::Matching | Ending::Joining | Ending::Dropped)
        let tellers = |el: &mut Self, at: usize| {
        let tells = |&k: &u32| match &self.w.jobs[k as usize] {
        let terms = &self.w.due[Stage::Walk as usize][from..];
        let text = |k: u32| *self.w.texts.get(self.w.jobs[k as usize].site as usize)?;
        let trial = self.begin_trial();
        let ty = self.m.former(ty);
        let unit = |&k: &u32| matches!(self.w.jobs[k as usize].work, Work::Unit(_));
        let waits = |&k: &u32| !matches!(job(k).work, Work::Done) && self.covers(mark, job(k));
        let whose = match ends {
        let why = match stands && (ring || self.older_text_may_tell(mark, job)) {
        let work = replace(&mut self.w.jobs[job as usize].work, Work::Done);
        loop {
        Mark {
        mark: Mark,
        match self.w.failed.len() == self.w.failed_before {
        match self.w.part_of.get(&on).copied().unwrap_or(on) {
        matches!(&it.work, Work::Term(it) if it.speaks == Speaks::ByWhatIsKnown)
        matches!(&self.w.jobs[job as usize].work, Work::Term(it) if it.speaks == Speaks::AsThingsStand)
        matches!(head, View::Blank(b, _) if self.role(b) == Role::Free)
        matches!(self.origin(b).by, By::Job(job)
        more?;
        Ok(())
        Ok(moved)
        Ok(self.progress() != before)
        Ok(self.still_waiting(mark).is_empty())
        ready.sort_unstable();
        Result<Problem, [Level; 2]>,
        self.drop_its_work(trial)
        self.drop_job(job);
        self.end_trial(trial);
        self.end_trial(trial);
        self.faces.back_to(trial.faces);
        self.horizon(Mark { but, ..from }, ends)
        self.jobs_under(mark, mark.jobs..self.w.jobs.len() as u32)
        self.levels.back_to(trial.levels);
        self.lifts_back_to(trial.lifts);
        self.m.age(on.opening()) < mark.blanks + mark.levels
        self.m.give_up([mark.blanks, mark.levels]);
        self.m.is_as_old_as(new.opening(), age);
        self.m.meter.walk(1);
        self.m.thaw(trial.frozen);
        self.matches.back_to(trial.matches);
        self.read.back_to(trial.read);
        self.settle()
        self.settle()
        self.settle().map(|()| true)
        self.settle()?;
        self.settle()?;
        self.settle()?;
        self.settle()?;
        self.take_failures()
        self.take_failures()
        self.take_failures()?;
        self.take_up(job, Stage::Walk, When::Last)?;
        self.tasks.back_to(trial.tasks);
        self.told.back_to(trial.told);
        self.told.guessed.extend(open.into_iter().filter(|_| moved));
        self.unifier.left_apart.truncate(trial.left[0]);
        self.unless_it_stops(|el| {
        self.w.due[stage as usize] = all;
        self.w.due[Stage::Walk as usize].iter().any(by_choice)
        self.w.ending
        self.w.ending = why;
        self.w.failed.truncate(self.w.failed_before);
        self.w.failed_before = trial.failed;
        self.w.given_up
        self.w.given_up += usize::from(!done);
        self.w.live -= u32::from(!matches!(work, Work::Done | Work::Unit(_)));
        self.w.live == 0
        self.w.part_of.insert(new, first);
        self.w.run = run;
        self.w.run = trial.run;
        self.w.stage = stage;
        self.w.tried = trial.tried;
        self.w.tries += u32::from(trial.tries != 1);
        self.w.tries == 1
        self.w.tries > 0
        self.w.woken.append(&mut woken);
        self.w.woken.clear();
        self.w.woken_terms = earlier;
        self.w.woken_terms = own;
        self.w.woken_terms.append(&mut terms);
        self.w.woken_terms.clear();
        self.waiting_since(mark)
        self.waiting_since(mark).iter().all(unit)
        self.wake_solved();
        self.wake_solved();
        self.wake_solved();
        self.wake_solved();
        self.wake_solved();
        Site,
        terms.extract_if(from.., done).for_each(drop);
        trial
        trial
        Trial {
        Vec<On>,
        while let Ok(true) = more {
        while next != NONE {
        while self.w.live > 0 && self.a_last_word(mark, Ending::Text, false)? {}
        while self.w.live > 0 {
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
    #[default]
    ) -> T {
    ) -> Vec<(
    )> {
    /// (A recursive call has been read, and is owed.)
    /// `laws`: if there is none, or it is a look-up that still waits, which can only refuse, split blanks take their laws first.
    /// `let` or a form, which go on.
    /// `new` was made for a part of `old`.
    /// A blank at a type with one element is solved; one whose type is open is asked again when that moves.
    /// a look-up's try, in which comparisons alone solve, and invert no eliminator
    /// A pair that holds as it stands, compared for what it may solve. It guards nothing, and its jobs are dropped if nothing was solved.
    /// A part of a type under a face that splits has been read: nothing later tells a term that waits its type, since each branch could
    /// a term that has another in reserve has been read: what could only refuse waits on
    /// A trial of text whose first reading stands: outside a try, what the kernel repeats is left as it was then.
    /// A trial of text whose term, if it is kept, is read as the text around is.
    /// A type in a `data` or `record` declaration or a block's parameters has been read: a term that waits in it has its last word, but in a call, a check, a
    /// All that is forced is solved. At the end of a text the terms that it has posted since the mark have their last words.
    /// another word, which cannot come first, may tell what it goes by
    /// as `Matching`, but only look-ups and forms wait, and no check
    /// Asked first thing by a term that has its last word.
    /// asked.
    /// Drops a job whose work is not undone: the text that waited does not count as read.
    /// each with the terms of those before it. Those that were posted between the two marks, by the call's own text, are not put off.
    /// For the words of a refusal: the comparisons that wait since the mark are given the first means of a horizon. No text is read.
    /// For words: it is told beside the refusal that is under way.
    /// how many terms had been taken up
    /// In the run for words comparisons that have failed in a body that nothing reads wait for those of the other bodies. So does, in any
    /// In the run for words: the trial's refusal, if that is told in place of `no`. Then the blanks and items stay that it may name.
    /// In the run that finds what would fit the blanks that are left open: one guess. `true`: it has solved something.
    /// Inside a trial whose refusal may be dropped.
    /// Inside a trial, but not in a second reading that began outside one.
    /// its entry is to be bound over its blanks
    /// its text has ended
    /// jobs that were posted since, and do not count
    /// later text may, and nothing is asked here: a signature that another follows
    /// later text may, but what is asked here cannot wait
    /// left out where its place overlaps a refusal's.
    /// Merges the failures since `failed_before` into `all` in the order of the text, one for a place. A comparison that failed late is
    /// nothing is taken from the trial but a refusal
    /// nothing later can decide them
    /// nothing later can decide them, and nothing is tried past the one element of a type: the signature of a `where` function
    /// nothing later can decide those of an entry of a tactic's list, though the text around it goes on
    /// Nothing of it stays.
    /// Of these, the first goes after each that may tell what it sees: by its term, or, unless it is a call with lists alone, by what is open in its type. One that could only
    /// refuse hands that on to what it waits for. In a ring a call that matches speaks first; `true`: all go by the hypotheses, so none can.
    /// run, the first call that is refused `for_a_hole` in a case: the later cases' holes are met.
    /// Some term that waits can be read as things stand.
    /// Something older than the mark for which a form since then waits.
    /// Takes the comparisons that have failed, as one refusal in the order of the text.
    /// tell another. `now`: it refuses at once.
    /// The comparisons that still wait: what (`Err`: two levels), where, why, for what, what stands for their run's term, and whose rule
    /// the entry's call is not made, or has given no term
    /// the entry's tactic has found all that it will
    /// the entry's tactic is about to match it: what could only refuse waits for that
    /// The first term that waits, of those posted since the mark, has its last word. `false`: there is none.
    /// The horizon of what was posted between the first two marks, or since the third.
    /// The job is a call that goes by the hypotheses and waits for something older than the mark, and so does a term that may still speak and does not wait for the
    /// The job is never taken up.
    /// The job was posted by text that has been read since the mark, and was not waiting then.
    /// The jobs among `all` that wait and that the mark covers, in the order of posting.
    /// The refusal that ends the run, among the comparisons that have failed, or that fail if they are taken up now.
    /// the same at the end of a signature, a body or a clause, from which no term goes on
    /// the same text is read, or the same pair is compared, outside the trial
    /// The term for which it stands can be read as things stand.
    /// The term that is to fill the blank, if it still waits, has its last word.
    /// The terms that have been woken so far are taken up after `f`: calls that one solution wakes are made in turn,
    /// These are open, and nothing that stays names them: they are gone, with what waits for them and what would have filled them.
    /// what is asked here can wait: only what the text itself has posted is given more means
    /// what is taken from it goes to the kernel
    /// What the trial has made and solved stays. What still waits in it guards the run around, and is run again.
    /// What waits is given the means of this stage. `true`: something was solved.
    /// What was to fill the blank is not done.
    /// Whether it was made before the mark, or for a part of one that was: the text since the mark has not left it open.
    /// Whether the blank or level was made before the mark, or one that was has come to name it.
    /// Whether the comparisons since the mark hold with the means of a text that goes on. No blank is given its one element.
    /// work in hand.
    /// Work that is kept or dropped whole. Until then no older blank or level is solved.
    ALocalSignature,
    AnEntry(Ending),
    AskedAgain,
    ATry,
    Bound,
    but: (u32, u32),
    Dropped,
    faces: usize,
    failed: usize,
    floor: u32,
    fn covers(&self, mark: Mark, job: &Job) -> bool {
    fn drop_its_work(&mut self, trial: Trial) -> Left {
    fn drop_job(&mut self, job: u32) {
    fn end_trial(&mut self, trial: Trial) {
    fn give_job_up(&mut self, job: u32) {
    fn horizon_of(&mut self, mark: Mark, ends: Ends) -> Res {
    fn in_their_places(&mut self, mut all: Vec<Finding>) -> Finding {
    fn is_told_by_none(&mut self, ready: &[(Speaks, u32, u32, u32)]) -> (usize, bool) {
    fn jobs_under(&self, mark: Mark, all: impl Iterator<Item = u32>) -> Vec<u32> {
    fn offer(&mut self, stage: Stage, mark: Mark) -> Res<bool> {
    fn older_text_may_tell(&self, mark: Mark, job: u32) -> bool {
    fn waiting_since(&self, mark: Mark) -> Vec<u32> {
    ForLater,
    ForNow,
    frozen: Frozen,
    ItsNoAlone,
    ItsOwn,
    Joining,
    left: [usize; 2],
    levels: [usize; 4],
    lifts: crate::lift::Mark,
    mark: Mark,
    Matched,
    matches: [usize; 7],
    Matching,
    pub blanks: u32,
    pub fn a_call_waits_between(&self, from: Mark, to: Mark) -> bool {
    pub fn a_form_waits_for(&self, mark: Mark) -> Option<On> {
    pub fn a_last_word(&mut self, mark: Mark, why: Ending, laws: bool) -> Res<bool> {
    pub fn a_term_waits_by_choice(&self) -> bool {
    pub fn before_the_woken<T>(
    pub fn begin_second_reading(&mut self) -> Trial {
    pub fn begin_trial(&mut self) -> Trial {
    pub fn begin_trial_in_place(&mut self) -> Trial {
    pub fn born_before(&self, mark: Mark, on: On) -> bool {
    pub fn can_only_refuse(&self, b: BlankId) -> bool {
    pub fn compare_to_solve(&mut self, pair: unify::Pair, site: Site) -> Res {
    pub fn does_not_count(self, _: Because) {}
    pub fn drop_filling(&mut self, b: BlankId) {
    pub fn drop_trial(&mut self, trial: Trial) -> Left {
    pub fn ending(&self) -> Ending {
    pub fn give_up(&mut self, all: &[On]) {
    pub fn guess(&mut self) -> Res<bool> {
    pub fn hold_with_all_means(&mut self, mark: Mark) -> Res<bool> {
    pub fn horizon(&mut self, mark: Mark, ends: Ends) -> Res {
    pub fn horizon_between(&mut self, [from, to, since]: [Mark; 3], ends: Ends) -> Res {
    pub fn inherit_age(&mut self, new: On, old: On) {
    pub fn is_an_applied_blank(&mut self, ty: Val) -> bool {
    pub fn is_in_a_try(&self) -> bool {
    pub fn is_nothing(&self) -> bool {
    pub fn is_older(&self, mark: Mark, on: On) -> bool {
    pub fn is_trying(&self) -> bool {
    pub fn its_last_word(&mut self, b: BlankId, why: Ending) -> Res {
    pub fn jobs_given_up(&self) -> usize {
    pub fn keep_trial(&mut self, trial: Trial) -> Res {
    pub fn level_origin(&self, p: u32) -> (Place, LevelOrigin) {
    pub fn mark(&self) -> Mark {
    pub fn nothing_waits(&self) -> bool {
    pub fn nothing_waits_since(&self, mark: Mark) -> bool {
    pub fn part_ends(&mut self, mark: Mark, now: bool) -> Res {
    pub fn refusal_of(&mut self, trial: Trial, its: Option<Finding>, no: Finding) -> Finding {
    pub fn still_waiting(
    pub fn type_ends(&mut self, cx: Cx, mark: Mark) -> Res {
    pub fn waits_by_choice(&self, b: BlankId) -> bool {
    pub fn what_stands_around(&self) -> Around {
    pub levels: u32,
    pub(crate) fn fails_too(&mut self, no: Option<Finding>) {
    pub(crate) fn its_one_element(&mut self, b: BlankId) {
    pub(crate) fn reads_on_past(&mut self, no: Finding, unread: bool, for_a_hole: bool) -> Res {
    pub(crate) fn settle_for_words(&mut self, mark: Mark) {
    pub(crate) fn take_failures(&mut self) -> Res {
    pub(crate) fn with_what_failed(&mut self, no: Finding) -> Res {
    pub(super) jobs: u32,
    pub(super) resumed: u32,
    read: [usize; 2],
    run: Run,
    tasks: [usize; 5],
    Text,
    TheKernelIsAsked,
    TheText,
    TheWhole,
    told: crate::told::Mark,
    TooSoon,
    Tried,
    tried: [u32; 2],
    tries: u32,
    units: u32,
    woken: [VecDeque<u32>; 2],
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
#[derive(Clone, Copy, Default, PartialEq)]
#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[must_use]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The end of a text, and work that is kept or dropped whole.
/// How much had been made at some point.
/// What a horizon does with terms that still wait.
/// Whether a comparison or a term still waited in a trial when it was dropped. Then the trial's yes is no yes.
/// Why a term has its last word.
/// Why it does not count what a trial has left.
impl El<'_, '_> {
impl Left {
pub enum Because {
pub enum Ending {
pub enum Ends {
pub struct Left(bool);
pub struct Mark {
pub struct Trial {
use antt_tree::syntax::DeclKind;
use antt_tree::syntax::Tm as Text;
use antt_values::conv;
use antt_values::{Set, View};
use crate::unify::Guess;
use super::*;
}
}
}
}
}
}
}
