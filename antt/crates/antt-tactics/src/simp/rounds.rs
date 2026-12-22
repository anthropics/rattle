
















































                        break None;
                    (self.give_up_at, self.gave_up, self.kept.overrun) = (outer, false, false);
                    (start, late) = (Some(self.stood(&run)), Late::within(outer));
                    _ => None,
                    by: Evidence::Line { line, back },
                    by: Evidence::Map(it.map),
                    fired: it.fired,
                    fired: walked.fired,
                    if !self.goes_on(tc, (cx, &mut run, &mut late), (plan, may), &mut seen) {
                    left: it.left,
                    left: walked.left(tc, over),
                    let it = start.take().expect("the call's own rounds");
                    return Ok(other);
                    run = self.back_to(it);
                    seen.begun_again_for_eta.extend(held);
                    self.rounds.eta_first.0.extend(&held);
                    self.rounds.second = plan.held;
                    self.rounds.wanted = wanted.or(self.rounds.wanted);
                    self.told.refused.get_or_insert(no);
                    Sort::Kan(l) => Some(l),
                    ways: it.ways,
                    ways: Vec::new(),
                    written: None,
                    written: Some((over, line)),
                    }
                ..63 => m.terms.mask(t) >> x & 1 == 1,
                ..Means::default()
                ..Means::default()
                _ => m.terms.far(t).is_none_or(listed),
                _ => self.by_paths(tc, cx, run, plan, round)?,
                _ if self.is_stopped() => break None,
                applied: false,
                break None;
                cases: plan.late && !plan.skips_cases,
                computed: !self.rewrites && outer.on.computed,
                computed: plan.late,
                continue;
                continue;
                Err(Went::Rest)
                false => [one, zero],
                false => outer.second,
                held: plan.late,
                held: self.rewrites,
                if self.rounds.depth == 0 {
                let (line, back) = (walked.body, round == Round::Marked);
                level = match self.m.sort_of(cx.depth, it.left) {
                None => Err(Went::Rest),
                Ok(Made {
                other => {
                parts: !self.rewrites && outer.on.parts,
                parts: plan.parts,
                parts: wanted.parts && matches!(went, Went::Rest),
                Round::Iff => self.by_functions(tc, cx, run, plan)?,
                run.closes(tc, cx);
                run.refused = true;
                self.gives_up();
                self.reads_late();
                Some(Err(no)) => Err(Went::Short(Short::Refused(no))),
                Some(Ok(it)) => Ok(Made {
                true => [zero, one],
                true => self.late.as_ref().is_none_or(|it| it.on),
                wanted = wanted.or(had);
                Went::ByEta(held) => {
                Went::On => went = Went::On,
                Went::On => {}
                Went::Rest => run.rested[k] = Some((now, self.rounds.wanted)),
                Went::Rest => {
                Went::Short(it) => break Some(it),
                }
                }
                }
                }
                })
                }),
                };
            ("in_a_condition", Part::Flag(inner)),
            ("last", Part::List(last.iter().map(written).collect())),
            ("rounds", Part::Number(rounds as i128)),
            ("whole", whole),
            (applied.iter().chain([&it.equation])).for_each(|&n| self.applied[n] = true);
            (now.on.applied, now.second, now.only_those) = (true, may.second, false);
            (now.on.parts, now.second, now.only_those) = (true, true, false);
            (now.second, now.only_those) = (true, true);
            (run.by_eta.1, run.rested) = (true, [None; 3]);
            (self.gave_up, self.spent) = (false, false);
            (short, seen.stopped) = (None, late.stage);
            ..Late::default()
            ..Means::default()
            ..Plan::default()
            ..Rounds::default()
            ..self.rounds.wanted
            // (a search may have used givens of its own, which it has taken off again)
            // (anew, if a condition's rounds were cut short of it)
            // (of a try the call asks this itself, within a bound)
            // (the rest may be owed to the steps for η, which have run out: they are granted once more)
            _ => Part::Word(whole),
            applied: now.wanted.applied && now.only_those,
            applied: self.applied || other.applied,
            began: tc.steps(),
            by_eta: Default::default(),
            carried(self, it.by, (false, None), (term, 0))
            cases: self.cases || other.cases,
            closed: None,
            closes: !self.rewrites,
            computed: self.computed || other.computed,
            crate::iff::applied(tc, f, term, !home)
            crate::rw::coerced(tc, level, [r, s, line, term])
            cut: self.cut.clone(),
            Err((no, false)) => {
            Err((no, true)) => Err(Went::Short(Short::Refused(no))),
            eta_first: (plan.alone.clone(), !plan.alone.is_empty()),
            false => std::mem::take(&mut run.by_eta.0),
            goal,
            goal: run.goal,
            held: self.held || other.held,
            if !plan.is_a_try(tc) {
            if idle || self.is_stopped() {
            if let (Evidence::Map(_), Some(_), true) = (it.by, level, k + 1 < turns.len()) {
            if let Some((_, had)) = run.rested[k].filter(|it| it.0 == now) {
            if self.rewrites {
            if tc.steps() > self.give_up_at {
            iff: false,
            iff: true,
            late.before = Some(self.stood(run));
            lent.for_each(|it| it.filled.set(true));
            let [applied, filled] = &it.by.served;
            let [r, s] = match home == back {
            let [zero, one] = [Node::Zero, Node::One].map(|end| tc.mk(end));
            let f = tc.m.shift(f, more);
            let idle = round == Round::Iff && !may.iff || !self.has.equations.has(round);
            let k = round as usize;
            let lent = (filled.iter().chain(&it.by.used)).filter_map(|&n| self.has.givens.get(n));
            let line = tc.m.shifted(line, more, 1);
            let made = match round {
            let now = (self.rounds.second, self.rounds.only_those, self.rounds.on);
            levels.push(level);
            line: tc.m.assume(cx, Val::INTERVAL).0,
            marks: self.marks(),
            match crate::iff::round(tc, self, (cx, goal), plan.forward)? {
            match made.map_or_else(|it| it, |it| self.stands(tc, (cx, round), run, plan, it)) {
            match self.pass(tc, cx, &mut run, plan, may)? {
            next.cases = true;
            next.computed = again;
            next.held = !self.rewrites || tc.matcher.last_try.asked();
            not_inside: plan.not_inside,
            Ok(_) if self.is_stopped() => Err(Went::Rest),
            Ok(walked) => {
            on: self.rounds.on,
            outer,
            Part::Form("simp-rounds", it) if inner => it[0].1.clone(),
            parts: (run.rested.iter().flatten()).any(|it| it.1.parts),
            parts: seen.wanted.parts,
            parts: self.parts || other.parts,
            parts_matter: plan.closes || plan.parts || tc.seeks_advice(),
            refused: false,
            rested: [None; 3],
            return endless.map_or(Went::On, |it| Went::Short(Short::Endless(it)));
            return false;
            return false;
            return false;
            return Ok(Err(Went::Rest));
            return true;
            return true;
            return true;
            return true;
            return Went::ByEta(held);
            return Went::Short(Short::Rounds);
            round,
            run = self.before_the_late_stages(tc, before);
            run: run.clone(),
            second: match self.rewrites {
            second: true,
            seen.closed = run.closed.flatten();
            self.give_up_at = self.give_up_at.min(plan.a_try_until);
            self.kept.overrun |= std::mem::take(&mut self.gave_up);
            self.kept.places = Default::default();
            self.limits_a_try(tc, plan);
            self.rounds.left_open = true;
            self.rounds.may_differ(self.rounds.trying);
            self.rounds.wanted = Means {
            self.tells_what_it_does(tc, plan.whole, 0, &[]);
            self.told.left_alone.clear();
            tc.counts_anew();
            term = carried(self, it.by, (true, level), (term, more));
            told: self.told.clone(),
            true => by_eta.clone(),
            turns: Vec::new(),
            wanted = wanted.or(self.rounds.wanted);
            wanted: self.rounds.wanted,
            watch: Watch::default(),
            whole: "the goal",
            wider: Means {
            wider: Means {
            written: None,
            || match x {
            }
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
            },
            },
            },
            },
            };
            };
            };
        !self.only_those || self.differ.1 || self.differ.0.contains(&n)
        !self.wanted.parts && (self.parts_matter || !self.rewritten)
        && (m.terms.rooted(t)
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (cx, round): (Cx, Round),
        (cx, run, late): (Cx, &mut Run, &mut Late),
        (cx, ty): (Cx, Val),
        (late.stage, late.begun, run.rested) = (next, Some(run.turns.len()), [None; 3]);
        (mut term, more): (Tm, u32),
        (now.on.cases, now.on.computed, now.on.held) = (!next.held, next.computed, next.held);
        (now.second, now.only_those) = (may.second, false);
        (plan, may): (&Plan, &May),
        (run.goal, run.written, run.rested, run.closed) = (left, made.written, [None; 3], None);
        (self.closed.get_or_insert_with(|| tc.refl(cx, goal))).is_some()
        (self.cut, self.kept.overrun) = (cut, false);
        (self.kept.places, self.kept.overrun) = Default::default();
        (self.on.parts, self.met_eta) = (false, false);
        (self.rewritten || self.eta_first.1 && !first) && self.eta_first.0.contains(&n)
        (self.rounds.eta_first, self.rounds.rewritten) = (outer.eta_first.clone(), outer.rewritten);
        (self.rounds.on, self.rounds.wanted) = (it.on, it.wanted);
        (self.rounds.on.held, self.rounds.second) = (plan.held, plan.held);
        (self.second, self.left_open, self.only_those) = (false, false, false);
        (self.told, self.cut) = (it.told, it.cut);
        (tc.doing, self.give_up_at) = (doing, give_up_at);
        (tc.matcher.cut_short).update(|was| was || badly || self.is_stopped());
        (turns.iter()).fold(term, |term, it| {
        )
        *wanted = self.rounds.depth == 0 && (*wanted || computed);
        // (a variable that the last line names counts as named, also if what is left does not name it)
        // A late stage comes only where the call would be refused, and on a share of steps.
        // An equation that runs on by η is not refused but held back: from the start, or from here if what is left converts with what stood.
        ];
        add_new(&mut run.by_eta.0, by_eta.iter().copied());
        add_new(&mut self.differ.0, equation);
        back: bool,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        Evidence::Line { line, back } => {
        Evidence::Map(f) => {
        for (it, level) in turns.iter().zip(levels).rev() {
        for (k, it) in turns.iter().enumerate() {
        for it in fired {
        for round in [Round::Unmarked, Round::Marked, Round::Iff] {
        if !(top && due && !run.by_eta.0.is_empty()) {
        if !now.second && now.left_open && may.second {
        if (now.met_eta || parts) && plan.closes && rewritten && run.closes(tc, cx) {
        if by_eta.is_empty() || tc.a_look(IN_THE_CASES, same) != Some(true) {
        if inner.left_open && !may.second {
        if late.before.is_none() {
        if let Some(before) = late.before.filter(|_| badly) {
        if may.cases && (wanted.cases || wanted.applied) && !(on.cases || on.held) {
        if now.wanted.applied && !now.on.applied && late.begun == Some(run.turns.len()) {
        if parts {
        if plan.is_a_try(tc) {
        if run.turns.len() >= self.most_rounds {
        if self.gave_up && tc.steps() <= self.give_up_at {
        if tc.steps() <= late.outer {
        if top && !run.by_eta.0.is_empty() && !run.by_eta.1 && !tc.is_still_paid(Costly::ByEta) {
        if top && plan.closes && short.is_none() && !(self.gave_up || run.turns.is_empty()) {
        if top && rewritten && (!plan.closes || run.closes(tc, cx)) {
        if top && self.rounds.on.held && run.turns.is_empty() {
        if top {
        it.run
        Late {
        late.computed += u32::from(next.computed);
        let (by, left, fired) = (made.by, made.left, &made.fired);
        let (computed, cut) = (self.rounds.wanted.computed, std::mem::take(&mut self.cut));
        let (doing, give_up_at) = (tc.doing.clone(), self.give_up_at);
        let (Evidence::Line { line: evidence, .. } | Evidence::Map(evidence)) = by;
        let (mut run, mut seen) = (Run::over(ty), Seen::default());
        let (mut went, now) = (Went::Rest, &mut self.rounds);
        let (on, wanted, may) = (self.rounds.on, self.rounds.wanted, may.wider);
        let (top, now) = (self.rounds.depth == 0, &mut self.rounds);
        let (top, outer) = (self.rounds.depth == 0, self.give_up_at);
        let (was, top) = (run.goal, self.rounds.depth == 0);
        let a_try = plan.is_a_try(tc);
        let again = late.computed <= AGAIN;
        let badly = short.is_some() || self.gave_up || self.kept.overrun;
        let by_eta = once(fired.iter().filter(free).map(|it| it.equation));
        let came = self.run(tc, (cx, ty), &plan, &may);
        let due = endless.is_some() || run.by_eta.1 && !by_eta.is_empty();
        let endless = (run.watch).after(tc, self, (cx, round), evidence, (fired, made.ways));
        let fields = vec![
        let fits = self.left.1;
        let free = |it: &&Fired| it.by.by_eta && !self.rounds.eta_first.0.contains(&it.equation);
        let goal = (run.written).map_or(run.goal, |(over, line)| over.at_its_end(tc, line));
        let goal = self.goal;
        let held = match endless.is_some() && !by_eta.is_empty() {
        let inner = self.rounds.depth > 0 && !self.rewrites;
        let inner = std::mem::replace(&mut self.rounds, outer);
        let last = once(fired.iter().map(|it| it.equation));
        let may = May {
        let may = May {
        let mut late = Late::within(outer);
        let mut levels = Vec::new();
        let mut next = Means::default();
        let mut short = loop {
        let mut start = top.then(|| self.stood(&run));
        let mut wanted = Means {
        let now = &mut self.rounds;
        let outer = std::mem::take(&mut self.rounds);
        let over = Over {
        let parts = may.wider.parts && now.wanted.parts && !now.on.parts;
        let past = self.gave_up || tc.steps() > self.give_up_at;
        let plan = Plan {
        let rewritten = !run.turns.is_empty();
        let run = self.back_to(before);
        let same = |tc: &mut Tc| tc.m.conv_ty(cx.depth as usize, was, left);
        let Some(first) = self.walk(tc, over, &Again::default())? else {
        let Some(next) = self.next_stage(tc, run, (may, again)).filter(|_| !a_try) else {
        let wanted = &mut self.rounds.wanted.computed;
        let whole = match &tc.doing {
        let written = |&n: &usize| self.listed_as(n).written();
        line: Tm,
        made: Made,
        may: &May,
        Means {
        mut level: Option<Level>,
        Ok(
        Ok((short.map_or(Ok((run.turns, run.goal)), Err), seen))
        Ok(came?.0)
        Ok(match self.typed(tc, over, first, fits)? {
        Ok(went)
        plan: &Plan,
        plan: &Plan,
        plan: &Plan,
        plan: &Plan,
        round: Round,
        run
        Run {
        run.by_eta.0.retain(|n| !held.contains(n));
        run.turns.push(Turn { by, left });
        run.watch = Watch::default();
        run: &mut Run,
        run: &mut Run,
        run: &Run,
        seen.begun_again_for_eta.clone_from(&plan.alone);
        seen.kept_the_calls = top && self.rounds.on.held && !run.turns.is_empty();
        seen.wanted = Means {
        seen.wanted.parts |= now.wanted.parts;
        seen: &mut Seen,
        self.differ = Default::default();
        self.differ.1 |= equation.is_none();
        self.give_up_at = (late.outer).min(tc.steps().saturating_add(IN_THE_CASES));
        self.give_up_at = outer;
        self.limits_a_try(tc, plan);
        self.limits_a_try(tc, plan);
        self.not_inside.is_some() && tc.matcher.lacked > 0
        self.put_marks(it.marks);
        self.rewritten |= self.depth == 0;
        self.rounds = Rounds {
        self.rounds.anew();
        self.rounds.anew();
        self.rounds.depth = outer.depth + 1;
        self.rounds.eta_first.0.extend(held);
        self.rounds.parts_matter = outer.parts_matter || !outer.rewritten;
        self.rounds.rewritten &= self.rounds.depth > 0 || !it.run.turns.is_empty();
        self.rounds.root = Some(cx);
        self.rounds.root = Some(over.line);
        self.rounds.wanted = wanted;
        self.rounds.wanted.computed |= inner.wanted.computed;
        self.rounds.wanted.parts |= inner.wanted.parts;
        self.run(tc, it, plan, &may)
        self.tells_what_it_does(tc, plan.whole, run.turns.len(), &last);
        Some(next).filter(|it| *it != Means::default())
        Stood {
        tc.doing = Part::Form("simp-rounds", fields);
        tc.m.meter.probe();
        tc.spend(A_TURN);
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        term
        true
        turns: &[Turn],
        Went::On
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if may.computed && wanted.computed && !on.held && (!on.computed || past) {
        } else if may.held && !on.held && run.refused && run.turns.is_empty() {
        })
        })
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
    (home, level): (bool, Option<Level>),
    (term, more): (Tm, u32),
    ) -> bool {
    ) -> Res<(Came, Seen)> {
    ) -> Res<Result<Made, Went>> {
    ) -> Res<Result<Made, Went>> {
    ) -> Tm {
    ) -> Went {
    /// `again`: the stage of computed calls may begin once more.
    /// `at h`: the evidence leads from what stood to what is left
    /// `first`: the round has rewritten no other place yet.
    /// `give_up_at` outside them
    /// `Rules::most_rounds` are made, and another would rewrite
    /// a `Part::Kernel`, for the fields `refusal` and `line`
    /// a bare `simp L`, which serves only if the constant path closes what is left
    /// A line of types under its dimension. What stood is at 0, or, `back`, at 1.
    /// A look-up has been left out for `not_inside`. Then no late stage begins.
    /// A round of each kind, each over what the one before has left.
    /// a round was refused at all its places
    /// After a round that has rewritten something, the plain places come first again.
    /// an applied variable of a lemma fits
    /// as `walk::How` has it
    /// At rest: turns on the next means, if one is due.
    /// by the call's own rounds
    /// calls are read as they are written
    /// calls are read as they are written from the start
    /// calls are read as they compute
    /// Carries a term of what the rounds left back to the type of `cx` at which they began. The term comes with the number of variables
    /// for each kind of round, the reading in which it has found nothing in `goal`, and what it wanted
    /// For the words of a call that breaks off.
    /// function parts follow the reading under binders
    /// functions that are applied further are places
    /// how many rounds are paused around these
    /// how often the stage of computed calls has begun
    /// it is one of ↔ steps
    /// It is to be found out whether function parts are wanted.
    /// Keeps the round, marks what has served in it, and looks whether the rounds go on for ever.
    /// Of a step by a path: the term that stands at the place in the line, and what replaces it in the goal that is left.
    /// of an ↔ step: the place around it, by its number among the ways of the round; past their end if there is none
    /// only those are tried, since the others have just been tried at the same places
    /// Passes, until one rewrites nothing and no further means is due.
    /// Rounds by paths over `ty`, for a side condition or for `search`. The rounds around them learn which means were wanted.
    /// something has fitted by η since the last rewrite
    /// that it has beyond `cx`, and so has the result. `level`: that of the first type, for `rw::coerced`.
    /// The call's own rounds over the type `ty` of `cx`.
    /// the calls as written gave a rewrite
    /// the cases of stuck eliminators are entered
    /// the constant path for `goal`, if that was asked
    /// the context of the type that the round rewrites, with the round's dimension if it goes by paths
    /// the count of steps past which rounds that are a try give up
    /// the equation whose arguments are being filled
    /// the equations for whose fits by η the rounds were begun again
    /// the equations of the round, each once
    /// the equations that [`Rounds::may_differ`] has named since the last rewrite, and whether it has named all
    /// the equations that fit by η only before the first rewrite, and whether at one place alone
    /// the equations that were applied by η and are not held back; whether the steps for η have been granted a second time
    /// The first of the late stages that is wanted and may come.
    /// the last round's line, if it went by paths
    /// the late stage that was stopped and undone
    /// the late stages may follow, with or without that of the cases
    /// the means that were wanted at the last rest; function parts, at any rest
    /// the one in progress, and how many turns stood when it began
    /// The other way, by rounds that were made `forward`.
    /// The reading under binders is on; it was wanted while it was off. The search for a side condition goes by these too.
    /// The reading under binders is to try this equation again; `None`: all of them.
    /// the rounds are to begin again, with these held back
    /// The share of a try holds from the first look-up that is left out.
    /// the wider means that are on, and those that were wanted
    /// these fit by η only before the first rewrite, and at the first place of such a round
    /// under `Plan::closes`, if something was rewritten: the constant path for what is left
    /// Undoes late stages that have not ended well. The searches that they cut short are still told.
    /// what `tc.doing` calls the type
    /// what stood before the first
    /// whether function parts are wanted is of interest also after a rewrite
    before: Option<Stood>,
    begun: Option<usize>,
    by: Evidence,
    by: Evidence,
    by: Evidence,
    by_eta: (Vec<usize>, bool),
    ByEta(Vec<usize>),
    closed: Option<Option<Tm>>,
    computed: u32,
    cut: Vec<(bool, Option<usize>)>,
    differ: (Vec<usize>, bool),
    Endless(Endless),
    eta_first: (Vec<usize>, bool),
    fired: Vec<Fired>,
    fn anew(&mut self) {
    fn back_to(&mut self, it: Stood) -> Run {
    fn before_the_late_stages(&mut self, tc: &mut Tc, before: Stood) -> Run {
    fn by_functions(
    fn by_paths(
    fn carried_back(
    fn carried_back(&mut self, cx: Cx, turns: &[Turn], level: Option<Level>, _: (Tm, u32)) -> Tm;
    fn carried_on(&mut self, turns: &[Turn], term: Tm) -> Tm {
    fn carried_on(&mut self, turns: &[Turn], term: Tm) -> Tm;
    fn closes(&mut self, tc: &mut Tc, cx: Cx) -> bool {
    fn goes_on(
    fn is_a_try(&self, tc: &Tc) -> bool {
    fn limits_a_try(&mut self, tc: &Tc, plan: &Plan) {
    fn next_stage(&mut self, tc: &mut Tc, run: &Run, (may, again): (&May, bool)) -> Option<Means> {
    fn or(self, other: Means) -> Means {
    fn over(goal: Val) -> Run {
    fn pass(&mut self, tc: &mut Tc, cx: Cx, run: &mut Run, plan: &Plan, may: &May) -> Res<Went> {
    fn run(
    fn stands(
    fn stood(&self, run: &Run) -> Stood {
    fn tells_what_it_does(&self, tc: &mut Tc, whole: &'static str, rounds: usize, last: &[usize]) {
    fn within(outer: u64) -> Late {
    goal: Val,
    iff: bool,
    left: Val,
    left: Val,
    let listed = |far: &[u32]| far.binary_search(&x).is_ok();
    Line {
    Map(Tm),
    marks: Marks,
    match by {
    On,
    on: Means,
    only_those: bool,
    outer: u64,
    parts_matter: bool,
    pub a_function: bool,
    pub a_try_until: u64,
    pub alone: Vec<usize>,
    pub applied: bool,
    pub around: usize,
    pub at: Place,
    pub begun_again_for_eta: Vec<usize>,
    pub by: Instance,
    pub by: Vec<usize>,
    pub cases: bool,
    pub closed: Option<Tm>,
    pub closes: bool,
    pub computed: bool,
    pub end: Tm,
    pub equation: usize,
    pub fn may_differ(&mut self, equation: Option<usize>) {
    pub fn rounds_of_their_own(&mut self, tc: &mut Tc, cx: Cx, ty: Val) -> Res<Came> {
    pub forward: bool,
    pub held: bool,
    pub held: bool,
    pub kept_the_calls: bool,
    pub kernel: Part,
    pub late: bool,
    pub left_open: bool,
    pub not_inside: Option<u64>,
    pub parts: bool,
    pub parts: bool,
    pub put: Tm,
    pub root: Option<Cx>,
    pub second: bool,
    pub skips_cases: bool,
    pub stopped: Means,
    pub trying: Option<usize>,
    pub wanted: Means,
    pub way: Way,
    pub whole: &'static str,
    pub(super) depth: u32,
    pub(super) fn asks_for_parts(&self) -> bool {
    pub(super) fn holds_eta_back(&self, n: usize, first: bool) -> bool {
    pub(super) fn rounds(&mut self, tc: &mut Tc, it: (Cx, Val), plan: &Plan) -> Res<(Came, Seen)> {
    pub(super) fn tries(&self, n: usize) -> bool {
    pub(super) met_eta: bool,
    pub(super) on: Means,
    pub(super) wanted: Means,
    Refused(Refused),
    refused: bool,
    Rest,
    rested: [Option<((bool, bool, Means), Means)>; 3],
    rewritten: bool,
    Rounds,
    run: Run,
    second: bool,
    Short(Short),
    stage: Means,
    tc: &mut Tc,
    told: Told,
    turns: Vec<Turn>,
    wanted: Means,
    watch: Watch,
    ways: Vec<(Way, usize)>,
    wider: Means,
    written: Option<(Over, Tm)>,
    written: Option<(Over, Tm)>,
    x < m.terms.loose(t)
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    },
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
) -> Tm {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Rounds, passes of three rounds, and the wider means that follow when a pass rewrites nothing.
/// A round that is ill typed.
/// A round that stands: what carries a term across it, and the type that it leaves.
/// All that is put back if what follows is undone. The note on what is open, which is made once a call, stays.
/// At rest: the rounds that stand, in their order, and what the last one leaves.
/// How often the stage of computed calls begins anew. What it has computed is kept, so it may get further each time.
/// One instance that a round has put, with where it stands.
/// One rewriting under way.
/// Over one turn: from what is left to what stood, if `home`.
/// The late stages of a rewriting.
/// The means after the reading under binders, in their order. Cases, calls as they compute and calls as written are the *late stages*.
/// The means that may follow at rest.
/// The reading and wishes of the rewriting in progress. A side condition sets the outer one aside and begins with a new one.
/// The steps that a round costs besides its work, so that a share of steps bounds the number of rounds.
/// What a round or a pass came to.
/// What a round rewrites, before it stands.
/// What an attempt of the call asks of its rounds.
/// What the call learns of its rounds besides what they came to.
/// Whether `t` may name the variable of index `x`, by what the store knows of `t` at no cost. A no is sure.
/// Why rounds ended before they came to rest.
const A_TURN: u64 = 80;
const AGAIN: u32 = 3;
enum Evidence {
enum Went {
fn carried(
impl Carries for Tc<'_, '_> {
impl Late {
impl Means {
impl Plan {
impl Rounds {
impl Rules {
impl Run {
pub enum Short {
pub fn may_name(m: &Machine, t: Tm, x: u32) -> bool {
pub struct Fired {
pub struct Refused {
pub struct Rounds {
pub struct Turn {
pub trait Carries {
pub type Came = Result<(Vec<Turn>, Val), Short>;
pub use super::loops::Endless;
pub(super) struct Means {
pub(super) struct Plan {
pub(super) struct Seen {
struct Late {
struct Made {
struct May {
struct Run {
struct Stood {
use antt_values::{Cx, Level, Machine, Node, Sort, Tm, Val};
use crate::matcher::Costly;
use crate::no::{Part, Res};
use crate::rules::{Marks, Round, Rules};
use crate::tc::Tc;
use crate::walk::{IN_THE_CASES, Way};
use super::apply::{Applies, Instance, Place};
use super::loops::Watch;
use super::places::{Again, Over};
use super::{Told, add_new, once};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
