










































                        break;
                        came.varies = false;
                        return Ok((came, height));
                    &mut met.listed_twice,
                    &mut met.passed_over,
                    &mut rounds.left_open,
                    (came.cut, came.varies) = (true, true);
                    _ => Val::NONE,
                    asked,
                    branch: fitted.map(|it| self.branch(it)),
                    break (itself, its);
                    break;
                    break;
                    break;
                    came = self.prove(goal, height, &[])?;
                    Came::default()
                    continue;
                    height,
                    if !came.cut || self.rules.spent {
                    if came.proof.is_some() {
                    it.failed = Some(known(came.cut));
                    let its = self.table.goals[first].ty;
                    let key = self.key(head, its);
                    return known;
                    return Ok(came);
                    Rule::Hypothesis(_, ty, _) => ty,
                    self.prove_there(premise, visit.height - 1, here)?
                    self.table.fitted.1.push(rule.clone());
                    self.table.written.extend(key.map(|it| (it, first)));
                    visit.again = (true, !its.cut && !self.rules.spent);
                    }
                    }
                (pi, self.goal_at(inner, cod))
                (place, self.rules.left.1) = (nearer, left);
                (self.tc.m).holds_beside(rules.len() * (size_of::<Rule>() + size_of::<usize>()));
                .cut
                .extend((!asked.cut.contains(&goal)).then_some(goal));
                .map(std::mem::take)
                // (a rule that fitted on the way may want a hypothesis that was left behind)
                // (the premises of a hypothesis are searched where it fits)
                [
                ]
                _ => continue,
                _ => twice.is_some() && may.fits_once,
                _ => {}
                _ if self.rules.spent => return Ok(Err(Some(true))),
                came.add(its);
                came.add(its);
                came.cut &= !visit.again.1;
                came.proof = its.proof;
                came.proof = its.proof;
                came.proof = its.proof;
                continue;
                cut,
                fitted.push((number(rule), self.table.goals[g].place));
                for height in 0..=height {
                if !self.rules.counts(1) {
                if !self.rules.counts(takes) {
                if height == 0 {
                if its.proof.is_some() || visit.again.1 || self.rules.spent {
                if itself && !visit.again.0 {
                if let Some(&known) = key.and_then(|it| self.table.written.get(&it)) {
                if let Some(first) = first {
                if nearer == place || self.rules.spent {
                if self.table.fitted.0.insert((number(rule), its)) {
                it.height = height;
                known = None;
                let (cx, x) = self.tc.m.assume(self.cx, dom);
                let (fitted, asked) = self.rewrites(ty, (place, height, own))?;
                let (met, rounds) = (&mut seeker.rules.search.met, &mut seeker.rules.rounds);
                let (premise, left) = (self.goal_at(place, ty), self.rules.left.1);
                let cod = self.tc.m.pi_cod(pi, x);
                let head = (place, self.head_of(ty));
                let inner = self.place(cx, Some(place));
                let its = if itself && visit.again.0 {
                let its = match *rule {
                let its = self.follows(branch, visit, None)?;
                let its = self.follows(way, visit, twice)?;
                let itself = premise == visit.goal && !visit.apart;
                let key = self.key(head, ty);
                let mut settled = std::mem::take(&mut self.table.branches[b].settled);
                let nearer = self.outermost(here, place, ty);
                let next = self.table.goals.len();
                let own = self.table.places[place].outer.is_none();
                let Some(branch) = self.fit(g, k, rule) else {
                let twice = twice.filter(|_| matches!(rule, Rule::Fact(_)));
                let ways = self.ways(&fitted, &mut settled).into_iter();
                None => {}
                None => {}
                None if !came.cut => return Ok(Err(None)),
                None if kept && it.failed.is_none_or(|it| it.cut) => {
                proof: None,
                return Ok(came);
                return Ok(came);
                return Ok(came);
                return Ok(came);
                return Ok(false);
                Rewritten {
                Rule::Congruence => !may.congruence,
                Rule::Fact(n) => (facts[n].of.whole, self.premises_of(&facts[n])),
                Rule::Hypothesis(_, ty, premise) => (ty, premise),
                Rule::Record => !may.records,
                Rule::Rewriting => !self.rules.rewrites,
                rules.into()
                rules.iter().map(number).collect(),
                self.follows(branch, &mut visit, twice)?
                self.rewritten(&mut visit)?
                self.rules.counts(known.fits);
                self.rules.search.met.second_fit |= twice.is_some();
                self.table.branches[b].fitted.learns(&fitted);
                self.table.branches[b].settled = settled;
                self.table.goals[g].place,
                self.table.heads.entry(head).or_insert(Some(g));
                self.table.written.extend(key.map(|it| (it, next)));
                Some(proof) => it.proved = Some((known(came.varies), proof, came.cut)),
                Some(proof) => return Ok(Ok(proof)),
                varies,
                View::Ext(..) => rules.push(Rule::Congruence),
                View::Record(..) | View::RecTy(..) => rules.push(Rule::Record),
                ways.map(|(takes, it)| (takes, self.branch(it))).collect()
                }
                }
                }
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
                };
                };
                };
            && !(self.rules.kept.written).may_name(self.tc, ty, cx.depth - 1)
            && let Place { cx, outer, .. } = self.table.places[place]
            && self.is_idle(place)
            (came.cut, came.varies) = (known.cut, known.cut);
            (came.proof, came.cut, came.varies) = (Some(proof), cut, known.cut);
            (it.failed, it.proved, it.rewritten, it.left_open) = (None, None, None, false);
            );
            ..
            // (a match that was broken off is not kept)
            // (a side condition keeps no failure whose cut was not counted)
            // (in a search that rewrites, a known failure takes nothing)
            _ => [4, head.tag() as u32],
            _ => {}
            again,
            apart: self.rules.search.may.fits_once && !around.is_empty(),
            asked
            asked.cut.extend(came.varies.then_some(goal));
            asked.must_be_made_again |= came.varies;
            asked.needs = asked.needs.max(deep + 1);
            beside,
            beside: (0, None),
            came = self.by_rounds(ty, height)?;
            came.add(its);
            came.add(its);
            came.cut |= its.cut && (!itself || its.proof.is_some());
            came.proof = closed;
            came.proof = self.comes_out(outer, (pi, cod), its.proof);
            came.varies |= its.varies;
            closed
            closed,
            closed: None,
            cut,
            cx,
            cx, outer, second, ..
            end,
            Ending(_, Some([2 | 4, ..])) if may.records => Ending(0, None),
            Ending(paths @ 1.., _) if may.congruence => Ending(paths, None),
            failed, left_open, ..
            failed: None,
            fits: Vec::new(),
            fitted,
            fitted.fill(proof);
            for &(takes, way) in ways.iter() {
            goal: g,
            height,
            if !self.goes_on() {
            if came.proof.is_some() {
            if came.proof.is_some() {
            if closed.is_none() {
            if height >= asked.needs && (height <= was || !asked.varies) {
            if holds(&known) && !self.rules.rewrites {
            if its.proof.is_some() || visit.again.1 {
            if lasts && !self.rules.spent {
            if let Some(first) = self.table.heads.get_mut(&head).map(Option::take) {
            if off {
            inside: None,
            it
            it => it,
            left_open: false,
            let (cut, varies) = (known.cut, known.cut);
            let (it, known) = (&mut self.table.goals[g], |cut| Known { height, cut, fits });
            let (itself, its) = loop {
            let (mut rules, head) = (self.rules_for(ty), self.tc.m.force(ty));
            let (outer, under) = (self.cx, self.table.places[place].cx);
            let (ty, premise) = match rule {
            let (was, asked) = (it.height, &mut it.asked);
            let before = raised(self);
            let came = self.for_an_equation(goal, Some(height))?.0;
            let came = self.prove(goal, height, &[])?;
            let closed = self.closes(ty);
            let fits = before.saturating_sub(self.rules.left.1);
            let fitted = self.fits(rule, self.table.goals[g].ty);
            let Goal { ty: cod, place, .. } = self.table.goals[inner];
            let head = (place, self.head_of(ty));
            let head = self.tc.m.force(ty);
            let it = (fitted.map(|it| narrow(self.branch(it))), raised(self));
            let its = if let Rule::Rewriting = rule {
            let its = self.prove(inner, height, &fitted)?;
            let kept = came.cut || !came.varies || self.rules.search.searches;
            let key = (
            let looks_up = facts.iter().filter(|it| it.of.in_brackets.contains(&true));
            let made = self.tc.term_pi(ty).map(|(dom, pi)| {
            let may = self.rules.search.may;
            let mut place = self.outermost(here, twice.unwrap_or(here), ty);
            let next = self.premise(&mut fitted);
            let off = match rule {
            let other = self.place(cx, outer);
            let place = self.place(self.cx, None);
            let raised = |seeker: &mut Self| {
            let second = self.table.places[self.table.goals[goal].place].second.0;
            let shared = self.table.lists.entry(key).or_insert_with(|| {
            let Some(proof) = its.proof else {
            let Some(ty) = next else { break };
            let twice = (around.iter().find(|it| it.0 == number(rule))).map(|it| it.1);
            let ty = self.table.goals[g].ty;
            let ty = self.tc.m.type_at(cx, cx.depth - 1);
            let was = std::mem::replace(&mut self.rules.rounds.second, second);
            let ways = (self.table.branches[b].ways.clone()).unwrap_or_else(|| {
            let whole = self.tc.steps() <= self.rules.breaks_off_at() && !self.rules.spent;
            m.guesses.on,
            m.instances.on,
            made
            match came.proof {
            match came.proof {
            match self.tc.m.view(head) {
            None => came.cut = known.is_none_or(|it| it.cut),
            None => self.goal_here(ty),
            None => {
            outer,
            place
            place = outer.expect("it lies inside `last`");
            place,
            place,
            proof,
            proved: None,
            return closed.or(beside.1.filter(|_| beside.0 <= all));
            return false;
            return known;
            return Ok(Came {
            return Ok(came);
            return Ok(came);
            return Ok(came);
            return Ok(came);
            return Ok(false);
            return self.prove(g, height, &[]);
            return Some(place);
            rewritten: None,
            rules.extend((head.tag() != Tag::Pi).then_some(Rule::Rewriting));
            rules: None,
            second,
            self.goes_under(under);
            self.raises(before);
            self.rules.counts(known.fits);
            self.rules.has.facts[*n].fitted.set(true);
            self.rules.rounds.may_differ(self.rules.rounds.trying);
            self.rules.rounds.second = was;
            self.rules.search.met.path |= matches!(self.tc.m.view(head), View::Ext(..));
            self.rules.search.table = std::mem::take(&mut self.table);
            self.table.branches[b].ways = Some(ways.clone());
            self.table.goals[g].beside = found.map_or((all, None), |it| (it.0 + 1, Some(it.1)));
            self.table.goals[g].closed = (!self.rules.spent).then_some(closed);
            self.table.goals[g].fits[k] = whole.then_some(it);
            self.table.goals[g].inside = Some(made);
            self.table.goals[g].rules.insert(shared.clone()).clone()
            self.table.places[other].second.1 = Some(place);
            self.table.places[place].second.1 = Some(other);
            self.table.roots.push((place, setting));
            self.tc.end_of(ty, cx.depth)
            settled,
            Some(_) if height == 0 => (came.cut, came.varies) = (true, true),
            Some(branch) if self.rules.counts(1) => {
            Some(height) => {
            Some(it) => it,
            Some(other)
            Some(place) => self.goal_at(place, ty),
            state.may.unknowns,
            state.peels,
            ty,
            ty,
            ty, place, inside, ..
            varies: cut,
            Vec::from_iter(looks_up.flat_map(|it| self.wanted_of(it.of.whole, &it.of.in_brackets)))
            View::Call(d, ..) | View::Rigid(d, ..) => [0, d.0],
            View::Data(d, ..) => [1, d.0],
            View::Record(r, ..) => [2, r.0],
            View::Var(l) => [3, l],
            wanted.extend(self.wanted_of(ty, &premise));
            ways,
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if height > was && self.fail_again(asked, height - 1)? {
            } else {
            } else {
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
        &mut self,
        (!self.rules.search.too_long.contains(&head)).then_some(())?;
        (cx == self.cx).then_some(())?;
        (place, height): (usize, u32),
        (self.rules.search.too_long).extend(it.is_none().then_some(head));
        (self.table.places).push(Place {
        (self.tc.m).holds_beside(size_of::<Branch>() + words * size_of::<Val>());
        (table.wanted, table.fitted) = Default::default();
        // (a premise that the rounds ask for has all that was bound since for hypotheses, and this search may have less)
        // (a record that is built, or a path by congruence, may want anything)
        // (a side condition searches again below that height)
        // (there a proof is gone through again, which takes less than to find it)
        // (to go through a long list is work, also where all is known)
        // (what was looked up holds at later visits, unless types turn on the proofs of premises)
        ];
        _ => usize::MAX / 2 - 2,
        all.len() - 1
        all.push(Branch {
        asked.varies = !asked.cut.is_empty();
        asked.varies |= came.varies;
        asked: &mut Asked,
        branch.map(|it| it as usize)
        came
        came = self.prove_anew(g, height, around)?;
        came.proof = self.made(fitted);
        came.varies |= came.cut;
        fits.extend(std::iter::repeat_n(None, more));
        for (k, rule) in rules.iter().enumerate() {
        for goal in std::mem::take(&mut asked.cut) {
        for height in 0..=depth {
        for it in &mut table.goals {
        for rule in std::mem::take(&mut self.table.fitted.1) {
        found.map(|it| it.1)
        idle
        if !self.rules.search.searches {
        if !self.rules.search.searches || self.rules.rewrites {
        if !self.rules.spent && !apart {
        if !self.rules.spent {
        if !self.table.heads.is_empty() {
        if asked.must_be_made_again || entered.count() as u32 != self.cx.depth - from {
        if came.proof.is_none() {
        if came.proof.is_some() {
        if came.varies && came.proof.is_none() && at.is_some() {
        if closed.is_some() || beside.1.is_some() || beside.0 >= all {
        if fitted.has_unknowns() {
        if let (Some(_), Rule::Fact(n)) = (branch, rule) {
        if let closed @ Some(_) = self.closed(g) {
        if let Some(&known) = self.table.same.get(&(place, ty)) {
        if let Some((known, proof, cut)) = proved.filter(|it| holds(&it.0) && !self.rules.rewrites)
        if let Some((pi, inner)) = self.inside(g) {
        if let Some(it) = &mut known {
        if let Some(known) = failed.filter(|it| free(it) || holds(it)) {
        if let Some(known) = failed.filter(|it| height <= it.height || !it.cut) {
        if place == here {
        if raised[2] {
        if second.0 == self.rules.rounds.second {
        if self.rules.search.own {
        inside.unwrap_or_else(|| {
        it
        known.map(|it| it.0).unwrap_or_else(|| {
        let (args, may) = (self.laid_out(ty), self.rules.search.may);
        let (branch, proof, cut) = (it.branch, None, it.asked.varies);
        let (branch, raised) = fits[k].unwrap_or_else(|| {
        let (came, deep) = self.for_an_equation(goal, height.checked_sub(1))?;
        let (cx, written) = (self.table.places[place].cx, &mut self.rules.kept.written);
        let (end, second) = (None, (self.rules.rounds.second, None));
        let (failed, proved) = (it.failed.filter(|_| !apart), it.proved.filter(|_| !apart));
        let (g, height) = (visit.goal, visit.height);
        let (here, lasts) = (self.table.goals[visit.goal].place, !fitted.named);
        let (m, second) = (&self.tc.matcher, self.rules.rounds.second);
        let (mut came, known) = (Came::default(), failed.filter(fails));
        let (rules, mut fitted) = (self.rules_at(g), around.to_vec());
        let (state, table) = (&self.rules.search, &mut self.table);
        let (ty, mut came) = (self.table.goals[g].ty, Came::default());
        let (ways, settled) = Default::default();
        let [kind, item] = match self.tc.m.view(head) {
        let again = (false, false);
        let all = &mut self.table.branches;
        let all = self.rules.has.givens.len();
        let apart = self.rules.search.may.fits_once && !around.is_empty();
        let at = self.place_as(place);
        let before = self.rules.left.1;
        let came = self.prove(g, height, &[])?;
        let came = self.rises(goal, depth);
        let closed = closed.unwrap_or_else(|| {
        let cx = self.table.places[place].cx;
        let end = end.unwrap_or_else(|| {
        let end = |it: crate::matcher::Var| match self.tc.end_of(it.ty, self.tc.cx.depth) {
        let entered = self.hypotheses.iter().filter(|it| it.level >= from);
        let entered = self.hypotheses.split_off(first);
        let facts = self.rules.has.facts.clone();
        let fails = |it: &Known| !it.cut || height.is_none_or(|height| height <= it.height);
        let first = self.hypotheses.len() - (inner.depth - cx.depth) as usize;
        let fits = &mut self.table.goals[g].fits;
        let found = self.given(beside.0.max(self.listed())..all, ty);
        let free = |it: &Known| height < it.height && self.rules.search.searches;
        let from = self.tc.cx.depth;
        let goal = match at {
        let goal = self.goal_at(place, goal);
        let Goal {
        let Goal {
        let Goal {
        let Goal { place, failed, .. } = self.table.goals[g];
        let Goal { ty, place, .. } = self.table.goals[g];
        let head = self.tc.head_of(ty);
        let here = |it: &Place| it.cx == self.cx && it.second.0 == second;
        let holds = |it: &Known| height == it.height || height > it.height && !it.cut;
        let idle = !wanted.iter().any(|it| it.may_agree(end));
        let inner = std::mem::replace(&mut self.cx, cx);
        let it = &self.table.goals[g];
        let it = match known {
        let it = self.goal_written_as(place, ty);
        let it = self.tc.to_spare_work(TO_WRITE, write);
        let known = (table.roots.iter()).find(|it| it.1 == setting && here(&table.places[it.0]));
        let more = (k + 1).saturating_sub(fits.len());
        let mut came = Came {
        let mut came = Came::default();
        let mut came = Came::default();
        let mut fitted = self.table.branches[b].fitted.clone();
        let mut known = self.table.goals[g].rewritten.clone();
        let mut visit = Visit {
        let mut wanted = self.table.wanted.take().unwrap_or_else(|| {
        let on = [
        let open = std::mem::take(&mut self.rules.rounds.left_open);
        let place = self.begins();
        let place = self.place(self.cx, None);
        let Place {
        let Place { cx, end, .. } = self.table.places[place];
        let rules = self.table.goals[g].rules.clone().unwrap_or_else(|| {
        let setting = (self.hypotheses.len(), on);
        let state = &mut self.rules.search.rewriting;
        let ty = self.tc.fold(ty);
        let types = (args.args.iter().zip(these)).filter_map(|it| it.0.open().filter(|_| *it.1));
        let words = 8 * fitted.filled.len();
        let write = |tc: &mut crate::Tc| written.if_any(tc, cx, (ty, Val::NONE), How::Folded);
        loop {
        match branch {
        match height.filter(|_| known.is_none() && self.rules.counts(1)) {
        Ok((came, 0))
        Ok(came)
        Ok(came)
        Ok(came)
        Ok(came)
        Ok(came)
        Ok(came.proof)
        Ok(Err(Some(false)))
        Ok(true)
        place
        Rule::Congruence => usize::MAX / 2 - 1,
        Rule::Fact(n) => n,
        Rule::Hypothesis(level, ..) => !(level as usize),
        Rule::Record => usize::MAX / 2,
        rules
        second.1.or_else(|| {
        self.cut |= other.cut;
        self.cx = inner;
        self.goal_at(place, ty)
        self.hypotheses.extend(entered);
        self.raises(raised);
        self.rules.rounds.left_open = open || self.table.goals[g].left_open;
        self.rules.rounds.left_open |= it.left_open;
        self.rules.rounds.left_open |= left_open;
        self.rules.rounds.left_open |= left_open;
        self.rules.search.met.listed_twice |= listed_twice;
        self.rules.search.met.passed_over |= passed_over;
        self.rules.search.met.record |= rules.iter().any(|it| matches!(it, Rule::Record));
        self.table = std::mem::take(&mut self.rules.search.table);
        self.table.goals.len() - 1
        self.table.goals.push(Goal {
        self.table.goals[g].left_open |= self.rules.rounds.left_open;
        self.table.goals[g].rewritten = (!self.rules.spent).then_some(it);
        self.table.places.len() - 1
        self.table.places[place].end = Some(end);
        self.table.same.insert((place, ty), it);
        self.table.wanted = Some(wanted);
        self.tc.m.deeper();
        self.tc.m.deeper();
        self.tc.m.holds_beside(more * size_of_val(&fits[k]));
        self.tc.m.holds_beside(size_of::<Goal>());
        self.tc.spend(1);
        self.tc.spend(rules.len() as u64 / 16);
        self.varies |= other.varies;
        Some((place, it??))
        state.ran_out |= self.rules.spent && !self.rules.gave_up && !state.ended;
        table.branches.iter_mut().for_each(|it| it.ways = None);
        ty: Val,
        types.map(end).collect()
        u64::from(kind) << 32 | u64::from(item)
        while place != last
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
        } = self.table.goals[g];
        } = self.table.goals[g];
        } = self.table.goals[goal];
        } = self.table.places[place];
        } else {
        })
        })
        })
        });
        });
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
    ) -> Res<Option<Proof>> {
    /// `around`: the rules that fit the function types from which the goal was entered, each with the place of that type.
    /// `cut` does not hold all that more height may change
    /// A goal of the context in hand, at a place of its own.
    /// A number for the head of a type as it is written.
    /// A premise at its own place, which may lie around `here`. There it costs nothing to know that it fails.
    /// A premise of an equation gets its shallowest proof, and the height of that. To know that it fails costs nothing; with no height left for it, it is cut.
    /// a premise that is the goal itself has failed; and with no cut, so that the goal fails at once
    /// a rule fitted where no height was left; not counted beneath a failed premise that is its own goal
    /// A rule that fits: first its unknowns, then its premises in order. `twice`: the place at which it has fitted a type around the goal.
    /// by a listed term, the constant path or a hypothesis
    /// By place and head, the one goal that is not written yet. None: they are all in `written`.
    /// by place and the very value
    /// Forgets what turns on the means or on what is at hand. The place at which the search begins.
    /// here or below, an argument or level was left open under a binder
    /// if it has unknowns: the branches in which it goes on, each with what it takes of `fits`
    /// more height may give another answer
    /// of a function type: its head form, and the goal under its binder
    /// of each rule that has been tried: its branch, if it fits, and what the fit has raised
    /// of the hypothesis that was entered
    /// Once a goal was too long to write, no other with its head is written.
    /// Rewriting as a rule; its premises take of `fits` when they are asked for. The rounds are made again only where the height tells on the premises of an equation.
    /// rules that fit around it are off, so it is another question than the goal as a premise
    /// The branch of rule `k`, if it fits. What the fit has raised is raised again at each search that comes to it.
    /// The goal that is written so at this place. One is written only when another has its head.
    /// the height has cut something short, so that more may give another answer
    /// the least height at which their proofs are found
    /// the lists of rules, by place and numbers, for goals to share
    /// The outermost place up to `last` at which the premise is the same goal: it names nothing that was entered since, and that can prove nothing.
    /// The place for the context in hand, if that is the context of `place`. The rounds may have begun to read under binders since.
    /// the places at which searches have begun, by what a fit turns on beside the context
    /// The proof of depth 0. Fields and made facts come and go at the end of the givens.
    /// The same for the rounds at a goal of `place` with this height. The context in hand is that of `place`, or lies inside it.
    /// the same, counted there too
    /// The shallowest proof within `depth`. A failure tells whether the fits ran out (`true`), or the depth (`false`), or neither.
    /// those rules, by number and type; and the ones that `wanted` has yet to take in
    /// those that may fit, and those that its shape gives, which a search may not be allowed
    /// those that were cut short of a proof
    /// up to which given it has been held against fields and made facts, and the proof, if the last of them gave one
    /// what terms at hand have made of it
    /// what the list's arguments in `⦃ ⦄` end in, and the premises of the rules that have fitted a goal
    /// What these arguments of a rule end in.
    /// whether rules are read under binders here; and the place of the same context where it is the other way
    /// Whether the hypothesis that was entered at the place can prove no premise of the rules that have fitted so far. The rounds may use any.
    /// Whether the premises that were cut fail at this height too, so that the rounds would come to the same.
    /// with the proof's [`Came::cut`]
    again: (bool, bool),
    apart: bool,
    asked: Asked,
    beside: (usize, Option<Proof>),
    branch: Option<usize>,
    branches: Vec<Branch>,
    closed: Option<Option<Proof>>,
    cut: bool,
    cut: Vec<usize>,
    cx: Cx,
    end: Option<Ending>,
    failed: Option<Known>,
    fits: u32,
    fits: Vec<Option<(Option<u32>, Raised)>>,
    fitted: (Set<(usize, Val)>, Vec<Rule>),
    fitted: Instance,
    fn add(&mut self, other: Came) {
    fn begins(&mut self) -> usize {
    fn branch(&mut self, fitted: Instance) -> usize {
    fn closed(&mut self, g: usize) -> Option<Proof> {
    fn fail_again(&mut self, asked: &mut Asked, height: u32) -> Res<bool> {
    fn fit(&mut self, g: usize, k: usize, rule: &Rule) -> Option<usize> {
    fn follows(&mut self, b: usize, visit: &mut Visit, twice: Option<usize>) -> Res<Came> {
    fn for_an_equation(&mut self, goal: usize, height: Option<u32>) -> Res<(Came, u32)> {
    fn goal_at(&mut self, place: usize, ty: Val) -> usize {
    fn goal_here(&mut self, ty: Val) -> usize {
    fn goal_written_as(&mut self, place: usize, ty: Val) -> usize {
    fn head_of(&mut self, ty: Val) -> u64 {
    fn inside(&mut self, g: usize) -> Option<(Val, usize)> {
    fn is_idle(&mut self, place: usize) -> bool {
    fn key(&mut self, (place, head): (usize, u64), ty: Val) -> Option<(usize, Tm)> {
    fn outermost(&mut self, mut place: usize, last: usize, ty: Val) -> usize {
    fn place(&mut self, cx: Cx, outer: Option<usize>) -> usize {
    fn place_as(&mut self, place: usize) -> Option<usize> {
    fn prove(&mut self, g: usize, height: u32, around: &[(usize, usize)]) -> Res<Came> {
    fn prove_anew(&mut self, g: usize, height: u32, around: &[(usize, usize)]) -> Res<Came> {
    fn prove_there(&mut self, g: usize, height: u32, here: usize) -> Res<Came> {
    fn raises(&mut self, [passed_over, listed_twice, left_open]: Raised) {
    fn rewritten(&mut self, visit: &mut Visit) -> Res<Came> {
    fn rises(&mut self, goal: usize, depth: u32) -> Res<Result<Proof, Option<bool>>> {
    fn rules_at(&mut self, g: usize) -> Rc<[Rule]> {
    fn wanted_of(&mut self, ty: Val, these: &[bool]) -> Vec<Ending> {
    goal: usize,
    goals: Vec<Goal>,
    heads: Map<(usize, u64), Option<usize>>,
    height: u32,
    height: u32,
    height: u32,
    inside: Option<Option<(Val, usize)>>,
    left_open: bool,
    lists: Map<(usize, Vec<usize>), Rc<[Rule]>>,
    match *rule {
    must_be_made_again: bool,
    needs: u32,
    outer: Option<usize>,
    place: usize,
    places: Vec<Place>,
    proved: Option<(Known, Proof, bool)>,
    pub cut: bool,
    pub proof: Option<Proof>,
    pub varies: bool,
    pub(super) fn deepens(&mut self, goal: Val, depth: u32) -> Res<Result<Proof, Option<bool>>> {
    pub(super) fn for_the_rounds(
    rewritten: Option<Rewritten>,
    roots: Vec<(usize, Setting)>,
    rules: Option<Rc<[Rule]>>,
    same: Map<(usize, Val), usize>,
    second: (bool, Option<usize>),
    settled: Settled,
    ty: Val,
    varies: bool,
    wanted: Option<Vec<Ending>>,
    ways: Option<Rc<[(u32, usize)]>>,
    written: Map<(usize, Tm), usize>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Default)]
#[derive(Clone, Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! and of those the first by rank. A table keeps what does not turn on the height: the goals, what closes them, the rules that
//! fit and where they lead. So a higher walk pays the matcher at new goals alone, and so does the next search of the call.
//! that remembers failures with their heights (Astrachan and Stickel 1992).
//! The search with one set of means. It walks depth first under a height that rises from 0, so the shallowest proof is found,
//! The walk is depth-first iterative deepening (Korf 1985; for proofs, Stickel 1988), over a table of goals (Tamaki and Sato 1986)
//! What is known of a goal changes no proof. It takes of `fits` what the work that it spares took, and nothing below a height at which the goal has failed.
/// `Met::passed_over`, `Met::listed_twice` and `Rounds::left_open`, as one fit has set them.
/// A context, and the place from which its last binder was entered.
/// A rule that fits a goal.
/// By which a rule is known again, at its place and inside it.
/// How many hypotheses there are; whether there are unknowns, numerals as successors, premises looked up, guesses.
/// Of a visit that ended by itself: its height, and what it took of `fits`.
/// Of the premises that the rounds asked for.
/// One visit to a goal.
/// The steps in which a goal is written as a term, by which it is known again.
/// What the rounds made of a goal: the branch to what is left, if they changed it.
const TO_WRITE: u64 = 20_000;
fn number(rule: &Rule) -> usize {
impl Came {
impl Seeker<'_, '_, '_> {
pub struct Table {
pub(super) struct Asked {
pub(super) struct Came {
struct Branch {
struct Goal {
struct Known {
struct Place {
struct Rewritten {
struct Visit {
type Raised = [bool; 3];
type Setting = (usize, [bool; 4]);
use antt_values::limit::narrow;
use antt_values::{Cx, Map, Set, Tag, Tm, Val, View};
use crate::added::*;
use crate::no::Res;
use crate::written::How;
use std::rc::Rc;
use super::fit::{Instance, Rule, Settled};
use super::proof::Proof;
use super::seeker::{Ending, Seeker};
}
}
}
}
}
}
}
}
}
}
}
}
