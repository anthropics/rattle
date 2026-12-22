











































                                    && self.prove(seeker, premise, None)?.is_err() =>
                                    .get_or_insert_with(|| seeker.tc.wholes(cx, goal, true));
                                if self.normal_forms
                                let known = computed
                                seeker.tc.leads(cx, (known, pairs), premise, true)
                            // a normal form may be long: it is read only if the premise is not at hand
                            leads => leads,
                            Leads::Aside
                            Rule::Fact(number)
                            Rule::Shape(None)
                            written.get_or_insert_with(|| seeker.tc.wholes(cx, goal, false));
                            {
                            }
                        if number == all {
                        Leads::Aside
                        let known =
                        match seeker.tc.leads(cx, (known, pairs), premise, false) {
                        number,
                        Some(way),
                        true,
                        }
                        } else {
                        },
                    !self.serves(j) || it.bound.contains(&now[j])
                    (
                    )
                    *made = seeker.tc.by_its_shape(cx, goal, &mut self.cases, way);
                    .concat()
                    .filter(|it| it.itself.is_none());
                    .filter(|it| tells && !(to_a_sum && it.0 == seeker.written(it.1)));
                    .for_each(|(named, l)| *named |= terms.mentions(told, l, l + 1));
                    .into();
                    .iter_mut()
                    .splice(listed..listed, std::iter::repeat_n(None, more));
                    .then(|| seeker.tc.statement(cx, goal, true))
                    .zip(depth..)
                    0
                    _ => leads,
                    _ => Leads::Down,
                    _ if !plain && !(own..=all).contains(&number) => {
                    _ if across(number) => Leads::Across,
                    _ if barred => None,
                    break left;
                    break left;
                    continue 'rules;
                    continue;
                    fitted.fill(Proof::plain(proof));
                    it.bound.get(j) == Some(&now[j])
                    Leads::Across => Some(&further[..]),
                    Leads::Aside => None,
                    Leads::Down if a_sum => Leads::Across,
                    Leads::Down | Leads::Anew => Some(&[][..]),
                    Leads::Down | Leads::Anew if a_sum && !seeker.tc.is_bare(cx, premise) => {
                    left
                    left.len()
                    None
                    None => maps.extend(place(tc, end).map(|to| (j, from, Some(to)))),
                    other
                    return Ok(came.map(|it| seeker.tc.m.app(always, it)));
                    return Ok(Err(left));
                    rules.extend((!plain).then_some((rule, number, true, None)));
                    seeker.along_a_retract((*n, places), goal, &mut self.cases, way)?
                    self.decided();
                    self.fails(seeker, told, true, from);
                    Some(_) => maps.push((j, from, None)),
                    sums.extend(tc.a_sum(d).filter(|it| !sums.contains(it)));
                    tc.note(tc.at, "hlevel-is-read-by-others", Vec::new());
                    }
                    }
                "hlevel-a-lemma-fits-as-written",
                && let [Arg::Open(dom)] = binds[..]
                && let rest = seeker.tc.m.eval_with(cx.env, &[Val::DEAD], written)
                && let Some(always) = seeker.always(dom, rest)
                && let Some(from) = place(tc, dom.ty)
                (all + 1 + *level as usize, premise.contains(&true), rule)
                (rest, Val::NONE),
                .and_then(|it| argument_of(args, tc.key_of(it)?))
                .any(|it| it.1.cons.len() < 2 || sums.iter().any(|sum| sum.0 != it.0)))
                .chain(self.row[self.row_from..].iter().copied());
                .filter(|it| goes_by_cases(it.1)),
                .filter(|it| it.tag() == Tag::Var)
                .flatten(),
                .iter()
                .iter()
                .iter()
                .map(|&d| (d, tc.m.data(d)))
                .map(|&it| (it, None))
                .map(|ty| unopened(Lemma::Term(term), usize::MAX, ty, levels, Rc::default())),
                .met
                .then(|| seeker.carries_along_a_retract(&f.of.args))
                .unwrap_or_default()
                // a conclusion may have computed, so that only a listed term shows an argument
                // a later argument may have come to want it
                // a sum is not shown, since the author did not write it; what a constructor's fields leave says more than the type itself
                // from one sum to another is no step down
                _ => None,
                by_cases.extend((0..ways).map(|way| {
                came => Ok(came),
                continue 'rules;
                continue;
                copies.retain(is_a_copy);
                crate::written::How::Folded,
                Err(left) if since.is_some() => self.by_discrete(seeker, goal, left),
                f.entry,
                f.lemma.clone(),
                f.levels.clone(),
                f.whole,
                if (!a_level || its.0 == 0) && (tc.read_by_others() || tc.stands.unfoldable) {
                if anew.is_some() {
                if came.is_ok() || !self.is_wanted(its) {
                if inside.is_err() && since == Some(&[]) {
                if left == seeker.written(goal) {
                if let Ok(proof) = proved {
                if let View::Data(d, ..) = tc.m.view(it) {
                if more == 0 && s.by_discrete != (false, true) {
                if named[j] {
                if plain || leads == Leads::Across && !last {
                if s.by_discrete != (false, true) {
                if self.failed_before(seeker, told, true) {
                left.splice(at..at, inside);
                let anew = (leads == Leads::Anew)
                let anew = anew.and_then(|it| Some((*it.subjects.last()?, Step::Anew)));
                let anew = anew.filter(|_| !barred);
                let at = if way.is_some() && number == all {
                let barred = anew.is_some_and(|it| self.bars(seeker, it));
                let came = self.prove(seeker, rest, since)?;
                let inside = (proved.err().map(|it| (it, premise)))
                let inside = self.entered(seeker, goal, since)?;
                let it = tc.m.force(it);
                let leads = match leads {
                let leads = match premise {
                let more = copies.len();
                let mut copies = anew(seeker.tc, has.facts[..listed].iter(), &has.givens);
                let proved = self.prove(seeker, premise, since)?;
                let since = match leads {
                let tc = &mut *seeker.tc;
                let told = *now.get(j).unwrap_or(&goal);
                let told = seeker.told(goal);
                match tc.ends(end) {
                named
                None
                None => (None, seeker.fits(&rule, goal)),
                None if way.is_some() && number != all => continue,
                Ok(inside.or(Err(left)))
                Rc::default(),
                return Ok(came);
                return Ok(Ok(proof.val));
                return Ok(proof.ok_or_else(|| seeker.written(goal)));
                return Ok(tc.m.quote_at(cx, proof, goal));
                Rule::Fact(n) if let Some(places) = self.retracts[*n] => {
                Rule::Shape(made) => {
                s.by_discrete.0 = true;
                s.by_discrete.0 |= more == 0;
                s.cases.in_a_row,
                s.cases.sums,
                s.listed = listed + more;
                s.normal_forms,
                s.retracts
                seeker.rules.has.facts = [&has.facts[..listed], &copies, &has.facts[listed..]]
                seeker.rules.search.peels,
                seeker.tc,
                seeker.tc.m.terms.binder(seeker.tc.m.text_in(pi)),
                seeker.written(dom),
                self.cut_at.extend(since.is_none().then_some(number));
                self.decided();
                self.deciding.extend(anew);
                self.deciding.push((ty, Step::Entering));
                self.met_again |= proof.is_none();
                self.met_again,
                Some((pairs, fitted)) => (Some(pairs), Some(fitted)),
                Some(at_0)
                Some(l)
                std::mem::replace(&mut self.row_from, self.row.len()),
                tc.type_of_lemma(cx, term)
                under,
                vec![("proof", Part::Val(cx, proof))],
                }
                }
                }
                }
                }
                }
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
                } else {
                }));
                };
                };
                };
                };
            !self.is_wanted(its) && !says_a_level(seeker.tc, cx, dom) && !seeker.decides(dom);
            "@more",
            "hlevel-goal-says-no-level",
            &mut noted,
            (
            (0..now.len()).all(|j| {
            (0..self.bound.len()).find(|&j| !self.bound[j].wants.is_empty() && self.serves(j))
            (facts[n].proves, goal),
            (n < listed && !is_a_copy(f))
            (self.row_from, self.met_again) = outer;
            ) = (false, false, None, halved || in_a_row);
            ));
            ),
            );
            );
            );
            ..Search::default()
            .cases
            .collect()
            .copied()
            .dec()
            .deciding
            .enumerate()
            .failed
            .filter(met)
            .filter(|&at| at < self.deciding.len())
            .filter(|it| *it.1)
            .filter_map(|(j, arg)| Some((j, arg.open()?)))
            .filter_map(|it| it.0.open());
            .find(was_bound)
            .find(|it| it.1 == a && it.2.is_some_and(|b| b != a))?;
            .find(|it| since.is_some() && it.0 == told)
            .flatten()
            .flatten()
            .fold(decided, |t, (x, dom)| tc.m.out().pi(x, dom, t));
            .for_each(|(&place, made)| proposed[place] = Some(made));
            .into_iter()
            .is_none()
            .is_some_and(|(d, sort)| its == Ending(0, Some([0, d.0, sort])))
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter_mut()
            .m
            .map(|it| *it.told.get_or_insert_with(|| seeker.told(it.ty)))
            .map(|it| it.owed_to);
            .map(|proof| seeker.tc.m.apps(proof, [a, b]))
            .map_err(|other| {
            .map_or_else(|| seeker.written(goal), |it| it.0)))
            .max();
            .or(left.first())
            .proved
            .retain(|it| it.owed_to.is_none_or(|at| at < self.deciding.len()));
            .rev()
            .rposition(|it| same(it.1) && seeker.converts(it.0, ty));
            .substitute(written, &|m, x| m.out().var(depth - 1 - x))
            .sums
            .then(|| s.sums_if_wanted(seeker))
            .then(|| tc.dec().zip(tc.kan(cx, written)))
            .zip([pairs, to, from, back])
            .zip(premise)
            // something may fit what stands under the two binders; not again for one type
            ["x", "y"].map(|it| tc.m.name(it)),
            [1, 0].map(|x| tc.m.out().var(x)),
            [1, 3].map(|by| tc.m.shift(written, by)),
            _ => (all, true, rule),
            _ => {}
            all.push(unopened(
            bound,
            came
            came => Ok(came),
            Class::CallIllFormed,
            continue;
            cx,
            ends_in: idle.then_some(its),
            equations: Rc::default(),
            Err(_) if since.is_some() && !in_a_row => self.fails(seeker, told, false, from),
            Err(left) => left,
            Err(left) if level == DECIDED && !self.bars(seeker, (ty, Step::Entering)) => {
            facts: facts.into(),
            facts[n].of.vars(self.rules.search.peels),
            for it in tc.statement(seeker.cx, f.proves, false).subjects {
            given: None,
            givens,
            goal,
            heads.extend(ty.map(|ty| unopened(lemma, usize::MAX, ty, levels, in_brackets)));
            if !halved && !std::mem::replace(&mut copied, true) {
            if !seeker.tc.m.terms.mentions(written, 0, 1)
            if came.is_ok() || !self.met_again || new.is_empty() {
            if j == now.len() || named[j] || self.serves(j) {
            if let (binds, end) = tc.open_some(var.ty, &[], usize::MAX)
            if let antt_values::Sort::Kan(l) = self.tc.m.sort_of(self.cx.depth, ty) {
            if let Some((_, proof)) = met.find(|it| seeker.converts(goal, it.0)) {
            if let Some(proof) = seeker.made(fitted) {
            if self.cases.met.len() > met && !plain {
            if tc.m.force(at_0).tag() == Tag::Pi && !says_a_level(tc, cx, at_0) {
            inside,
            Kind::TacticRefused,
            let (a_sum, to_a_sum) = way.map_or((false, false), |_| self.cases.last);
            let (dom, name) = (
            let (pairs, fitted) = match along {
            let (under, x) = seeker.tc.m.assume(cx, dom);
            let along = match &mut rule {
            let any = Vec::from_iter(levels.iter().map(|&p| tc.m.level_param(p)));
            let came = attempt(self, seeker, goal, since)?;
            let came = self.while_the_row_grows(seeker, goal, since, Self::by_the_rules)?;
            let came = self.while_the_row_grows(seeker, inner, since, Self::prove)?;
            let had = self.row.len();
            let halved = s.cases.halved && !s.cases.in_a_row;
            let levels = Rc::<[u32]>::from_iter((0..own as u32).map(|j| tc.pattern_level(j)));
            let met = self.cases.met.len();
            let met = self.met_again;
            let mut met = since
            let new = Vec::from_iter(self.row.drain(had..).filter(|it| it.1.is_some()));
            let outer = (
            let rest = seeker.tc.m.pi_cod(pi, x);
            let Some(mut fitted) = fitted else { continue };
            let tells = !last || number == own || way.is_some();
            let term = tc.lemma_term(&lemma, cx.depth, &any);
            let ty = if own == 0 {
            let written = seeker.rules.kept.written.of(
            listed,
            m.eval_with(cx.env, &[to, from], made[3]),
            Ok(came.map_err(|left| inside = left).ok())
            Ok(proof) => {
            Ok(proof) if since.is_some() => self.proved.push((told, self.bound.len(), proof)),
            owed_to,
            Part::Form(
            proves: false,
            return false;
            return match self.entered(seeker, goal, since)? {
            return Ok(Err(left));
            return Ok(Err(left));
            return Ok(Err(seeker.written(goal)));
            return Ok(Err(seeker.written(goal)));
            return Ok(None);
            return Ok(Ok(it.2));
            return Ok(Ok(proof.val));
            return self.as_a_whole(seeker, goal, since);
            Rule::Fact(n) => (*n, facts[*n].of.premise(seeker.tc).contains(&true), rule),
            Rule::Hypothesis(level, _, premise) => {
            rules.pop_front().or_else(|| by_cases.pop_front())
            s.cases.sums = Some(sums);
            s.normal_forms = true;
            seeker.rules.has.facts.clone(),
            seeker.rules.search.peels = true;
            seeker.tc.at,
            seeker.tc.cx.depth,
            seeker.tc.m.out().pi(name, dom, inside)
            seeker.tc.m.terms,
            self.bound_now(seeker),
            self.by_the_rules(seeker, goal, since)?
            self.cases
            self.cases.sums.as_ref().map_or(0, |sums| sums.len().max(1)),
            self.listed,
            self.met_again = false;
            self.met_again |= met;
            self.retracts.len(),
            self.row.extend(new);
            self.row.truncate(self.row_from);
            self.tc.open_some(ty, &[], usize::MAX).0,
            self.tc.premises(self.cx, ty, &[]),
            self.wanted.append(&mut self.bound[j].wants);
            Some(tc.m.force(ty))
            tc.m.levels(&[level]),
            tc.m.reference(Node::Data(dec, sort, levels)),
            tc.type_of_lemma(tc.cx, term)
            told: None,
            ty: dom,
            vec![None; facts[n].of.args.len()],
            VecDeque::from_iter(rules.into_iter().map(|it| (it.2, it.0, across(it.0), None)));
            VecDeque::new(),
            wants,
            while let Some(premise) = seeker.premise(&mut fitted) {
            {
            {
            || !entries.any(|it| seeker.end_of(it) == its));
            || met
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if !halved {
            } else {
            } else {
            })
            }))
            };
            };
            };
            };
        "hlevel-no-evidence",
        && (matches!(its.1, None | Some(Ending::RECORD | Ending::UNIVERSE))
        &mut Seeker::new(tc, &mut rules, cx),
        &mut self,
        &mut self,
        'rules: while let Some((mut rule, number, last, way)) =
        (n, places): (usize, [usize; 5]),
        (self.cases.a_set
        (self.cases.a_set || !met.is_empty()).then_some(())?;
        )
        ),
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        .and_then(|&n| seeker.rules.listed.get(facts.get(n)?.of.entry))
        .chain(a_level.then_some(goal));
        .chain(has.givens.iter().map(|it| it.ty))
        .cut_at
        .find_map(|own| tc.level_under(cx, value, own))
        .first()
        .into_iter()
        .is_some_and(|it| matches!(tc.m.view(it), View::Data(d, ..) if !tc.m.data(d).info().plain));
        .is_some_and(|it| tc.is_stuck(it) && tc.head_of(it).tag() != Tag::Var);
        .iter()
        .map(|it| it.proves)
        .map(|it| tc.fold(it.0));
        .map(|it| tc.m.force(it))
        .map_or(Part::Absent, Listed::part);
        .map_or(Vec::new(), |it| it.1)
        .then_some(sums)
        .with("a_way_was_cut", Part::Flag(!s.cut_at.is_empty()))
        .with("at", at)
        .with("goal", Part::says(cx, goal));
        .with("left", Part::Tm(cx, left))
        .with("of_no_plain_type", Part::Flag(no_plain));
        // an argument that the rest does not name, and that can prove nothing, is not bound
        // at a statement that is no path, a premise that ends in one is a side road
        // each function of one argument: its place, where it comes from, and where it goes if that is no path
        // under a call at `Dec`, a premise that is other data may reach the witness
        // what happens to have been proved before is not at hand: the order would tell
        at.is_some()
        attempt: fn(&mut Self, &mut Seeker, Val, Since) -> Came,
        back: false,
        cases.in_a_row = in_a_row;
        cases.in_a_row |= record.is_some() && !cases.a_level && !self.decides(goal);
        cases: &mut Cases,
        Class::NothingFound,
        else {
        entry,
        Err(_) => no,
        for (j, var) in args
        for (lemma, in_brackets, at_0, own) in entries.iter().cloned() {
        for f in &seeker.rules.has.facts[..self.listed] {
        for j in (0..=now.len()).rev() {
        found = proof(tc, listed, rules, tc.goal, true);
        goal: Val,
        goal: Val,
        heads.extend(
        holds.is_some()
        if !all.iter().any(|it| it.lemma == f.lemma) {
        if !self.failed.iter().any(|it| met(&it)) {
        if idle {
        if in_a_row {
        if let Some(it) = self
        if let Some(proof) = seeker.closes(goal) {
        if pi.tag() != Tag::Pi {
        if seeker.rules.search.met_a_numeral.get() && !peels {
        if self.failed_before(seeker, told, false) {
        in_brackets,
        it.by_normal_forms,
        it.keeps_the_listed,
        it.looks_up,
        it.peels,
        it.searches,
        Kind::NoProofFound,
        lemma,
        let (back, a, _) = *maps.iter().find(|it| it.2.is_none())?;
        let (back, mut proposed) = (
        let (cx, facts, mut noted) = (self.cx, self.rules.has.facts.clone(), self.binds());
        let (cx, pi) = (seeker.cx, seeker.tc.m.force(goal));
        let (cx, plain) = (seeker.cx, since.is_none());
        let (dec, [again, family]) = (
        let (from, ..) = *maps.iter().find(|it| Some(it.1) == b && it.2 == Some(a))?;
        let (in_the_row, mut inside) = (self.row.len(), Tm(0));
        let (levels, [x, y], [first, second]) = (
        let (mut left, mut written, mut computed) = (Vec::new(), None, None);
        let (mut maps, tc) = (Vec::new(), &mut *self.tc);
        let (now, depth, terms) = (
        let (own, all, facts) = (
        let (premise, args) = (
        let (tc, mut sums) = (&mut *seeker.tc, Vec::<Sum>::new());
        let (to, _, b) = *maps
        let (ways, mut by_cases) = (
        let (written, depth) = (self.tc.spelled(self.cx, ty, false), self.cx.depth);
        let [k, l] = [dom, rest].map(kan);
        let [pairs, to, from] = [0, 1, 2].map(|k| m.eval_in(cx.env, made[k]));
        let across = |number: usize| [own, own + 1, all.wrapping_sub(1)].contains(&number);
        let ahead = left.iter().find(|it| choice && seeker.end_of(it.1).0 == 0);
        let at = self
        let barred = self.bars(seeker, (ty, Step::ByDiscrete));
        let between = tc.path_type(family, first, second);
        let bound = self.bound_now(seeker);
        let came = if since == Some(&[]) {
        let came = self.prove(seeker, statement, Some(&[]))?;
        let choice = left.len() > 1 && seeker.end_of(goal).0 == 0;
        let cx = seeker.cx;
        let decided = tc.app(dec, &[between]);
        let entered = seeker.enters(pi, |seeker, inner| {
        let fits = self.tc.instance(
        let fitted = self.fits(&Rule::Fact(n), goal);
        let found = seeker.rules_for(goal);
        let from = self.barred_by.len();
        let from = self.barred_by.len();
        let further = [since.unwrap_or_default(), &[goal]].concat();
        let head = self.tc.m.eval_in(self.cx.env, head);
        let head = self.tc.of_levels(ALWAYS, &[k?, l?])?;
        let holds = self
        let idle =
        let in_a_row = cases.in_a_row;
        let in_a_row = since.is_some_and(|it| !it.is_empty());
        let its = seeker.end_of(dom);
        let its = self.end_of(ty);
        let kan = |ty| {
        let left = match s.prove(seeker, goal, Some(&[]))? {
        let levels = Rc::<[u32]>::from_iter((0..tc.m.levels_of(d)).map(|j| tc.pattern_level(j)));
        let listed = opened(tc, heads, &[]);
        let m = &mut *self.tc.m;
        let made = record.and_then(|ty| self.tc.as_pairs(cx, ty, cases, way));
        let met = Vec::from_iter(
        let met = |it: &&Failed| it.goal == goal && (it.inside || !inside);
        let mut heads = Vec::new();
        let mut named = vec![false; now.len()];
        let mut no = No::new(
        let mut rules =
        let mut rules = Vec::from_iter(found.into_iter().chain([Rule::Shape(None)]).map(numbered));
        let numbered = |rule: Rule| match &rule {
        let others = Vec::from_iter(premises.filter(|var| !says_a_level(self.tc, self.cx, var.ty)));
        let owed_to = self.barred_by[from..]
        let own = Vec::from_iter(levels.iter().map(|&p| tc.m.level_param(p)));
        let peels = seeker.rules.search.peels;
        let place = |tc: &mut Tc, ty: Val| {
        let premise = f.of.premise(seeker.tc);
        let premises = args
        let record = noted.of(facts[n].of.open[places[0]].key).filter(|_| fits);
        let same = |it| it == step || (it, step) == (Step::Entering, Step::ByDiscrete);
        let Some(((dec, sort), level)) = (!barred && self.by_discrete.0)
        let Some((a, b, ty)) = seeker.tc.decides_a_path(cx, goal) else {
        let Some((dom, _)) = seeker.tc.term_pi(pi) else {
        let Some((ty, level)) = seeker.tc.level_of(seeker.cx, goal) else {
        let Some(d) = tc.built_in(&format!("Prim.Derive.{name}")) else {
        let Some(Some(made)) = made else {
        let statement = [(y, again), (x, written)]
        let statement = tc.m.eval_in(cx.env, statement);
        let tc = &mut *seeker.tc;
        let term = tc.def(d, &own);
        let told = seeker.told(goal);
        let wants = seeker.wanted_by(dom);
        let was_bound = |it: &&Failed| {
        let written = tc.m.quote(cx, ty);
        levels,
        Lists {
        loop {
        match came {
        match self.as_a_whole(seeker, goal, since)? {
        no.says_little = Some(4);
        Ok(came
        Ok(came)
        Ok(entered.ok_or_else(|| {
        Ok(Err(ahead
        Ok(fitted.map(|fitted| (made[0], fitted)))
        Ok(proof) => no.with(
        others.into_iter().map(|var| self.end_of(var.ty)).collect()
        places[1..]
        proof(tc, (Vec::new(), Rc::default()), rules.clone(), goal, false).ok()
        return Err(no);
        return Err(no);
        return Err(no);
        rules.sort_by_key(|&(n, takes, _)| (across(n), takes, !(own..=all).contains(&n)));
        s.cut_at.clear();
        s.failed.clear();
        s.retracts.push(
        s.wanted.extend(seeker.wanted_by(ty));
        s.wanted.extend(seeker.wants(&f.of.args, premise));
        Search {
        seeker.tc.at,
        seeker.tc.m.deeper();
        seeker: &mut Seeker,
        self.barred_by.extend(at);
        self.barred_by.extend(holds.flatten());
        self.bound
        self.bound.pop();
        self.bound.push(Bound {
        self.bound[j].ends_in.is_none_or(|its| self.is_wanted(its))
        self.by_discrete.1 |= !barred;
        self.decided();
        self.deciding.pop();
        self.deciding.push((ty, Step::ByDiscrete));
        self.failed
        self.failed.push(Failed {
        self.proposed = Some(proposed);
        self.proved.retain(|it| it.1 <= self.bound.len());
        self.row.extend(in_a_row.then_some((goal, came.ok())));
        self.row.truncate(in_the_row);
        self.tc
        self.tc
        self.tc.end_of(ty, self.tc.cx.depth)
        self.wanted.iter().any(|it| it.may_agree(its))
        self.wants(&args, &premise)
        since: Since,
        Some([a, b?, to, from, back])
        Some(and_its_own(tc, listed))
        Some(self.tc.m.apps(head, [dom, rest]))
        taken: Taken::Fact {
        tc.cx,
        tc.notes.truncate(notes);
        ty,
        way: Option<usize>,
        while let Some(j) =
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
        } else if !s.normal_forms && !s.cut_at.is_empty() {
        } else if let Some(sums) = s
        } else {
        } else {
        }))
        });
        });
        })?;
        },
        },
        },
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
    "always",
    "path_prop",
    "prop_path",
    "prop→set",
    "retract_discrete",
    "retract_prop",
    "retract_set",
    "×_discrete",
    "Π_prop",
    "Π_set",
    "Σ_prop",
    "Σ_set",
    "∥∥₁_prop",
    "⊥_prop",
    (
    (givens, entries): (Vec<Term>, Rc<[Listed]>),
    (level == its).then_some((a, b))
    (rules.left, rules.rounds.second) = ((u32::MAX, u32::MAX), true);
    (s.cases.a_level, s.cases.in_a_row) = (a_level, in_a_row);
    (seeker.rules.search.by_normal_forms, s.normal_forms) = (false, false);
    ) -> Came {
    ) -> Res<Option<(Tm, Instance)>> {
    ) = (true, false, true, true, false);
    );
    );
    );
    // (what is spelled as it is wanted comes first)
    // a code is a value that text may read, so it keeps the shape of the row
    // a goal that says no level and is no path may be data: it is taken only where an entry ends in the same constant or variable
    // a lemma that a listed term has settled is wanted at other terms too
    // a proof that goes by how the goal is written
    // to unfold a definition may give it parts
    /// `Dec (a ≡ b)` from `Discrete` of its type.
    /// `Discrete T` is entered
    /// `Discrete T` is wanted for a goal `Dec (a ≡ b)`
    /// `None`: it may prove something whatever is wanted
    /// First what has no premise, then what no list brings. A rule that leads across is put off to the end; last, a data type as a sum.
    /// of each fact that carries a statement along a retract: the places of the two types, the two functions and the path
    /// such a premise is looked at again in normal form
    /// The attempt; and again, if it failed at a goal of the row that was under way, while each try proves another.
    /// The fact fitted at the pairs of what stands for its first type; and the pairs.
    /// the goals proved, each with how much was bound there
    /// the goals to which steps across have led and that are done with
    /// the innermost step around it that barred a goal on the way: the failure holds while that does
    /// the rules that have failed at a premise that leads aside
    /// The sums, if a data type has been met that can be seen as one.
    /// the types of the variables that were bound there
    /// under its two binders too
    /// what a goal that says no level may end in
    /// What makes of a proof of `rest` the constant function from `dom`: a call, so that the proof stands under no binder.
    /// What those premises end in that say no level.
    /// where those of the innermost row begin
    /// whether [`Search::by_discrete`] is tried, and whether it was wanted
    /// Whether the goal has failed where each variable that may prove something now was bound too, and each that is named was bound at the same place.
    /// Whether the step is under way at this type. To want `Discrete T` where it has been entered is to go round.
    /// With each variable told by its level, so that it reads alike in a longer context.
    Anew,
    barred_by: Vec<usize>,
    bound: Vec<Bound>,
    bound: Vec<Tm>,
    by_discrete: (bool, bool),
    ByDiscrete,
    cases: Cases,
    cut_at: Vec<usize>,
    deciding: Vec<(Val, Step)>,
    determined(tc, "hlevel-goal-is-not-determined")?;
    done.unwrap_or_else(|it| std::panic::resume_unwind(it))
    ends_in: Option<Ending>,
    Entering,
    entry: usize,
    Err(match s.prove(seeker, goal, Some(&[]))? {
    facts.extend(opened(tc, heads, &[]));
    failed: Vec<Failed>,
    fn along_a_retract(
    fn always(&mut self, dom: Val, rest: Val) -> Option<Val> {
    fn as_a_whole(&mut self, seeker: &mut Seeker, goal: Val, since: Since) -> Came {
    fn bars(&mut self, seeker: &mut Seeker, (ty, step): (Val, Step)) -> bool {
    fn bound_now(&mut self, seeker: &mut Seeker) -> Vec<Tm> {
    fn by_discrete(&mut self, seeker: &mut Seeker, goal: Val, left: Tm) -> Came {
    fn by_the_rules(&mut self, seeker: &mut Seeker, goal: Val, since: Since) -> Came {
    fn carries_along_a_retract(&mut self, args: &[Arg]) -> Option<[usize; 5]> {
    fn decided(&mut self) {
    fn decides(&mut self, ty: Val) -> bool {
    fn end_of(&mut self, ty: Val) -> Ending {
    fn entered(&mut self, seeker: &mut Seeker, goal: Val, since: Since) -> Came {
    fn failed_before(&mut self, seeker: &mut Seeker, goal: Tm, inside: bool) -> bool {
    fn fails(&mut self, seeker: &mut Seeker, goal: Tm, inside: bool, from: usize) {
    fn is_wanted(&self, its: Ending) -> bool {
    fn prove(&mut self, seeker: &mut Seeker, goal: Val, since: Since) -> Came {
    fn serves(&self, j: usize) -> bool {
    fn sums_if_wanted(&self, seeker: &mut Seeker) -> Option<Vec<Sum>> {
    fn told(&mut self, ty: Val) -> Tm {
    fn wanted_by(&mut self, ty: Val) -> Vec<Ending> {
    fn wants(&mut self, args: &[Arg], premise: &[bool]) -> Vec<Ending> {
    fn while_the_row_grows(
    for (n, f) in has.facts.iter().enumerate() {
    for f in facts.map(|f| &f.of) {
    for name in &LEVELS[FIRST_RULE..] {
    for ty in Vec::from_iter(seeker.hypotheses.iter().map(|it| it.ty)) {
    found.map(Made::of)
    goal: Tm,
    goal: Val,
    heard: bool,
    if !heard {
    if !seeker.tc.advises() {
    if found.as_ref().is_err_and(|no| no.looked()) && tc.turns_to_eta() {
    if no_entry && (a_level || seeker.tc.decides_a_path(cx, end).is_none()) {
    in_brackets: Rc<[bool]>,
    inside: bool,
    it.of.settled.iter().any(Option::is_some)
    lemma: Lemma,
    let ((b, its), (a, level)) = (tc.level_of(cx, other)?, tc.level_of(cx, one)?);
    let (cx, has) = (
    let (in_a_row, mut copied) = (!a_level && !seeker.decides(goal), false);
    let (its, a_level) = (seeker.end_of(goal), says_a_level(seeker.tc, cx, goal));
    let (listed, mut heads) = (facts.len(), Vec::new());
    let (listed, notes) = ((list.givens, list.listed), tc.notes.len());
    let (seeker, mut s) = (
    let (tc, facts) = (&mut *seeker.tc, &seeker.rules.has.facts);
    let at = s
    let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| work(tc)));
    let end = seeker.tc.open_some(goal, &[], usize::MAX).1;
    let it = &mut rules.search;
    let left = loop {
    let list = List::read(tc, &given, true)?;
    let mut all = Vec::<Unopened>::new();
    let mut entries = has.facts[..listed]
    let mut found = proof(tc, listed.clone(), rules.clone(), tc.goal, true);
    let mut rules = crate::rules::Rules::of(has.clone(), Rc::default(), entries);
    let no = no
    let no = no.with("@vain", vain.unwrap_or(Part::Absent));
    let no = No::new(
    let no_entry = its.0 == 0
    let no_plain = of
    let of = [4, 2]
    let outer = std::mem::replace(&mut tc.cx, cx);
    let plain = anew(tc, list.facts.iter().filter(|it| is_a_copy(it)), &[]);
    let rules = and_its_own(tc, [&list.facts[..], &plain].concat());
    let vain = waits.then_some(Part::Tm(cx, left));
    let value = tc.m.eval_in(cx.env, left);
    let waits = of
    levels: Rc<[u32]>,
    listed: usize,
    met_again: bool,
    normal_forms: bool,
    opened(tc, all, givens)
    owed_to: Option<usize>,
    proved: Vec<(Tm, usize, Val)>,
    retracts: Vec<Option<[usize; 5]>>,
    row: Vec<(Val, Option<Val>)>,
    row_from: usize,
    Rules(facts, listed)
    Rules(facts, listed): Rules,
    s.by_discrete.0 = no_entry;
    s.failed.clear();
    s.wanted.extend((!a_level).then_some(its));
    seeker.tc.has_refused(&no);
    standing_in(tc, cx, |tc| {
    standing_in(tc, cx, |tc| {
    tc.cx = outer;
    tc.level_under(cx, ty, 2).is_some()
    tc.opened_all(heads, givens, false)
    tc: &mut Tc,
    told: Option<Tm>,
    ty: Val,
    ty: Val,
    Unopened {
    wanted: Vec<Ending>,
    wants: Vec<Ending>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    })
    };
#[derive(Clone)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Default)]
) -> Res<Tm> {
) -> Unopened {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `hlevel` (s4 §4.13): `IsProp T`, `IsSet T`, `Discrete T` and `Dec (a ≡ b)` by the structure of the type. At each part every rule is tried, with no bound,
//! so the verdict hangs on no order. It ends by the question where a premise leads.
/// A listed term has settled an argument of the lemma.
/// A proof, or the statement that is left.
/// A step at a type that could lead on forever.
/// Of another tactic's entries, those that are no functions or end in a level. Each: the lemma, its brackets, its type at level 0, how many levels it has of its own.
/// The goals from which a row of steps across leads here; `None`: no rule is applied that leaves a premise.
/// The lemmas, each once, opened anew.
/// The listed rules and then `hlevel`'s own, and how many are listed.
/// The prelude's lemmas that `hlevel` names; from `FIRST_RULE` on they are its own rules.
/// The types of which the two speak, if both say one level.
/// Whether the type says a level under its binders.
/// With `cx` for the call's context.
];
const ALWAYS: usize = 2;
const EMPTY: usize = 10;
const FIRST_RULE: usize = 4;
enum Step {
fn and_its_own(tc: &mut Tc, mut facts: Vec<Fact>) -> Rules {
fn anew<'f>(tc: &mut Tc, facts: impl Iterator<Item = &'f Fact>, givens: &[Term]) -> Vec<Fact> {
fn is_a_copy(it: &Fact) -> bool {
fn opened(tc: &mut Tc, heads: Vec<Unopened>, givens: &[Term]) -> Vec<Fact> {
fn proof(
fn standing_in<T>(tc: &mut Tc, cx: Cx, work: impl FnOnce(&mut Tc) -> T) -> T {
fn unopened(
impl Search {
impl Seeker<'_, '_, '_> {
pub fn by_these_rules(tc: &mut Tc, cx: Cx, rules: &Rules, goal: Val) -> Option<Tm> {
pub fn hlevel(tc: &mut Tc, given: Given) -> Res<Made> {
pub fn of_one_level(tc: &mut Tc, cx: Cx, one: Val, other: Val) -> Option<(Val, Val)> {
pub fn rules_of(tc: &mut Tc, cx: Cx, entries: &[(Lemma, Rc<[bool]>, Val, usize)]) -> Option<Rules> {
pub fn says_a_level(tc: &mut Tc, cx: Cx, ty: Val) -> bool {
pub mod leads;
pub mod shape;
pub struct Rules(Vec<Fact>, usize);
pub(crate) const LEVELS: [&str; 14] = [
struct Bound {
struct Failed {
struct Search {
type Came = Res<Result<Val, Tm>>;
type Since<'s> = Option<&'s [Val]>;
use antt_tree::finding::Kind;
use antt_values::{Cx, Node, Tag, Tm, Val, View};
use crate::added::*;
use crate::lemma::{Arg, Lemma, argument_of};
use crate::no::{Class, Part};
use crate::rules::{Fact, Given as Term, Listed, Lists, Taken, Unopened};
use crate::search::fit::{Instance, Rule};
use crate::search::proof::Proof;
use crate::search::seeker::{Ending, Seeker};
use crate::search::{List, determined};
use crate::{Given, Made, No, Res, Tc};
use leads::{DECIDED, Leads};
use shape::{Cases, Sum, goes_by_cases};
use std::collections::VecDeque;
use std::rc::Rc;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
