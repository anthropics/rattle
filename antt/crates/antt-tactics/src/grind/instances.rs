





















































                                && !(last && self.has_been_met((lemma, key), &way, &at))
                                .collect(),
                                .filter_map(|it| self.told_by_both(&way, it))
                                .iter()
                                .iter()
                                .map(|&n| (n != NO_TERM).then(|| self.head(self.spine(n).0)));
                                longer.push((way, at));
                                self.fits(lemma, (form, n), way.clone(), (lets, WAYS))?
                                || had.insert((Vec::from_iter(roots), Vec::from_iter(heads), near)))
                            (if applied { &mut level } else { &mut above }).push(it);
                            // (calls of one function at the same levels may fit in the same ways)
                            _ => self.fits(lemma, (form, n), way.clone(), (later, WAYS))?,
                            _ if k == first => {
                            alone.insert((form, n), (!self.of_matching.short).then_some(its));
                            at[k] = n;
                            continue;
                            found.extend(longer.into_iter().map(|(terms, at)| Fit { terms, at }));
                            if (calls == 1
                            let heads = at
                            let its = self.fits(lemma, (form, n), none.clone(), (lets, WAYS))?;
                            let mut at = at.clone();
                            let near = at.iter().any(|&n| self.is_near(n, near_to));
                            let roots = way.iter().map(|n| n.map(|n| self.root_alike(n)));
                            return Ok((found, true));
                            self.cut(Count::Ways);
                            self.is_fresh(it, round, false);
                            self.of_matching.short = false;
                            Some(Some(its)) if !self.differ_in_code(&way, its) => its
                            {
                            || !self.may_be_met(lemma, form, n)
                            || last && !near()
                            || self.is_near(n, near) || at.iter().any(|&n| self.is_near(n, near));
                            }
                            }
                        && self.how.means.wide
                        // (a later call is fitted by itself, once, unless a part of it needs what another call tells)
                        // (an application is as tall as its function)
                        called.entry(it).or_insert(top);
                        false => next.push(it),
                        for way in both {
                        if (applied || goes_up) && met.insert((it, false)) {
                        if k != first && !key.by_values && !alone.contains_key(&(form, n)) {
                        if k <= first && fresh(self, n) != (k == first)
                        if last && found.len() + longer.len() >= FITS {
                        let applied = self.head(it) == Head::App && self.kid(it, 0) == n;
                        let both = match alone.get(&(form, n)).filter(|_| k != first) {
                        let goes_up = depth < tallest && (inner || depth == 0);
                        let near =
                        None => Some(&all[k]),
                        self.back(&mark);
                        self.cut(Count::Nesting);
                        self.instances.near.set(n.0, part.0 + 1);
                        self.is_fresh(n, round, true);
                        self.wants_equal(n, at)?;
                        Some((x, by)) => way[*x].and_then(|n| by.get(&self.root_alike(n))),
                        true => {}
                        true if head == Head::App => level.push(it),
                        {
                        }
                        }
                        }
                        }
                        }
                        };
                    && (it.stage == 3 && (near.is_some() || served) || near.is_some() && asks(it))
                    && vars.len() < POINTS
                    (self.instances.of_each).set(lemma.number, had + u32::from(new));
                    (self.of_instances.by_a_value).extend(by_a_value.then_some(lemma.number));
                    (ty, path) = (cod, self.as_path(step, both[0], both[1]));
                    (Vec::new(), self.by_a_shared_variable(lemma, &ways, &all[k]));
                    _ => below.extend(self.kids(n)),
                    any = true;
                    any |= new;
                    both = at.map(|it| self.read(it, cod));
                    called.insert(d.0);
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    doms.into_iter().collect::<Option<Vec<_>>>(),
                    doms.push(quoted(self.tc.m, self.cx, dom, Val::NONE));
                    end.filter(|_| !vars.is_empty()),
                    false => vec![n],
                    for &(form, n) in terms.into_iter().flatten() {
                    for it in names(self, p) {
                    for it in users {
                    form,
                    fresh(self, n),
                    Head::App => below.extend(self.spine(n).1),
                    Head::Proj(_) => {}
                    if !(self.same(n, at) || self.join_if_they_convert(n, at))
                    if self.instances.near.get(n.0) != part.0 + 1 {
                    let (cod, arg) = (self.tc.m.pi_cod(pi, v), self.read(v, dom));
                    let (top, same) = (self.top(it), self.converts(n, it));
                    let (x, v) = self.bind(under, Name(0), dom);
                    let applied = self.node_of(Head::App, &[both[0], arg], [at[0]; 2], cod);
                    let asks = !key.is.is_empty() || key.stage == 3 && key.by_values;
                    let at = both.map(|it| self.tc.m.app(self.shown(it), v));
                    let by_a_value = new && (asks || runs_forward(lemma, key));
                    let step = Pf::Along(applied, [(0, path)].into(), both[1]);
                    let step = self.pf(step, Of::Path(applied, both[1]));
                    let terms = match &shared {
                    let top = self.top(p);
                    let users = Vec::from_iter(self.users_of(n));
                    match self.head(it) == Head::App && self.kid(it, 0) == n {
                    None => {
                    parts,
                    return Ok((Vec::new(), false));
                    self.add(it);
                    self.add(n);
                    self.head(n),
                    self.instances.by_top.push(top, it);
                    self.instances.last.insert((lemma.number, k, near), round);
                    self.instances.latest.insert(top, round);
                    self.is_fresh(it, round, true);
                    self.is_near(n, near),
                    self.join(same);
                    self.lam(under, &vars, path, Of::Type(all)),
                    self.of_instances.far += u64::from(far && new);
                    self.of_instances.inner.insert(Top(Symbol::Numeral, 0));
                    self.owes(1);
                    self.stated(all),
                    self.toil(1 + users.len() as u64 / 4);
                    self.toil(terms.map_or(0, Vec::len) as u64 / 16);
                    Some(done) => done?,
                    todo.extend(self.spine(it).1);
                    true => self.class_alike(n),
                    vars.push(x);
                    {
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    };
                (all.max().copied(), it.0.number)
                (fit.at.iter()).for_each(|&n| self.is_fresh(n, round + 1, true));
                ) else {
                ))
                );
                .filter_map(|it| self.instances.latest.get(&(it.1, flat)));
                .is_none()
                .iter()
                .then(|| Fit::new(vec![None; lemma.args.len()], &[]));
                // (an early key only joins the numbers, after which the lemma's first key fits; but one that meets a term of the goal
                // (the last keys are tried on all terms at once)
                // (these go by the values, or by numbers that the term does not name)
                // is taken, if the terms of which it asks values are among its calls)
                < calls.filter(|&&it| self.node(it).of_the_text).count()
                all.iter().any(|p| self.node(*p).holes && peels(p))
                any = true;
                away.insert(n, far);
                break;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                for (way, at) in ways {
                for it in self.users_of(n) {
                for n in all {
                for n in self.class(root) {
                found.extend(fits.into_iter().filter(due).map(|fit| (lemma, key, fit)));
                if !(self.is_added(it) || self.node(it).holes) && self.is_in_scope(self.shown(it)) {
                if !(serves && self.how.means.widest && self.instances.paired.insert((f, g))) {
                if !self.is_in_use(key.with) {
                if away.contains_key(&n) || code && far > 0 || self.form(n) == Some(n) && shared {
                if key.stage == 6 && near.is_some() {
                if let Head::Const(d, _) = self.head(f) {
                if looked {
                if self.head(p) == Head::Suc {
                if self.instances.latest.get(&top) != Some(&round) {
                if self.node(p).holes {
                if self.top(n) == self.top(at) && closed(self) {
                it.by_values
                latest = latest.max(Some(it));
                let (cx, under, mut both) = (self.cx, self.a_place(), [f, g]);
                let (f, args) = self.spine(it);
                let (f, mark) = ((it.head, it.ty), self.mark());
                let (fits, looked) = self.fresh_fits(lemma, key, since, roots.as_ref())?;
                let (head, shared) = (self.head(n), self.form(n).is_some_and(constant));
                let (mut longer, shared) =
                let (mut ty, mut path) = (self.type_of(f), self.explain(f, g));
                let (mut vars, mut doms) = (Vec::new(), Vec::new());
                let (says, by) = (
                let (Some(doms), Some(end)) = (
                let a_side = |n: &N| roots.as_ref().is_some_and(|it| it.contains(&self.root(*n)));
                let all = it.2.at.iter().map(|n| away.get(n).unwrap_or(&u32::MAX));
                let all = match inner && met.insert((self.root_alike(n), true)) {
                let all = self.over_holes(&[call]);
                let all = self.tc.m.eval_in(cx.env, all);
                let all = self.tc.m.out().pis(&doms, end);
                let below = if far == 0 { &mut level } else { &mut next };
                let closed = |s: &mut Self| !s.node(n).holes && s.is_in_scope(s.shown(n));
                let code = matches!(head, Head::Code(..) | Head::Data(..) | Head::Record(..));
                let constant = |it| self.fields(it).is_empty();
                let due = |it: &Fit| due(key) || told && it.at.iter().any(a_side);
                let end = quoted(self.tc.m, self.cx, self.ty(says), Val::NONE);
                let far = self.instances.last.get(&(lemma.number, k, None)).copied();
                let from = (From::Instance, Some(it.lemma));
                let inner = self.how.means.wide || self.of_instances.inner.contains(&top);
                let moves = key.by_values || key.known_equal.is_some() || self.peels_to_a_call(key);
                let mut had = Set::default();
                let own = self.instances.last.get(&(lemma.number, k, near)).copied();
                let parts = Vec::from_iter(self.kids(n).iter().map(|&it| self.root_alike(it)));
                let peels = |&p: &N| self.head(p) == Head::Suc && under(self.kid(p, 0));
                let says = self.equation(both[0], both[1]);
                let serves = f != g && (is(self, g) || self.begins_a_key(g));
                let shared = shared.filter(|_| !key.by_values);
                let since = far.max(own).filter(|_| !moves);
                let Some(&it) = self.instances.latest.get(&(top, flat)) else {
                let told = asks(key);
                let top = (self.filed_at(n), flat);
                let top = self.filed_at(n);
                let top = self.filed_at(p);
                let top = self.top(call);
                let under = |n| !matches!(self.head(n), Head::Suc | Head::Hole(_));
                level.extend(if shared { Vec::new() } else { self.class(n) });
                match head {
                match self.unless_deep(|s| s.waits(f, &it.terms, from.0, from.1)) {
                met.insert((
                next.extend(sides.get(&n).into_iter().flatten());
                None => {}
                None if key.stage > 1 || stage == 1 => break,
                return Ok((Vec::new(), false));
                self.cut(Count::Instances);
                self.cx = cx;
                self.instances.by_top.push(top, n);
                self.instances.count.0 += u64::from(counted && !it.for_levels);
                self.instances.fresh.set(at, round);
                self.instances.put_off.0 = true;
                self.instances.put_off.0 = true;
                self.instances.taken_at.push(root, k);
                self.is_fresh(n, round + 1, true);
                self.is_fresh(n, round, true);
                self.know(says, by, From::Case)?;
                self.met.a_call_fired |= waits && *its != top;
                self.met.wants.widest |= serves;
                self.node(n).of_the_text && self.node(n).val.stuck(),
                self.of_instances.inner.insert(top);
                self.of_instances.taken.insert(it.lemma);
                self.see(n);
                self.top(n),
                served && (!it.is.is_empty() || runs_forward(lemma, it)) || short && it.stage == 4
                sides.entry(a).or_default().push(b);
                sides.entry(b).or_default().push(a);
                some = true;
                Some(new) => {
                todo.extend(args);
                todo.extend(self.kids(n));
                todo.extend(self.kids(p));
                ways = longer;
                while let Some((dom, pi)) = ty.some().and_then(|ty| self.tc.term_pi(ty))
                {
                |&(form, top)| (self.instances.by_top.get(&top).iter()).map(move |&n| (form, n));
                |it: &Key| !it.is.is_empty() && it.is.iter().all(|is| it.calls.contains(&is.0));
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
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
                };
                };
            && !std::mem::replace(&mut self.instances.far.0, true)
            && (self.of_instances.sides.iter()).any(|&it| self.same(it, n))
            && lemma.premises().next().is_none()
            && self.a_round(goal, false)?)
            && self.instances.regrouped.at()
            (_, args) => args,
            (f, args) if args.is_empty() => self.kids(f).to_vec(),
            (fit.at.iter().map(|&n| what(s.node(n))).max()).unwrap_or(0)
            (found.iter()).for_each(|it| *fits.entry(far(it)).or_default() += 1);
            );
            ..lets
            .filter(|_| key.stage == 4)
            .map(N)
            // (a sealed definition is the term's own head)
            // (near the goal, or once it has served, a repeated number fits early where the arithmetic equates the two)
            // (too many fits: the nearest go alone, and of these the fits of the lemma that has the fewest; the others are sought again)
            _ => self.top(n),
            _ => Vec::new(),
            all.extend(power.then_some((call, Top(Symbol::Numeral, 0))));
            all.max().copied()
            behind = self.how.chain.saturating_sub(1);
            by.entry(root).or_default().push(it);
            by_the_text: false,
            chain: behind.saturating_add(1),
            closed: key.by_values && due,
            flat &= new && hole || matches!(self.head(p), Head::Code(Code::Cases, _));
            follows: !due,
            for &call in &key.calls {
            for (k, last) in order.zip((0..calls).map(|it| it + 1 == calls)) {
            for (key, k) in (lemma.keys.iter().zip(0..)).filter(|it| due(it.0) || early(it.0)) {
            for g in self.class(a) {
            for it in self.writings(p) {
            for it in self.writings_by(n, Some(&called)) {
            for its in names(self, n).iter().filter_map(|it| called.get(it)) {
            for n in (from..self.terms.len() as u32).map(N) {
            for n in Vec::from_iter(rest.flat_map(|it| it.2.at)) {
            for p in self.over_holes(&calls) {
            forms.push(all);
            found.extend(ways.into_iter().map(|(terms, at)| Fit { terms, at }));
            found.sort_by(|a, b| a.at.cmp(&b.at));
            Head::Num(_) => Top(Symbol::Numeral, 0),
            if !(self.node(p).holes && met.insert(p)) {
            if !matches!(top, Top(Symbol::Head(Head::Var(..)) | Symbol::Itself(_), 0)) {
            if !self.instances.spelled.insert((n, names)) {
            if !self.is_seen(n) {
            if far && self.of_instances.far >= FAR {
            if had >= share {
            if latest <= since {
            if lemma.large && near.is_none() && !self.instances.far.0 {
            if let Says::Le(a, b) = self.says(self.facts.all[k].says) {
            if let Some(root) = root.filter(|_| !roots[..j].contains(&root)) {
            if new && !hole {
            if next.is_empty() {
            if roots.contains(&root) && met.insert(root) {
            if self.instances.fresh.get(at) != round {
            if self.instances.of_each.get(lemma.number) >= share {
            if self.note_if_new(it.lemma, &terms) {
            if whole && !self.node(n).holes {
            kept!(self.of_instances.peels, call, {
            let (away, mut fits) = (self.how_far_from(goal), Map::<_, u32>::default());
            let (f, args) = self.spine(call);
            let (lemma, terms) = self.instances.taken[k as usize].clone();
            let (new, hole) = (met.insert(p), matches!(self.head(p), Head::Hole(_)));
            let (top, waits) = (
            let a = self.equal.joined[k].0;
            let again = |it: &Key| {
            let all = it
            let all = s.on_the_way(&calls).into_iter().map(|it| s.tc.m.aux(it));
            let all = self.forms_of_a_part(call).into_iter();
            let applied = |&it: &N| (self.head(it) == Head::App).then(|| self.kid(it, 0));
            let asks =
            let at =
            let at = 2 * n.0 + u32::from(flat);
            let brought = || fit.at.iter().any(|&n| self.node(n).chain > 0);
            let calls = s.terms.calls.get(&n).cloned().unwrap_or_default();
            let calls = Vec::from_iter(lemma.keys.iter().flat_map(|it| it.calls.clone()));
            let due = |it: &Key| has_its_turn(it, (stage, others)) || again(it);
            let early = |it: &Key| {
            let far = lemma.large && (near.is_none() || self.instances.far.0 && brought());
            let far = |it: &(&Rc<Lemma>, &Key, Fit)| {
            let first = found.iter().map(rank).min();
            let fit = since
            let had = self.instances.of_each.get(lemma.number);
            let mut above = Vec::new();
            let mut all = Vec::from_iter(all.map(|it| (it, self.top(it))));
            let mut latest = None;
            let mut met = Set::default();
            let mut next = Vec::new();
            let mut terms = it.values.clone();
            let mut ways = vec![(none.clone(), vec![NO_TERM; calls])];
            let n = self.equal.seen[k];
            let n = self.equal.seen[k];
            let now = self.roots_alike(&terms);
            let order = ([first].into_iter()).chain((0..calls).filter(|&k| k != first));
            let others = self.instances.others.0;
            let own = |&d: &u32| matches!(s.head(s.spine(n).0), Head::Const(it, _) if it.0 == d);
            let power = self.instances.stage.0 >= 5 && self.operation(call) == Some(K::Pow);
            let rank = |it: &_| (far(it).0, fits[&far(it)]);
            let rest = found.extract_if(.., |it| Some(rank(it)) != first);
            let root = self.root(self.equal.joined[k].1);
            let root = self.root_alike(*args(it.1).get(j)?);
            let served = self.of_instances.served.contains(&lemma.number);
            let short = self.of_instances.short.contains(&lemma.number);
            let Some(f) = self.form(a).filter(|&f| is(self, f) && met.insert(f)) else {
            let top = self.filed_at(n);
            let tops = Vec::from_iter(self.tops_of(part).into_iter().rev());
            let whole = std::iter::successors(Some(n), applied).any(|it| fit.at.contains(&it));
            let x = (lemma.args.iter()).position(|it| it.hole == p)?;
            level = above;
            level = next;
            match self.take(lemma, key, &fit, true)? {
            matches!(s.head(n), Head::Code(Code::Lam, _))
            n => (self.room(1) as u32 / 2 / (n + lemmas.len() as u32)).max(SHARE),
            n if n + lemmas.len() as u32 <= FEW_LEMMAS && self.reads_at_length() => u32::MAX,
            n if n == 0 || !self.may_be_put_off() => u32::MAX,
            Rc::<[N]>::from(self.walk(&tops, Self::counts))
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return had.1.clone();
            return known;
            return Ok((Vec::from_iter(fit), since.is_none()));
            return Ok((Vec::new(), false));
            return Ok(false);
            return Ok(false);
            return Ok(false);
            return Ok(false);
            return Ok(false);
            return Ok(false);
            return Ok(None);
            return Ok(Some(false));
            return Ok(Some(false));
            return Ok(Some(false));
            return Ok(Some(false));
            return Ok(Some(self.equal.seen.len() > seen));
            return Ok(true);
            Says::Le(a, b) | Says::Eq(a, b) => vec![b, a],
            Says::Opaque | Says::Record | Says::Data => vec![self.type_term(part)],
            self.come_near(part, roots);
            self.cut(Count::Instances);
            self.has_steps()?;
            self.instances.before.0 = self.terms.len() as u64;
            self.instances.known.insert((lemma, now));
            self.instances.long_wait.0 = true;
            self.instances.regrouped.0 += 1;
            self.instances.taken_at.push(root, k);
            self.instances.used_up.0 = true;
            self.instances.written.0 = 0;
            self.is_fresh(n, self.instances.round.0 as u32, true);
            self.mark_all_fresh();
            self.mark_all_fresh();
            self.of_instances.short.insert(lemma.number);
            self.of_instances.tallest = self.node(call).height.max(self.of_instances.tallest);
            self.out_of_reach();
            self.out_of_reach();
            self.taken_anew(self.equal.joined_alike[k].0);
            self.toil(1);
            self.toil(all.len() as u64 / 4);
            self.toil(terms.len() as u64);
            Set::from_iter(all.iter().map(|&n| self.root(n)))
            tall: of(self, |it| it.built),
            terms.push(Some(N(u32::MAX - it.head.0)));
            terms.retain(|&(form, n)| {
            todo.extend(self.kids(f).iter().copied().chain(args));
            todo.extend(self.kids(p));
            told: false,
            told: lets.twice && !key.is.is_empty() && key.stage == 3,
            twice: key.by_values && due,
            Vec::from_iter(all.filter(|d| !own(d)))
            Vec::from_iter(it.iter().flat_map(at))
            ways.iter().all(|it| it.0[x].is_some()).then_some((j, x))
            while let Some(n) = level.pop() {
            while let Some(n) = level.pop() {
            |(a, b): (&Option<N>, &Option<N>)| a.zip(*b).is_none_or(|(a, b)| self.alike(a, b));
            || self.a_round(goal, false)?
            || self.a_round(goal, true)?
            || self.at_instances()?
            || self.has_to_follow()
            || self.of_instances.served.contains(&lemma.number)
            || self.one_more_function()?
            || std::mem::take(&mut self.instances.put_off.0) && self.take_lemmas(goal)?)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            };
            };
        !read && self.call.takes_any_term(self.tc)
        &mut self,
        &mut self,
        &mut self,
        (a.iter().zip(b).all(agree)).then(|| a.iter().zip(b).map(|(a, b)| a.or(*b)).collect())
        (all.iter()).any(|b| a.iter().zip(b).filter_map(|(a, b)| a.zip(*b)).any(differ))
        (key.calls.iter()).any(|&call| {
        (self.instances.far.0, self.of_instances.far) = (true, 0);
        (self.of_instances.flat).insert((first, key.calls.len()), flat);
        (terms.iter().map(|it| it.map(|n| self.root_alike(n)))).collect()
        (ways.len() > 1 && terms.iter().all(|it| it.0 == form)).then_some(())?;
        // (`first` is the first call that meets a fresh term)
        // (a fit with no call goes by the terms that are put for its variables)
        // (a wider fit may leave the instance's call apart from the term)
        // (all that is known to be empty is one term, so a lemma could go round at a call that is empty as its argument is: it waits
        // (from stage 3 on keys fit more terms, from stage 6 on a power fits a numeral, and long chains wait no longer)
        // (functions that are still to come into use keep half of the count)
        // (most keys meet nothing new)
        // (terms with one head over parts that are alike fit in the same ways, unless they tell levels)
        // (the whole call of a key that was cut short comes into sight)
        // (where a call has a known value, the later calls only tell what it leaves open)
        // (where instances crowd, long chains wait until no split is left)
        // (with the count used up, the terms of the goal itself still get their instances)
        // for the keys of stage 3)
        // What uses a term that has moved is fresh; so is what uses its class, if a key may go through the term.
        /// by lemma, key and the part of the goal to which the terms were near: its last round
        /// each as it was first noted, and under which root
        /// for each term, the part of the goal to which it came near, plus one
        /// for each term, the round in which it was last fresh, and that in which it was last new (`key_is_flat`)
        /// how far the terms in sight have been joined with their writings
        /// how many definitions the keys call
        /// how many instances each lemma has; while functions are still to come into use, it leaves some for them
        /// how many terms had been read before the first instance
        /// instances at the end of long chains were left for later
        /// pairs of numbers whose equation was put to the arithmetic, each with the count of facts
        /// the keys of stage 6 are in use ahead of their stage
        /// the laws of large records are taken far from the goal too
        /// the same by the present roots
        /// the same for any term with this top
        /// the terms in sight by their tops, and how far the lists of equal.rs have been gone through
        /// the third count is in use
        /// up to which stage keys are in use, less 1
        alike
        any
        away
        before: Number,
        by_top: Lists<Top, N>,
        called: Number,
        calls.any(|&it| matches!(self.top(it), Top(its, more) if its == head && more > args))
        count: Number,
        counted: bool,
        far: Flag,
        fit: &Fit,
        flat
        for &at in fit.at.iter().filter(|_| wide) {
        for &call in &key.calls {
        for &call in &key.calls {
        for &it in terms {
        for (j, &root) in roots.iter().enumerate() {
        for (lemma, key, fit) in found {
        for depth in (0..=tallest).filter(|_| tallest > 0) {
        for far in 0.. {
        for first in 0..calls {
        for flat in [false, true].into_iter().take(1 + usize::from(new)) {
        for it in self.instances_at(lemma, key, fit)? {
        for k in 0..self.equal.joined.len() {
        for k in 0..self.facts.all.len() {
        for k in 0..self.instances.seen.at() {
        for k in new {
        for k in new {
        for k in new {
        for k in self.instances.taken_at.get(&gone).to_vec() {
        for lemma in &lemmas {
        for lemma in self.lemmas.all.so_far() {
        for n in (from..self.terms.len() as u32)
        for n in (self.equal.seen.so_far().into_iter()).filter(|_| !called.is_empty()) {
        for terms in (all.iter_mut()).filter(|_| key.calls.len() > 1 && lemma.levels.is_empty()) {
        fresh: Row<u32>,
        if !(self.lemmas.all.iter().flat_map(|it| &it.keys)).any(|it| it.stage == 6) {
        if !self.how.means.wide && self.instances.stage.0 < 2 {
        if !self.how.means.wide {
        if !self.instances.known.insert((lemma, roots.clone())) {
        if !self.is_due(key, lemma, fit) {
        if !used_up || self.tries > 0 || self.equal.seen.len() as u64 >= self.most(FEW_TERMS) {
        if again && found.len() as u64 > room && self.any_proof_serves() {
        if any && key.stage == 4 && self.premises.trying.is_empty() && self.any_proof_serves() {
        if behind >= self.how.chain && fit.at.len() == 1 && self.regroups(lemma, fit.at[0]) {
        if calls > 1 {
        if counted && behind >= self.how.chain {
        if counted && crowded && behind >= LONG && self.instances.stage.0 == 0 {
        if counted && self.instances.count.0 >= self.room(key.stage) {
        if early && self.node(n).chain > 1 && self.is_empty(n) && round(self) {
        if full && !(near.is_some() && self.any_proof_serves()) {
        if had.0 == (lemmas, last) {
        if key.calls.is_empty() {
        if latest.is_none_or(|it| it.into_iter().max() <= since) {
        if let Some(&known) = self.of_instances.flat.get(&(first, key.calls.len())) {
        if let Some((part, roots)) = near.zip(roots.as_ref()) {
        if roots.as_ref().is_some_and(|it| it.is_empty()) {
        if self.has_been_met((lemma, key), &fit.terms, &fit.at) {
        if self.instances.count.0 == 0 {
        if self.instances.stage.0 + 1 >= u64::from(stage) {
        if self.join_writings() {
        if self.lemmas.all.is_empty() {
        if self.node(n).chain >= self.how.chain && !self.regroups(lemma, n) {
        if self.of_instances.at_the_goal && fit.terms.iter().flatten().any(brought) {
        if stage == 3 || stage == 6 || std::mem::take(&mut self.instances.long_wait.0) {
        if std::mem::replace(&mut self.instances.called.0, names) != names {
        if std::mem::replace(&mut self.instances.wide.0, wide) != wide {
        if used && more && u64::from(n.0) >= self.instances.before.0 {
        joined: Number,
        kept!(self.of_instances.near, part, {
        key: &Key,
        key: &Key,
        known: Once<Taken>,
        last: Table<(u32, u32, Option<St>), u32>,
        latest: Table<(Top, bool), u32>,
        lemma: &Lemma,
        lemma: &Lemma,
        lemma: &Rc<Lemma>,
        let (before, is) = (self.facts.all.len(), |s: &Self, n| {
        let (j, x) = args(form).into_iter().enumerate().find_map(told)?;
        let (lemmas, had) = (self.lemmas.all.len(), &self.of_instances.called);
        let (mut any, from) = (false, self.terms.len() as u32);
        let (mut away, mut level) = (Map::default(), self.tops_of(goal.part));
        let (mut found, began) = (Vec::new(), self.steps());
        let (mut found, calls, mut alone) = (Vec::new(), all.len(), Map::default());
        let (mut level, mut met) = (self.equal.moved[new].to_vec(), Set::default());
        let (mut met, mut called) = (Set::default(), Set::default());
        let (mut todo, mut met, mut flat) = (Vec::new(), Set::default(), true);
        let (none, mut forms) = (vec![None; lemma.args.len()], Vec::new());
        let (round, mut any) = (self.instances.round.0 as u32 + 1, false);
        let (round, mut met) = (self.instances.round.0 as u32, Set::default());
        let (Top(head, args), all) = (self.top(f), self.lemmas.all.so_far());
        let again = room > 0 && share == u32::MAX && self.steps() < began + A_CHEAP_ROUND;
        let agree =
        let alike = top == self.top(b) && self.node(a).height == self.node(b).height;
        let all = fit.at.iter().chain(put);
        let args = |n| match self.spine(n) {
        let at = |n: N| 2 * n.0 + u32::from(flat);
        let brought = Brought {
        let brought = |&n: &N| self.node(n).chain > 0;
        let called = self.called_in_keys();
        let calls = self.instances.by_top.get(&top).iter();
        let code = |n| matches!(self.head(n), Head::Code(..));
        let crowded = self.instances.count.0 >= self.most(INSTANCES[0] / 2);
        let differ = |(a, b): (N, N)| (code(a) || code(b)) && !self.alike(a, b);
        let divides = |&it: &N| self.operation(it) == Some(K::Div);
        let due = served || has_its_turn(key, (stage, self.instances.others.0));
        let early = self.instances.stage.0 < 2;
        let empty = |it| matches!(self.head(it), Head::Con(_)) && self.fields(it).is_empty();
        let few = self.instances.count.0 < u64::from(self.how.chain);
        let first = key.calls.first().copied().unwrap_or(NO_TERM);
        let flat = self.key_is_flat(key) && !self.how.means.wide;
        let form = terms.first()?.0;
        let fresh = |s: &Self, n| since.is_none_or(|it| s.instances.fresh.get(at(n)) > it);
        let full = self.instances.used_up.0 && self.instances.count.0 >= self.room(stage);
        let given = || self.node(n).of_the_text || self.kids(n).iter().any(divides);
        let heads = at.iter().filter(|_| !lemma.levels.is_empty());
        let heads = heads.map(|&n| N(1 << 31 | self.spine(n).0.0));
        let in_sight = |it: &Vec<(N, Top)>| {
        let k = self.instances.taken.len() as u32;
        let keys = self.lemmas.all.iter().flat_map(|it| &it.keys);
        let last = self.lemmas.all.last().map(|it| it.number);
        let later = Lets {
        let latest = forms.iter().map(latest).collect::<Option<Vec<u32>>>();
        let latest = |it: &Vec<(N, Top)>| {
        let lemmas = self.lemmas.all.so_far();
        let lets = Lets {
        let met = self.met((lemma, key), &fit.terms, &fit.at);
        let more = (at.iter().copied().chain(heads).chain([which])).map(Some);
        let more = self.instances.more.0 > 0 || self.of_instances.at_the_goal;
        let more = self.instances.more.0 > 0 || self.of_instances.at_the_goal;
        let multiple = || self.kids(n).iter().any(|&it| self.numeral(it).is_some());
        let mut all = Vec::from_iter(forms.iter().map(in_sight));
        let mut any = false;
        let mut behind = all.map(|&n| self.node(n).chain).max().unwrap_or(0);
        let mut by = Map::<N, Vec<_>>::default();
        let mut called = Map::default();
        let mut calls = all.iter().flat_map(|it| &it.keys).flat_map(|it| &it.calls);
        let mut keys = self.lemmas.all.iter().flat_map(|it| &it.keys);
        let mut met = Set::default();
        let mut sides = Map::<N, Vec<N>>::default();
        let mut some = false;
        let mut todo = Vec::from_iter(keys.flat_map(|it| it.calls.clone()));
        let mut todo = Vec::from_iter(self.equal.seen[new].iter().rev().copied());
        let names = called.len() as u64;
        let names = |s: &mut Self, n| {
        let near = near.then_some(goal.part);
        let near_to = near;
        let new = self.instances.joined.at()..self.equal.joined_alike.len();
        let new = self.instances.moved.at()..self.equal.moved.len();
        let new = self.instances.neared.at()..self.equal.joined.len();
        let new = self.instances.seen.at()..self.equal.seen.len();
        let new = self.instances.written.at()..self.equal.seen.len();
        let of = |s: &Self, what: fn(&super::terms::Node) -> u32| {
        let outer = std::mem::replace(&mut self.terms.brought, brought);
        let put = fit.terms.iter().flatten().filter(|_| fit.at.is_empty());
        let read = self.tc.read_by_others() || self.tc.stands.unfoldable;
        let room = self.room(1).saturating_sub(self.instances.count.0);
        let root = self.root_alike(gone);
        let roots = near.map(|part| self.terms_of_the_part(part));
        let roots = roots.map(|all| {
        let roots = self.roots_alike(&self.met(by, terms, at));
        let roots = self.roots_alike(terms);
        let round = self.instances.round.0 as u32 + 1;
        let round = self.instances.round.0 as u32;
        let round = |s: &Self| s.spine(n).1.iter().any(|&it| s.same(it, n));
        let Says::Eq(a, b) = self.says(lemma.end) else {
        let seen = self.equal.seen.len();
        let served = !key.is.is_empty() && self.of_instances.served.contains(&lemma.number);
        let share = match self.functions_to_come() {
        let some = self.lemmas.all.iter().any(|it| it.large);
        let stage = self.instances.stage.0 as u8 + 1;
        let stage = self.instances.stage.0 as u8 + 1;
        let tallest = self.of_instances.tallest;
        let told = |(j, p)| {
        let top = self.top(a);
        let used = self.instances.count.0 >= self.most(INSTANCES[0]);
        let used_up = self.instances.used_up.0 && self.instances.more.0 == 0;
        let which = (lemma.keys.iter()).position(|it| std::ptr::eq(it, key));
        let which = N(u32::MAX - which.map_or(0, |k| k as u32 + 1));
        let wide = any && (self.fits_late() || self.of_matching.loose);
        let wide = u64::from(self.how.means.wide) + u64::from(self.how.means.widest);
        long_wait: Flag,
        match self.head(n) {
        match self.says(part) {
        more: Number,
        moved: Number,
        near.is_none_or(|it| n != NO_TERM && (self.node(n).chain > 0 || it.contains(&self.root(n))))
        near: Option<&Set<N>>,
        near: Row<u32>,
        neared: Number,
        of_each: Row<u32>,
        Ok((found, true))
        Ok(any || self.has_to_follow())
        Ok(self.facts.all.len() > before)
        Ok(self.take_lemmas(goal)? || self.has_to_follow())
        Ok(self.witnesses.by_name.0 && self.all_implications()?
        Ok(some
        Ok(Some(any))
        Ok(stage == 3 && self.has_last_keys() || self.take_lemmas(goal)? || self.has_to_follow())
        paired: Once<(N, N)>,
        pub asked: Once<(N, N, usize)>,
        pub others: Flag,
        pub stage: Number,
        put_off: Flag,
        regrouped: Number,
        round: Number,
        seen: Number,
        self.cut(Count::Reach);
        self.form(n).is_some_and(empty) && self.is_recursive(n)
        self.instances.by_top.get(&top)
        self.instances.joined.0 = new.end as u64;
        self.instances.known.contains(&(by.0.number, roots))
        self.instances.more.0 = 1;
        self.instances.moved.0 = new.end as u64;
        self.instances.neared.0 = new.end as u64;
        self.instances.others.0 = true;
        self.instances.round.0 += 1;
        self.instances.round.0 += 1;
        self.instances.seen.0 = new.end as u64;
        self.instances.stage.0 = u64::from(stage) - 1;
        self.instances.stage.0 >= 2 && keys.any(|it| it.stage == 3)
        self.instances.taken.push((lemma, roots));
        self.instances.written.0 = new.end as u64;
        self.keep_up();
        self.keep_up();
        self.keys_up_to(2, goal)
        self.mark_all_fresh();
        self.mark_all_fresh();
        self.met.wants.flat_cases |= few && self.tries == 0;
        self.most(INSTANCES[if more { 2 } else { usize::from(stage > 1) }])
        self.note_if_new(lemma.number, &met);
        self.of_instances.at_the_goal = false;
        self.of_instances.at_the_goal = false;
        self.of_instances.at_the_goal = full;
        self.of_instances.called = ((lemmas, last), Rc::new(called));
        self.of_instances.called.1.clone()
        self.of_instances.sides = near.map_or(Vec::new(), |it| self.tops_of(it));
        self.of_instances.taken.contains(&lemma)
        self.operation(call) != Some(K::Mul) || !multiple() || self.instances.stage.0 > 0 && given()
        self.owes(1);
        self.probe();
        self.take_lemmas(goal)
        self.terms.brought = outer;
        self.toil(all.iter().map(Vec::len).sum::<usize>() as u64 / 8);
        self.toil(away.len() as u64);
        self.toil(lemmas.len() as u64 / 4);
        self.toil(met.len() as u64 / 4);
        self.toil(new.len() as u64 / 2);
        self.toil(self.equal.joined.len() as u64);
        self.toil(self.equal.seen.len() as u64 / 4);
        self.toil(self.instances.seen.0 / 4);
        since: Option<u32>,
        some
        Some((x, by))
        spelled: Once<(N, u64)>,
        taken: Stack<Taken>,
        taken_at: Lists<N, u32>,
        terms: &[(N, N)],
        true
        u64::from(key.stage) <= self.instances.stage.0 + 1
        used_up: Flag,
        Vec::from_iter(terms.iter().copied().chain(more).chain([None]))
        ways: &[(Way, Vec<N>)],
        while let Some(n) = todo.pop() {
        while let Some(p) = todo.pop() {
        while let Some(p) = todo.pop() {
        wide: Number,
        written: Number,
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
        };
        };
        };
        };
        };
        };
        };
    ) -> Option<(usize, Map<N, Vec<(N, N)>>)> {
    ) -> Try<(Vec<Fit>, bool)> {
    ) -> Try<Option<bool>> {
    /// `called_in_keys` for the lemmas that were in use, told by their count and the last of them
    /// A chain is at its end. With fewer instances than links, cases have made it long.
    /// A fit as it is noted: its terms, and marks for the key and for the heads, which may tell other levels though they are alike.
    /// A law with no premise that equates two calls of one function and height is followed past the longest chain along a side of the
    /// a product for late keys only, if the text has it or it multiplies a quotient.
    /// A round near the goal, then at all terms in sight; then lemmas are read at instances, and one more function at hand comes into
    /// all their arguments. Whether a fact was added.
    /// Files the new terms in sight, and marks as fresh what stands over classes that grew.
    /// for each part of the goal, its terms
    /// From here on the keys up to this stage are in use. Whether that brought anything.
    /// From here on the laws of large records are taken far from the goal, and counted anew.
    /// From here on the other calls of a lemma's end are keys too. Whether that brought anything.
    /// goal, for as many instances as the text has calls of that function.
    /// Has each key tried on each term once more.
    /// How many instances the case may have by now, for a key of this stage.
    /// how many instances the laws of large records have had far from the goal
    /// how tall the tallest key is
    /// If all ways tell a variable that is an argument of the next call: its place, and the terms by their arguments there.
    /// If the instances are used up: more of them, at the terms that were there before the first.
    /// In how many steps a term is reached from those of the goal: to an equal term, a call of it, an argument, or the other side
    /// in one that closed its case. The other cases take the latter by such keys at once.
    /// It is known to be a constant of a recursive type.
    /// Keys of stage 3 are in use, so a premise that was tried in vain is tried once more.
    /// Lemmas that were run forward, or taken by a key which asks for a value or repeats a number: in the late stages under way, and
    /// Marks the term as fresh; with `new`, also for keys on which no equation bears.
    /// Not past the longest chain; under the third count only at terms from before the first instance; and a multiple by a numeral is
    /// Notes the instances at a root that has gone by their present roots.
    /// Notes the tops below the key's calls. Whether there are none and each variable stands once, so that no equation bears on the key.
    /// of an order. A constant, a function, a type or the record of a field joins nothing.
    /// Takes the instances at the fit. Whether one was new; none if the count is used up.
    /// Takes the laws of large records far from the goal too.
    /// The definitions whose calls stand in the keys in use as they are written.
    /// The fits with a term that is fresh since that round and a term that is near; and whether any term was looked at.
    /// The key's stage has come, or the lemma has served by such a key.
    /// The keys of stage 2.
    /// the lemmas of which an instance was taken
    /// the round in hand may take instances at the goal's own terms alone
    /// the sides of the goal, if the round in hand is near it
    /// The terms in sight that have this top, in the order in which they came.
    /// The terms of a part of the goal, if it is an order, an equation, or a type known as a whole.
    /// The terms that have become equal to one of the goal's count as new.
    /// the tops that stand in keys, below their calls
    /// those that a dead end has taken by a key that was cut short, which the cases to come have from their start
    /// Tries all keys in use on the terms that are fresh to them. What it finds does not feed the round itself.
    /// Two writings of one function or type may stand for a variable.
    /// Under `Means::wide`, joins each term in sight with the calls that have computed to it, of definitions that keys call.
    /// Under `Means::widest`, a λ and an equal function, which is a λ too or begins a key, give a function at hand that equates them at
    /// use. Whether that brought anything.
    /// What both tell, if they agree.
    /// Whether a call in a key has the function's head and more arguments.
    /// Whether a call stands under `suc` in the key.
    /// Whether a key and a term in sight both came from calls of one definition.
    /// Whether an instance of the lemma was taken, in any case or try.
    /// Whether it is new; from now on it is not.
    /// Whether one was.
    at_the_goal: bool,
    called: ((usize, Option<u32>), Rc<Set<u32>>),
    far: u64,
    flat: Map<(N, usize), bool>,
    fn a_round(&mut self, goal: Goal, near: bool) -> Try<bool> {
    fn begins_a_key(&mut self, f: N) -> bool {
    fn by_a_shared_variable(
    fn called_in_keys(&mut self) -> Rc<Set<u32>> {
    fn come_near(&mut self, part: St, roots: &Set<N>) {
    fn differ_in_code(&self, a: &Way, all: &[Way]) -> bool {
    fn filed_at(&mut self, n: N) -> Top {
    fn fresh_fits(
    fn has_been_met(&self, by: (&Lemma, &Key), terms: &[Option<N>], at: &[N]) -> bool {
    fn how_far_from(&mut self, goal: Goal) -> Map<N, u32> {
    fn is_fresh(&mut self, n: N, round: u32, new: bool) {
    fn is_near(&self, n: N, near: Option<&Set<N>>) -> bool {
    fn join_writings(&mut self) -> bool {
    fn keep_up(&mut self) {
    fn key_is_flat(&mut self, key: &Key) -> bool {
    fn may_be_met(&mut self, lemma: &Lemma, call: N, n: N) -> bool {
    fn met(&self, (lemma, key): (&Lemma, &Key), terms: &[Option<N>], at: &[N]) -> Vec<Option<N>> {
    fn note_if_new(&mut self, lemma: u32, terms: &[Option<N>]) -> bool {
    fn out_of_reach(&mut self) {
    fn peels_to_a_call(&mut self, key: &Key) -> bool {
    fn regroups(&mut self, lemma: &Lemma, n: N) -> bool {
    fn room(&self, stage: u8) -> u64 {
    fn roots_alike(&self, terms: &[Option<N>]) -> Rc<[Option<N>]> {
    fn taken_anew(&mut self, gone: N) {
    fn told_by_both(&self, a: &Way, b: &Way) -> Option<Way> {
    fn tops_of(&mut self, part: St) -> Vec<N> {
    inner: Set<Top>,
    key.stage <= stage || key.stage == 3 && !key.is.is_empty() || key.stage == 6 && others
    lemma.listed && key.stage == 5 && plain
    let plain = !key.by_values && key.known_equal.is_none() && key.settled.is_empty();
    near: Map<St, Rc<[N]>>,
    peels: Map<N, bool>,
    pub by_a_value: Vec<u32>,
    pub fn any_proof_serves(&mut self) -> bool {
    pub fn far_laws(&mut self, goal: Goal) -> Try<bool> {
    pub fn far_laws_anew(&mut self) {
    pub fn has_last_keys(&self) -> bool {
    pub fn in_sight_at(&mut self, top: Top) -> &[N] {
    pub fn is_empty(&mut self, n: N) -> bool {
    pub fn keys_up_to(&mut self, stage: u8, goal: Goal) -> Try<bool> {
    pub fn late_keys(&mut self, goal: Goal) -> Try<bool> {
    pub fn mark_all_fresh(&mut self) {
    pub fn may_bring_terms(&self, lemma: &Lemma, key: &Key) -> bool {
    pub fn may_fit_wider(&mut self) -> bool {
    pub fn more_instances(&mut self, goal: Goal) -> Try<bool> {
    pub fn other_calls(&mut self, goal: Goal) -> Try<bool> {
    pub fn pointwise(&mut self) -> Try<bool> {
    pub fn take(
    pub fn take_lemmas(&mut self, goal: Goal) -> Try<bool> {
    pub fn was_taken(&self, lemma: u32) -> bool {
    pub served: Set<u32>,
    pub struct Instances {
    pub(super) fn terms_of_the_part(&mut self, part: St) -> Rc<[N]> {
    short: Set<u32>,
    sides: Vec<N>,
    taken: Set<u32>,
    tallest: u32,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A key is tried on a term again only if the term is *fresh*: it came into sight, or a class under it grew, since the key's
//! last round.
//! Where and when lemmas are taken, and how often.
/// `others`: the other calls of a lemma's end are keys ahead of their stage.
/// A chain of so many instances waits once half of the first count is used.
/// A key that goes by a known value fits only once the value is known, and does not wait for its stage.
/// A lemma may have so many instances, however many functions are still to come into use.
/// A lemma, and the roots of the terms at which it was taken, with marks behind them (`met`, `take`).
/// Fits that took more steps to find are not left for a later round.
/// In the place of a call that has not been fitted yet.
/// So few do not crowd one another out.
/// The key is made of a listed lemma's premises, from which the lemma is run forward.
/// The last of these counts is for a case with fewer terms in sight than this.
/// The most arguments to which two equal functions are applied.
/// The most fits of one key in a round.
/// The most instances of the laws of large records far from the goal.
/// The most instances on the way to one case: at first, with the late keys, and at terms that were there before the first instance.
/// What lasts for the search.
const A_CHEAP_ROUND: u64 = 20_000;
const FAR: u64 = 60;
const FEW_LEMMAS: u32 = 4;
const FEW_TERMS: u64 = 12_000;
const FITS: usize = 200;
const INSTANCES: [u64; 3] = [300, 400, 1_500];
const LONG: u8 = 3;
const NO_TERM: N = N(u32::MAX);
const POINTS: usize = 8;
const SHARE: u32 = 6;
fn has_its_turn(key: &Key, (stage, others): (u8, bool)) -> bool {
fn runs_forward(lemma: &Lemma, key: &Key) -> bool {
impl Search<'_, '_, '_> {
pub struct Kept {
type Taken = (u32, Rc<[Option<N>]>);
undone! {
use antt_values::{Map, Name, Set, Val};
use crate::omega::kit::K;
use std::rc::Rc;
use super::facts::From;
use super::keys::{Fit, Key, Lemma};
use super::matching::{Lets, Symbol, Top, WAYS, Way};
use super::proof::{Of, Pf};
use super::read::quoted;
use super::says::{Says, St};
use super::search::Goal;
use super::terms::{Brought, Code, Head, N};
use super::told::Count;
use super::trail::kept;
use super::trail::{Flag, Lists, Number, Once, Row, Stack, Table, undone};
use super::{Search, Try};
}
}
}
}
}
