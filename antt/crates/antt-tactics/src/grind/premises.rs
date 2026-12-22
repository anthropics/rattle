




























































                                    Ok(self.pf(Pf::Con(ConId(c), all.into()), Of::Type(ty))),
                                );
                                return Ok(
                                self.call.chose_past_a_cut.update(|it| it || past);
                            Err(split) => asked = asked.or(split),
                            false => open.replace(Split::Equal(a, b)).is_some(),
                            Ok(all) => {
                            true => yes == denied,
                            }
                        (!fails).then_some(())?;
                        (x, y)
                        (y, x)
                        _ => {}
                        Err(split) => return Ok(Err(split)),
                        Holds => return Ok(Holds),
                        its if best == Fails => best = its,
                        let (yes, no) = (self.same(a, b), self.known_apart(a, b));
                        let fails = match yes || no {
                        let here = self.type_term(it);
                        let open = side.iter().find_map(|&it| self.unsettled(it, deep + 1));
                        let path = self.explain(from, here);
                        Ok(p) => (p, self.as_value(p, dom)),
                        return Ok(Err(asked.or(open)));
                        return Ok(false);
                        return Ok(true);
                        self.as_a_goal(it)?.ok_or(asked)
                        self.moved(path, p, ty)
                        self.wants_an_element(premise);
                        Truth::Fails => {}
                        Truth::Holds => match self.proofs_of(side, tries, deep)? {
                        Truth::Open(split) => asked = asked.or(Some(split)),
                        },
                        };
                    && let Ok(p) = self.proof_anew(it, false, deep)? =>
                    && self.ground
                    (Fails, _) => Holds,
                    (Holds, end) => end,
                    (open, _) => open,
                    .unwrap_or(Ok(Fails))?,
                    _ => return None,
                    _ => self.truth_of(p, true, 0)? == Truth::Holds,
                    _ if self.at_hand(it).is_some() => Holds,
                    asked => asked,
                    Err(asked) if tries && !self.is_of_numbers(inside, deep) => {
                    false => self.truth_of(inside, false, deep + 1)?,
                    if !side.iter().try_fold(false, news)? {
                    if own && !self.may_pass_over(side, since) {
                    if self.is_news(part, deep + 1)? {
                    if whole && self.at_hand(premise).is_none() {
                    its.unwrap_or(Ok(Err(None)))?.map(|p| {
                    let (cx, place) = (self.cx, self.a_place());
                    let its = self.unless_met(from, |s| s.outright_or_tried(to, tries, deep + 1));
                    let news = |some, &part| Ok(some || self.is_news(part, deep + 1)?);
                    let premise = self.stated(dom);
                    let since = self.breaks();
                    let Some(side) = side else { continue };
                    let whole = self.says(premise) == Says::Opaque || self.is_shut(premise);
                    let x = self.bind(place, Name(0), dom).0;
                    match self.outright_or_tried(premise, true, 0)? {
                    match self.truth_of_all(side, hopes, deep)? {
                    match self.truth_of_all(side, tries, deep)? {
                    more = true;
                    Ok(p) => Ok(self.pf(Pf::Con(c, [p].into()), Of::Type(ty))),
                    past |= self.met.passed_a_cut;
                    return Ok(Ok(self.lam(place, &[x], p, Of::Type(ty))));
                    return Ok(Some(Split::Order(a, b)));
                    return Ok(Truth::Fails);
                    says => (false, says),
                    Says::Eq(a, b) if self.is_a_number(a) => {
                    Says::Implies(a, end) if self.is_bottom(end) => (true, self.says(a)),
                    Says::Le(a, b) => self.follows_le(a, b)?.is_some(),
                    Says::Le(a, b) if !denied && self.follows_le(a, b).ok()?.is_some() => {}
                    self.cx = cx;
                    self.follow().map_err(|_| None)?;
                    self.follow()?;
                    self.met.passed_a_cut = false;
                    self.premises.concluded.insert(k as u32);
                    self.see_statement(now);
                    Some(if self.value(x) < self.value(y) {
                    true => Holds,
                    unreachable!("a sum")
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
                    })
                    })
                !(std::mem::take(&mut s.witnesses.for_the_goal.0) || s.shows_all());
                && self.at_hand(it).is_none()),
                && self.is_news(b, deep + 1)?
                (inner.into_iter()).find_map(|it| self.unsettled(it, deep + 1))
                (None, false) => (proofs.next().expect("a proof"), Val::STAR),
                (None, true) => {
                (Says::Eq(x, y), _) if self.is_a_number(x) => {
                (Says::Le(..), Split::Order(x, y)) => Some((y, x)),
                (self.inner(it).into_iter()).all(|it| self.is_of_numbers(it, deep + 1))
                (Some(x), _) => (self.val(x, dom), x),
                .is_some_and(|it| self.is_of_numbers(it, deep + 1)),
                .try_fold(true, |all, &part| Ok(all && self.may_hold(part, deep + 1)?)),
                // (the types are made anew, at the proofs themselves)
                _ => None,
                _ => {}
                _ => {}
                all.map(|all| self.pf(Pf::Rec(labels, all.into()), Of::Type(ty)))
                asked = asked.or(its);
                asked[1] = asked[1].or(Some(split));
                best
                continue;
                continue;
                continue;
                continue;
                end => match (self.truth_of(a, !hopes, deep + 1)?, end) {
                Err(on) => Err(on),
                Err(on) => on.map_or(Fails, Open),
                Err(open.map(Split::Term))
                Err(split) => asked = split,
                Err(split) => asked[0] = asked[0].or(split),
                Err(split) => return Ok(Err(split)),
                for &part in self.parts(it).chunk_by(|a, b| a == b).map(|same| &same[0]) {
                for &premise in &it.premises {
                for (side, c) in self.sides(it).iter().zip(first..) {
                for side in self.sides(it).iter().flatten() {
                for side in sides.chunk_by(|a, b| a == b).flat_map(|same| &same[0]) {
                gives.extend(self.inner(it.end));
                Holds
                Holds => Holds,
                if its { self.tc.rigid(dom).1 } else { Val::STAR }
                if self.equal.seen.len() > seen {
                if self.follows_le(above, a)?.is_none() {
                if self.is_seen(ty) {
                if self.premises.out_of_sight.0 && !(self.is_seen(a) && self.is_seen(b)) =>
                if tries
                in_vain |= its.is_some_and(|it| self.one_too_many(it, &mut idle));
                inner.dedup();
                its if worst == Truth::Holds => worst = its,
                its if worst == Truth::Holds => worst = its,
                let (a, b) = (self.type_term(it), self.type_term(other));
                let (denied, says) = match self.says(p) {
                let (first, mut asked) = (self.tc.m.data(d).first_con.0, None);
                let (now, seen) = (self.stated(self.shown(to)), self.equal.seen.len());
                let (own, mut past) = (self.witnesses.for_the_goal.0, false);
                let (parts, labels) = (self.parts(it), self.tc.m.labels(head));
                let above = self.suc(b);
                let all = self.proofs_of(&parts, tries, deep)?;
                let dom = m.pi_dom(ty);
                let has = match self.says(p) {
                let inside = self.stated(inside);
                let inside = self.stated(inside);
                let its = self.equal_outright(u, v, deep + 1)?.err().flatten();
                let its = self.tc.mentions_its_variable(pi);
                let mut best = Fails;
                let mut inner = self.inner(it);
                let parts = self.parts(it);
                let sides = self.sides(it);
                let sum = self.says(inside) == Says::Sum;
                let ty = self.type_term(it);
                let View::Data(d, ..) = self.view(head) else {
                let whole = m.var(depth as usize, ty);
                let x = m.variable(depth, dom).1;
                match hopes && !self.is_of_numbers(inside, deep) {
                match says {
                match self.outright_or_tried(inside, tries && sum, deep + 1)? {
                named |= its;
                None
                None => s.outright_or_tried(b, false, deep + 1)?.ok(),
                Ok(()) => {
                Ok((from, to)) => {
                Ok((to, now))
                Ok((ty, to)) => (self.unless_met(ty, |s| s.truth_of(to, hopes, deep + 1)))
                Ok(false)
                Ok(p)
                Ok(p) => proofs.push(p),
                Ok(p) => {
                Ok(self.at_hand(it).is_none())
                Ok(self.explain(a, b))
                Ok(true)
                Ok(true)
                premises.push(self.stated(dom));
                return args.iter().map(|it| self.weight(it, depth, left)).sum();
                return Ok(Err(None));
                return Ok(Some(Split::Order(a, b)));
                return Ok(true);
                return self.add(ty);
                s.settle()?;
                self.as_a_goal(it)?.ok_or(None)
                self.at_hand(it).ok_or(asked)
                self.broken.at(Count::Comparisons);
                self.broken.at(Count::Comparisons);
                self.of_premises.truths = Map::default();
                self.same(a, b)
                self.same(a, x) && self.same(b, y)
                self.toil(1);
                self.truth_of_all(&parts, hopes, deep)?
                short.extend((!has).then(|| self.says(p)));
                Some(no) => Some(s.absurd(no, s.ty(b))),
                Some(split)
                Truth::Fails => return Ok(Truth::Fails),
                Truth::Fails => return Ok(Truth::Fails),
                Truth::Open(it) if wide && self.one_too_many(it, &mut idle) => {
                vec![dom, m.pi_cod(ty, x)]
                Vec::from_iter((0..m.tele(ty, FIELDS).len()).map(|k| m.field_type(ty, whole, k)))
                |s: &mut Self, it| s.say_the_same(it, goal.part) || s.say_the_same(it, goal.is);
                || !gives.into_iter().any(|it| wanted(self, it))
                }
                }
                }
                }
                }
                }
                }
                }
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
                };
                };
                };
            && !matches!(own, Head::Data(..) | Head::Path)
            && !std::mem::replace(&mut self.premises.last.0, true)
            && (says != Says::Each || self.predicate(it).is_some() || !self.is_a_statement(it)?)
            && (self.denied().iter()).all(|it| self.root(it.0) != root && self.root(it.1) != root)
            && (self.premises.trying.so_far().into_iter()).any(|it| form(self, it) == own)
            && (self.says(it) == Says::Opaque || self.is_shut(it))
            && let above = self.suc(x)
            && let Some((x, y)) = match (self.says(a), split) {
            && let Some(p) = self.at_hand(it)
            && let Some(p) = self.equal_proofs(a, b)
            && let Some(p) = self.some_datum(it)
            && let Some(split) = self.unsettled(a, deep)
            && self.class(n).into_iter().all(|it| plain(self, it))
            && self.follows_le(above, y)?.is_none()
            && self.of_premises.put_off
            && self.serves_here(known)
            && self.users(n).into_iter().all(|it| holds(self, it))
            (end, premises) = (rest, premises + 1);
            (kept.unproved, kept.truths) = Default::default();
            (pairs.into_iter()).find_map(|(x, y)| self.numbers_between(x, y, deep + 1))
            (s.premises.last.0, s.premises.of_an_ask.0) = (false, false);
            (Says::Le(a, b), Says::Le(x, y)) | (Says::Eq(a, b), Says::Eq(x, y)) => {
            (Says::Opaque, Says::Opaque) => {
            (self.equal.joined.len() + self.facts.all.len()) as u64 + switches + self.epoch();
            (self.is_a_number(b) && !self.known_apart(a, b)).then_some(Split::Equal(a, b))
            (self.says(a), self.unsettled(a, deep))
            (tells && !self.premises.concluded.contains(&(k as u32))).then_some(())?;
            (x, y) == (a, b) || (x, y) == (b, a)
            + way.depth.0;
            + way.stage.0
            .iter()
            .map(|it| u64::from(it.0))
            .or(asked)
            .or(open(end))
            .or_else(|| self.unsettled(a, deep))))
            .sum::<u64>()
            // (`grind_qf` takes a side that needs no try first)
            // (a law of an equal type was taken at the goal's variables only as it was stated)
            // (two fields have one type unless it moves with a field before)
            0
            [it, around].map(|it| self.weight(self.ty(it), self.cx.depth, &mut PARTS.clone()));
            _ => (self.truncates(it).map(|it| self.stated(it.0)))
            _ => A_TRY,
            _ => Err(None),
            _ => Fails,
            _ => false,
            _ => None,
            _ => None,
            _ => Ok(self.truth_of(it, false, deep)? != Truth::Holds),
            _ => Ok(self.truth_of(it, true, deep)? != Truth::Fails),
            _ => return 0,
            _ => {
            _ if *left == 0 => return 0,
            _ if deep > DEEP => false,
            _ if deep > DEEP => None,
            _ if ground => u64::MAX,
            _ if hopes && self.premises.proved.get(&it).is_some() || self.at_hand(it).is_some() => {
            _ if last || late => A_SHORT_TRY,
            _ if self.is_far_inside(deep) => Fails,
            _ if self.is_far_inside(deep) || !met.insert(it) => return,
            args.push(if it.named { self.val(x, dom) } else { arg });
            brought,
            done => Ok(done.ok()),
            end = self.tc.m.pi_cod(pi, x);
            end,
            Err(_) => {}
            Err(asked.filter(|_| !in_vain))
            Err(split) => Ok(Err(split)),
            Err(split) => return Ok(Err(split)),
            Err(split) if deep >= FAR => _ = self.of_premises.unproved.insert(key, split),
            Err(Stop::Count(Count::Steps)) if ground => Err(Stop::Count(Count::Steps)),
            f,
            false => (0, [None; 2]),
            false => self.app(f, &args, of),
            false => self.of_premises.cut.remove(&it),
            for &p in &it.premises {
            for &p in &it.premises {
            found.into_iter().for_each(|p| self.join(p));
            from,
            if !ground {
            if !self.of_premises.truths.is_empty() {
            if !self.premises.concluded.contains(&(k as u32)) && self.is_news(it.end, 0)? {
            if here && self.value(a) <= self.value(b) && self.follows_le(a, b)?.is_none() {
            if last.replace((u, v)) != last && !self.same(u, v) && self.have_one_type(x, k, u, v) {
            if let [Says::Le(a, b)] = short[..] {
            if let Truth::Open(split) = it {
            if self.clash().is_some() {
            if self.of_premises.cut.contains(&it) {
            if self.premises.concluded.contains(&(k as u32))
            if self.premises.concluded.contains(&(k as u32)) {
            if self.says(it.end) == Says::Each {
            if self.value(a) != self.value(b) {
            if stands == Truth::Fails || !self.is_news(it.end, 0)? {
            it.premises.iter().for_each(|&p| self.see_statement(p));
            kept.put_off = true;
            late.into()
            lemma,
            let (arg, x) = match (*term, it.named) {
            let (dom, pi) = self.tc.term_pi(end).expect("an argument");
            let (dom, pi) = self.tc.term_pi(ty).expect("an argument");
            let (x, y) = (self.root(it.0), self.root(it.1));
            let equal = self.is_a_number(b) && self.value(a) == self.value(b);
            let found = match s.clash() {
            let found = self.follows_eq(a, b)?;
            let here = [a, b].into_iter().all(|n| self.is_in_scope(self.shown(n)));
            let it = self.premises.all[k].clone();
            let it = self.premises.all[k].clone();
            let it = self.premises.all[k].clone();
            let it = self.premises.all[k].clone();
            let mut gives = vec![it.end];
            let mut open = None;
            let mut pairs = self.like_fields(a, b)?;
            let mut short = Vec::new();
            let open = self.side_to_split(a, b);
            let open = self.side_to_split(a, b);
            let stands = self.truth_of_all(&it.premises, true, 0)?;
            let tells = matches!(self.says(it.end), Says::Eq(a, _) if self.same(a, n));
            let ty = s.type_term(it);
            let wanted =
            let x = s.assume(place, Name(0), dom, From::Case)?.0;
            let x = term.unwrap_or_else(|| {
            match self.concluded(&it, tries && !more)? {
            match self.equal_at_the_values(pair, hopes, deep + 1)? {
            match self.outright_or_tried(b, tries, deep + 1)? {
            match self.outright_or_tried(it, tries, deep + 1)? {
            match self.truth_of(it, hopes, deep + 1)? {
            n = self.kid(n, 0);
            n = self.kid(n, 0);
            named,
            None
            None => Err(self.waits_for(ty).map(Split::Term)),
            Ok((end, by)) => self.know(end, by, it.from).map(Ok),
            Ok(all) => all.into_iter(),
            Ok(found.map(|p| s.lam(place, &[x], p, Of::Type(ty))))
            Ok(p) => self.premises.proved.insert(it, p),
            Ok(self.explain(a, b))
            open
            pairs.dedup();
            premises,
            return false;
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(Err(known));
            return Ok(Err(None));
            return Ok(Err(None));
            return Ok(Err(Some(split)));
            return Ok(Err(Some(split)));
            return Ok(found.ok_or(Some(Split::Equal(a, b))));
            return Ok(if equal { Truth::Holds } else { Truth::Fails });
            return Ok(if self.same(a, b) {
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(Ok(known));
            return Ok(Ok(p));
            return Ok(Ok(p));
            return Ok(Ok(p));
            return Ok(Ok(p));
            return Ok(Ok(p));
            return Ok(Ok(self.explain(a, b)));
            return Ok(open.map_or(Truth::Fails, |n| Truth::Open(Split::Term(n))));
            return Ok(Some(known));
            return Ok(Truth::Fails);
            return Ok(Truth::Holds);
            return Ok(Truth::Holds);
            return self.concluded(&it, true).map(|_| ());
            return self.equal_outright(a, b, deep);
            return self.truth_anew(it, hopes, deep);
            return true;
            return true;
            return true;
            s.head(s.spine(ty).0)
            s.premises.trying.push(it);
            s.prove(it)
            s.see_statement(b);
            s.settle()?;
            s.witnesses.free.0 |=
            Says::Data if self.a_bare_constructor(it).is_some() => Holds,
            Says::Each => {
            Says::Each => {
            Says::Each if deep < DEEP => (self.parts(it).iter())
            Says::Each if deep < DEEP => {
            Says::Each if self.witnesses.by_name.0 && self.predicate(it).is_some() => {
            Says::Each | Says::Sum => {
            Says::Empty => Fails,
            Says::Empty | Says::Cube => return,
            Says::Eq(a, _) => self.is_a_number(a),
            Says::Eq(a, b) => Ok(!self.same(a, b)),
            Says::Eq(a, b) => self.equal_at_the_values((a, b), hopes, deep)?,
            Says::Eq(a, b) => self.numbers_between(a, b, deep),
            Says::Eq(a, b) => Some((a, b)),
            Says::ForAll if self.ground => Ok(self.known(it).is_none()),
            Says::ForAll | Says::Record if hopes && self.is_tried_now(it) => Holds,
            Says::ForAll | Says::Record if tries && self.is_tried_now(it) => {
            Says::Implies(..) if self.premises.out_of_sight.0 => Ok(self.at_hand(it).is_none()),
            Says::Implies(..) | Says::Each | Says::Sum => self.inner(it),
            Says::Implies(a, b) => match self.truth_of(b, hopes, deep + 1)? {
            Says::Implies(a, b) => self.an_implication_outright(it, (a, b), tries, deep)?,
            Says::Implies(a, b) if deep < DEEP => Ok(self.may_hold(a, deep)?
            Says::Le(..) => true,
            Says::Le(a, b)
            Says::Le(a, b) => (self.is_said(it) == Known::Open).then_some(Split::Order(a, b)),
            Says::Le(a, b) => of(self.value(a) <= self.value(b)),
            Says::Le(a, b) => self.follows_le(a, b)?.ok_or(Some(Split::Order(a, b))),
            Says::Le(a, b) if self.value(a) > self.value(b) => Err(None),
            Says::Le(a, b) | Says::Eq(a, b) => return [a, b].into_iter().for_each(|n| self.add(n)),
            Says::Opaque => match self.computed(it) {
            Says::Opaque => match self.computed(it) {
            Says::Opaque if let Some((inside, _)) = self.holds_inside(it) => {
            Says::Opaque if let Some((inside, c)) = self.holds_inside(it) => {
            Says::Opaque if self.computed(it).is_err() => Ok(true),
            Says::Record => A_SHORT_TRY,
            Says::Sum
            Says::Sum => {
            Says::Sum => {
            Says::Sum if deep < DEEP && self.at_hand(it).is_none() => {
            Says::Sum | Says::Each => {
            self.broken.at(Count::Comparisons);
            self.cut(Count::Comparisons);
            self.has_steps()?;
            self.head(x) == self.head(y) && matches!(self.head(x), Head::Con(_) | Head::Rec(_));
            self.join(p);
            self.know(it, *p, From::Instance)?;
            self.of_premises.lost[usize::from(asked)] += self.steps() - began;
            self.premises.all.len() as u64
            self.premises.asked.set(asked);
            self.premises.lacked.0 += 1;
            self.toil(1);
            self.truth_anew(it, hopes, deep)?
            self.wants_an_element(it);
            Some(_) => Err(None),
            Some(to) if to != ty => {
            stage
            terms,
            true => (self.premises.judged.at(), *self.premises.asked.get()),
            true => f,
            true => self.of_premises.cut.insert(it),
            ty = self.tc.m.pi_cod(pi, x);
            View::Data(d, .., args) if m.data(d).info().plain => {
            View::Pi(..) => {
            View::Record(..) | View::RecTy(..) => {
            while s.clash().is_none() && s.read_what_is_equated() {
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
            } else if let Truth::Open(split) = stands {
            } else {
            } else {
            });
            });
            },
            },
            },
            };
            };
        !self.premises.idle.0 && self.one_too_many(Split::Term(n), &mut 0)
        !waits
        &mut self,
        &mut self,
        &mut self,
        (!around.iter().any(|&it| self.same(it, form))).then_some(())?;
        (0..self.premises.all.len()).find_map(|k| {
        (a, b): (St, St),
        (grown + self.version_of_the_values()) << 1 | u64::from(tries)
        (last || self.ground || self.of_premises.lost.iter().all(|&it| it < A_TRY))
        (parts.into_iter()).for_each(|p| self.add_statement(p, deep + 1, met));
        (self.form(on).is_none() && !unrolls && self.may_be_split(on)).then_some(on)
        (self.of_premises.proved).extend(done.iter().map(|&p| (it, p)));
        *idle += u32::from(self.is_idle(it));
        *idle > self.premises.idle.0.into()
        *left = left.saturating_sub(1);
        // (`grind` chooses no type for a premise)
        // (a denial of numbers that the arithmetic alone leaves open is decided by its split)
        // (a statement of one form at other terms is the same try again)
        // (half of the steps that are left stay for the work around it)
        // (one that asks for a value has more candidates at each stage; any other is tried once more with the final means)
        // (one that ends in its own premise says nothing, but the terms of its equations may fit keys)
        // (what was judged beside the same facts, classes, values and means is not judged again)
        /// by their places in `all`
        /// how many of `all` have been judged, and `what_premises_go_by` at that time
        /// how many of `Kept::unfolded` are under way
        /// how many of the orders that were lacked have been looked at
        /// one idle split for a value is due
        /// premises tried as goals, each with the depth of the case, `last`, and the means that were on
        /// the first split for a premise that holds at the values, and for one that they leave open
        /// the premises in hand are those of a lemma that was asked for
        /// the premises that are being proved as goals, the outermost first
        /// the tries that were put off are due
        1 + (parts.into_iter().map(|it| self.weight(it, depth + 1, left))).sum::<u32>()
        all.into_iter().filter_map(sides).collect()
        all: &[St],
        all: Stack<Rc<Waits>>,
        asked: Now<[Option<Split>; 2]>,
        concluded: Once<u32>,
        deep > DEEP && !self.ground
        deep: u32,
        deep: u32,
        done
        due && !std::mem::replace(&mut self.premises.idle.0, true)
        f: (P, Val),
        for &it in all {
        for &it in all.chunk_by(|a, b| a == b).map(|same| &same[0]) {
        for (k, (u, v)) in pairs.into_iter().enumerate() {
        for k in 0..self.premises.all.len() {
        for k in 0..self.premises.all.len() {
        for k in from..self.premises.all.len() {
        for pair in pairs {
        for term in &it.terms {
        for term in terms {
        found
        from: From,
        holds.or(open)
        if !(self.ground || self.is_a_statement(end)?) {
        if !(self.premises.tried).insert((it, self.way.depth.0, last, self.epoch() << 8 | stage)) {
        if !all.any(|k| self.says(self.facts.functions[k].says) == Says::ForAll) {
        if !idle || matches!(self.says(end), Says::Eq(..)) {
        if !matches!(self.says(it), Says::Implies(..))
        if !self.ground && (premises.iter()).any(|&it| self.is_a_family(self.ty(it))) {
        if (0..k).all(|j| !self.is_leaned_on(of, j)) {
        if *self.premises.asked.get() != asked {
        if deep < FAR && !(kept.unproved.is_empty() && kept.truths.is_empty()) {
        if deep < FAR {
        if done.is_err() && deep == 0 {
        if end == Truth::Holds {
        if idle {
        if it.premises.is_empty() {
        if let (Says::Le(..), Some(split)) | (Says::Eq(..), Some(split @ Split::Equal(..))) =
        if let Ok(p) = &done
        if let Says::Eq(a, b) = says {
        if let Some(&known) = kept.proved.get(&it)
        if let Some(&known) = self.premises.proved.get(&it) {
        if let Some(p) = assumed? {
        if self.has_a_shut_truncation() && self.chooses() {
        if self.same(a, b) {
        if self.same(a, b) {
        if self.same(a, b) || deep > DEEP {
        if self.says(b) == Says::Empty
        if tries && let Some(p) = self.as_a_goal(it)? {
        if trying.contains(&it) {
        it.lemma.map(|k| self.of_premises.applied.insert(k));
        it: St,
        its < outer
        judged: Number,
        judged_at: Number,
        lacked: Number,
        last.is_none_or(|it| self.way.places.binary_search(&it).is_ok())
        last: Flag,
        lemma: Option<u32>,
        let (a, b) = (self.root(a), self.root(b));
        let (began, deep) = (self.steps(), self.premises.trying.len());
        let (end, brought, terms) = (self.stated(end), self.terms.brought, terms.to_vec());
        let (found, looked) = (self.denied().iter().any(is), self.denied().len());
        let (from, mut asked) = match self.premises.judged_at.0 == self.what_premises_go_by(tries) {
        let (ground, last, kept) = (self.ground, self.premises.last.0, &self.of_premises);
        let (it, way) = (&self.premises, &self.way);
        let (kept, trying) = (&mut self.of_premises, &self.premises.trying);
        let (key, kept) = ((it, tries, self.cx.env.list), &mut self.of_premises);
        let (mut args, (f, mut ty)) = (Vec::new(), it.f);
        let (mut end, mut premises) = (it.says, 0);
        let (mut in_vain, mut idle) = (false, 0);
        let (mut more, joined) = (false, self.equal.joined.len());
        let (mut premises, mut named, mut end) = (Vec::new(), false, f.1);
        let (mut worst, wide, mut idle) = (Truth::Holds, pairs.len() > FEW_FIELDS, 0);
        let (s, t) = (self.type_of(u), self.type_of(v));
        let (stage, late) = (self.way.stage.0, self.way.stage.0 >= FINAL);
        let (ty, dom) = (self.ty(it), self.ty(a));
        let (ty, head, says) = (self.ty(it), self.former(it), self.says(it));
        let (ty, root) = (self.type_head(n), self.root(n));
        let (x, mut asked, mut last) = (self.form(a).expect("a value"), None, None);
        let (x, y) = (self.form(a)?, self.form(b)?);
        let [holds, open] = *self.premises.asked.get();
        let [its, outer] =
        let all = Vec::from_iter(self.premises.all.iter().flat_map(|it| it.premises.clone()));
        let around = &self.of_premises.unfolded;
        let asked = self.premises.of_an_ask.0;
        let assumed = self.under(|s, place| {
        let brought = std::mem::replace(&mut self.terms.brought, it.brought);
        let by = match args.is_empty() {
        let done = self.a_try(steps, |s| {
        let done = self.applied(it, tries).and_then(|found| match found {
        let done = work(self);
        let due = self.has_met_idle_fields() && self.way.kept_whole.get().is_none();
        let end = if it.named { self.stated(ty) } else { it.end };
        let end = self.truth_of(b, tries, deep + 1)?;
        let first = self.truth_of(a, false, deep + 1)?;
        let form = |s: &mut Self, it| {
        let found = self.proof_anew(it, tries, deep)?;
        let grown =
        let half = self.until.saturating_sub(self.steps()) / 2;
        let holds = |s: &Self, it| matches!(s.head(it), Head::Con(_) | Head::Rec(_));
        let idle = it.premises.contains(&end);
        let is = |it: &(N, N, P, Val)| {
        let it = Rc::new(Waits {
        let key = (it, hopes, self.cx.env.list);
        let last = self.proofs.places(self.proofs.row(p).needs).next();
        let like =
        let m = &mut *self.tc.m;
        let mut all = 0..self.facts.functions.len();
        let mut asked = None;
        let mut proofs = match self.proofs_of(&it.premises, tries, 0)? {
        let mut proofs = Vec::new();
        let mut worst = Truth::Holds;
        let new = !std::mem::replace(&mut self.premises.out_of_sight.0, true);
        let of = Of::Type(self.ty(end));
        let of = |holds| if holds { Holds } else { Fails };
        let on = matches!(self.head(n), Head::Elim(_)).then(|| self.kid(n, 0))?;
        let open = |it| {
        let outer = self.premises.unfolded;
        let own = form(self, it);
        let parts = match m.view(ty) {
        let parts = match self.says(it) {
        let plain = |s: &Self, it| matches!(s.head(it), Head::Var(..) | Head::Proj(_));
        let sides = |it| match self.says(it) {
        let since = self.breaks();
        let Some(&around) = self.premises.trying.last() else {
        let Some(mut pairs) = self.like_fields(a, b) else {
        let Some(pairs) = self.like_fields(a, b) else {
        let Split::Term(n) = it else { return false };
        let stage = if self.held_inside(it).a_value {
        let stage = stage << 1 | u64::from(self.has_last_keys());
        let steps = if ground { steps } else { steps.min(half) };
        let steps = match self.says(it) {
        let switches = [it.last, it.out_of_sight, it.idle]
        let ty = self.force(ty);
        let ty = self.ty(it.says);
        let ty = self.type_head(n);
        let ty = self.type_term(it);
        let unrolls = self.would_unroll(n);
        let waits = !self.premises.last.0 && self.is_shut(it);
        like.then(|| self.side_by_side(x, y))
        match (self.says(it), self.says(other)) {
        match done {
        match done.is_err() && self.breaks() > since {
        match found {
        match self.form(ty) {
        match self.says(it) {
        match self.says(it) {
        match self.says(it) {
        match self.says(it) {
        matches!(self.view(ty), View::Data(d, ..) if self.data_is_flat(d)) && self.may_be_split(n)
        more |= self.equal.joined.len() > joined;
        Ok(())
        Ok(())
        Ok(Err(open(first)
        Ok(found)
        Ok(if self.same(a, b) {
        Ok(kept!(self.of_premises.truths, key, {
        Ok(match says {
        Ok(match self.says(it) {
        Ok(more)
        Ok(new && (self.conclude()? || self.a_premise_asks().is_some()))
        Ok(None)
        Ok(None)
        Ok(Ok((end, by)))
        Ok(Ok(proofs))
        Ok(self.conclude_so(false)? || !self.witnesses.by_name.0 && self.conclude_so(true)?)
        Ok(worst)
        Ok(worst)
        out_of_sight: Flag,
        pairs.dedup();
        proved: Table<St, P>,
        pub idle: Flag,
        pub of_an_ask: Flag,
        pub trying: Stack<St>,
        self.add(ty);
        self.add_statement(end, 0, &mut Set::default());
        self.data_of(ty).is_some_and(|it| it.0.cons.len() > 1)
        self.descend();
        self.face_to_face(a, b)?;
        self.follow()?;
        self.notes_a_use(by, it.f, &it.terms);
        self.of_premises.applied.contains(&lemma)
        self.of_premises.applied.insert(lemma);
        self.of_premises.idle
        self.of_premises.idle |= *idle > 0;
        self.of_premises.put_off |= waits;
        self.of_premises.unfolded.push(form);
        self.of_premises.unfolded.truncate(outer.at());
        self.one_type(s, t)
        self.outright_or_tried(it, true, 0)
        self.premises.all.push(it);
        self.premises.judged.0 = if more {
        self.premises.judged_at.0 = self.what_premises_go_by(tries);
        self.premises.last.0 &= !self.ground;
        self.premises.unfolded = outer;
        self.premises.unfolded.0 += 1;
        self.probe();
        self.probe();
        self.probe();
        self.probe();
        self.probe();
        self.probe();
        self.probe();
        self.probe();
        self.probe();
        self.probe();
        self.probe();
        self.terms.brought = brought;
        self.toil(1);
        self.toil(1);
        self.toil(1);
        self.toil(1);
        self.toil(1);
        self.toil(1);
        self.toil(1);
        self.toil(1);
        self.toil(looked as u64);
        self.toil(self.denied().len() as u64);
        self.toil(self.premises.all.len() as u64);
        self.waits((it.by, ty), &vec![None; premises], it.from, None)
        self.wants_equal(a, b)?;
        Some(done)
        terms: &[Option<Val>],
        tried: Once<(St, u64, bool, u64)>,
        tries: bool,
        tries: bool,
        unfolded: Number,
        use Truth::*;
        while let Says::Implies(_, rest) = self.says(end) {
        while let Some(&(a, b)) = self.of_premises.lacked.get(self.premises.lacked.at()) {
        while matches!(self.head(n), Head::App | Head::Proj(_)) {
        while matches!(self.head(n), Head::Proj(_)) {
        {
        {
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
        } else if !ground && trying.len() >= TRIES {
        } else if !last && (ground || kept.lost[usize::from(asked)] >= A_TRY) {
        } else if (says != Says::Sum || self.held_inside(it).further_in)
        } else if asked && kept.lost[1] >= 2 * A_TRY {
        } else if deep > DEEP {
        } else if deep > DEEP || self.is_denied(a, b) {
        } else if ground && !self.is_lighter(it) {
        } else if hopes && (self.type_head(a).tag() == Tag::Pi || self.may_be_a_proof(a)) {
        } else if let Some(&known) = kept.unproved.get(&key) {
        } else if matches!(says, Says::ForAll | Says::Record | Says::Implies(..)) {
        } else if says == Says::Data
        } else if self.how.means.proofs
        } else if self.is_a_number(a) {
        } else if self.is_a_number(a) {
        } else if self.is_a_number(a) {
        } else if self.is_far_inside(deep) {
        } else {
        } else {
        } else {
        } else {
        })
        })
        })
        })
        }))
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
    ) -> Try {
    ) -> Try<Outright> {
    ) -> Try<Result<Vec<P>, Option<Split>>> {
    /// `hopes`: what only a try could prove counts as holding.
    /// A decision between numbers that alone keeps an instance from telling what the term, or the record of which it is a field, is.
    /// A function at hand waits for its first arguments, as far as no type depends on them. `grind` leaves out one that ends in data.
    /// A late means: a value that differs in one idle field asks for the split.
    /// A late means: concludes orders that hold at the values only because their terms are not in sight, and implications.
    /// A late means: the tries that were put off become due. Once tries have cost much in vain, that waits for the `last` means.
    /// a later type names the proof of a premise
    /// A number that changes with anything on which the standing of a premise turns.
    /// A proof with no split, for which parts that bind a variable may be tried as goals of their own.
    /// A record with a field that cannot be written comes from a fact as a rule, so it is tried last.
    /// A split on a term with several constructors that no denial, match or call names: its cases tell nothing.
    /// a try was put off
    /// Adds to the graph the terms by which it stands or falls.
    /// An idle split waits for [`Search::an_idle_split`].
    /// an idle split was left out
    /// An order or an equation of numbers on which the statement depends, and which is not known either way.
    /// An order that was lacked, holds at the values and names what is at hand: a try cannot lean on values, so it is made a case.
    /// are proved, or now if it has none. What it brings is marked as `terms.brought` says now. `lemma`: its number, for the refusal.
    /// Asks for elements of the premises that are known only as wholes and are not at hand, where the end would be news.
    /// Beside a fact that binds a variable each try brings new premises, so a try has to be smaller than the one around it.
    /// Concludes what can be concluded, the oldest first. Whether anything was added.
    /// Counts the idle splits of one value, of which one is made among the last means.
    /// for the parts from depth `FAR` on, which may be met in many ways: how each stands, and those with no proof
    /// For two terms that are known as values of one constructor or record type: their parts, side by side.
    /// How many function and record types it is made of.
    /// In each new case the tries of `grind_qf` wait until nothing else is left.
    /// It is of data with no index, path or recursion, and may be split.
    /// made for lemmas that were asked for.
    /// Made of orders and equations of numbers alone, so that the values tell how it stands.
    /// Makes its end a fact, if its premises are proved.
    /// Numbers go by their values, values of one constructor by their fields, and functions by `hopes`.
    /// Proves it by its end, with its premise as a fact, or as a goal of its own.
    /// Proves numbers equal by the arithmetic, and values by their fields.
    /// refuted: the split on it. Not beside a truncation, which could close the other case and so choose a value.
    /// The function `f`, with its type, at these terms; an argument with none is a premise. Its end becomes a fact once the premises
    /// the orders for want of which alone a record was not built
    /// The proof, found elsewhere, names nothing but what is bound around the case at hand.
    /// The sides of the equations among the premises of what waits.
    /// The split for which a premise asks first.
    /// the steps that outermost tries have taken in vain: for instances that wait, and for lemmas that a goal or a pair has asked for
    /// the stuck types that are being gone into by what they have computed to, the outermost first
    /// The term on which a stuck term's match waits, if it may be split.
    /// The values do not speak against it. They tell nothing of a type that is known only as a whole.
    /// the values do not tell; this split would
    /// those whose last try was broken off
    /// Tries to prove it with all means, once in a case. Once tries have lost `A_TRY` they are put off, and at twice that no more are
    /// waits for.
    /// What a stuck type has computed to, as a term and as a statement, which is in sight if the type is; else a split on what it
    /// What needs no try goes first. While a record is sought by its name, tries wait until no split is left.
    /// what was proved as a goal of its own
    /// Where what waits ends in the goal, or in a record with it as a field, and just one premise is short, an order that is not
    /// Whether a part of a statement stands too deep to be looked at. `grind_qf` has no such count.
    /// Whether an instance of the lemma has been concluded in this search.
    /// Whether it says more than the values do. An equation that is not known always does.
    /// Whether part `k` of `of`, and the like part of a term with the same head, have one type.
    /// Work on what a stuck type has computed to, unless such work on the same type is under way.
    applied: Set<u32>,
    brought: Brought,
    cut: Set<St>,
    end: St,
    f: (P, Val),
    Fails,
    fn add_statement(&mut self, it: St, deep: u32, met: &mut Set<St>) {
    fn an_implication_outright(
    fn applied(&mut self, it: &Waits, tries: bool) -> Try<Result<(St, P), Option<Split>>> {
    fn computed(&mut self, it: St) -> Result<(N, St), Option<Split>> {
    fn concluded(&mut self, it: &Waits, tries: bool) -> Try<Result<(), Option<Split>>> {
    fn equal_at_the_values(&mut self, (a, b): (N, N), hopes: bool, deep: u32) -> Try<Truth> {
    fn is_idle(&mut self, it: Split) -> bool {
    fn is_lighter(&mut self, it: St) -> bool {
    fn is_news(&mut self, it: St, deep: u32) -> Try<bool> {
    fn is_of_numbers(&mut self, it: St, deep: u32) -> bool {
    fn is_tried_now(&mut self, it: St) -> bool {
    fn may_hold(&mut self, it: St, deep: u32) -> Try<bool> {
    fn numbers_between(&mut self, a: N, b: N, deep: u32) -> Option<Split> {
    fn one_too_many(&mut self, it: Split, idle: &mut u32) -> bool {
    fn proof_anew(&mut self, it: St, tries: bool, deep: u32) -> Try<Outright> {
    fn proofs_of(
    fn say_the_same(&mut self, it: St, other: St) -> bool {
    fn truth_anew(&mut self, it: St, hopes: bool, deep: u32) -> Try<Truth> {
    fn truth_of(&mut self, it: St, hopes: bool, deep: u32) -> Try<Truth> {
    fn truth_of_all(&mut self, all: &[St], hopes: bool, deep: u32) -> Try<Truth> {
    fn unsettled(&mut self, it: St, deep: u32) -> Option<Split> {
    fn weight(&mut self, ty: Val, depth: u32, left: &mut u32) -> u32 {
    fn what_premises_go_by(&mut self, tries: bool) -> u64 {
    from: From,
    Holds,
    idle: bool,
    lemma: Option<u32>,
    lost: [u64; 2],
    named: bool,
    Open(Split),
    premises: Vec<St>,
    proved: Map<St, P>,
    pub fn a_premise_asks(&self) -> Option<Split> {
    pub fn an_idle_split(&mut self) -> bool {
    pub fn an_implication(&mut self, it: Fact) -> Try {
    pub fn an_order_that_was_lacked(&mut self) -> Try<Option<Split>> {
    pub fn as_a_goal(&mut self, it: St) -> Try<Option<P>> {
    pub fn conclude(&mut self) -> Try<bool> {
    pub fn conclude_so(&mut self, tries: bool) -> Try<bool> {
    pub fn ends_out_of_sight(&mut self) -> Try<bool> {
    pub fn equal_outright(&mut self, a: N, b: N, deep: u32) -> Try<Outright> {
    pub fn equations_asked(&mut self) -> Vec<(N, N)> {
    pub fn has_met_idle_fields(&self) -> bool {
    pub fn have_one_type(&mut self, of: N, k: usize, u: N, v: N) -> bool {
    pub fn is_denied(&mut self, a: N, b: N) -> bool {
    pub fn is_far_inside(&self, deep: u32) -> bool {
    pub fn is_flat(&mut self, n: N) -> bool {
    pub fn like_fields(&self, a: N, b: N) -> Option<Vec<(N, N)>> {
    pub fn note_applied(&mut self, lemma: u32) {
    pub fn outright_or_tried(&mut self, it: St, tries: bool, deep: u32) -> Try<Outright> {
    pub fn premises_want_elements(&mut self) -> Try {
    pub fn serves_here(&self, p: P) -> bool {
    pub fn stands_before_the_goal(&mut self, goal: Goal) -> Try<Option<Split>> {
    pub fn tries_put_off(&mut self, last: bool) -> bool {
    pub fn tries_wait_again(&mut self) {
    pub fn unless_met<T>(&mut self, form: N, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
    pub fn waits(
    pub fn waits_as_idle(&mut self, n: N) -> bool {
    pub fn waits_for(&mut self, mut n: N) -> Option<N> {
    pub fn was_applied(&self, lemma: u32) -> bool {
    pub fn with_tries(&mut self, it: St) -> Try<Outright> {
    pub fn would_tell(&mut self, mut n: N) -> Option<Split> {
    pub lacked: Vec<(N, N)>,
    pub put_off: bool,
    pub struct Premises {
    terms: Vec<Option<Val>>,
    truths: Map<(St, bool, Val), Truth>,
    unfolded: Vec<N>,
    unproved: Map<(St, bool, Val), Option<Split>>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Implications and instances that wait for their premises; how a statement stands at the values; proofs that need no split.
/// A function at terms for its variables, which waits for its premises.
/// A proof; else the split that would help, if any.
/// From this depth on, a part of a statement is judged once.
/// How a statement stands at the values.
/// How deep a statement is gone into, what stuck types compute to included.
/// How many parts of a type are weighed.
/// The steps of a premise that is proved as a goal, and of one that asks for a value or was put off; how many such tries nest.
/// Values with more fields than this are not told apart by splits on fields of which nothing else speaks.
/// What lasts for the search.
const A_SHORT_TRY: u64 = 30_000;
const A_TRY: u64 = 500_000;
const DEEP: u32 = 64;
const FAR: u32 = 6;
const FEW_FIELDS: usize = 4;
const PARTS: u32 = 200;
const TRIES: usize = 2;
impl Search<'_, '_, '_> {
pub enum Truth {
pub struct Kept {
pub type Outright = Result<P, Option<Split>>;
struct Waits {
undone! {
use antt_values::cube::FIELDS;
use antt_values::{ConId, Map, Name, Set, Tag, Val, View};
use std::rc::Rc;
use super::facts::{Fact, From};
use super::learn::Known;
use super::proof::{Of, P, Pf};
use super::says::{Says, St};
use super::search::FINAL;
use super::search::Goal;
use super::splits::Split;
use super::terms::{Brought, Head, N};
use super::told::Count;
use super::trail::{Flag, Now, Number, Once, Stack, Table, kept, undone};
use super::{Search, Stop, Try};
}
}
}
}
}
