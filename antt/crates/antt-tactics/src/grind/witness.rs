






















































                            .filter(|_| firm && forces && !self.node(t).holes),
                            .into_iter()
                        && self.head(p) == self.head(t)
                        && self.names(p, hole)
                        [p, t]
                        _ => Err(Stop::Open(None)),
                        all.extend((!all.contains(&t)).then_some(t));
                        all.extend(self.terms_among(had, ty, hole, CANDIDATES)?);
                        all.extend(self.terms_among(had, ty, hole, CANDIDATES)?);
                        all.push(new);
                        Err(Stop::Count(count)) if !brief => Err(Stop::Count(count)),
                        later.extend(self.inner(it).into_iter().map(|it| (it, false)));
                        let n = self.type_term(it);
                        let ty = self.tc.m.entry_type(head, FIELDS, k, |_, j| all[j]);
                        let ty = self.type_term(it);
                        let ty = self.type_term(it);
                        let x = s.read(next, Val::NONE);
                        return Err(Stop::Open(None));
                        s.linear_in(x, p).is_some_and(|it| it.0.is_pos())
                        self.follow()?;
                        self.names(n, x)
                        self.see(x);
                        self.tc.rigid(ty).1
                        todo.extend(self.side_by_side(p, t));
                        |&it: &N| self.is_added(it) && self.is_added(new) && self.same(it, new);
                    (!by_parts || self.predicate(it).is_some()) && {
                    (done.values).push(hole.map_or(Val::STAR, |_| self.as_value(p, ty)));
                    (self.head(p), self.head(t), self.node(t).holes)
                    );
                    .take(1),
                    _ => false,
                    break;
                    continue;
                    continue;
                    continue;
                    done.proofs.push(p);
                    false => Val::NONE,
                    fits = self.terms_for(call, hole, CANDIDATES)?;
                    if !(had.is_empty() || self.chooses()) {
                    if !all.iter().any(had) {
                    if !had.is_empty() {
                    if head == self.head(form) =>
                    if hole.is_none() && self.turns_on_an_order((it, &done), field, at)? {
                    if k > given && later.len() < 64 {
                    if matches!(self.head(x), Head::Proj(_)) && !self.node(x).holes {
                    if p == hole {
                    later.extend(self.inner(it).into_iter().map(|it| (it, false)));
                    let (p, t) = if self.node(a).holes { (a, b) } else { (b, a) };
                    let by_parts = matches!(self.says(it), Says::Each | Says::Record | Says::Sum);
                    let element = matches!(kind, Field::Element);
                    let forces = matches!(self.head(p), Head::Con(_)) || solves(self);
                    let had =
                    let had = self.types_at_hand(it);
                    let had = self.types_at_hand(it);
                    let its = self.greatest(edge)?.and_then(|it| it.to_i128());
                    let its = self.ty(it.says);
                    let label = self.labels(it.says)[k];
                    let new = self.read(value, self.ty(field.says));
                    let open = self.a_side_turns_on(goal)?;
                    let p = self.prove_unless_it_failed(field)?;
                    let pairs = (self.fields(p).iter().copied()).zip(self.fields(form).to_vec());
                    let solves = |s: &mut Self| {
                    let value = self.tc.m.proj(whole, label);
                    let whole = self.as_value(it.by, self.ty(it.says));
                    most = most.max(its.filter(|&it| it <= FEW).unwrap_or(0));
                    None => continue,
                    open.map(|it| self.split(it, goal)).transpose()
                    past |= (self.of_witnesses.passed.get(&place)).is_some_and(|&it| it != n);
                    return (self.guess((it, done), (field, hole, element), &later, at)).map(Ok);
                    return Err(Stop::Count(count));
                    return match done {
                    return Ok(p);
                    s.witnesses.after_a_constant.insert(it);
                    Says::Eq(a, b) => firm && !s.is_a_number(a) && (s.names(a, x) || s.names(b, x)),
                    self.add(edge);
                    self.call.chose_past_a_cut.update(|it| it || past);
                    self.chooses_on(since)?;
                    self.class(t)
                    self.follow()?;
                    self.former_of(it.says) == shape && self.one_type(its, ty)
                    self.note_a_key(r);
                    self.of_witnesses.owed.insert(place, n);
                    self.see(t);
                    Some(&it) => return Some(it),
                    todo.extend(
                    todo.extend(pairs.rev().filter(|it| self.node(it.0).holes));
                    todo.push((self.kid(p, 0), self.numeral_term(&(&n - &Int::ONE))));
                    true => {
                    vec![t]
                    Vec::from_iter(self.in_sight_at(top).iter().rev().map(|&n| (call, n)));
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
                    } else if met.insert((p, t))
                    };
                    };
                (!self.node(t).holes && self.is_a_number(t)).then(|| self.linear_in(hole, p));
                (_, _, None) => return Ok(Err(done)),
                (_, Some(t), _) if self.is_of_type(t, ty) => self.shown(t),
                (false, Head::App | Head::Elim(_)) => self.see(n),
                (Field::Proved, None, _) => {
                (head @ (Head::Con(_) | Head::Rec(_) | Head::Suc), _)
                (Head::Suc, Some(n)) if n.is_pos() => {
                (kind, _, Some(at)) => {
                (later.iter()).any(|&(it, firm)| match s.says(it) {
                (self.kids(n).iter()).filter(|&&it| self.node(it).holes && seen.insert(it)),
                (true, Head::App) => todo.extend(self.spine(n).1),
                (true, Head::Op(_) | Head::Suc | Head::Con(_)) => todo.extend(self.fields(n)),
                // (a field among its arguments may be known as another term)
                // (a record that the call has opened is met again by its fields)
                // (what stands in an implication comes after all else)
                _ => (Vec::new(), outer),
                _ => continue,
                _ => hole.and_then(|x| self.told(x, &later)),
                _ => Ok(None),
                _ => true,
                _ => {}
                _ => {}
                _ => {}
                _ => {}
                _ => {}
                _ if !met.insert(n) => {}
                _ if chooses => {}
                _ if last => _ = self.of_witnesses.failed.insert(key),
                _ if later.len() < 64 => {
                all = self.where_calls_fit((x, ty), later)?;
                all.extend(self.form(n).filter(known).into_iter().chain([n]));
                all.extend(self.solutions(x, later));
                all.push((above, edge));
                all.push(match named {
                all.push(self.product(&[&factors[..k], &factors[k + 1..]].concat()));
                break;
                class.retain(|&n| self.top(n) == self.top(p));
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                done if !passes(self) => {
                Err(Stop::Count(count)) if !brief && count != Count::Instances => {
                false => (false, b, a),
                false => args,
                false => as_met || first == (k == 0 && holes[k] != Val::NONE),
                false => self.as_value(p, ty),
                false => self.less(t, &rest),
                false => u64::MAX,
                Field::Proved => hole.and_then(|_| self.carried_by_a_pair(field)),
                firm.filter_map(|it| self.through_constructors(x, it.0))
                for x in self.spine(call).1 {
                found.extend(fits);
                head => matches!(head, Head::Op(_) | Head::Suc),
                Head::Elim(_) | Head::App => k == 0,
                Head::Hole(_) | Head::Suc | Head::Con(_) | Head::Rec(_) | Head::Code(..) => false,
                Head::Op(_) => self.operation(n) != Some(K::Add),
                if above && self.tells(t) {
                if brief {
                if fits.is_empty() && self.has_to_follow() {
                if let (Head::Con(_), Head::Proj(_), false) =
                if let Head::Record(r, _) = self.head(call) {
                if let Some(field) = field.filter(fits) {
                if self.held_inside(it).a_value {
                it,
                known << 8 | stage << 1 | u64::from(brief),
                later.iter().any(|&(it, _)| {
                let (p, t) = if self.node(a).holes { (a, b) } else { (b, a) };
                let by = s.numeral(s.kid(n, j))?.clone();
                let earlier = |_: &mut _, i| values.get(i).map_or_else(|| to_come(i), |&v| v);
                let edge = self.less(t, &rest);
                let field = self.is_public(head, k).then(|| self.field(it, k));
                let fits = |it: &super::facts::Fact| {
                let found = self.terms_among(class, p, hole, 1).ok()?;
                let k = (!k.is_one()).then(|| self.numeral_term(&k));
                let known = |&form: &N| matches!(self.head(form), Head::Con(_));
                let label = self.labels(it.says)[0];
                let later = s.later(it, &done.values, value);
                let mut class = if self.chooses() {
                let mut fits = self.terms_for(call, hole, CANDIDATES)?;
                let mut todo =
                let n = self.read(v, Val::NONE);
                let to_come = |i| if i == k { next } else { holes[i] };
                let top = self.top(call);
                let ty = self.tc.m.entry_type(head, FIELDS, j, earlier);
                let value = self.tc.m.proj(whole, label);
                let whole = self.as_value(it.by, self.ty(it.says));
                match found.first() {
                matches!(self.head(x), Head::Proj(_)) && self.head(self.kid(x, 0)) == Head::App
                Moment::AtADeadEnd => self.by_the_parts_of_an_equation(goal),
                Moment::AtADeadEnd if *self.way.kept_whole.get() == Some(it) => Ok(None),
                Moment::AtADeadEnd if self.says(it) == Says::Opaque => self.as_computed(it),
                Moment::AtADeadEnd if self.says(it) == Says::Sum => {
                Moment::AtADeadEnd if self.witnesses.stays.0 => Ok(None),
                Moment::BeforeLemmas => self.by_the_other_constant(goal),
                Moment::BeforeSplits => self.by_two_orders(goal),
                more.values.clone(),
                Ok(Ok(p)) => {
                past = true;
                rest.push(k.map_or(n, |k| self.operate(K::Mul, &[k, n])));
                rest.push(self.numeral_term(&k));
                return None;
                return Ok(p);
                return Some(t);
                return true;
                s.fill(it, more, Some(at))
                s.may_pass_over(&Vec::from_iter(later.iter().map(|it| it.0)), since)
                s.met.passed_a_cut = false;
                s.way.stage.0 = stage;
                s.witnesses.brief.0 |= brief;
                Says::Each => (self.parts(it).to_vec(), outer),
                Says::Each | Says::Record | Says::Sum => {
                Says::Eq(a, b) if chooses => {
                Says::Eq(a, b) | Says::Le(a, b) => vec![a, b],
                Says::Implies(..) | Says::Each | Says::Sum => inside.extend(self.inner(it)),
                Says::Le(a, b) | Says::Eq(a, b) => todo.extend([a, b]),
                Says::Le(a, b) | Says::Eq(a, b) if !chooses || plain(self, a) || plain(self, b) => {
                Says::Opaque => todo.push(self.type_term(it)),
                Says::Opaque => vec![self.type_term(it)],
                Says::Record => (self.at_holes(it), outer),
                Says::Sum => (self.inner(it), false),
                self.add(n);
                self.close(goal)
                self.constants(field)
                self.cx.env.list,
                self.met.choice_cut = None;
                self.note_what_the_type_holds(it);
                self.of_witnesses.passed.entry(place.clone()).or_insert(n);
                self.read(value, its)
                self.see_fields_that_force(it);
                self.see_statement(it);
                self.wants_an_element(it);
                self.whole_or_built(goal).or(Err(no))
                self.witnesses.begun.insert(it, begun);
                Some((s.kid(n, 1 - j), s.times(&k, &by)))
                times = &times + &k;
                todo.extend([(self.kid(n, 1), k.clone()), (self.kid(n, 0), k)]);
                todo.push((self.kid(n, 0), k));
                todo.push((self.stated(ty), true, 0));
                todo.push(factor(self, 0).or_else(|| factor(self, 1))?);
                true => (true, a, b),
                true => holes[k] != Val::NONE,
                true => self.as_unknown(p, ty),
                true => self.kids(n).to_vec(),
                true => SHARES[2],
                true => t,
                true if owed == Some(n) => SHARES[1],
                Vec::new()
                while let Some((p, t)) = todo.pop().filter(|_| all.len() < CANDIDATES / 2) {
                {
                {
                |it: &(Int, Vec<N>)| it.0.is_one() && (above || it.1.is_empty() || !chooses);
                || matches!(self.head(n), Head::Unknown(_) | Head::Unread(_)) && self.node(n).holes
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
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
                });
                };
                };
            && (self.witnesses.after_a_constant.contains(&it) || !self.chooses())
            && hole.is_some_and(|x| {
            && let Some(k) = self.kids(t).iter().position(|&n| n == it)
            );
            );
            );
            .1;
            .collect()
            .filter_map(first)
            .partition(|it| self.ground && matches!(it.from, From::Case | From::Goal));
            .rev()
            .take(CANDIDATES / 2)
            .under_its_arguments(self.call.cx, self.call.goal, &[])
            // (a datum of which nothing is said is not made up; at a choice an equation of such data has to speak of it)
            // (a small numeral beside a multiple is what the division leaves)
            // (at a choice a product of two is turned round only if it is the other side as written)
            // (it is no candidate, so the later fields know nothing of it)
            4 * CANDIDATES
            _ => (SHARES[1], known),
            _ => None,
            _ if self.ground && at != Moment::AtADeadEnd && !whole => return Ok(None),
            all.extend(
            all.extend(below.into_iter().map(|n| (self.suc(n), false)));
            all.extend(is_a_call.then_some(n));
            all.extend(later.iter().find_map(|it| self.an_exponent(x, it.0)));
            all.extend(self.at_bounds(x, later)?);
            all.extend(self.at_the_same_place(x, later));
            all.extend(self.in_pairs(ty, false));
            all.push(by.map_or_else(|| whole, |by| self.operate(K::Div, &[whole, by])));
            all.reverse();
            all.truncate(self.most_in_pairs());
            CANDIDATES
            class.retain(|&n| self.numeral(n).is_none());
            done
            done.proofs.push(proof);
            done.proofs.push(self.val(value, ty));
            done.values.push(value);
            done.values.push(value);
            Err(_) => Ok(None),
            Err(no) => Err(no),
            Err(no) if proved && !first && !no.is_final() && self.may_come_whole(it, false) => {
            Err(Stop::Count(count)) if share == u64::MAX => Err(Stop::Count(count)),
            false => (above, N(0)),
            false => share.min((left / 4).max(LEAST)),
            Field::Element
            Field::Proved
            for (k, named) in named.into_iter().enumerate() {
            for call in self.calls_naming(hole, tops) {
            for call in self.calls_naming(hole, vec![a, b]) {
            for k in (0..holes.len()).filter(due) {
            for n in found {
            found.push((it, outer));
            if !self.ground && it.neutral() {
            if all.is_empty() && !self.ground {
            if all.len() >= self.most_in_pairs() {
            if at == Moment::Solved {
            if let (Says::Eq(a, b), true) = (self.says(it), firm) {
            if let Ok(p) = self.fill(it, more, Some(at))? {
            if let Some((_, rest)) = shape.flatten().filter(bounds) {
            if let Some(k) = at.filter(|_| self.same(m, t) && !written) {
            if n == hole
            if n == hole {
            if n == hole || !seen.insert(n) || !self.names(n, hole) {
            if p == hole {
            if self.of_witnesses.failed.contains(&key) {
            if self.of_witnesses.owed.remove(&place).is_some() {
            if self.says(it.says) != Says::Record {
            if self.tc.m.terms.mentions(tele[j], x, x + 1) {
            if std::mem::take(&mut self.met.passed_a_cut) {
            inner.dedup();
            k += 1;
            k += 1;
            known,
            let (above, p, t) = match self.node(a).holes {
            let (firm, mark) = (later.iter().filter(|it| it.1), self.mark());
            let (head, args) = self.spine(n);
            let (head, holes) = (self.former(it.says), self.holes(it.says));
            let (mut inner, firm) = match self.says(it) {
            let (p, t) = if self.node(a).holes { (a, b) } else { (b, a) };
            let (Says::Eq(a, b) | Says::Le(a, b)) = self.says(it) else {
            let (Says::Le(a, b), true) = (self.says(it), firm || !chooses) else {
            let above = self.suc(x);
            let at = factors.iter().position(|&x| self.same(x, g));
            let below = self.where_calls_fit((x, ty), &later)?;
            let bounds =
            let by = (!k.is_one()).then(|| self.numeral_term(&k));
            let due = |&k: &usize| match named {
            let equated = |s: &mut Self, x| {
            let factor = |s: &mut Self, j| {
            let field = self.is_public(head, 0).then(|| self.field(it, 0))?;
            let field = self.stated(ty);
            let goes_on = deep < DEEP || far && deep < 8 * DEEP && found.len() < 2_000;
            let head = self.former(it);
            let head = self.former(it.says);
            let hole = hole.some().map(|x| self.read(x, Val::NONE));
            let inner = inner.into_iter().rev().filter(|_| goes_on);
            let inner = match args.is_empty() {
            let is_a_call = match self.head(head) {
            let it = self.force(v);
            let it_is = match self.chooses() {
            let its = self.ty(field.says);
            let k = done.values.len();
            let key = (
            let kind = self.kind_of_field(field, hole, &later)?;
            let later = self.later(it, &done.values, hole);
            let later = self.later(it, &done.values, self.node(above).val);
            let left = |s: &Self, n: &N| s.numeral(*n).is_some_and(|c| c < &k);
            let may = hole.is_some_and(|x| !self.chooses() || equated(self, x));
            let more = with(done, it_is, p);
            let more = with(done.clone(), value, self.val(value, ty));
            let mut all = Vec::new();
            let mut found = self.equal_to_the_other_side(hole, it)?;
            let n = self.type_term(it);
            let named = self.tc.m.named_later(self.tc.m.tele(head, FIELDS));
            let of_a_call = |&x: &N| {
            let own = self.operation(t) == Some(K::Mul) && self.kid(p, 1) == hole;
            let p = self.under(|s, _| s.prove(field))?;
            let passes = |s: &mut Self| {
            let plain = |s: &mut Self, n| s.walk(&[n], under).contains(&hole);
            let rest = |s: &mut Self| {
            let Says::Eq(a, b) = self.says(it) else {
            let shape =
            let shape = (!self.node(t).holes).then(|| self.linear_in(hole, p));
            let share = match brief {
            let since = self.breaks();
            let Some((k, rest)) = shape.flatten().filter(|it| it.0.is_pos()) else {
            let Some(form) = self.form(t) else { continue };
            let told = match kind {
            let tops = match self.says(it) {
            let ty = (self.tc.m).entry_type(head, FIELDS, k, |_, j| done.values[j]);
            let ty = self.tc.m.entry_type(head, FIELDS, k, |_, j| holes[j]);
            let under = |s: &mut Self, n, k| match s.head(n) {
            let value = match (kind, told, at) {
            let value = self.shown(n);
            let whole = match rest.iter().all(|n| left(self, n)) {
            let written = factors.len() == 2 && !own && self.chooses();
            let x = (j - 1 - k) as u32;
            match (self.head(p), self.numeral(form).cloned()) {
            match (self.node(n).holes, self.head(n)) {
            match self.a_try(share, rest) {
            match self.says(it) {
            match self.says(it) {
            Moment::AtADeadEnd => (u64::MAX, known),
            Moment::BeforeLemmas => (SHARES[0], self.facts.large_opened.0),
            Moment::BeforeLemmas if whole => return self.a_pair_from_a_lemma(it, true),
            Moment::BeforeSplits => (SHARES[1], 0),
            Ok(done) => Ok(done.ok()),
            Ok(Err(begun)) => {
            Ok(Ok(p)) => Ok(p),
            Rc::<[Val]>::from(all)
            return Err(Stop::Open(None));
            return match at {
            return None;
            return None;
            return Ok(false);
            return Ok(false);
            return Ok(Field::Value);
            return Ok(found);
            return Ok(if may {
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(p);
            return Ok(Vec::new());
            return Ok(Vec::new());
            return Ok(Vec::new());
            return self.close(goal).map(Some);
            return self.kid(t, 1 - k);
            return self.sought_whole(goal);
            return Vec::new();
            return Vec::new();
            return Vec::new();
            s.sought_whole(goal)
            s.witnesses.begun.insert(goal.is, Filled::default());
            s.witnesses.whole.insert(goal.is);
            Says::Eq(x, t) | Says::Eq(t, x) if x == hole && !self.node(t).holes => Some(t),
            self.back(&mark);
            self.chooses_on(since)?;
            self.cx.env.list,
            self.first_to_say(field),
            self.has_steps()?;
            self.kids(n).iter().any(of_a_call)
            self.numeral(self.form(t)?)?,
            self.numeral(self.kid(power, 0))?,
            self.of_premises.lacked.push((a, b));
            self.of_witnesses.failed.insert(key);
            self.one_type(its, ty).then(|| {
            self.pf(Pf::Rec(labels, done.proofs.into()), Of::Type(ty))
            self.says(field) == Says::Opaque && !plain::no_value(self.tc, &self.kit, self.cx, ty);
            self.stated(ty)
            self.toil(1);
            self.toil(1);
            self.toil(1);
            self.toil(1);
            self.toil(1);
            self.toil(1);
            self.witnesses.held.insert(it);
            t = self.kid(t, 0);
            todo.extend(
            todo.extend(inner.into_iter().rev());
            todo.extend(inner.map(|it| (it, firm, deep + 1)));
            true => (above && self.numeral(n).is_none(), n),
            true => share,
            Vec::new(),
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
            } else if !self.node(n).holes {
            } else if p != top && self.as_a_call(p).0 && tells {
            } else if self.head(n) == Head::Suc {
            } else if self.operation(n) == Some(K::Add) {
            } else if self.operation(n) == Some(K::Mul) {
            } else {
            } else {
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
        !(self.witnesses.free.0 || self.call.takes_any_term(self.tc))
        &mut self,
        &mut self,
        &mut self,
        (!self.node(t).holes).then_some(())?;
        ((self.facts.all.len() + self.equal.joined.len()) as u64) << 8 | self.epoch()
        (0..holes.len()).map(each).collect()
        (field, hole, element): (St, Option<N>, bool),
        (it, done): (St, &Filled),
        (it, done): (St, Filled),
        (it, field): (St, St),
        (later.iter().filter(|it| it.1)).find_map(|&(it, _)| match self.says(it) {
        (self.numeral(n)).is_none_or(|k| k.to_i128().is_some_and(|k| k <= SMALL))
        (self.operation(power) == Some(K::Pow) && self.kid(power, 1) == hole).then_some(())?;
        ))
        );
        );
        // (all are tried with the first means; with those of a later stage only once that has nothing else to add)
        // (at a choice a record inside is a goal of its own)
        // (at a choice they go in the order in which they were met, but for upper bounds that are no numerals)
        // (the caller takes it out of sight again)
        // (the try of a premise keeps steps for its later moments)
        // (the value would not compute under that case, so an order with a short proof, or beside a value that others read, is proved here)
        /// a declared record is sought as it stands
        /// a premise is being proved, or what a truncation holds, so any value serves; the try to come is for a side of the goal
        /// a stuck goal that has computed is not taken apart
        /// but for those that the goal binds
        /// for each record that is a goal, the first fields, which need no guess
        /// how far the functions at hand have been gone through, where all implications come in together
        /// the equations that are being proved by their fields
        /// the records at hand stay shut
        /// the records that are sought whole before they are built
        /// the records that have such a constant
        /// the tries made, each with how much was known if it is made again when more is
        /// what follows a constant has to be immediate, so only constants are tried, and nothing is sought whole but by its name
        /// what the types of records that are goals hold
        after_a_constant: Once<St>,
        all
        all
        all
        all
        all
        all.extend(self.constants(field));
        all.extend(self.in_pairs_brought(ty));
        all.extend(small.map(|k| (true, self.numeral_term(&Int::from(k)))));
        all.into_iter()
        all.retain(|&n| seen.insert(n) && self.is_of_type(n, its));
        all.retain(|&n| self.is_of_type(n, ty));
        all.retain(|&n| self.may_be_tried(n));
        all.retain(|it| it.from == From::Instance && self.says(it.says) == Says::Record);
        all.retain(|it| seen.insert(it.0));
        all.sort_by_key(|&(above, n)| match chooses {
        all.sort_by_key(|it| Some(it.0) != owed);
        all.truncate(CANDIDATES);
        at: Moment,
        at: Moment,
        at: Option<Moment>,
        bare.map(|it| (self.read(it, ty), recurs)).collect()
        begun: Table<St, Filled>,
        class.sort_unstable_by(|a, b| b.cmp(a));
        data.then(|| self.in_pairs(ty, true).first().copied())?
        done
        Err(Stop::Outside(Outside::ValueToBeFound))
        false
        field: St,
        first.map_or(Ok(false), |k| self.is_a_statement(fields[k]))
        for &(it, _) in later {
        for &(it, _) in later {
        for &(it, firm) in later {
        for (first, &it) in turns.flat_map(|first| records.iter().map(move |it| (first, it))) {
        for (it, firm) in self.later(it, &done.values, next) {
        for (it, firm) in self.later(it, &done.values, next) {
        for (m, factors) in self.monomials() {
        for (stage, (n, brief)) in stages.flat_map(|s| all.iter().map(move |&it| (s, it))) {
        for j in (k + 1..tele.len()).rev().filter(|_| holes[k] != Val::NONE) {
        for v in self.tc.m.parts(head).from(1).to_vec() {
        found
        held: Once<Val>,
        hole: Option<N>,
        if !(self.is_a_statement(field)? || self.holds_nothing(ty, 1)) {
        if !self.ground || at.is_none() || self.follows_le(a, b)?.is_some() {
        if !self.witnesses.tried.insert((it, at, depth, self.epoch())) {
        if all.len() < CANDIDATES {
        if at > Moment::AtADeadEnd && self.see_what_is_fixed(it, &begun) {
        if element {
        if first && let Ok(p) = self.whole_or_built(goal) {
        if k == inside.len() {
        if lacks && !self.of_premises.lacked.contains(&(a, b)) {
        if let (Some(K::Add), &[it]) = (self.operation(t), rest)
        if let (Some(x), false) = (hole, self.ground || self.how.means.holds_back) {
        if let (Some(x), Moment::Solved) = (hole.filter(|_| a_number), at) {
        if let found @ Some(_) = self.a_pair_from_a_lemma(it, at > Moment::BeforeLemmas)? {
        if let Some(x) = hole {
        if let Some(x) = hole.filter(|_| a_number && at > Moment::AtADeadEnd) {
        if let Some(x) = hole.filter(|_| free && at >= Moment::AtADeadEnd) {
        if matches!(done, Err(Stop::Open(None))) && !(self.witnesses.brief.0 || cut) {
        if self.chooses() {
        if self.chooses() {
        if self.ground {
        if self.ground || !data.info().plain || data.sorts.len() > 1 || data.cons.len() > CANDIDATES
        if self.is_shut(it) {
        if self.node(t).holes || a_sum || bare || !self.tells(t) {
        if self.says(it) != Says::Record {
        if self.tries > 0 && self.of_witnesses.failed.contains(&key) {
        if self.witnesses.brief.0
        kept!(self.of_witnesses.holes, it, {
        later: &[Later],
        later: &[Later],
        let (base, whole) = (
        let (head, holes) = (self.former(it), self.holes(it));
        let (head, holes) = (self.former(it), self.holes(it));
        let (head, holes, k) = (self.former(it), self.holes(it), values.len());
        let (holes, fields) = (self.holes(it), self.at_holes(it));
        let (mut all, given, mut later, mut k) = (Vec::new(), later.len(), later.to_vec(), 0);
        let (mut all, mut met) = (Vec::new(), Set::default());
        let (mut all, mut most, chooses) = (Vec::new(), 1, self.chooses());
        let (mut all, mut seen) = (Vec::new(), Set::default());
        let (mut all, shape) = (Vec::new(), self.former_of(asked));
        let (mut found, far) = (Vec::new(), self.reads_at_length());
        let (mut inside, mut k) = (Vec::from_iter(later.iter().map(|it| it.0)), 0);
        let (mut todo, mut seen) = (vec![n], Set::default());
        let (mut todo, mut times, mut rest) = (vec![(n, Int::ONE)], Int::ZERO, Vec::new());
        let (next, before) = (self.holes(it)[done.values.len()], self.equal.seen.len());
        let (now, known) = (self.way.stage.0, self.how_much_is_known());
        let (of_cases, others): (Vec<_>, Vec<_>) = (self.records_at_hand().into_iter())
        let (p, t) = if self.node(a).holes { (a, b) } else { (b, a) };
        let (p, t) = if self.node(a).holes { (a, b) } else { (b, a) };
        let (place, mut past) = ((it, done.values.clone()), false);
        let (power, t) = if self.node(a).holes { (a, b) } else { (b, a) };
        let (share, depth) = match at {
        let (Some(g), mut all) = (by.flatten(), Vec::new()) else {
        let (tele, mut todo) = (self.tc.m.tele(head, FIELDS), Vec::new());
        let (top, tells, mut todo) = (p, self.tells(t), vec![(p, t)]);
        let (ty, head) = (self.ty(field), self.former(field));
        let (ty, labels) = (self.ty(it), self.tc.m.labels(head));
        let a_number = self.of_numbers_type(field);
        let a_number = self.of_numbers_type(field);
        let a_sum = self.operation(p) == Some(K::Add) && !self.chooses();
        let as_met = named || self.chooses();
        let asked = self.stated(ty);
        let bare = matches!(self.head(p), Head::Hole(_) | Head::Suc);
        let bare = self.constants_of(head).into_iter();
        let by = (self.operation(p) == Some(K::Mul)).then(|| by(0).or(by(1)));
        let by = |k: usize| (self.kid(p, k) == hole).then(|| self.kid(p, 1 - k));
        let chooses = self.chooses();
        let chosen = self.says(field) == Says::Opaque
        let cut = self.breaks() > since && self.a_cut_bars();
        let data =
        let done = self.under(|s, _| s.prove(field));
        let done = self.witnesses.begun.get(&it).cloned().unwrap_or_default();
        let each = |k| {
        let end = (self.tc)
        let first = holes.iter().position(|&x| x != Val::NONE);
        let first = i128::from(all.iter().any(|it| !it.0));
        let first = proved && (self.names_a_call(it) || self.may_come_whole(it, true));
        let first = |it: super::facts::Fact| {
        let free = !(self.ground || self.chooses());
        let half = self.until.saturating_sub(self.steps()) / 2;
        let head = self.former(it);
        let head = self.former(it);
        let head = self.former(it);
        let it = goal.is;
        let it = goal.is;
        let its = self.type_of(n);
        let k = super::matching::exponent(base, whole)?;
        let key = (
        let known = self.how_much_is_known() << 8 | self.way.stage.0;
        let known = self.how_much_is_known();
        let lacks = matches!(rest, Ok(Ok(_))) && self.value(a) <= self.value(b);
        let last = (self.holes(it)[done.values.len() + 1..].iter()).all(|&x| x == Val::NONE);
        let late = now > 0 && at > Moment::AtADeadEnd;
        let left = self.until.saturating_sub(self.steps());
        let mut all = self.candidates((it, field), hole, later, at)?;
        let mut all = self.records_at_hand();
        let mut all = Vec::from_iter(all.into_iter().map(|n| (n, false)));
        let mut all = Vec::new();
        let mut all = Vec::new();
        let mut class = self.class(t);
        let mut low = Vec::from_iter(all.into_iter().map(|it| it.1));
        let mut met = Set::default();
        let mut more = done.clone();
        let mut seen = Set::default();
        let mut seen = Set::default();
        let mut todo = Vec::new();
        let n = self.type_term(goal.is);
        let next = self.holes(it)[done.values.len()];
        let owed = self.of_witnesses.owed.get(&place).copied();
        let proved = self.begins_with_a_proof(it)?;
        let records = Vec::from_iter(of_cases.into_iter().chain(others));
        let recurs = (data.info().cons.iter()).any(|c| c.recs.iter().any(Option::is_some));
        let rest = self.a_try(SHARES[2], |s| s.fill(it, more, at));
        let Says::Eq(a, b) = self.says(it) else {
        let Says::Eq(a, b) = self.says(it) else {
        let Says::Eq(a, b) = self.says(it) else {
        let Says::Le(a, b) = self.says(field) else {
        let share = match self.premises.trying.is_empty() {
        let short = |s: &mut Self| s.under(|s, _| s.prove(field));
        let since = self.breaks();
        let since = self.breaks();
        let since = self.breaks();
        let small = (first..=most).filter(|&k| k != 1 || most > 1);
        let Some((data, _)) = self.data_of(head) else {
        let Some(begun) = self.witnesses.begun.get(&it).cloned() else {
        let stages = [0, now].into_iter().take(1 + usize::from(late));
        let sum = (rest.iter().copied()).reduce(|a, b| self.operate(K::Add, &[a, b]));
        let turns = [true, false].into_iter().skip(as_met.into());
        let ty = self.ty(field);
        let ty = self.ty(field);
        let ty = self.ty(field);
        let ty = self.ty(field);
        let waits = lacks && !self.how.means.holds_back && self.a_try(SHARES[2], short).is_err();
        let whole = self.witnesses.whole.contains(&it);
        let with = |mut done: Filled, value, proof| {
        let written = self.terms_among(class, p, hole, CANDIDATES)?;
        low.push(self.numeral_term(&Int::ONE));
        low.retain(|&n| self.may_be_tried(n));
        match self.a_try(share, |s| s.fill(it, begun, Some(at))) {
        match self.fill(it, Filled::default(), None) {
        matches!(self.view(head), View::Data(d, ..) if d == self.kit.nat.0)
        matches!(self.view(head), View::Record(..)) && {
        more.proofs.push(self.refl(a));
        more.values.push(Val::STAR);
        None
        Ok([written, self.cofactors(hole, p, t)].concat())
        Ok(all)
        Ok(all)
        Ok(if chosen {
        Ok(low)
        Ok(Ok(
        Ok(waits || !matches!(rest, Ok(Ok(_)) | Err(Stop::Count(_))))
        pub brief: Flag,
        pub but_the_goals: Flag,
        pub by_fields: Once<(N, N)>,
        pub by_name: Flag,
        pub for_the_goal: Flag,
        pub free: Flag,
        pub implications: Number,
        pub stays: Flag,
        pub unopened: Flag,
        self.a_try(half, |s| {
        self.close(goal)
        self.descend();
        self.equal.seen.len() > before
        self.follow().ok()?;
        self.is_seen(t) || self.witnesses.held.contains(&self.node(t).val) || !self.chooses()
        self.one_type(its, ty)
        self.see(n);
        self.see(t);
        self.tc.read_by_others() || self.force(end).tag() == antt_values::Tag::Data
        self.witnesses.begun.get(&goal.is).is_some()
        Some((times, rest))
        Some(self.numeral_term(&k))
        sum.map_or(t, |sum| self.operate(K::Sub, &[t, sum]))
        todo.reverse();
        tried: Once<(St, Moment, u64, u64)>,
        while !self.is_seen(t) && matches!(self.head(t), Head::Proj(_)) {
        while let Some(&(it, _)) = later.get(k) {
        while let Some(&hole) = holes.get(done.values.len()) {
        while let Some(&it) = inside.get(k).filter(|_| k < 64) {
        while let Some((it, outer, deep)) = todo.pop() {
        while let Some((n, k)) = todo.pop() {
        while let Some((p, t)) = todo.pop() {
        while let Some(n) = todo.pop() {
        while let Some(n) = todo.pop() {
        while let Some(n) = todo.pop() {
        whole: Once<St>,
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
        } else if !self.may_choose_on(since) {
        } else if first && self.held_inside(it).a_value {
        } else {
        } else {
        })
        })
        })
        })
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
    ) -> Try<bool> {
    ) -> Try<P> {
    ) -> Try<Vec<(N, bool)>> {
    /// `grind_qf` has few other candidates, so it tries more of these.
    /// `t` less these summands; one that `t` has as it is written cancels.
    /// A declared record with a field of a call among its arguments.
    /// A field that a later equation holds against a constructor's value is in sight, so that its form is found out.
    /// A field that stayed open beside one candidate, and does not name it, stays open beside the next.
    /// a function that binds a variable, or a named predicate
    /// A number that grows with the facts, the equations and the means.
    /// A record in which a field names another, or that cannot be built.
    /// an element of a stuck type or a family, on which later fields depend
    /// Brings into sight the calls in later fields that name no field to come; at a choice, those alone of an equation that
    /// built by the constructors of the other.
    /// candidate fails. If they are proved and the order holds at the values, it is noted, to be made a case. Whether to give the candidate up.
    /// Each with whether it is taken only if the rest follows at once.
    /// equal to it.
    /// equation; the text under its binders may not.
    /// Fills the fields after those that are done. With no moment nothing is guessed, and `Err` has the fields before the first that
    /// For `g * x ≡ t`: the other factors of each monomial that is the same as `t` and has the factor `g`.
    /// For `grind_qf`, at an order that the arithmetic alone does not give, the later fields are tried first. If they stay open, the
    /// For `t ≡ c ^ x`, where `t` is known to be a power of the numeral `c`: its exponent.
    /// For a field that holds data on which no later statement depends: an element that a dependent record at hand holds.
    /// for a function, the head of the stuck type in which it ends
    /// for a record and its first values, the candidate whose try was broken off, which goes first until it has been tried to the end
    /// for a record type, a hole for each field that a later field names, else `NONE`
    /// for a record, how often a lemma's try at it was broken off
    /// For an equation with a side that names no field to come: what stands in place of the hole, where that side is known to be
    /// forces the value. Whether one is new.
    /// needs a guess.
    /// None if no later field holds an order or an equation about it.
    /// numbers at the bounds that later fields set
    /// numbers that solve an equation, and successors
    /// one or the other, also in a premise or in a side of a sum
    /// orders and equations that were proved as goals
    /// pair begins come first where any value serves; for `grind_qf` those of a case or of the goal come first.
    /// Seeks the record whole, then builds it, on half of the steps that are left.
    /// The constructors with no field, of data of one sort with no index, no path and few constructors; each with whether the type recurs.
    /// The first field that a later one names is a statement.
    /// The first fields, of this type, of the last pairs that instances have given, which wide records must not crowd out.
    /// The goal ends in data, or others read the term: then a value in the proof of a premise may show too.
    /// The goal is a record for whose fields no value was found.
    /// The lower bounds, the upper ones, 0 if there is no lower one, 1, and each number under a small upper bound.
    /// The other side of the first equation that has the hole for a side, if it names no field to come.
    /// The outermost first.
    /// the same as `owed` where a later one may be taken, of which a note then tells
    /// The solutions of the equations in which the hole stands linearly.
    /// the steps that `still_whole` has taken in vain
    /// The term as a multiple of the hole plus summands that name no hole.
    /// The term, or the record of which it is a field, is in sight or held by the type; or no choice hangs on that.
    /// The terms at which one side of an equation fits a term that is the same as the other side, the newest such term first.
    /// The terms of the hole's type at which the calls in the later fields are in sight. A constructor's value goes before a term known
    /// The types of the fields, at holes for those that they name.
    /// The value is one of the call's own goal, with which other text may compute: it comes from the short list alone.
    /// The values of the variables that the record type names are known to congruence, and may tell a value as the other side of an
    /// The values of this type in the dependent records at hand, or just those that a later field has `named`. Those with which a
    /// Tries each candidate in turn, until the later fields are proved.
    /// values at which the rest was not proved, and fields that stayed open, with the context and how much was known
    /// what a stuck type has computed to.
    /// What stands in the hole's place in calls of the same functions, whatever their other arguments are.
    /// What the fields that name the next one state, through records and sums, with `next` in its place.
    /// What the form of the goal allows at this moment: values for a record's fields, the parts of an equation, a split for a sum,
    /// Whether the hole stands in the term, or may.
    AtADeadEnd,
    AtBounds,
    BeforeLemmas,
    BeforeSplits,
    Element,
    failed: Set<(St, Vec<Val>, Val, u64)>,
    fn an_exponent(&mut self, hole: N, it: St) -> Option<N> {
    fn at_bounds(&mut self, hole: N, later: &[Later]) -> Try<Vec<N>> {
    fn at_the_same_place(&mut self, hole: N, later: &[Later]) -> Vec<N> {
    fn begins_with_a_proof(&mut self, it: St) -> Try<bool> {
    fn calls_naming(&mut self, hole: N, mut todo: Vec<N>) -> Vec<N> {
    fn candidates(
    fn carried_by_a_pair(&mut self, field: St) -> Option<N> {
    fn cofactors(&mut self, hole: N, p: N, t: N) -> Vec<N> {
    fn constants(&mut self, field: St) -> Vec<(N, bool)> {
    fn equal_to_the_other_side(&mut self, hole: N, it: St) -> Try<Vec<N>> {
    fn fill(&mut self, it: St, mut done: Filled, at: Option<Moment>) -> Try<Result<P, Filled>> {
    fn guess(
    fn holes(&mut self, it: St) -> Rc<[Val]> {
    fn how_much_is_known(&self) -> u64 {
    fn in_pairs(&mut self, ty: Val, named: bool) -> Vec<N> {
    fn in_pairs_brought(&mut self, ty: Val) -> Vec<N> {
    fn kind_of_field(&mut self, field: St, hole: Option<N>, later: &[Later]) -> Try<Field> {
    fn later(&mut self, it: St, values: &[Val], next: Val) -> Vec<Later> {
    fn less(&mut self, t: N, rest: &[N]) -> N {
    fn linear_in(&mut self, hole: N, n: N) -> Option<(Int, Vec<N>)> {
    fn may_be_tried(&self, n: N) -> bool {
    fn most_in_pairs(&self) -> usize {
    fn names(&mut self, n: N, hole: N) -> bool {
    fn names_a_call(&mut self, it: St) -> bool {
    fn note_what_the_type_holds(&mut self, it: St) {
    fn of_numbers_type(&mut self, it: St) -> bool {
    fn prove_unless_it_failed(&mut self, field: St) -> Try<P> {
    fn see_fields_that_force(&mut self, it: St) {
    fn see_what_is_fixed(&mut self, it: St, done: &Filled) -> bool {
    fn solutions(&mut self, hole: N, later: &[Later]) -> Vec<N> {
    fn sought_whole(&mut self, goal: Goal) -> Try<P> {
    fn tells(&mut self, mut t: N) -> bool {
    fn through_constructors(&mut self, hole: N, it: St) -> Option<N> {
    fn told(&mut self, hole: N, later: &[Later]) -> Option<N> {
    fn turns_on_an_order(
    fn where_calls_fit(&mut self, (hole, its): (N, Val), later: &[Later]) -> Try<Vec<N>> {
    fn whole_or_built(&mut self, goal: Goal) -> Try<P> {
    holes: Map<St, Rc<[Val]>>,
    owed: Map<(St, Vec<Val>), N>,
    passed: Map<(St, Vec<Val>), N>,
    proofs: Vec<P>,
    Proved,
    pub a_law: bool,
    pub a_value: bool,
    pub ends: Map<St, Option<Top>>,
    pub fn at_holes(&mut self, it: St) -> Vec<St> {
    pub fn chooses(&mut self) -> bool {
    pub fn is_of_type(&mut self, n: N, ty: Val) -> bool {
    pub fn lacks_a_value(&self, goal: Goal) -> bool {
    pub fn shows_all(&mut self) -> bool {
    pub fn try_values(&mut self, goal: Goal, at: Moment) -> Try<Option<P>> {
    pub fn with_values_for_fields(&mut self, goal: Goal) -> Try<P> {
    pub further_in: bool,
    pub inside: Map<St, Inside>,
    pub pairs_owed: Map<St, u64>,
    pub proved: Map<St, P>,
    pub stayed: u64,
    pub struct Witnesses {
    Solved,
    Value,
    values: Vec<Val>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Hash)]
#[derive(Clone, Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Values for the fields of a goal that later fields name: those that the later fields tell, then guesses from a short list.
/// A statement in a later field, and whether it has to hold: it stands under records alone.
/// How deep later fields are looked into.
/// How many candidates are taken from what is in sight, and how many constructors a type may have whose constants are tried.
/// No greater numeral is tried; under a bound up to `FEW` each number is.
/// The first fields of a record.
/// The least share for values in the try of a premise, so that the shares of records inside records do not dwindle.
/// The steps for values before lemmas are taken, before the first split, and for the rest after a constant such as `0` or `[]`.
/// What a part of the goal holds, through records and the ends of functions.
/// What lasts for the search.
const CANDIDATES: usize = 6;
const DEEP: u32 = 8;
const FEW: i128 = 8;
const LEAST: u64 = 8_000;
const SHARES: [u64; 3] = [40_000, 300_000, 3_000];
const SMALL: i128 = 16;
enum Field {
impl Search<'_, '_, '_> {
pub enum Moment {
pub struct Inside {
pub struct Kept {
struct Filled {
type Later = (St, bool);
undone! {
use antt_values::cube::FIELDS;
use antt_values::{Map, Set, Val, View};
use crate::int::Int;
use crate::omega::kit::K;
use std::rc::Rc;
use super::facts::From;
use super::matching::Top;
use super::proof::{Of, P, Pf};
use super::says::{Says, St};
use super::search::Goal;
use super::terms::{Head, N};
use super::told::{Count, Outside};
use super::trail::kept;
use super::trail::{Flag, Number, Once, Table, undone};
use super::{Search, Stop, Try, plain};
}
}
}
}
}
}
}
