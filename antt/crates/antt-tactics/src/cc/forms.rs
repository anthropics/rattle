








































                        .collect();
                        .filter(|it| it.neutral() || it.tag() == Tag::Con)
                    Bound::ConstructorsPutIn
                    break args
                    break;
                    cc.at_its_head(made);
                    cc.shares.patience = patience.map(|it| it.max(2 * SMALL));
                    cc.shares.patience = patience;
                    false => self.remade(graph[it].shape, &parts, 0),
                    let args = args.iter().map(|it| m.open(it));
                    let patience = cc.shares.patience;
                    parts.any(|&it| s.classes.root(it) == class || pass.shows[&(it, class)]);
                    return false;
                    return true;
                    return true;
                    return true;
                    share
                    true => graph[it].term,
                (graph.parts(it).iter().zip(0..)).map(move |(&part, k)| (part, head && k == 0))
                .filter(|_| !self.s.graph.is_built(by));
                .forms
                .get(&n)
                .into_iter()
                .iter()
                .labels(labels)
                .m
                .made_for
                .position(|&it| it == label)
                .s
                .tc
                .terms
                .zip(0..);
                // (what is under way stands as it is, so that a term which equals a constructor over itself has an end)
                0 => cc.opens(n),
                _ => break Vec::new(),
                _ => cc.normalizes(n),
                break;
                break;
                break;
                continue;
                continue;
                done.insert(key, graph[key.0].term);
                done.insert(key, t);
                followed.extend(new.map(|&it| (it, deep + 1)));
                gained = true;
                if cc.goal.sides.contains(&n) {
                if first {
                if kind == 0 && self.shares.small && self.two_constructors_clash() {
                if self.seeks_instances() || self.each_term(kind, share) {
                if self.shares.small && self.shares.ran_out {
                if starved && !self.shares.small && self.computes_the_near_sides() {
                let head = matches!(graph[it].shape, Shape::App | Shape::Proj(_));
                let it = self.put_for(key.0).filter(|_| !key.1).unwrap_or(key.0);
                let it = self.take(t, Place::At(Val::NONE), Met::Written);
                let made = cc.put_into(n, &mut pass)?;
                let new = self.s.graph.order[before..].iter().rev();
                let parts = Vec::from_iter(keys(it).map(|key| done[&key]));
                let same = (keys(it).zip(&parts)).all(|(a, &b)| graph[a.0].term == b);
                let share = if round == 0 {
                let shows =
                let starved = share == Bound::FormsInBetween && self.shares.left(share) == 0;
                let t = match same {
                None => break,
                None => return false,
                on.push(it);
                pass.shows.insert((it, class), shows);
                return false;
                return false;
                return true;
                return true;
                self.in_vain.unread.insert((v, whole));
                self.projected(r, k);
                self.s.forms.forced.extend(v.stuck().then_some(it));
                self.s.forms.went_on.insert(n);
                self.s.forms.went_to.insert(n, field);
                self.s.graph.order.push(n);
                self.shares.met(Bound::OneForm);
                self.shares.ran_out = true;
                Some(_) => self.s.forms.done[kind] += usize::from(deep == 0),
                Some(made)
                Some(made) => gained |= made.is_some(),
                Some(None) if self.shares.ran_out && !ran_out => return false,
                Some(Some(_)) if self.close() => return true,
                Some(Some(_)) if self.goal.sides.contains(&n) && self.close() => return true,
                todo.extend(keys(it).map(|key| (key, None)));
                todo.extend(parts.map(|&it| (it, false)));
                todo.push((it, true));
                todo.push((key, Some(it)));
                View::App(on, _) | View::Proj(on, _) | View::ExtApp(on, _) | View::OutS(on) => on,
                View::Elim(_, on, ..) => break vec![m.open(on)],
                View::Rigid(_, _, args) if m.is_operation(v) => {
                |(&it, &l): (&Id, _)| graph[it].shape == Shape::Proj(l) && graph.parts(it)[0] == of;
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
            (!again && self.shows(n, both[1], pass)).then_some(())?;
            (all.next()).is_some_and(|first| all.any(|it| it.0 == first.0 && it != first))
            (graph.parts(n).iter().zip(terms.labels(labels)).all(own)).then_some(())?;
            (None, None) => self.shares.lost_patience = true,
            (None, Some(_)) => self.shares.ran_out = true,
            (Some(_), _) => {}
            .get(&n)
            .is_some_and(|it| it.is_some_and(|it| it != n))
            _ => all.next(),
            _ => break None,
            _ => matches!(self.tc.m.node(graph[n].term), Node::Lam(Binder::Term, _)),
            _ => None,
            _ if graph.is_built(n) || self.s.forms.built_by_computing.contains(&n) => None,
            cc.tc.fold_calls(v)
            cc.tc.fold_calls(v)
            else {
            false => Place::Head,
            for (share, kind) in kinds {
            for n in std::mem::take(&mut self.s.forms.due) {
            if !(self.puts_in(&all) || self.s.classes.waiting() > 0 || hiding(self)) {
            if !self.s.classes.same(field, n) {
            if again {
            if before == self.instances() || self.shares.small && self.shares.ran_out {
            if kind == 0 && deep < FOLLOWED {
            if let Some(it) = parts_done {
            if let Some(t) = (self.tc).normal_within(most, self.cx, (v, Val::NONE), false) {
            if parts_done {
            if round == rounds || self.seeks_instances() {
            if self.close() {
            if self.computes_in_order() {
            if waits && !long {
            let (ran_out, before) = (self.shares.ran_out, self.s.graph.order.len());
            let again = had.is_some_and(|&it| classes.same(it, by)) || pass.served.contains(&both);
            let before = self.instances();
            let both = [n, by].map(|it| classes.root(it));
            let by = self.goes_on_by(n, pass)?;
            let classes = &self.s.classes;
            let field = self.s.graph.parts(r)[k];
            let graph = &self.s.graph;
            let had = self
            let hiding = |cc: &mut Self| cc.puts_in_hiding(&cc.s.graph.order.clone());
            let keys = |it: Id| {
            let kinds = [Bound::FormsInBetween, Bound::NormalForms]
            let mut all = s.classes.built(class).iter().filter_map(constructor);
            let mut parts = s.graph.parts(it).iter();
            let next = self.s.graph.order.get(self.s.forms.done[kind]);
            let of = graph.parts(graph.parts(n)[0])[0];
            let own =
            let Shape::Rec(labels) = self.s.graph[r].shape else {
            let short = self.short_form(n);
            let Some((n, deep)) = followed.pop().or(next.map(|&it| (it, 0))) else {
            let Some(all) = self.on_share(Bound::ConstructorsPutIn, Self::may_go_on) else {
            let Some(k) = self
            let v = cc.val(n);
            let v = past_a_match(cc.tc.m, v).unwrap_or_else(|| cc.tc.unfolding(v));
            let work = |cc: &mut Self| match kind {
            let work = |cc: &mut Self| {
            m.tick();
            match self.on_share(Bound::ConstructorsPutIn, work) {
            match self.on_share(share, work) {
            None => in_sight || cc.tc.infer(cx, t).is_ok(),
            pass.served.insert(both);
            Place::At(ty)
            Place::Head
            return false;
            return false;
            return false;
            return false;
            return false;
            return known;
            return known;
            return known;
            return None;
            return None;
            return None;
            return self.at_one_type(n, of).then_some(of);
            return self.settles(n);
            return self.settles(n);
            return Some(*self.s.graph[n].normal.insert(end));
            return Some(known.clone());
            return Some(work(self));
            return true;
            self.due.push(n);
            self.folds_literals();
            self.in_vain.broken_off.insert(t, steps);
            self.s.classes.join(a, b, super::classes::Why::Computes);
            self.s.forms.built_by_computing.insert(n);
            self.s.forms.by_eta.extend(short.map(|it| [n, it]));
            self.s.forms.kept_back.insert(n);
            self.s.forms.kept_back.insert(n);
            self.s.forms.made_for.insert(made, both[1]);
            self.s.forms.opened.insert(n, form);
            self.s.forms.unsettled.remove(&n);
            self.s.forms.waits_on.insert(n, Vec::new());
            self.s.forms.went_on.insert(n);
            self.shares.met(share);
            Shape::Con(_) => all.find(|&it| graph.is_literal(it)),
            Shape::Con(c) => Some((m.con_ref(c).data, c)),
            Shape::Rec(_) => !graph.parts(n).is_empty() && graph.parts(n).iter().all(projection),
            Some(ty) => ty != Val::DEAD && cc.tc.check(cx, t, ty).is_ok(),
            true => Place::At(at.unwrap_or(Val::NONE)),
            v = m.open(v);
            v = match m.view(v) {
            View::App(on, _) | View::Proj(on, _) => m.open(on),
            View::Elim(_, on, ..) => break Some(m.force(on)),
            waited = Some(both);
            |n: &&Id| graph[**n].root != Root::Rigid || matches!(graph[**n].shape, Shape::Proj(_));
            || !(self.s.forms.kept_back.contains(&n) || self.shares.small && self.shares.ran_out)
            || it.normal == Some(n)
            || matches!(it.shape, Shape::Con(_) | Shape::Rec(_))
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if !done.contains_key(&key) {
            } else if !pass.shows.contains_key(&(it, class)) {
            } else {
            };
            };
            };
            };
            };
            };
            };
            };
        (!forms.went_on.contains(&n)).then_some(())?;
        (!in_sight).then_some(made)
        (!self.s.forms.unsettled.contains(&n)).then_some(())?;
        (!v.waits() || self.s.forms.forced.contains(&n)).then_some(())?;
        (any && has_parts || eliminates).then_some(())?;
        (any || !known || self.goes_on_by(n, pass).is_some()).then_some(())?;
        (any || !self.lacks_arguments(n)).then_some(())?;
        (forms.may_go_on).extend(graph.order[forms.listed..].iter().filter(may));
        (forms.may_go_on).retain(|n| !forms.went_on.contains(n));
        (last.iter().rev().zip(0..).all(bound)).then_some(())?;
        (self.computes_itself(n) && !self.s.graph.too_long.contains(&n)).then_some(())?;
        (self.s.forms.unasked.get(n.ix()) < Some(&UNASKED)).then_some(())?;
        (t != self.s.graph[n].term && !self.s.forms.tried.contains(&t)).then_some(())?;
        (t != self.s.graph[n].term && !self.s.forms.tried.contains(&t)).then_some(())?;
        (waited.is_some() || !often).then_some(())?;
        (whole || v.waits()).then_some(())?;
        *self.s.forms.opened.get(&n)?
        // (a long form can wait for the means that come later, if there are such)
        // (the look is no part of the share)
        // (what has been broken off is not begun again on as little)
        // Of the forms of one term that wait for one thing, the first that shows it is enough, and what was made for it goes on by its forms.
        [&self.goal.sides[..], all].concat()
        all.resize(before.max(all.len()), 0);
        all.resize(self.s.graph.len(), all[n.ix()] + unasked);
        body.is_some_and(|it| m.terms.lams(it).0 as usize > args.len())
        by
        done
        done[&(n, true)]
        for &[a, b] in &forms.by_eta[from..] {
        for &n in all {
        for r in self.s.classes.built(subject).to_vec() {
        for round in 0..=rounds {
        for v in all {
        form
        form.filter(|&it| it != n)
        forms.listed = graph.order.len();
        frames.push(v);
        from < forms.by_eta.len()
        gained
        gained
        if !any && self.waits_on(n).is_some() {
        if !classes.filter(|&it| seen.insert(it)).any(clash) {
        if !it.may_compute
        if !it.whole && self.lacks_arguments(n) {
        if form.is_some()
        if form.is_some() || !(self.shares.small && self.shares.ran_out) {
        if gained && self.close() {
        if let known @ Some(_) = self.s.graph[n].normal {
        if let Shape::Rec(labels) = graph[n].shape {
        if let Some(&known) = pass.goes_on_by.get(&n) {
        if let Some(&known) = self.s.forms.opened.get(&n) {
        if let Some(both) = waited {
        if let Some(end) = opened.filter(|&it| !self.s.graph[it].may_compute) {
        if let Some(known) = self.s.forms.waits_on.get(&n) {
        if let Some(None) = done {
        if matches!(v.tag(), Tag::Lam | Tag::Rec) && !self.s.graph[n].whole {
        if s.laws.on || self.for_search || self.an_entry_waits() {
        if self.kept_back.remove(&n) {
        if self.s.forms.unsettled.contains(&n) {
        if self.s.forms.unsettled.contains(&n) {
        if self.s.graph.is_built(form) {
        if self.shares.left(share) == 0 {
        let (any, graph, forms) = (self.an_entry_waits(), &self.s.graph, &mut self.s.forms);
        let (any, it, forms) = (self.an_entry_waits(), &self.s.graph[n], &self.s.forms);
        let (binders, body) = terms.lams(graph[n].term);
        let (from, cx) = (self.tc.steps(), self.cx);
        let (front, last) = args.split_at(args.len().checked_sub(binders as usize)?);
        let (graph, mut all) = (&self.s.graph, self.s.classes.built(n).iter().copied());
        let (graph, new) = (&self.s.graph, self.s.graph.ids().skip(before));
        let (graph, terms) = (&self.s.graph, self.tc.m.terms);
        let (head, args) = m.terms.applied(self.s.graph[n].term);
        let (head, args) = terms.applied(body);
        let (most, mut on) = (Bound::OneForm.most(), Vec::new());
        let (mut todo, before) = (vec![((n, true), None)], done.len());
        let (s, before) = (&self.s, pass.shows.len());
        let (s, m) = (&self.s, &*self.tc.m);
        let (subject, mut gained) = (self.s.graph.parts(n)[0], false);
        let again = (self.in_vain.broken_off.get(&t)).is_none_or(|&at| steps > 2 * at);
        let all = &mut self.s.forms.unasked;
        let all = if any { &graph.order } else { &forms.may_go_on };
        let all = loop {
        let at = (!self.tc.m.infers(t)).then(|| self.ty(n));
        let at_once = on.iter().copied().find(|&it| self.put_for(it).is_some());
        let before = self.s.graph.len();
        let before = self.s.graph.len();
        let body = (m.terms.def(head)).and_then(|(d, _)| m.body_text(d, self.cx.held()));
        let bound = |(&it, x): (&Tm, u32)| terms.var(it) == Some(x);
        let by = at_once.or_else(|| on.into_iter().find_map(|it| self.goes_on_by(it, pass)));
        let clash = |class: Id| {
        let classes = s.classes.met.iter().map(|&it| s.classes.root(it));
        let constructor = |&n: &Id| match s.graph[n].shape {
        let depth = self.cx.depth;
        let done = again.then(|| crate::tc::within(self, |cc| cc.tc, steps, work));
        let done = done.flatten();
        let done = work(self);
        let eliminates = matches!(it.shape, Shape::App | Shape::Proj(_)) && it.root != Root::Rigid;
        let f = (self.tc.m).moved_by(f, [depth + binders, depth, depth], &|_, _| None)?;
        let f = self.tc.app(head, front);
        let few = self.shares.small || self.an_entry_waits();
        let form = self.has_the_form(n, head, true)?;
        let form = self.has_the_form(n, next, false);
        let form = self.has_the_form(n, v, false);
        let form = self.take(t, place, met);
        let forms = &mut self.s.forms;
        let from = self.tc.steps();
        let from = std::mem::replace(&mut forms.joined_by_eta, forms.by_eta.len());
        let graph = &self.s.graph;
        let has_parts = !self.s.graph.parts(n).is_empty();
        let head = self.evaluation(n, |cc| cc.tc.m.force(v))?;
        let head = self.head_form(n)?;
        let head = self.head_form(n)?;
        let in_sight = self.s.graph.has(t) && at.is_none();
        let in_sight = self.s.graph.has(t);
        let it = &self.s.graph[n];
        let known = forms.waits_on.contains_key(&n);
        let long = self.in_vain.unread.contains(&(v, whole));
        let looked = self.tc.steps() - from;
        let m = &mut *self.tc.m;
        let m = &mut *self.tc.m;
        let made = self.take(t, place, Met::Written);
        let made = self.written_anew(n, t, waited.is_none().into())?;
        let matches = |n: &Id| graph[*n].root == Root::Match && graph[*n].shape == Shape::App;
        let may =
        let may = match graph[n].shape {
        let met = if whole { Met::Normal } else { Met::Written };
        let most = if waits { SMALL } else { Bound::OneForm.most() };
        let mut followed = Vec::new();
        let mut gained = read.count() > 0;
        let mut pass = Pass::default();
        let mut seen = Set::default();
        let mut todo = vec![(n, false)];
        let mut v = m.force(v);
        let mut waited = None;
        let next = self.evaluation(n, |cc| {
        let often = self.s.forms.unasked.get(n.ix()) >= Some(&UNASKED);
        let on = self.waits_on(n).unwrap_or_default();
        let opened = self.s.forms.opened.get(&n).copied().flatten();
        let place = if self.s.graph[n].whole {
        let place = match self.s.graph[n].whole {
        let projection = |it: &Id| matches!(graph[*it].shape, Shape::Proj(_));
        let read = (!long).then(|| self.tc.normal_within(most, self.cx, (v, ty), whole));
        let read = all.iter().filter(|&&n| self.reads_the_field(n, true));
        let rounds = if few { IN_A_ROW } else { u32::MAX };
        let Shape::Proj(label) = self.s.graph[n].shape else {
        let small = self.shares.small.then_some(SMALL);
        let Some(steps) = small.or(self.shares.patience) else {
        let Some(t) = read.flatten() else {
        let t = self.put_in(n, &mut pass.put);
        let t = self.put_in(n, done);
        let t = self.s.graph[n].term;
        let ty = Some(self.ty(n)).filter(|&it| it != Val::DEAD);
        let ty = ty.unwrap_or(Val::NONE);
        let typed = self.on_share(Bound::KernelsLook, |cc| match at {
        let v = self.evaluation(n, |cc| {
        let v = self.val(n);
        let v = self.val(n);
        let v = self.val(n);
        let v = self.val(n);
        let waits = self.shares.small && !self.for_search;
        let whole = matches!(self.s.graph[n].shape, Shape::Whole | Shape::Cases(_));
        loop {
        loop {
        match (&done, small) {
        match graph[n].shape {
        pass.goes_on_by.insert(n, by);
        pass.shows[&(n, class)]
        self.came_of(n, before, 0);
        self.came_of(n, before, unasked);
        self.close()
        self.close()
        self.computes(n, form);
        self.computes_itself(n).then_some(())?;
        self.computes_itself(n).then_some(())?;
        self.has_the_form(n, head, false)
        self.opened
        self.s.forms.forced.insert(n);
        self.s.forms.long.extend(may.then_some(n));
        self.s.forms.tried.insert(t);
        self.s.forms.unsettled.contains(&n).then_some(())?;
        self.s.forms.unsettled.extend(new.filter(matches));
        self.s.forms.waits_on.insert(n, on.clone());
        self.s.forms.went_to.insert(n, made);
        self.s.graph[n].normal = Some(form);
        self.s.laws.on = true;
        self.settles(made);
        self.shares.gives(Bound::ConstructorsPutIn, looked);
        self.shares.took(share, self.tc.steps() - from);
        self.tc.called(v)?;
        self.tc.m.deeper();
        self.tc.spend((done.len() - before) as u64 / 2);
        self.tc.spend((pass.shows.len() - before) as u64 / 2);
        self.tc.spend(1 + all.len() as u64 / 8);
        self.val(n).waits().then_some(())?;
        self.went_on.contains(&n)
        self.written_anew(n, t, 1)
        Some(done)
        Some(form)
        Some(form)
        Some(head)
        Some(made)
        Some(on)
        Some(self.take(f, Place::At(Val::NONE), Met::Written))
        true
        typed.filter(|&it| it)?;
        v = match m.view(v) {
        while let Some((it, parts_done)) = todo.pop() {
        while let Some((key, parts_done)) = todo.pop() {
        while let Some(n) = self.s.forms.long.pop() {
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
        } else {
        });
        })?;
        })?;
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
    .map(|on| (frames.into_iter().rev()).fold(on, |on, frame| m.replay(frame, on)))
    /// A constructor's application gives way to a literal alone, on which an operation waits.
    /// A term with constructors put in may compute with no call to open.
    /// how far in the order of the terms each kind has come: openings, normal forms
    /// If two constructors of one type have been joined, the laws spare the normal forms. Whether the sides are joined.
    /// Its head form, with the calls in its parts folded.
    /// Joins a projection to the field of a record value that equals what is projected: the first that gives something new, or each.
    /// Joins the long forms to their short forms. Whether there were any.
    /// of a term whose head form is known, the terms for whose constructors it waits
    /// of a term, what was last made of it, or the field to which it was joined
    /// of each term, how many times on the way to it constructors were put in for which nothing waited
    /// Of the terms for which it waits, and for which these wait, the first for which something is put in.
    /// of what was made of them, that for which they waited: if it waits for this again, its forms go on
    /// One evaluation, which is broken off in the short try, or where patience has a bound. It must change nothing but values.
    /// One kind of computing, for each term that has not had it, parts first, until the sides are joined or the share is spent.
    /// Reads fields off record values, and then puts constructors into those of these terms that are stuck. Whether that gave something new.
    /// Runs `work` on this share, if some of it is left.
    /// Takes `t`, which is `n` with equals for parts, into sight if it is well typed.
    /// Takes `v`, to which the term computes, into sight as one with it. `whole`: in normal form.
    /// terms of which a λ or a record value was kept back, since they were only applied or projected
    /// the calls that have been opened, each with what it came to
    /// the calls whose head forms have been computed
    /// the classes of terms that have gone on, each with the class for which they waited
    /// The head form of its value.
    /// The next form of a call.
    /// The term with constructors put in, if it may compute so, is well typed and new.
    /// The term with constructors put in, whether it waits for them or not.
    /// The term with these in place of its parts; not of one that is applied or projected.
    /// The terms for whose constructors it waits first; none if its head form has not been computed.
    /// The terms from `before` on have come of `n`.
    /// The terms of a new instance get them too.
    /// the terms that have computed to a constructor's application, a literal or a record value
    /// the terms that have gone on with the constructor for which they waited
    /// The terms that may go on if constructors are put in, the goal's sides first. What does not compute may still show an instance.
    /// the terms that may yet do so, of the first so many in order
    /// the terms whose evaluation was broken off, each with the steps that it had
    /// the terms with constructors put in that have been looked at
    /// The three kinds of computing, in order, on what is left of their shares. Whether the sides are joined.
    /// the values that were not read, and whether in normal form
    /// those of them that were not computed yet, since that was broken off
    /// those that have come to stand whole since
    /// What is put in the place of a part: the first constructor's application, literal or record value of its class, unless it computes to one.
    /// what is written for a term, as a head or not
    /// What the call was opened to.
    /// Whether a part of the term is of this class.
    /// Whether it is a call that lacks arguments, by the text of its definition.
    /// Whether the term itself, and not only a part of it, may come to another.
    /// λs and record values that may be long forms, and the pairs of a long and a short form, with how many have been joined
    broken_off: Map<Tm, u64>,
    built_by_computing: Set<Id>,
    done: [usize; 2],
    due: Vec<Id>,
    fn came_of(&mut self, n: Id, before: usize, unasked: u8) {
    fn computes_in_order(&mut self) -> bool {
    fn computes_itself(&mut self, n: Id) -> bool {
    fn each_term(&mut self, kind: usize, share: Bound) -> bool {
    fn goes_on_by(&mut self, n: Id, pass: &mut Pass) -> Option<Id> {
    fn lacks_arguments(&mut self, n: Id) -> bool {
    fn may_go_on(&mut self) -> Vec<Id> {
    fn put_in(&mut self, n: Id, done: &mut Map<(Id, bool), Tm>) -> Tm {
    fn put_into(&mut self, n: Id, pass: &mut Pass) -> Option<Id> {
    fn settles(&mut self, n: Id) -> Option<Id> {
    fn short_form(&mut self, n: Id) -> Option<Id> {
    fn shows(&mut self, n: Id, class: Id, pass: &mut Pass) -> bool {
    fn two_constructors_clash(&mut self) -> bool {
    fn written_anew(&mut self, n: Id, t: Tm, unasked: u8) -> Option<Id> {
    forced: Set<Id>,
    goes_on_by: Map<Id, Option<Id>>,
    kept_back: Set<Id>,
    let (mut frames, mut v) = (Vec::new(), m.open(whole));
    listed: usize,
    long: Vec<Id>,
    loop {
    made_for: Map<Id, Id>,
    may_go_on: Vec<Id>,
    opened: Map<Id, Option<Id>>,
    pub by_eta: Vec<[Id; 2]>,
    pub fn at_its_head(&mut self, n: Id) -> Option<Id> {
    pub fn computes_all(&mut self) -> bool {
    pub fn evaluation<T>(&mut self, n: Id, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
    pub fn has_the_form(&mut self, n: Id, v: Val, whole: bool) -> Option<Id> {
    pub fn head_form(&mut self, n: Id) -> Option<Val> {
    pub fn is_opened(&self, n: Id) -> bool {
    pub fn joins_by_eta(&mut self) -> bool {
    pub fn normalizes(&mut self, n: Id) -> Option<Id> {
    pub fn notes_its_short_form(&mut self, n: Id) {
    pub fn on_share<T>(&mut self, share: Bound, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
    pub fn opened(&self, n: Id) -> Option<Id> {
    pub fn opens(&mut self, n: Id) -> Option<Id> {
    pub fn put_for(&self, n: Id) -> Option<Id> {
    pub fn put_into_any(&mut self, n: Id, done: &mut Map<(Id, bool), Tm>) -> Option<Id> {
    pub fn puts_in(&mut self, all: &[Id]) -> bool {
    pub fn reads_the_field(&mut self, n: Id, first: bool) -> bool {
    pub fn stands_whole(&mut self, n: Id) {
    pub fn waits_on(&mut self, n: Id) -> Option<Vec<Id>> {
    pub fn went_on(&self, n: Id) -> bool {
    pub joined_by_eta: usize,
    pub went_to: Map<Id, Id>,
    put: Map<(Id, bool), Tm>,
    served: Set<[Id; 2]>,
    shows: Map<(Id, Id), bool>,
    tried: Set<Tm>,
    unasked: Vec<u8>,
    unread: Set<(Val, bool)>,
    unsettled: Set<Id>,
    waits_on: Map<Id, Vec<Id>>,
    went_on: Set<Id>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Default)]
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The forms of a term: what it comes to as it computes, and its short form by η.
/// How far the openings of one term are followed before the next has its turn.
/// How many times in a row constructors are put in by the short try, and where each time may bring instances.
/// How many times in a row they are put in where nothing waits for them, since a term may equal a constructor over itself.
/// Of an eliminator at a call: what it comes to at the call's head form. The forms on the way there are the call's own.
/// What holds while constructors are put in once.
/// What took too long, which no try undoes.
const FOLLOWED: u32 = 64;
const IN_A_ROW: u32 = 3;
const UNASKED: u8 = 8;
fn past_a_match(m: &mut Machine, whole: Val) -> Option<Val> {
impl Cc<'_, '_, '_> {
impl Forms {
pub struct Forms {
pub struct InVain {
struct Pass {
use antt_values::{Binder, Machine, Map, Node, Set, Tag, Tm, Val, View};
use super::Cc;
use super::graph::{Id, Met, Place, Root, Shape};
use super::shares::{Bound, SMALL};
}
}
}
}
}
}
