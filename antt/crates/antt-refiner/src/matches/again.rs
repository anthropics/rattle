







































                            "the second reading of this recursive call gave another term",
                            [el.one_side(again, cx.depth(), &functions, false), body]
                            self.tree.at(e),
                        ));
                        ..
                        _ => [again, body],
                        return Err(Finding::internal(
                        return Ok(Compared::Held);
                        subject: Some(_),
                        Text::Body(Whose::Function(..)) => {
                        | Written::App(..)
                        | Written::End(_)
                        | Written::Global(..)
                        | Written::Numeral(_)
                        }
                    !call
                    (self.m.out().app(f, front), std::slice::from_ref(last))
                    (self.text_of(it).0, read.expect("the body has been read"))
                    ..goal
                    .map_err(Finding::from)?
                    .try_to_serve(cx, e, tm, (!checked).then_some(ty))
                    // (a call has the first reading's term, made among lets that this one may leave open)
                    [a, b].map(|t| el.later(cx, t)),
                    _ => self.m.cof_eq(Val::dim(y), to),
                    _ => Some(to),
                    el.check(cx, text, goal)
                    el.check_elim(cx, text, goal)
                    el.horizon(mark, ends)?;
                    Err(on) => on,
                    faces: 0,
                    Finding::internal(at, "the second reading of this clause gave another term")
                    Finding::internal(at, "this motive was elaborated to two different terms")
                    if settled || el.fills(first, again, &mut Set::default()) {
                    Late::Says(Rc::new(differs)),
                    let (tm, ty) = (tm.map_err(fault)?, ty.map_err(fault)?);
                    let [again, first] = both(el);
                    let [tm, ty] = [tm, ty].map(|t| self.carried_over(there, t, was));
                    let again = el.m.unaudited(|m| m.zonk(cx.k, again));
                    let body = el.m.zonk(cx.k, body);
                    let call = matches!(tree[t], Written::Call(_));
                    let fault = |what| Finding::internal(self.tree.at(e), what);
                    let functions = Vec::from_iter(el.functions_around(cx).iter().map(|it| it.1));
                    let read = self.matches.again.read_in[leaf as usize - 1].1;
                    let settled = el.is_settled(again, mark);
                    let ty = self.quote(was, ty);
                    let ty = self.quote(was, ty);
                    let what = "the second reading of this clause gave another term";
                    match whose {
                    None => self.named_alike(cx, was),
                    NotYetSupported::CallInATypeGivesTwoTerms { tactic }.at(self.tree.at(e))
                    Ok(_) => {
                    Ok(served) if self.is_written_so(served, tm) => return Ok(Out::term(served)),
                    Ok(Some((Out::term(tm), self.eval(cx, ty))))
                    Ok(Some((Out::term(tm), self.eval(cx, ty))))
                    return Err(Finding::internal(at, what));
                    return Err(no);
                    return Ok(Compared::Held);
                    return Ok(met);
                    return true;
                    self.tree[e],
                    Some((there, ..)) => self.bound_alike(there, cx, was),
                    tree[t],
                    Val::TOP => Val::cof_var(y),
                    View::Dim(l) => level(self, l).map(Val::dim),
                    want: false,
                    work.extend((call && state.choose.insert(t)).then_some(t));
                    Written::Con(_)
                    Written::Elim {
                    }
                    }
                    }
                    }
                "the second reading of this clause met text that the first did not",
                && !a.is_empty()
                && !self.sketch
                && a.iter().zip(b).all(|(&a, &b)| self.fills(a, b, seen))
                && branches(was).eq(branches(cx))
                && match there {
                && matches!(
                && self.copies(was, since).eq(self.copies(cx, since))
                && terms.alike_but_children(first, again)
                )
                );
                );
                );
                *arg = motive.tm;
                .again
                .again
                .all(|(&x, k)| self.m.terms.var(x) == Some(k))
                .became
                .entry((leaf, e))
                .extract_if(.., |_| taken.next() == Some(true)),
                .first
                .get(&(leaf, g))?
                .iter()
                .iter()
                .lifted
                .note(Text::Body(whose), (leaf, cx), at, body);
                .or_default()
                .push((cx, tm, ty));
                .rev()
                .rfind(|it| around.ends_with(&branches(it.0)))
                .tm;
                .zip(next..)
                _ => return false,
                _ => return false,
                _ => self.matches.clauses.carried.1 += 1,
                all.entry((here.leaf, e)).or_default().push((cx, closed));
                all.windows(2).any(|it| it[0].is_none() || it[0] != it[1])
                continue;
                continue;
                el.horizon(mark, Ends::ItsOwn)?;
                el.same(Site::new(cx, at, Late::Types), Some(ty), both, false, other)?;
                Err(no) if no.kind() == Kind::Internal || no.is_declined() || at_a_limit(&no) => {
                face = self.m.cof_and(face, atom);
                for ends in [Ends::ItsOwn, Ends::TheText] {
                if a == b {
                if let Compared::Differs(_) = met {
                Kept::Became(key) => _ = self.became.get_mut(&key).map(Vec::pop),
                Kept::Group(key) => _ = self.groups.get_mut(&key).map(Vec::pop),
                Kept::Lifted(key) => _ = self.lifted.get_mut(&key).map(Vec::pop),
                Kept::MadeOf(key) => _ = self.made_of.get_mut(&key).map(Vec::pop),
                let ((_, passed), g) = helpers.iter().find(|it| it.0.0 == head)?;
                let ([a, b], late) = (
                let (head, args) = spine(m.terms, t);
                let (Some(y), Some(to)) = (level(self, y), to) else {
                let [a, b] = both(el);
                let again = if matches!(whose, Text::Body(_)) {
                let all = Vec::from_iter(all.iter().map(|&it| self.by_names(it, shared, how)));
                let atom = match to {
                let both = [motive.val, el.eval(cx, *arg)];
                let both = |el: &mut Self| {
                let differs = move |_: &mut El, _| {
                let goal = Goal {
                let mark = el.mark();
                let met = el.compare(Site::new(cx, at, late), Some(goal.ty), a, b, false)?;
                let name = a_name(m, 1, g.ix() as u32);
                let name = a_name(self.m, 0, pat_var(x).0);
                let name = el.m.terms.binder(out.tm);
                let other = |_: &mut El, _| {
                let rest = args.get(passed.len()..)?.iter();
                let rest = Vec::from_iter(rest.map(|&a| named(m, a, helpers)));
                let tactic = Thing::Item(self.tree[call].tactic);
                let tm = self.m.shift(tm, cx.depth() - depth);
                let tm = self.m.zonk(cx.k, tm);
                let to = match self.m.view(to) {
                lets.push((self.bare_if_small(cx, tm), name));
                match self
                Node::App(f, [front @ .., last]) => {
                Node::Both(_, written) => break written,
                Node::ExtApp(f, dims) => (f, dims),
                Node::Lam(_, inner) | Node::ExtLam(inner) => (inner, short += 1).0,
                Node::The(_, inner) => inner,
                None => {
                Ok(Compared::Differs(_)) => {
                Ok(Compared::Held) if whole => {}
                Ok(Compared::Waits)
                plain
                plain &= matches!(
                return Err(
                return false;
                return Ok(out);
                return Ok(Out::term(el.m.out().let_in(name, ty, it.tm, body)));
                self.begin_second_reading(),
                self.matches.again.keeps(Kept::Group((here.leaf, e)));
                self.tree.at(e),
                self.with_ambient(cx, |it| it.second = true),
                Some((there, ..)) => {
                Some(m.out().app(name, &rest))
                state.note(Text::Form(e, ty), (leaf, cx), self.tree.at(e), tm);
                subject, motives, ..
                Text::Body(_) if self.matches.again.apart.contains(&leaf) => continue,
                Text::Body(it) => {
                Text::Form(e, _) if self.matches.again.met.contains(&(e, body)) => continue,
                Text::Form(e, ty) => (e, (cx, Goal::part(ty))),
                tree.walk(rest, |t| {
                while crate::unify::give_laws(el, mark, true)? {}
                {
                || !el.nothing_open() && el.sees_what_is_open(cx, goal)
                || el.find_text(e, form).is_some()
                || el.is_beside_a_form(cx)
                || in_a_body && el.group_holds(UNFOLD)
                }
                }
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
                };
                };
                };
                };
                };
                };
                };
                }?
            (_, Some(levels), Some(_)) => self.m.at_levels(again, levels) == first,
            (both, from) = ([tm.ok()?, ty.ok()?], self.stated_in(there));
            (k, x) = self.m.assume(k, dom);
            (Node::Type(_), ..) => matches!(self.m.node(again), Node::Type(_)),
            (whole.entry(e).or_default()).extend(all.iter().map(|it| (it.0, it.1)));
            (written, next) = (f, next + last.len() as u32);
            )),
            );
            *args.last_mut().expect("the subject") = it.tm;
            ..
            .became
            .filter(|_| !chosen.is_empty())
            .filter(|_| !self.sketch && !self.reads_blanks(cx))
            .first
            .helpers()
            .into_iter()
            .iter()
            .iter()
            .map(|it| (spine(terms, it.1.tm), it.1.decl));
            .map(|it| read(it).is_some_and(|cx| these(self, cx)));
            .map(|k| all[k])
            .read_here(cx, all.iter().map(|it| it.0))
            .sorted()
            .whose
            // (it has come to no eliminator, in text that goes into no term)
            [t, self.bare_if_small(cx, t)]
            _ => false,
            _ => Some(shared + vars + l.checked_sub(body)?),
            _ => {
            _ if l < shared => Some(l),
            all.retain(|it| self.under_like_faces(cx, it.1, &level));
            at,
            at,
            body,
            body,
            chooses && apart && el.ends_in_data(cx, goal)
            closed.extend(plain.then_some(((text, goal.ty), body)));
            count(now.clause) == count(first.clause) && self.m.subst(face, now.clause) == Val::TOP
            cx,
            cx,
            cx,
            cx,
            dom = self.m.pi_dom(goal);
            for &rest in state.rests.get(&e).into_iter().flatten() {
            for (arg, (motive, ty)) in args[first..].iter_mut().zip(all) {
            for (y, to) in self.m.entries(first.clause) {
            go,
            go,
            goal = self.m.former(goal);
            goal = self.m.pi_cod(goal, x);
            if !closed || all.contains_key(&(here.leaf, e)) {
            if !in_a_body
            if !last
            if closed.get(&(text, goal.ty)) == Some(&body) {
            if let (Node::Let(ty, _, body), true) = (el.m.node(out.tm), motives.is_empty()) {
            if let (Some(x), Named::Term { tm, depth, .. }) = (x, named) {
            if let (Written::Call(call), true) = (self.tree[e], differ && self.calls_a_tactic(e)) {
            if motives.is_empty() || !matches!(el.m.node(out.tm), Node::App(..)) {
            leaf,
            leaf,
            let (all, _, at) = el.motives(cx, e, (it, of), Some(ty))?;
            let (dom, x);
            let (f, last) = match self.m.node(written) {
            let (head, mut args) = antt_values::data::spine(el.m.terms, out.tm);
            let (it, of) = el.out_of_its_subtypes(cx, e, subject)?;
            let (text, (cx, goal)) = match whose {
            let (trial, cx) = (
            let [tm, ty] = both.map(|t| self.carried_over(there, t, was));
            let all = &mut self.matches.again.groups;
            let count = |it| self.m.entries(it).count();
            let differ = (0..3).all(|how| {
            let first = el.m.params(of).len() + if all.len() == 1 { own } else { 0 };
            let in_a_body = leaf > 0 && state.read_in[leaf as usize - 1].1.is_some();
            let is = |it: &[Tm; 2]| it.iter().any(|&it| m.shift(it, under) == t);
            let is = |m: &mut Machine, it: &(Tm, Tm)| m.shift(it.0, under) == t;
            let k = entries.iter().position(is)?;
            let lists = all.iter().map(|it| it.0.k.env.list);
            let made = self.matches.again.made_of.get(&e).or(whole.get(&e));
            let met = self.unread(|el| {
            let mut face = Val::TOP;
            let mut plain = self.m.terms.loose(body) == 0 && !self.m.terms.hole(body);
            let out = Out::term(el.m.zonk(cx.k, out.tm));
            let own = el.m.part(of, 1).as_nat().expect("a sort") as usize;
            let shared = lists.reduce(|a, b| self.m.common(a, b));
            let shared = shared.map_or(0, |it| self.m.count(it));
            let Some(all) = made.filter(|it| it.len() > 1).cloned() else {
            let t = self.m.zonk(cx.k, t);
            let t = self.one_side(t, cx.depth(), &functions, false);
            let tree = self.tree;
            let whole = self.drop_trial(trial).is_nothing();
            let x = lets.iter().rev().find(|it| is(m, it))?.1;
            let x = self.m.out().var(cx.index(l));
            lets.push((self.bare_if_small(cx, x), x));
            m.meter.probe();
            m.rewrite(t, &mut |m, t, _| {
            Map::<_, Vec<_>>::default(),
            match it {
            match met {
            Node::Blank(id) if self.is_open(id) => On::Blank(id),
            None => Err(Finding::internal(
            None => Some(l),
            number,
            Ok(Out::term(el.m.out().app(head, &args)))
            plain(tm)[0],
            return closed;
            return first == again || terms.hole(again);
            return Ok(None);
            return Ok(None);
            return Ok(Out::term(tm));
            return Ok(Some((out, ty)));
            return self.fills(first, closed, seen);
            return self.m.moved_off(bare, cx.depth(), &put);
            self.bare_if_small(cx, tm)
            self.m.node(first),
            self.matches
            self.matches
            self.matches.again.choose.insert(e);
            self.tree.at(e),
            self.tree.at(e),
            served = match self.m.node(served) {
            Some(&(Some(x), _)) => Some(shared + pat_var(x).0),
            Some((_, _, [from, to])) if l >= from => Some(l - from + to),
            Some((out, ty)),
            Some((there, _, [_, to])) => el.image_of_a_variable(there, l).map(|i| to - 1 - i),
            Some((was, tm, ty)) => match there {
            Some(a_name(m, 2, k as u32))
            Some(m.shift(x, under))
            Speaks::AsThingsStand,
            Speaks::Never,
            state
            state
            state.keeps(Kept::Became((leaf, e)));
            std::mem::take(&mut state.choose),
            terms.levels_at(again),
            terms.levels_at(first),
            text,
            text: whose,
            Text::Body(_) => state.read_in[it.leaf as usize - 1].1.map(|it| it.0),
            Text::Form(..) => Some(it.cx),
            tm
            tree.walk(text, |t| {
            ty,
            ty,
            Until::Head(subject.1),
            Until::Solved(on),
            Vec::from_iter(entries.iter().map(|&t| plain(t))),
            was.depth() + to == cx.depth() + from
            Written::Elim {
            {
            {
            || a.len() == b.len()
            || matches!(self.m.node(again), Node::Blank(id) if self.role(id) == Role::Free)
            }
            }
            }
            }
            }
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
            });
            });
            },
            },
            };
            };
            };
            };
        !open.iter().any(waits) && self.still_waiting(since).is_empty()
        &mut self,
        (self.m.within(SMALL, |m| m.without_lets(cx.k, t))).unwrap_or(t)
        (self.matches.again.lifted.entry(key).or_default()).push((cx, it));
        (self.matches.again.read_in).push((around, None));
        (self.read_here(cx, all.iter().map(|it| it.0))).is_none_or(|k| all[k].1)
        )
        )
        ) = (self.as_first_read(cx, e)?, self.tree[e])
        ) {
        );
        );
        )?;
        // (a `where` function is one name, less what each copy passes to it)
        // (a signature stands also beside a body with holes)
        // (a text that names no variable, at a goal at which it has come to a closed term)
        all.into_iter().all(|(now, first)| {
        all.into_iter().any(|v| self.m.open_in(v) != Open::Nothing)
        all.last().map(|it| it.0)
        at_levels
        cx: Cx,
        else {
        fn named(m: &mut Machine, t: Tm, helpers: &[((Tm, Vec<Tm>), DeclId)]) -> Tm {
        for (&(_, e), all) in state
        for (x, named, _) in Vec::from_iter(self.names_of(cx)) {
        for e in chosen.sorted() {
        for First {
        for l in Vec::from_iter((shared..cx.depth()).filter(is_let)) {
        goal.as_universe().is_some() || crate::is_plainly_data(self.m, k, goal)
        if !here.second {
        if !self.ambient(cx).second {
        if all.len() > 1 {
        if first == again || !terms.hole(again) || !seen.insert((first, again)) {
        if how < 2 {
        if let (leaf, false) = (here.leaf, unchecked || here.second) {
        if let Node::Moved(closed, []) = self.m.node(again) {
        if let Some((_, true, _)) = self.statement_around(cx) {
        if let Some((there, ..)) = self.statement_around(cx).filter(|_| leaf == here.leaf) {
        if let Some(whose) = clause
        if self.is_in_a_type(cx) && !self.in_an_entry(cx) && held(self) {
        let (
        let (a, b) = (terms.children(first), terms.children(again));
        let (body, vars) = (read.map_or(0, |it| it.0.depth()), self.tree.vars() as u32);
        let (chosen, mut whole) = (
        let (entries, tm) = (
        let (here, state) = (self.ambient(cx), &mut self.matches.again);
        let (leaf, &(was, mut both)) = leaves.find_map(|leaf| Some((leaf, its(leaf)?)))?;
        let (leaf, at) = (self.ambient(cx).leaf, clause.at);
        let (mut k, mut goal) = (cx.k, self.m.former(goal));
        let (tm, terms) = (self.m.zonk(cx.k, tm), self.m.terms);
        let (tree, state) = (self.tree, &mut self.matches.again);
        let [from, to] = there.map_or([0; 2], |it| it.2);
        let [tm, ty] = both.map(|t| self.weaken(t, from, cx));
        let all = self.matches.again.became.get(&(self.ambient(cx).leaf, e));
        let all = self.matches.again.groups.get(&(here.leaf, e));
        let all = Vec::from_iter((0..cx.depth()).flat_map(entry).chain([goal]));
        let all = Vec::from_iter(all.into_iter().flatten().copied());
        let all = Vec::from_iter(all.into_iter().flatten().copied());
        let all = Vec::from_iter(self.assumed(cx).zip(self.assumed(was)));
        let apart = self.ambient(cx).split || recurs;
        let around = branches(cx);
        let around = self.ambient(cx).leaf;
        let at_levels = match (
        let bare = if how == 0 {
        let branches = |cx| self.assumed(cx).map(|it| it.branch);
        let branches = |cx| Vec::from_iter(self.assumed(cx).map(|it| it.branch));
        let entry = |l| [self.m.type_at(cx.k, l), self.m.value_at(cx.k, l)];
        let form = |t| matches!(tree[t], Written::Sibling(_) | Written::Elim { .. });
        let functions = Vec::from_iter(self.functions_around(cx).iter().map(|it| it.1));
        let functions = Vec::from_iter(self.functions_around(cx).iter().map(|it| it.1));
        let go = move |el: &mut El, _| el.serve_again(cx, e, tm, ty, checked);
        let go = move |el: &mut El, _| {
        let held = |el: &mut Self| {
        let helpers = self
        let helpers = Vec::from_iter(helpers.filter(|it| terms.def(it.0.0).is_some()));
        let here = self.ambient(cx);
        let here = Some(self.ambient(cx)).filter(|it| it.second)?;
        let here = |&(_, was): &(usize, Cx)| {
        let in_a_body = !self.ambient(cx).declared_type || self.ambient(cx).in_where;
        let is_let = |&l: &u32| self.m.entry_at(cx.k, l) == Entry::Let;
        let its = |leaf| {
        let key = (self.ambient(cx).leaf, g);
        let kind = self.tree[self.ambient(cx).decl].kind;
        let leaf = self.ambient(cx).leaf;
        let leaf = self.matches.again.read_in.len() as u32;
        let level = |el: &mut Self, l: u32| match there {
        let live = |&l: &u32| self.m.entry_at(cx.k, l) != Entry::Dead;
        let mut all = Vec::from_iter(all.enumerate().filter(here));
        let mut closed = Map::default();
        let mut from = was;
        let mut leaves = std::iter::successors(Some(here.leaf), out);
        let mut lets = Vec::new();
        let mut next = 0;
        let mut open = Vec::new();
        let mut plain = |t| {
        let mut short = 0;
        let mut taken = taken.into_iter();
        let mut work = state.choose.sorted();
        let mut written = loop {
        let name = |l| match names.iter().find(|it| it.1 == Some(l)) {
        let named = self.m.rewrite(bare, &mut |m, t, under| {
        let names = Vec::from_iter(self.names_of(cx).map(|it| (it.0, it.1.entry(self.m.terms))));
        let number = self.made;
        let on = match self.m.node(self.spine(tm).0) {
        let out = Out::term(self.m.zonk(cx.k, out.tm));
        let out = self.wait(
        let out = |&leaf: &u32| Some(state.read_in[leaf.checked_sub(1)? as usize].0);
        let put = |m: &mut Machine, l| Some(m.out().var(name(l)?));
        let read = (self.ambient(cx).leaf as usize).checked_sub(1);
        let read = read.and_then(|k| self.matches.again.read_in[k].1);
        let read = |it: &First| match it.text {
        let recurs = self.has_calls(cx) && self.recursion_around(cx).iter().all(live);
        let since = there.map_or(0, |it| self.ambient(self.stated_in(it.0)).again);
        let Some(subject) = subject.map(|t| self.synth(cx, t, true)).transpose()? else {
        let state = &mut self.matches.again;
        let state = &self.matches.again;
        let state = &self.matches.again;
        let taken = state
        let taken = Vec::from_iter(taken);
        let terms = self.m.terms;
        let there = self.statement_around(cx);
        let there = self.statement_around(cx);
        let tm = self.m.rewrite(tm, &mut |m, t, under| {
        let tm = self.one_side(tm, cx.depth(), &functions, true);
        let tm = self.with_names_of(tm, &helpers);
        let tree = self.tree;
        let unchecked = self.sketch && !here.declared_type;
        let val = self.later(cx, tm);
        let waits = |on: &On| matches!(*on, On::Blank(b) if self.role(b) != Role::Free);
        level: &dyn Fn(&mut Self, u32) -> Option<u32>,
        match self
        named(self.m, t, helpers)
        Ok(())
        Ok(())
        Ok(Some((out, ty)))
        self.all_open(zonked, &mut open);
        self.first.is_empty()
        self.first.push(First {
        self.kept.push((self.made, it));
        self.m.deeper();
        self.m.meter.probe();
        self.m.moved_off(named, cx.depth(), &put)
        self.made
        self.made += 1;
        self.made += 1;
        self.matches.again.keeps(Kept::Lifted(key));
        self.matches.again.met.insert((e, out.tm));
        self.matches.again.read_in[leaf as usize - 1].1 = Some((cx, goal));
        self.matches.again.read_in[self.ambient(leaf).leaf as usize - 1].1
        self.now.in_a_type || matches!(kind, DeclKind::Data { .. })
        self.wait(
        self.with_ambient(cx, |it| it.leaf = leaf)
        Some((Out { tm, val }, self.eval(cx, ty)))
        state.keeps(Kept::MadeOf(e));
        state.made_of.entry(e).or_default().push((cx, tm));
        state.rests.insert(e, rests);
        Vec::from_iter(
        was: Cx,
        while goal.tag() == Tag::Pi {
        while let Some((_, it)) = self.kept.pop_if(|it| it.0 >= mark) {
        while let Some(e) = work.pop() {
        while next < short {
        while self.first.pop_if(|it| it.number >= mark).is_some() {}
        written == self.m.shift(call, short)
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
        } else {
        } in all.into_iter().rev()
        })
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
    ) -> bool {
    /// (1), or with names for such values (2).
    /// `body`: as it goes into the term.
    /// `entries`: the terms of its lists that hold no call, each of which counts as a name.
    /// `level`: where a dimension of `was` is in `cx`.
    /// `where` functions as their clauses were checked: context, term, type
    /// A call in a type gives one term, by the names of the text, each time it is read, unless each reading went by a
    /// A difference is a fault. A text that cannot be read by itself is passed over, and counted.
    /// a form outside all clauses, at its goal: its subject and motives are read again
    /// All of a constructor's signature counts.
    /// by leaf: the leaf around it; where the body was read, and against what
    /// closed goal alone (s4 §4.13).
    /// In a second reading: what the text became in the first, the last time it was read here.
    /// It ends in a universe or in plain data.
    /// Nothing waits: what a comparison has said of the term holds whatever fills the blanks that are left.
    /// Of the contexts in which a text was first read, the last that stands where `cx` does.
    /// Takes out the first readings that were made in these contexts, but for those whose body still waits.
    /// the calls in types that were made beside what may differ
    /// The form as it was compiled, at its subject and motives as they are read now.
    /// the forms whose subjects and motives have been read again, with their first terms
    /// the leaves whose bodies have been read in their statements' contexts
    /// The term with a number for each variable that all readings give it: as it stands (0), with the values of `let`s for their names
    /// those texts
    /// what `became`, `made_of`, `groups` and `lifted` have been given, in order
    /// what a call, a form or a constant became at a leaf
    /// what a tactic has made of such a call, without the texts that are checked in place
    /// Whether `first` is `again` but at the open levels of `again` and at its blanks that stand for no check.
    /// Whether `served` carries the call as it is written, applied to the variables of the λs for the arguments that it leaves out.
    /// whether the type of a group served its later names, if it did not at first
    /// Whether the type of a group's first names serves the later ones: in a second reading as in the first.
    at: Place,
    Became((u32, TmId)),
    became: Map<(u32, TmId), Vec<(Cx, Tm, Val)>>,
    Body(Whose),
    body: Tm,
    choose: Set<TmId>,
    cx: Cx,
    first: Vec<First>,
    fn bare_if_small(&mut self, cx: Cx, t: Tm) -> Tm {
    fn by_names(&mut self, (cx, tm): (Cx, Tm), shared: u32, how: u8) -> Option<Tm> {
    fn ends_in_data(&mut self, cx: Cx, goal: Val) -> bool {
    fn fills(&mut self, first: Tm, again: Tm, seen: &mut Set<(Tm, Tm)>) -> bool {
    fn is_written_so(&mut self, mut served: Tm, call: Tm) -> bool {
    fn keeps(&mut self, it: Kept) {
    fn note(&mut self, text: Text, (leaf, cx): (u32, Cx), at: Place, body: Tm) {
    fn read_here(&mut self, cx: Cx, all: impl Iterator<Item = Cx>) -> Option<usize> {
    fn sees_what_is_open(&mut self, cx: Cx, goal: Val) -> bool {
    fn with_names_of(&mut self, t: Tm, helpers: &[((Tm, Vec<Tm>), DeclId)]) -> Tm {
    Form(TmId, Val),
    Group((u32, TmId)),
    groups: Map<(u32, TmId), Vec<(Cx, bool)>>,
    kept: Vec<(usize, Kept)>,
    leaf: u32,
    Lifted((u32, DeclId)),
    lifted: Map<(u32, DeclId), Vec<(Cx, [Tm; 2])>>,
    m.out().mk(Node::Big(&[number, kind, u32::MAX, 0]))
    made: usize,
    made_of: Map<TmId, Vec<(Cx, Tm)>>,
    MadeOf(TmId),
    met: Set<(TmId, Tm)>,
    number: usize,
    pub apart: Set<u32>,
    pub fn a_new_leaf(&mut self, cx: Cx) -> Cx {
    pub fn a_tactic_has_made(&mut self, cx: Cx, e: TmId, tm: Tm, entries: &[Tm], rests: Vec<TmId>) {
    pub fn as_first_read(&mut self, cx: Cx, e: TmId) -> Res<Option<(Out, Val)>> {
    pub fn back_to(&mut self, mark: usize) {
    pub fn became_at_a_leaf(&mut self, cx: Cx, e: TmId, tm: Tm, ty: Val) {
    pub fn calls_in_types_agree(&mut self) -> Res {
    pub fn first_readings(&mut self, these: &dyn Fn(&Self, Cx) -> bool) -> Vec<First> {
    pub fn form_again(&mut self, cx: Cx, e: TmId) -> Res<Option<(Out, Val)>> {
    pub fn is_empty(&self) -> bool {
    pub fn is_in_a_type(&self, cx: Cx) -> bool {
    pub fn is_settled(&mut self, zonked: Tm, since: Mark) -> bool {
    pub fn mark(&self) -> usize {
    pub fn note_a_choice(&mut self, cx: Cx, e: TmId, goal: Val, chooses: bool) {
    pub fn note_the_lift(&mut self, cx: Cx, g: DeclId, it: [Tm; 2]) {
    pub fn note_the_reading(&mut self, cx: Cx, clause: Clause, body: Tm) {
    pub fn read_again(&mut self, all: Vec<First>) -> Res {
    pub fn reads_the_body(&mut self, cx: Cx, goal: Goal) {
    pub fn serve_again(&mut self, cx: Cx, e: TmId, tm: Tm, ty: Val, checked: bool) -> Res<Out> {
    pub fn serves_the_group(&mut self, cx: Cx, e: TmId, closed: bool) -> bool {
    pub fn under_like_faces(
    pub fn where_again(&mut self, cx: Cx, g: DeclId) -> Option<(Out, Val)> {
    pub fn where_it_was_read(&self, leaf: Cx) -> Option<(Cx, Goal)> {
    read_in: Vec<(u32, Option<(Cx, Goal)>)>,
    rests: Map<TmId, Vec<TmId>>,
    text: Text,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! first's.
//! The second reading of a body (s6 §6.8): in the context of the clause's statement (clauses.rs), or else where its leaf read it, and
//! then it must meet the first. Calls, `where` functions and subjects are read here; tactics' terms, inner forms and constants are the
/// A numeral that no text writes, since its last digit is zero.
/// The work for which the values of `let`s are written out to be compared.
const SMALL: u64 = 1 << 14;
enum Kept {
enum Text {
fn a_name(m: &mut Machine, kind: u32, number: u32) -> Tm {
impl El<'_, '_> {
impl State {
pub struct First {
pub struct State {
use antt_tree::finding::{Kind, NotYetSupported, Thing};
use antt_tree::syntax::{DeclId, DeclKind, Tm as Written, TmId};
use antt_tree::{Finding, Place};
use antt_values::data::spine;
use antt_values::hash::{Map, Set};
use antt_values::{Entry, Machine, Node, Open, Tag, Tm, Val, View};
use crate::drive::at_a_limit;
use crate::text::UNFOLD;
use crate::unify::Compared;
use crate::wait::{Ends, Late, Mark, On, Role, Site, Speaks, Until};
use crate::{Cx, El, Goal, Named, Out, Res};
use std::rc::Rc;
use super::clauses::Whose;
use super::drive::Written as Clause;
use super::pats::pat_var;
}
}
}
}
}
}
}
