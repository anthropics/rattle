






















































































                            false => self.enter(cases, args, kont),
                            lv: scope.lv,
                            made: came @ 1.., ..
                            Node::Data(..) | Node::Elim(..) | Node::Record(..) | Node::PathCon(..)
                            terms.node(f),
                            top: self.m.sp,
                            true => self.ret(cases, kont),
                        && !matches!(
                        (Kont::Case(..), 0) => self.alone(Todo::Order(d), next),
                        (QUOTIENT, Is::Quotient)
                        ) =>
                        _ => self.later(Todo::Order(d), next),
                        Bind::At(.., came)
                        Bind::At(x, is, _),
                        Env {
                        let b = self.fresh(Bind::Term(t, scope));
                        let cases = self.fresh(Bind::Term(t, scope));
                        return match args.is_empty() {
                        return self.jump(Todo::Bind(b, NO), kont);
                        self.set(b, Bind::At(x, Is::Literal, came));
                        t,
                        | Bind::Hyp {
                        || self.m.fits(Tm(aux), &mut { crate::shape::SMALL })) =>
                        },
                        },
                        };
                    && !v.neutral()
                    && (kind == Kind::Cases
                    && (row.small() || self.m.lowered.strict.get(key) != 0)
                    && let Some((c, fields)) = self.m.as_con(v) =>
                    && let Some(answer) = self.m.answer_at_sight(op, d, both)
                    (
                    (kont, t) = (self.then(Kont::Proj(label), kont), x);
                    (scope, t) = (self.bind(scope, args.remove(0)), body);
                    (scope, t) = (self.bind(scope, x), body);
                    ) => Bind::At(x, is, came),
                    );
                    _ => (0, Is::Literal),
                    _ => known,
                    args.splice(0..0, self.of_terms(xs, scope));
                    cases: Cases(cases, t, scope.lv),
                    con: c,
                    cons * usize::from(is_small(data)),
                    d.0.into(),
                    false => 0,
                    false => kont,
                    false => self.later(Todo::Enter(f, all), kont),
                    far
                    field,
                    if !self.sure && terms.flags(t) & DIM != 0 {
                    if args.len() <= indices {
                    if args.len() <= MOST
                    if let Bind::At(x, Is::Head, came) = self.get(b) {
                    if self.at.fuel > PLAIN || self.m.terms.lams(t).0 == 0 && self.may_recur(t) =>
                    k,
                    kont = self.then_apply(std::mem::take(&mut args), kont);
                    Kont::First(d, ..) if op == DIV_ && self.m.def_row(d).op == MOD_ => {
                    left = left.and_then(|n| n.checked_sub(1 + u32::from(rec.is_some())));
                    let (_, indices, _) = terms.cases(t).expect("cases");
                    let answer = self.fresh(Bind::Const(answer));
                    let args = [self.listed(indices), vec![on], self.listed(more)].concat();
                    let b = self.fresh(at(v, Is::Lazy));
                    let b = self.fresh(Bind::Con(c, fields));
                    let b = self.fresh(Bind::Const(v));
                    let b = self.fresh(Bind::Rec(labels, fields));
                    let b = self.fresh(Bind::Term(t, scope));
                    let b = self.var(scope, x);
                    let both = self.list([b, second]);
                    let call = self.fold(d, lv, vec![a, b]);
                    let call = self.fold(d, lv, vec![b, second]);
                    let cases = self.fresh(Bind::Term(t, scope));
                    let fields = self.list(fields);
                    let fields = self.list(fields);
                    let fields = self.of_terms(xs, scope);
                    let fields = self.of_terms(xs, scope);
                    let indices = self.list(args);
                    let kont = self.then(Kont::Before(call, k), kont);
                    let kont = self.then(Kont::Case(t, scope, indices, more), kont);
                    let lv = self.m.lenv_of(scope.lv, t, ls);
                    let more = self.list(args.drain(indices + 1..));
                    let on = args.pop().expect("a scrutinee");
                    let stuck = self.later(Todo::Fold(d, lv, both), next);
                    let target = match user {
                    let v = self.m.later(
                    let v = self.tree(t, scope, EVAL);
                    let x = self.make(PROJ, x, &[label.0.into(), 0], &[]);
                    let x = self.of_term(x, scope);
                    let x = self.value(b);
                    links[at[1] as usize]
                    lv.word().0,
                    made: 0,
                    rec.is_some() && left.is_none_or(|n| mask >> n.min(63) & 1 == 1)
                    return self.enter(b, args, kont);
                    return self.enter(cases, args, kont);
                    return self.enter(f, self.listed(all), kont);
                    return self.go_bind(b, args, kont);
                    return self.go_bind(b, args, kont);
                    return self.go_bind(on, vec![], kont);
                    return self.go_def(d, lv, args, kont);
                    return self.out.extend([target; 3]);
                    return self.ret(answer, next);
                    return self.ret(b, kont);
                    return self.ret(b, kont);
                    return self.ret(b, kont);
                    return self.run(FORCE, call, &[], &[], next);
                    return self.run(FORCE, call, &[], &[], next);
                    row.takes as usize > fields.len() || !whole || self.m.applies(method);
                    self.at.fuel = self.at.fuel.saturating_sub(1);
                    self.emit(NUMERAL, self.at.depth.into(), x, &[stuck], &[]);
                    self.emit(ORDER, self.at.depth.into(), x, &words, &[]);
                    self.fresh(at(x, Is::Lazy))
                    self.go(t, scope, args, kont)
                    self.go_bind(self.listed(args)[k as usize], vec![], kont)
                    self.later(Todo::Fold(d, lv, both), next),
                    self.set(b, Bind::At(x, Is::Literal, came));
                    self.stand();
                    self.sure = false;
                    t = f;
                    true => self.forced_by_body(inner, lv.held()),
                    true => self.then(Kont::Set(b), kont),
                    true => u64::MAX,
                    u64::from(data.first_con.0) | (cons as u64) << 32,
                    u64::from(first * u32::from(forced != 0)),
                    u64::from(y),
                    unreachable!()
                    unreachable!()
                    user = self.m.lowered.konts[after as usize];
                    usize::from(n >= lams as usize),
                    whole,
                    || args[methods..].iter().all(|&a| self.fits(a, room))
                    || self.may_recur(t)
                    }
                    }
                    }
                    }
                    };
                (
                (
                (self.listed(args).into_iter()).for_each(|arg| self.unroll(arg, on));
                )
                )
                *args = self.list(all);
                .filter(|_| found == 0)
                .filter(|_| strict != 0)
                .map_or(0, |d| d.0 + 1);
                .shapes
                .unread
                0
                0,
                ];
                _ => self.call(call, kont),
                _ => {
                _ if terms.closed(t) && args.is_empty() => {
                a = x.3;
                again.push((y.0, y.1));
                all[k as usize] = self.operand(x, Is::Head);
                args.len() < n as usize
                assert!(entry != 0);
                at = if far[3] >= depth {
                b = y.3;
                Bind::At(_, Is::Lazy | Is::Quotient, _) | Bind::Hyp { .. }
                Call::Cases(_, _, args, _) if k < args.1.min(8) => {
                con.recs.iter().any(|rec| {
                false
                false => self.enter(b, args, kont),
                for b in [a, b] {
                head
                if !literal && !matches!(known, Bind::At(..)) || !self.branches(next) {
                if !recurs
                if !self.branches(next) || op == COMPARE && next != 0 && self.plain != 0 {
                if entry == 0 || !whole && !self.branches(kont) {
                if k as usize == data.cons.len() {
                if let (Bind::At(x, Is::Head, came), true) = (known, self.waits(second)) {
                if let Some(both) = self.all_constant(&[x, y])
                if op == COMPARE {
                if self.at.fuel > PLAIN
                it.binds[x.0 as usize] = x.2;
                known,
                let (c, key) = (ConId(self.m.data_of(t).first_con.0 + k), self.listed(key));
                let (Call::Def(.., args) | Call::Cases(_, _, args, _)) = &mut call;
                let (fields, row) = (self.fields(c), self.m.con_row(c));
                let (found, _) = self.m.strict_in_cases(cases.1, cases.2, args.1 as usize);
                let (how, is) = match user.0 {
                let (lams, inner) = self.terms.lams(method);
                let (lams, inner) = self.terms.lams(t);
                let (mut all, x) = (self.listed(*args), self.value(b));
                let (mut left, mask) = (Some(lams), self.terms.mask(inner));
                let (op, x, y) = (self.m.def_row(d).op, self.value(a), self.value(b));
                let all = [self.constants(parts.from(1)), args].concat();
                let all = self.list([self.listed(indices), vec![b], self.listed(more)].concat());
                let all = self.list(args);
                let answer = self.fresh(at(answer, is));
                let answer = self.fresh(Bind::Const(answer));
                let answer = self.m.def_row(d).answer(k.cmp(&1));
                let answer = self.make(NATIVE + u64::from(op), x, &words, &[]);
                let args = self.list(args);
                let at = self.constant(lv.word());
                let at = self.m.terms.labels(labels).iter().position(|&l| l == label);
                let Bind::Hyp { cases, .. } = self.get(hyp) else {
                let both = self.list([a, b]);
                let c = ConId(data.first_con.0 + k);
                let call = self.fold(d, lv, self.listed(args));
                let Call::Cases(cases, on, args, stuck) = call else {
                let cases = self.fresh(Bind::Term(t, scope));
                let cons = data.cons.len();
                let data = self.data_decl(self.owner(t));
                let data = self.m.data_of(t);
                let entry = self.m.entry(Entry::Body, d.0, lv, 0);
                let entry = self.m.entry(Entry::Cases, t.0, lv, args.1 as usize);
                let far = links[at[2] as usize];
                let field = self.field(b, label).unwrap_or_else(|| {
                let field = self.m.proj(r, label);
                let fields = self.constants(fields);
                let fields = self.fields(c);
                let first = lams.saturating_sub(forced.trailing_zeros());
                let first = u64::from(self.m.data_of(t).first_con.0) | (cons as u64) << 32;
                let forced = match lams as usize == n {
                let front = vec![self.value(cases), self.value(on)];
                let head = self.m.force(v);
                let known = match (known, self.get(var)) {
                let kont = match args.is_empty() {
                let kont = self.then(Kont::Before(call, strict.trailing_zeros()), kont);
                let kont = self.then(Kont::Recur(b, all), kont);
                let kont = self.then(Kont::Second(d, lv, b), next);
                let kont = self.then(Kont::Set(b), kont);
                let kont = self.then_apply(args, kont);
                let lv = Lenv::of(parts.get(0));
                let lv = Machine::trim(scope.lv, self.m.terms.flags(t));
                let method = self.m.terms.app(t).expect("cases").1[row.method as usize];
                let methods = args.len().saturating_sub(self.g.data(d).cons.len());
                let more = self.list(key[2..].iter().copied());
                let mut user = self.m.lowered.konts[next as usize];
                let mut words = [
                let r = self.m.at_hand(v).filter(|r| r.tag() == Tag::Rec)?;
                let scope = self.captured(Tm(aux), lv, |k| Bind::Const(parts.get(1 + k as usize)));
                let second = self.listed(args)[1];
                let sorts = &self.m.data_of(t).sorts;
                let stuck = match whole {
                let target = self.later(Todo::Branch(b, t, scope, indices, more), kont);
                let thunk = self.close(Kind::Thunk, t, scope);
                let thunk = self.fresh(at(thunk, Is::Lazy));
                let whole = matches!(&sorts[..], [sort] if sort.indices.is_empty());
                let whole = self.m.terms.lams(method).0 as usize >= fields.len() + key.len() - 2;
                let word = entry as u64 * (1 << 32 | 1);
                let word = entry as u64 | (entry as u64 - 2 * u64::from(f == cases)) << 32;
                let x = self.value(b);
                let x = self.value(b);
                let xs = [front, self.values(self.listed(args))].concat();
                let xs = [vec![at], self.values(self.listed(args))].concat();
                Node::App(..) if is_closure(terms, t) => {
                Node::App(f, xs)
                Node::Con(c, xs) if xs.len() <= MOST => {
                Node::Def(d, ls) => {
                Node::Lam(..) => {
                Node::Lam(_, body) if !args.is_empty() => {
                Node::Let(_, x, body) => {
                Node::Proj(x, label) => {
                Node::Rec(labels, xs) if xs.len() <= MOST => {
                Node::The(_, x) => t = x,
                Node::Var(x) => {
                None => 0,
                return self.enter(thunk, args, kont);
                return self.jump(Todo::Bind(b, args), kont);
                self.at.fuel -= parts.len() as u32;
                self.at.kont = self.then_apply(key.split_off(takes), 0);
                self.call(call, next)
                self.chosen(t, scope, c, fields, None, more, kont)
                self.chosen(t, scope, c, fields, None, more, kont);
                self.chosen(t, scope, c, fields, Some((key[0], key[1])), more, kont)
                self.chosen(t, scope, c, self.listed(fields), None, more, kont)
                self.emit(CASE, self.at.depth.into(), x, &[first], &[]);
                self.emit(GIVE, 0, x, &[], &[])
                self.go(t, scope, vec![], kont)
                self.go(Tm(aux), scope, args, kont)
                self.go_bind(arg, vec![], kont)
                self.go_bind(b, args, kont)
                self.go_bind(field, vec![], kont)
                self.go_bind(field, vec![], next)
                self.go_bind(second, vec![], kont)
                self.go_def(DefId(aux), Lenv::of(parts.get(0)), all, kont)
                self.lowered.entries.put(key, asked + 1);
                self.m.reads.has(Read::Body, d.0)
                self.out.extend(vec![target; cons + 1]);
                self.recur(Cases(cases, t, lv), b, more, ((cases, all), None), kont)
                self.recur(cases, b, args, ((hyp, args), None), next)
                self.recur(cases, on, args, (stuck, Some(found.into())), kont)
                self.remembered =
                self.ret(answer, kont)
                self.ret(answer, next)
                self.ret(var, next)
                self.run(CALL, xs.len() as u32, &[word], &xs, kont)
                self.run(FORCE, call, &[], &[], kont)
                self.run(RECUR, xs.len() as u32, &[word, stuck], &xs, kont)
                self.set(var, known);
                self.stand();
                self.sure = false;
                self.value(b);
                Some((cases, whole)) => self.fresh(Bind::Hyp {
                Some(self.fresh(Bind::Const(field)))
                Some(self.listed(fields)[at.expect("a field")])
                Todo::Enter(key[0], self.list(key[1..].iter().copied()))
                true => self.ret(b, kont),
                usize::from(!self.terms.closed(t) && runs(self.terms.node(t))),
                while let (Kont::Set(_), after) = user {
                words[0] |= (how | 5 << 8) << 32;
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
                } else {
                })
                }),
                });
                };
                };
                };
                };
                };
                };
                };
                };
            && let (Kont::Apply(more), next) = self.m.lowered.konts[kont as usize]
            (Kont::Apply(args), _) => self.go_bind(b, self.listed(args), next),
            (Kont::Before(mut call, k), _) => {
            (Kont::Case(t, scope, indices, more), _) => self.case(b, t, scope, indices, more, next),
            (Kont::Done, _) => {
            (Kont::First(d, lv, args), _) => {
            (Kont::Proj(label), _) => {
            (Kont::Recur(hyp, args), _) => {
            (Kont::Second(d, lv, a), _) => {
            (Kont::Set(var), _) => {
            (v, links) = (self.cell(v), links + 1);
            ),
            ),
            *self = Lowered::new();
            ..=MANY => self.entry(what, id, lv, n),
            ..scope
            ..self.at
            .collect()
            .collect()
            .map(|k| self.fresh(part(k)))
            .map(|s| self.fresh(at(slot(s), Is::Lazy)))
            .push((b, bind, old, before, it.sets[before as usize].4 + 1));
            .push(i | to >> 23 << 8 | (to % LAST) << 16 | u64::from(a) << 32);
            // what the closure makes of the arguments that it binds is shared
            0 => Bind::Const(self.named(x)),
            0 => {
            _ => at(x, is),
            _ => Kind::Memo as u64,
            _ => matches!(known, Bind::At(_, Is::Literal | Is::Quotient, _)),
            _ => None,
            _ => self.call(call, kont),
            _ => self.enter(b, args, kont),
            _ => self.enter(known, args, kont),
            _ => self.m.reads.has(Read::Native, d.0),
            _ => Todo::Go(t, scope, self.list(key[1..].iter().copied())),
            _ => true,
            _ => {
            _ if args.is_empty() => self.ret(b, kont),
            _ if parts.len() as u32 > self.at.fuel => self.enter(known, args, kont),
            _ if read && self.m.parts(v).len() <= self.m.def_row(DefId(self.m.aux(v))).needs() => v,
            _ if recurs || !self.branches(kont) || kont != 0 && self.plain != 0 => {
            _ if self.terms.closed(t) && !is_closure(self.terms, t) => true,
            all
            all.get(strict.trailing_zeros() as usize)
            args.extend(rec.as_ref().map(|_| match own {
            args.extend(self.listed(more));
            args.push(field);
            asked @ ..=MANY if asked < if self.warm(1) { FEW } else { MANY } => {
            at: block,
            Bind::At(_, Is::Lazy | Is::Quotient, _) | Bind::Hyp { .. } => self.enter(b, args, kont),
            Bind::Con(c, fields) if !recurs => {
            Bind::Const(v)
            Bind::Const(v) => matches!(v.tag(), Tag::Nat | Tag::Lit),
            Bind::Const(v) => self.go_const(b, v, args, kont),
            Bind::Const(v) => v.waits(),
            Bind::Const(v) => {
            Bind::Hyp { con, field, k, .. } if self.rec(con, k).doms == 0 => {
            Bind::Hyp { made: 1.., .. } if args.is_empty() => self.enter(b, args, kont),
            Bind::Rec(labels, fields) => {
            Bind::Term(..) if b < self.plain => self.enter(b, args, kont),
            Bind::Term(t, _) => !is_closure(self.m.terms, t) && self.m.terms.nat(t).is_none(),
            Bind::Term(t, _) => self.m.terms.closed(t) && self.m.terms.flags(t) & DIM == 0,
            Bind::Term(t, _) if self.is_closed(b) && self.m.terms.def(t).is_none() => {
            Bind::Term(t, scope) => {
            Bind::Term(t, scope) if is_closure(self.m.terms, t) => match args.is_empty() {
            Bind::Term(t, scope) if self.is_closed(b) => self.go(t, scope, args, kont),
            binds: Grown(vec![none]),
            blocks: Grown(vec![]),
            Call::Cases(Cases(cases, t, lv), on, args, (f, all)) => {
            Call::Def(d, lv, args) => {
            copies: 0,
            copies: self.at.copies + u32::from(kont != 0),
            counted: 0,
            depth: 0,
            depth: 0,
            depth: scope.depth + 1,
            entries: Exact::new(),
            Entry::Body => (0, 1),
            Entry::Body => self.def_row(DefId(id)).sym() | Kind::Call as u64,
            Entry::Cases => Todo::Method(t, scope, self.list(key)),
            Entry::Cases => {
            Entry::Closure => {
            Entry::Closure if key.len() > takes => {
            Entry::Thunk => (
            first,
            fuel: FUEL,
            if (spent || copied) && runs(node) && !is_closure(terms, t) && !terms.closed(t) {
            if x.4 >= y.4 {
            kind @ (Kind::Clo | Kind::Cases)
            Kind::Call | Kind::Rigid => {
            known = u64::from(unread) << 32 | (u64::from(found) + 1);
            known => (known - MANY - 1) as usize,
            known => matches!(
            known => matches!(known, Bind::Const(_)),
            kont = next;
            kont,
            kont: 0,
            konts: Grown(vec![(Kont::Done, 0)]),
            let (links, depth) = (&self.m.lowered.links, scope.depth - x);
            let (x, kont) = (self.value(f), self.then(Kont::Set(f), kont));
            let (x, y) = (it.sets[a as usize], it.sets[b as usize]);
            let all = self.list(args.iter().copied());
            let all = self.m.pushed(from);
            let args = self.list(args);
            let args = self.slots(1 + u32::from(row.takes));
            let body = self.m.open_body(row, lv.held());
            let call = self.fold(d, lv, args);
            let call = self.fold(d, lv, args);
            let call = self.fresh(Bind::Const(self.named(call)));
            let copied = self.at.copies >= COPIES && args.is_empty() && kont != 0;
            let found = self.forced_by_cases(t, lv.held(), further, Val::NONE);
            let found = self.m.strict(row, lv.held());
            let known = self.alone(Todo::Ends(call), kont);
            let kont = self.then(Kont::First(d, lv, all), kont);
            let mut at = links[scope.link as usize];
            let node = terms.node(t);
            let row = self.m.def_row(DefId(id));
            let scope = self.captured(body, lv, |_| unreachable!());
            let scope = self.captured(body, lv, |_| unreachable!());
            let spent = self.at.fuel == 0 || self.at.depth > MANY_SLOTS;
            let target = self.later(Todo::Held(call), kont);
            let unread = self
            let v = self.m.make(kind, kind.tag(), aux, own, parts.iter());
            let what = u64::from(cases.1.0) | u64::from(args.1) << 32;
            let word = u64::from(xs[1]) | u64::from(args.1) << 32;
            let words = [lazy, known, what, cases.2.word().0];
            let xs = [self.value(on), self.value(cases.0)];
            limit(Limit::Full)
            limit(Limit::Rows)
            link: 0,
            link: self.m.lowered.links.len() as u32 - 1,
            links: Grown(vec![[0; 4]]),
            lists: Grown(vec![]),
            lv,
            lv.word().0,
            m: self,
            match node {
            Node::App(e, args) if let Node::Elim(d, .., n, _) = self.terms.node(e) => {
            Node::App(f, args) => self.fits(f, room) && args.iter().all(|&a| self.fits(a, room)),
            Node::Con(_, xs) | Node::Rec(_, xs) => xs.iter().all(|&a| self.fits(a, room)),
            Node::Lam(_, x) | Node::The(_, x) | Node::Proj(x, _) => self.fits(x, room),
            Node::Let(_, x, body) => self.fits(x, room) && self.fits(body, room),
            None => self.fresh(Bind::Term(t, scope)),
            None => {
            None if self.sure => {
            out: Grown(vec![]),
            plain: 0,
            remembered: true,
            return 0;
            return 0;
            return at[0];
            return false;
            return known as usize;
            return kont;
            return self.call(call, kont);
            return self.call(call, kont);
            return self.constant(v);
            return self.emit(i, u64::from(self.at.depth) | LAST, a, words, xs);
            return self.emit(RECURS, self.at.depth.into(), x, &words, &[]);
            return self.go(body, scope, args, kont);
            return self.go_bind(args[0], vec![], kont);
            return self.go_bind(b, self.listed(more), next);
            return self.go_bind(call, rest, kont);
            return self.jump(Todo::Def(d, lv, args), kont);
            return self.out.extend([target; 9]);
            return self.ret(known, kont);
            return self.run(FORCE, call, &[], &[], kont);
            return self.run(FORCE, x, &[], &[], kont);
            return;
            root,
            root: 0,
            roots: Grown(vec![]),
            self.at.copies = self.at.copies.max(COPIES - 1);
            self.at.fuel = self.at.fuel.min(PLAIN);
            self.at.fuel = self.at.fuel.saturating_sub(1);
            self.at.root = self.m.lowered.roots.len() as u32 - 1;
            self.at.todo = Todo::Go(body, scope, self.list(args[1..].iter().copied()));
            self.begin(what, id, lv, n);
            self.emit(ENDS, self.at.depth.into(), x, &[lazy], &[]);
            self.emit(HELD, self.at.depth.into(), xs[0], &[word], &[]);
            self.lowered.entries.put(key, MANY + 1);
            self.lowered.strict.put(key, known);
            self.m.answered(d);
            self.m.lowered.blocks[number] = self.at;
            self.m.lowered.roots.push((0, 0));
            self.m.lowered.strict.put(key, u64::from(found) + 1);
            self.m.sp = from;
            self.meter.tick(links / 16);
            self.plain = self.m.lowered.binds.len() as B;
            self.sure = false;
            sets: 0,
            sets: Grown(vec![(0, none, none, 0, 0)]),
            Some(&arg) if strict != 0 && self.waits(arg) => {
            Some(head) => head,
            Some(x) => self.var(scope, x),
            strict: Exact::new(),
            sure: true,
            todo,
            todo: Todo::Entry(what, id, lv, n as u32),
            Todo::Bind(b, args) => self.go_bind(b, self.listed(args), kont),
            Todo::Branch(on, t, scope, indices, more) => {
            Todo::Call(call) => self.call(call, kont),
            Todo::Def(d, lv, args) => self.go_def(d, lv, self.listed(args), kont),
            Todo::Ends(call) => {
            Todo::Enter(f, args) => self.enter(f, self.listed(args), kont),
            Todo::Entry(..) => unreachable!(),
            Todo::Fold(d, lv, args) => {
            Todo::Go(t, scope, args) => self.go(t, scope, self.listed(args), kont),
            Todo::Held(call) => match call {
            Todo::Method(t, scope, key) => {
            Todo::Order(d) => {
            u64::from(id) << 16 | (n.min(MOST + 1) as u64) << 2 | what as u64,
            u64::from(lv.held().0) | (further as u64) << 32,
            u64::from(t.0) << 1,
            unreachable!()
            while at[3] > depth {
            xs.iter().for_each(|&x| self.m.push(self.named(x)));
            {
            {
            || (data.info().cons.iter().zip(methods)).any(|(con, &method)| {
            || self.terms.app(t).is_some()
            || self.terms.kids(t).any(|(kid, _)| self.applies(kid))
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            }));
            },
            },
        !is_small(data)
        &mut self,
        &mut self,
        (0..self.m.g.con(c).fields)
        (again.into_iter().rev()).for_each(|(var, bind)| it.binds[var as usize] = bind);
        (from..from + n)
        (known as u32 - 1, known >> 32 != 0)
        (self.m.put_code(&[v.0]) as X) << 2
        (self.text.at(at)).set((code as u64) << 32 | u64::from(remembered));
        (stuck, found): ((B, Bs), Option<u64>),
        *room = less;
        *root = self.at.sets;
        // (a lowering that was cut short has left what it took)
        // (one that has no body is found out where a whole one is opened)
        // (operands that are laid out on the stack fit into the room above a frame)
        // (places in these lists have 32 bits)
        // what has not been read is read when the code is about to run
        /// where it is, once it is made; else 0
        [
        [
        ]
        ]
        App(..) | Let(..) | The(..) | Proj(..) | Con(..) | Rec(..)
        args.extend(self.listed(more));
        args: Bs,
        assert!(b != 0 && self.m.lowered.roots[self.at.root as usize].0 == self.at.sets);
        assert!(row.data == self.m.owner(t));
        assert!(x & 1 == 0);
        assert!(xs.len() < MOST_SLOTS as usize || matches!(i, MAKE | TREE));
        at
        Bs(at as u32, (self.m.lowered.lists.len() - at) as u32)
        c: ConId,
        cases: Cases,
        cases: Cases,
        con: ConId,
        d
        field: B,
        fields: Vec<B>,
        for (k, (&field, rec)) in (0..).zip(fields.iter().zip(recs)) {
        if !(self.entries.is_empty() && self.strict.is_empty() && self.blocks.is_empty()) {
        if !closed && row.small() && self.at.fuel > PLAIN {
        if !fits || targets == 0 || n > MOST {
        if !matches!(self.get(on), Bind::At(_, Is::Literal, _)) {
        if !may_end || !self.branches(kont) || !all.iter().any(|&arg| self.waits(arg)) {
        if !self.sure && !read && (open || row.op != 0 || !row.sealed()) {
        if !self.warm(32) {
        if (1..LOG2).contains(&row.op) && args.len() == 2 {
        if arg.is_some_and(|arg| arg.is_none_or(|&arg| !self.waits(arg))) {
        if args.is_empty() {
        if args.is_empty() {
        if closed || alias {
        if held >> 30 != 0 {
        if known == 0 || unread.is_some_and(|d| self.reads.has(Read::Body, d)) {
        if known == Some(APPLIES.into()) {
        if kont == 0 {
        if let ([], (Kont::Apply(more), next)) = (&args[..], self.m.lowered.konts[kont as usize]) {
        if let (Kont::Apply(Bs(_, 0)), _) | (Kont::Set(_), 0) = (k, kont) {
        if let Some(known) = self.lowered.entries.get(key).checked_sub(MANY + 1) {
        if let Some(parts) = self.all_constant(xs) {
        if let Todo::Entry(what, id, lv, n) = self.at.todo {
        if links >= 16 {
        if self.at.depth >= MOST_SLOTS {
        if self.m.lowered.roots[self.at.root as usize].1 > ENOUGH || self.m.has_enough() {
        if self.sure && self.m.lowered.strict.get(key) == 0 {
        if what == Entry::Body {
        it.binds[b as usize] = bind;
        it.block(k, number);
        it.roots[self.at.root as usize].0 = self.at.sets;
        it.sets
        k: u32,
        kept(SYM, v);
        kont = self.then_apply(args.split_off(args.len().min(MOST)), kont);
        kont: u32,
        kont: u32,
        let (aux, parts) = (self.m.aux(head), self.m.parts(head));
        let (data, (_, shared)) = (self.data_of(cases), self.terms.app(cases).expect("cases"));
        let (e, _) = self.terms.app(cases).expect("cases");
        let (k, next) = self.m.lowered.konts[kont as usize];
        let (more, targets) = match what {
        let (mut a, mut b, mut again) = (*root, self.at.sets, vec![]);
        let (root, out, remembered) = (it.at.root as usize, it.out, it.remembered);
        let (s, suc) = (self.take(1), c.0 == self.m.zero.0 + 1);
        let (x, lazy) = (self.value(on), self.later(Todo::Call(call), kont));
        let [_, _, far, depth] = links[scope.link as usize];
        let [_, _, farther, between] = links[far as usize];
        let alias = row.alias() && !args.is_empty();
        let all = self.list(args);
        let all = self.listed(args);
        let arg = known.map(|strict| {
        let at = self.m.lowered.lists.len();
        let at = self.put_code(&[0, head, 0, head, more]) + 2;
        let bare = row.op == 0 && !row.sealed() && !open && !self.m.found_wanting(row);
        let before = self.at.sets;
        let block = self.lowered.blocks[number];
        let body = (open || bare).then(|| self.m.open_body(row, lv.held()));
        let call = !args.is_empty() && v.tag() == Tag::Call && self.m.kind(v) == Kind::Call;
        let call = Call::Cases(cases, on, args, stuck);
        let call = Call::Def(d, lv, self.list(args.iter().copied()));
        let closed = !alias && args[..takes].iter().all(|&b| self.is_closed(b));
        let code = self.put_code(&out);
        let cons = &self.m.data_of(cases).cons;
        let cons = &self.m.data_of(cases.1).info().cons;
        let cons = self.m.data_decl(self.m.owner(t)).cons.len();
        let even = depth - between == between - links[farther as usize][3];
        let far = if even { farther } else { scope.link };
        let fields = cons.iter().take(MOST_CASES).map(|con| 1 + con.fields.len());
        let first = self.m.lowered.binds.len() as B;
        let fits = what == Entry::Body || self.free(t, false).nth(MOST_PARTS - 1).is_none();
        let from = self.m.sp;
        let from = self.take(n);
        let head = match self.m.at_hand(v) {
        let head = match what {
        let head = u64::from(id) << 32 | head;
        let held = self.lowered.words() + self.put_code(&[]);
        let it = &mut self.m.lowered;
        let it = &mut self.m.lowered;
        let k = known.unwrap_or(0).trailing_zeros();
        let key = [u64::from(d.0) << 1 | 1, lv.held().0.into()];
        let key = Machine::cases_key(cases.1, cases.2, args.1 as usize);
        let key = Self::cases_key(t, lv, further);
        let key = Self::entry_key(what, id, lv, n);
        let key = Self::entry_key(what, id, lv, n);
        let known = found.or(known.filter(|known| known >> 32 == 0));
        let known = self.fresh(Bind::Const(head));
        let known = self.get(b);
        let known = self.m.lowered.strict.get(key).checked_sub(1);
        let kont = self.at.kont;
        let kont = self.then(Kont::Before(call, k), kont);
        let kont = self.then_apply(args.split_off(args.len().min(MOST)), kont);
        let kont = self.then_apply(rest, kont);
        let links = &mut self.m.lowered.links;
        let literal = match known {
        let may_end = cons.len() <= 4 && cons.iter().any(|con| matches!(*con.recs, [Some(_)]));
        let method = self.m.terms.app(t).expect("cases").1[row.method as usize];
        let methods = &shared[data.params.len() + data.sorts.len()..];
        let mut args = vec![];
        let mut it = Lowering {
        let mut key = self.slots(1 + u32::from(what == Entry::Cases) + n);
        let mut known = self.lowered.strict.get(key);
        let mut links = 0;
        let n = self.m.free(root, false).count() as u32;
        let Node::Elim(d, ..) = self.terms.node(e) else {
        let none = Bind::Const(Val::NONE);
        let number = self.later(todo, kont);
        let number = self.lowered.blocks.len() as u64 - 1;
        let number = self.text.at(at).get() as u32 as usize;
        let old = self.get(b);
        let open = row.op == 0 && self.m.unfolds(row, lv.held());
        let pair = |p: &[X]| u64::from(p[0]) | u64::from(p[p.len() - 1]) << 32;
        let part = |k| at(if suc { slot(s) } else { field(s, k) }, Is::Lazy);
        let read = call && (self.sure || self.m.reads.has(Read::Body, self.m.aux(v)));
        let read = match row.op {
        let recs = &self.m.g.data(row.data).info().cons[row.at as usize].recs;
        let recs = &self.m.g.data(row.data).info().cons[row.at as usize].recs;
        let recurs = self.may_recur(t);
        let rest = args.split_off(takes);
        let result = self.fresh(at(x, Is::Head));
        let root = &mut it.roots[self.at.root as usize].0;
        let row = self.m.con_row(c);
        let row = self.m.con_row(c);
        let row = self.m.def_row(d);
        let scope = self.captured(t, lv, |k| at(field(0, 1 + k), Is::Lazy));
        let small = 5 * self.binds.len() + 2 * self.links.len() + self.lists.len() / 2;
        let Some(body) = body.filter(|_| args.len() >= takes) else {
        let Some(less) = room.checked_sub(1) else {
        let Some(Some(&arg)) = arg else {
        let Some(x) = x.checked_sub(scope.depth) else {
        let strict = self.m.lowered.strict.get(key).saturating_sub(1);
        let t = Tm(id);
        let t = Tm(id);
        let takes = 1 + self.m.terms.lams(t).0 as usize;
        let takes = row.needs();
        let target = self.alone(todo, kont);
        let terms = self.m.terms;
        let to = self.take(1);
        let unread = ((known >> 32) as u32).checked_sub(1);
        let words = [u64::from(aux) << 32 | kind as u64, kind.tag() as u64 | own];
        let words = held - std::mem::replace(&mut self.lowered.counted, held);
        let x = self.make(i, a, words, xs);
        let xs = [vec![self.value(f)], self.values(args)].concat();
        links.push([b, scope.link, far, depth + 1]);
        loop {
        Lowered {
        made: X,
        match (k, known) {
        match args.get(strict.trailing_zeros() as usize) {
        match call {
        match self.at.todo {
        match self.get(b) {
        match self.get(b) {
        match self.get(b) {
        match self.get(b) {
        match self.get(b) {
        match self.lowered.entries.get(key) {
        match self.m.kind(head) {
        match self.m.terms.var(t) {
        match self.terms.node(t) {
        more: Bs,
        node,
        number
        on: B,
        own: Option<(B, B)>,
        recs[k as usize].as_ref().expect("a recursive field")
        Scope {
        Scope {
        scope.first + self.m.place(scope.root, x)
        scope: Scope,
        self.at.depth += n;
        self.at.depth - n
        self.at.fuel = self.at.fuel.saturating_sub(cons as u32 / 8);
        self.at.fuel = self.at.fuel.saturating_sub(ts.len() as u32);
        self.at.fuel = self.at.fuel.saturating_sub(values.len() as u32);
        self.at.fuel > 0 && (kont == 0 || self.at.copies < COPIES)
        self.at.sets = it.sets.len() as u32 - 1;
        self.at.todo = match what {
        self.charge(words);
        self.count_lowered();
        self.emit(i, to.into(), a, words, xs);
        self.emit(JUMP, self.at.depth.into(), 0, &[target], &[])
        self.fresh(match x & 1 {
        self.g.data(self.owner(cases))
        self.go(method, scope, args, kont)
        self.go_bind(arg, vec![], kont)
        self.lowered.blocks.push(Block {
        self.lowered.counted as u64 > 16 * ENOUGH as u64 + self.meter.spent()
        self.lowered.entries.put(key, MANY + 1 + at as u64);
        self.lowered.roots[root].1 += self.count_lowered();
        self.m.lowered.binds.extend((0..n).map(known));
        self.m.lowered.binds.len() as B - 1
        self.m.lowered.binds.push(bind);
        self.m.lowered.binds[b as usize]
        self.m.lowered.blocks.len() as u64 - 1
        self.m.lowered.blocks.push(Block {
        self.m.lowered.blocks[number as usize].copies = self.at.copies;
        self.m.lowered.konts.len() as u32 - 1
        self.m.lowered.konts.push((k, kont));
        self.m.lowered.lists.extend(all);
        self.m.lowered.lists[at as usize..][..n as usize].to_vec()
        self.m.may_recur(cases)
        self.m.meter.owe(fields.sum::<usize>() as u64 / 256);
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.meter.probe();
        self.make(MAKE, xs.len() as u32, &words, xs)
        self.meter.owe(words as u64 / 8);
        self.meter.probe();
        self.meter.probe();
        self.out
        self.out.extend(words);
        self.out.extend(xs.chunks(2).map(pair));
        self.put_code(&vec![number; targets]);
        self.ret(result, kont)
        self.run(ENTER, xs.len() as u32, &[0, 0], &xs, kont)
        self.stand();
        self.sure = false;
        self.terms.weight(t) > 24
        self.then(Kont::Apply(all), kont)
        slot(to)
        small + 8 * self.konts.len() + 12 * self.sets.len() + 10 * self.blocks.len()
        Some(self.furthest(v)).filter(|it| !it.waits())
        t: Tm,
        ts.iter().map(|&t| self.of_term(t, scope)).collect()
        v
        Val(self.m.text.at(x as usize / 4).get())
        values.iter().map(|v| self.fresh(Bind::Const(v))).collect()
        while a != b {
        while args.len() < takes
        while v.waits() && self.cell(v) != Val::NONE {
        whole: B,
        words
        xs.iter().all(|x| x & 1 == 0).then(|| {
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
        })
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
    #[allow(clippy::too_many_arguments)]
    #[allow(clippy::upper_case_acronyms, non_camel_case_types)] enum I { _Zero, $($i),* }
    #[cold]
    #[cold]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(never)]
    $($(#[$doc])* pub const $i: u64 = I::$i as u64;)*
    (k * 4 * MOST_SLOTS) | (s << 2) | 3
    )
    ) {
    ) {
    /// (No one reads a variable after the frame's result.)
    /// 0, or past the bounds the first variable of this block: older texts are not lowered again
    /// 0: the text is left to eval.rs.
    /// `forced_by_cases`, once a task, and again when a body has been read that might tell more; whether there is
    /// A constant is forced here, where the code is about to force it.
    /// a method that recurs is about to run, and the scrutinee has been seen to end
    /// a numeral, or a folded division of two, which the remainder alone takes as it is
    /// A target that goes on from here, beside another.
    /// A variable for an operand.
    /// a variable, the link below, one farther below (as in a skew binary number), how many there are
    /// An instruction that fills a new slot.
    /// any value
    /// As `go`, of a variable.
    /// as `NATIVE`, then three targets
    /// by entry: the step at which `binds` stands, and how many words its lowering has taken
    /// By the general road.
    /// Charges what lowering has taken since the last time; no trial pays for it.
    /// Code for the head form of t at the arguments.
    /// Goes on with a head form.
    /// how often asked for, up to `MANY`; above that the place of the entry, or 0 for none
    /// Is anything applied in it? Of a long text it is not looked into.
    /// it has waited for a body to be read; levels and symbols
    /// it is the argument of this number, which the call forces first
    /// it is the field of this hypothesis, which has these arguments
    /// it is the first of the operation's arguments, or the second, after this one
    /// it is the frame's result
    /// it is the scrutinee: text, indices, further arguments
    /// it is the value of this variable
    /// Lowers part k of the block that the target at `at` names. The target is then the code's place, over whether
    /// May a method use a hypothesis? Of a wide declaration it is not looked into.
    /// May it take work to find its head form?
    /// May what follows be lowered once more for each case?
    /// not yet made
    /// of these cases, with the key of the call
    /// plus the operation. to, x; y, how, and how many words on it goes on; target unless both are literals; reference
    /// Puts `binds` as they are on this path.
    /// scrutinee, arguments)
    /// scrutinee, arguments, and the application to make if it is no constructor
    /// slot 0: so many words lie past the room of a record, a function and its arguments
    /// such a body. A method that recurs is about to run, and the scrutinee has been seen to end.
    /// target
    /// text or definition, and how many arguments
    /// the call is remembered.
    /// the call that this block begins is looked for, and remembered
    /// The call, after the argument that it is known to force first.
    /// The cases `t` at the head form `b`.
    /// The constant that an operand names.
    /// the entry, in `roots`
    /// The entry, once it has been asked for a few times; else 0.
    /// The field of a record that is known.
    /// the first free slot
    /// The frame holds the key of the call, or the thunk.
    /// The head form, if it is at hand.
    /// the hypothesis of field k of `whole`
    /// The last on the way through cells that are filled. A long way is work.
    /// the last step in `sets`
    /// The method of c at its fields. `own`: the cases and the scrutinee, if hypotheses may be used.
    /// The same of a reference.
    /// the same of cases, a constructor's value and further arguments
    /// The same of one that computes a head form; goes on with it unless it is the result.
    /// the same of what may wait
    /// The same, where no more is copied for it.
    /// The scope of a closure's text, whose k-th free variable is known so.
    /// The text has no more than so many nodes that would be lowered in its place. A closed part that is no closure is a constant.
    /// the words of these and of code that have been charged
    /// Their values on the stack, if all are constants.
    /// Those of the value in the next slot; of `suc` that slot holds the field.
    /// to, constructor's value; cases and field number
    /// to, field; cases and sort
    /// to, n; definition; levels and symbols; arguments: the call, folded
    /// to, n; entry, and where the call is counted; the frame: the same of a definition
    /// to, n; header; tag and flags; parts
    /// to, n; sort and the scrutinee of the recursion that takes it; cases, field, arguments: force.rs `try_unroll`
    /// to, n; text and how; levels and symbols; values of its variables: by eval.rs
    /// to, n; the same; target if the scrutinee is no constructor, or all ones: then as `ENTER`; the frame (cases,
    /// to, n; two spare words; the frame (function, arguments)
    /// to, x: its head form. With `LAST` in `to` it is the result
    /// to, x; constructor
    /// to, x; first constructor and their number; targets, one more for what is none. The value (of `suc` its field) goes to `to`
    /// to, x; label; labels and place as last seen
    /// what is lowered next will run, since nothing in this block so far can be stuck
    /// What it finds outlasts the task, so it makes no row and notes no read.
    /// what shape.rs found, plus one
    /// what was learned on a path: variable, new, old, the step before, how many before
    /// where it is, and where it was before it was forced: objects hold that word, as those made earlier do
    /// x: the result
    /// x; cases and how many arguments; targets: by the argument that is forced first as their values tell, then for none
    /// x; target unless x is a literal
    /// x; target unless x is seen to end
    /// x; the same, and unless its constructor recurs; target, for which it gives way from then on; text of the cases, how many arguments, and how often
    Apply(Bs),
    APPLY,
    assert!(k as usize <= MOST_PARTS);
    At(X, Is, X),
    at: Block,
    Before(Call, u32),
    Bind(B, Bs),
    Bind::At(x, is, x)
    binds: Grown<Bind>,
    blocks: Grown<Block>,
    Body,
    Branch(B, Tm, Scope, Bs, Bs),
    Call(Call),
    CALL,
    Case(Tm, Scope, Bs, Bs),
    CASE,
    Cases(Cases, B, Bs, (B, Bs)),
    Cases,
    CHOOSE,
    Closure,
    Con(ConId, Bs),
    Const(Val),
    copies: u32,
    counted: usize,
    data.cons.len() <= MOST_CASES && data.cons.iter().all(|c| c.fields.len() <= MOST)
    Def(DefId, Lenv, Bs),
    Def(DefId, Lenv, Bs),
    depth: u32,
    depth: u32,
    Done,
    Ends(Call),
    ENDS,
    Enter(B, Bs),
    ENTER,
    entries: Exact<2>,
    Entry(Entry, u32, Lenv, u32),
    First(DefId, Lenv, Bs),
    first: B,
    fn all_constant(&mut self, xs: &[X]) -> Option<Run<'h>> {
    fn alone(&mut self, todo: Todo, kont: u32) -> u64 {
    fn applies(&self, t: Tm) -> bool {
    fn begin(&mut self, what: Entry, id: u32, lv: Lenv, n: u32) {
    fn bind(&mut self, scope: Scope, b: B) -> Scope {
    fn block(&mut self, k: u32, number: usize) {
    fn branches(&self, kont: u32) -> bool {
    fn call(&mut self, call: Call, kont: u32) {
    fn captured(&mut self, root: Tm, lv: Lenv, known: impl Fn(u32) -> Bind) -> Scope {
    fn case(&mut self, b: B, t: Tm, scope: Scope, indices: Bs, more: Bs, kont: u32) {
    fn cases_key(t: Tm, lv: Lenv, further: usize) -> [u64; 2] {
    fn chosen(
    fn constant(&mut self, v: Val) -> X {
    fn constants(&mut self, values: Run) -> Vec<B> {
    fn count_lowered(&mut self) -> usize {
    fn data_of(&self, cases: Tm) -> &'h Data {
    fn emit(&mut self, i: u64, to: u64, a: u32, words: &[u64], xs: &[X]) {
    fn enter(&mut self, f: B, mut args: Vec<B>, kont: u32) {
    fn entry(&mut self, what: Entry, id: u32, lv: Lenv, n: usize) -> usize {
    fn entry_key(what: Entry, id: u32, lv: Lenv, n: usize) -> [u64; 2] {
    fn field(&mut self, b: B, label: Name) -> Option<B> {
    fn fields(&mut self, c: ConId) -> Vec<B> {
    fn fresh(&mut self, bind: Bind) -> B {
    fn get(&self, b: B) -> Bind {
    fn go(&mut self, mut t: Tm, mut scope: Scope, mut args: Vec<B>, mut kont: u32) {
    fn go_bind(&mut self, b: B, args: Vec<B>, kont: u32) {
    fn go_const(&mut self, b: B, v: Val, args: Vec<B>, kont: u32) {
    fn go_def(&mut self, d: DefId, lv: Lenv, mut args: Vec<B>, mut kont: u32) {
    fn has_enough(&self) -> bool {
    fn is_closed(&self, b: B) -> bool {
    fn jump(&mut self, todo: Todo, kont: u32) {
    fn later(&mut self, todo: Todo, kont: u32) -> u64 {
    fn list(&mut self, all: impl IntoIterator<Item = B>) -> Bs {
    fn listed(&self, Bs(at, n): Bs) -> Vec<B> {
    fn make(&mut self, i: u64, a: u32, words: &[u64], xs: &[X]) -> X {
    fn may_recur(&mut self, cases: Tm) -> bool {
    fn may_recur(&self, cases: Tm) -> bool {
    fn named(&self, x: X) -> Val {
    fn object(&mut self, kind: Kind, aux: u32, own: u64, xs: &[X]) -> X {
    fn of_term(&mut self, t: Tm, scope: Scope) -> B {
    fn of_terms(&mut self, ts: &[Tm], scope: Scope) -> Vec<B> {
    fn operand(&mut self, x: X, is: Is) -> B {
    fn rec(&mut self, c: ConId, k: u32) -> &'h crate::data::RecInfo {
    fn recur(
    fn ret(&mut self, b: B, kont: u32) {
    fn run(&mut self, i: u64, a: u32, words: &[u64], xs: &[X], kont: u32) {
    fn set(&mut self, b: B, bind: Bind) {
    fn slots(&mut self, n: u32) -> Vec<B> {
    fn stand(&mut self) {
    fn take(&mut self, n: u32) -> u32 {
    fn then(&mut self, k: Kont, kont: u32) -> u32 {
    fn then_apply(&mut self, args: Vec<B>, kont: u32) -> u32 {
    fn var(&mut self, scope: Scope, x: u32) -> B {
    fn waits(&self, b: B) -> bool {
    fn words(&self) -> usize {
    Fold(DefId, Lenv, Bs),
    FOLD,
    FORCE,
    fuel: u32,
    GIVE,
    Go(Tm, Scope, Bs),
    Head,
    Held(Call),
    HELD,
    Hyp {
    HYP,
    HYP_OF,
    JUMP,
    kont: u32,
    konts: Grown<(Kont, u32)>,
    Lazy,
    link: u32,
    links: Grown<[u32; 4]>,
    lists: Grown<B>,
    Literal,
    lv: Lenv,
    m: &'a mut Machine<'h>,
    MAKE,
    matches!(
    Method(Tm, Scope, Bs),
    NATIVE
    NUMERAL,
    Order(DefId),
    ORDER,
    out: Grown<u64>,
    PICK,
    plain: B,
    Proj(Name),
    PROJ,
    pub fn new() -> Lowered {
    pub fn reset(&mut self) {
    pub(crate) fn at_hand(&mut self, v: Val) -> Option<Val> {
    pub(crate) fn fits(&self, t: Tm, room: &mut u32) -> bool {
    pub(crate) fn furthest(&mut self, mut v: Val) -> Val {
    pub(crate) fn hot(&mut self, what: Entry, id: u32, lv: Lenv, n: usize) -> usize {
    pub(crate) fn lower(&mut self, at: usize, k: u32) {
    pub(crate) fn owner(&self, cases: Tm) -> DataId {
    pub(crate) fn strict_in_cases(&mut self, t: Tm, lv: Lenv, further: usize) -> (u32, bool) {
    Quotient,
    Rec(Labels, Bs),
    Recur(B, Bs),
    RECUR,
    RECURS,
    remembered: bool,
    root: Tm,
    root: u32,
    roots: Grown<(u32, usize)>,
    s << 2 | 1
    Second(DefId, Lenv, B),
    Set(B),
    sets: Grown<(B, Bind, Bind, u32, u32)>,
    sets: u32,
    strict: Exact<2>,
    SUC,
    sure: bool,
    Term(Tm, Scope),
    Thunk,
    todo: Todo,
    TREE,
    UNROLL,
    use Node::*;
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq)]
);
// Copyright 2026 Anthropic PBC
// one word.
// SPDX-License-Identifier: Apache-2.0
// The first word: the instruction, `LAST` at bit 8, a slot `to` from bit 16, an operand or a count from bit 32. A target is
//!
//!   one list of levels and one set of symbols, so closed values stand in it as constants.
//!   these a text becomes a thunk or an application, which has an entry of its own or is left to eval.rs.
//! - A block runs in a frame of slots. It writes each slot once, and never one below the depth at which it began.
//! - A body is opened and a constant is forced only where the code is sure to do so next.
//! - A variable is made when a path first needs it. What is known of it (`Bind`) holds on that path alone.
//! - Code computes the head form that eval.rs gives for the same text and values. It is the task's own, and is made for
//! - There is no join: what follows a case is lowered again in each branch, within `COPIES`, `FUEL` and `ENOUGH`. Past
//! The lowering: a text that a task runs often becomes code for run.rs, a block when it is first reached.
/// `depth` variables in `links`, then the free variables of `root`, which are neighbors from `first` on.
/// A place on a path.
/// A variable, by its place in `binds`. Number 0 is one that no text reads.
/// Above two bits: the place of a constant (0), a slot (1), or a slot under the number of a part of its object (3).
/// An entry is [how its calls were remembered (run.rs); aux, flag and kind of their keys; the argument that a closure
/// forces first, plus one, or first constructor and their number; targets]. The first two words stand before it once
/// From so many on, texts become thunks.
/// How `NATIVE` goes: of a long numeral the quotient is the call, folded; or, with two words in all, it answers only at
/// How `TREE` goes: `eval`, `later`, or a thunk if the operand of the number above these is a closure.
/// How often eval.rs runs a text before it gets an entry, in a warm task and before. What code calls gets one at once.
/// How often what follows a case is copied on one path.
/// more, for cases that are not called by a hypothesis.
/// Nodes and arguments that are lowered on a path from an entry; nothing is put in place in the last third. A unit
/// numerals of one word, and else goes on at the `FOLD` that follows.
/// Of arguments and fields; of constructors; of captured values.
/// takes one slot at most, so that with arguments and hypotheses a frame stays within `MOST_SLOTS`.
/// The closure, its text, and its levels and symbols.
/// The code that every task begins with: nothing, then four words on slot 0.
/// Variables: a place in `lists`, and how many.
/// What an operand holds.
/// What is done with a head form. In `konts` each has the number of the next; number 0 is `Done`.
/// What is known of a variable.
/// With what a block begins.
/// Words that all paths from an entry may take, and a sixteenth of what a task may take beside one for each unit of
/// work. From then on nothing is put in place or copied, so that a text is lowered once.
const COPIES: u32 = 6;
const ENOUGH: usize = 1 << 18;
const FEW: u64 = if cfg!(antt_lower_at_once) { 0 } else { 2 };
const FUEL: u32 = 2000;
const MANY: u64 = 16;
const MANY_SLOTS: u32 = 320;
const MOST: usize = 256;
const MOST_CASES: usize = 1 << 10;
const MOST_PARTS: usize = (1 << 18) - 1;
const NO: Bs = Bs(0, 0);
const PLAIN: u32 = FUEL / 3;
enum Bind {
enum Call {
enum Is {
enum Kont {
enum Todo {
fn at(x: X, is: Is) -> Bind {
fn field(s: u32, k: u32) -> X {
fn is_small(data: &Data) -> bool {
fn runs(node: Node) -> bool {
fn slot(s: u32) -> X {
impl Lowered {
impl<'h> Lowering<'_, 'h> {
impl<'h> Machine<'h> {
instructions!(
macro_rules! instructions { ($($(#[$doc:meta])* $i:ident),*) => {
mod lazy;
pub const EVAL: u64 = 0;
pub const FIXED: [u64; 5] = [0, FORCE | 1 << 8 | 1 << 32, GIVE | 1 << 32, APPLY, CHOOSE];
pub const LAST: u64 = 1 << 23;
pub const LATER: u64 = 1;
pub const MOST_SLOTS: u32 = 4096;
pub const QUOTIENT: u64 = 1;
pub const SOON: u64 = 2;
pub enum Entry {
pub struct Lowered {
pub type X = u32;
struct Block {
struct Bs(u32, u32);
struct Cases(B, Tm, Lenv);
struct Lowering<'a, 'h> {
struct Scope {
type B = u32;
use crate::globals::{ConId, Data, DataId, DefId};
use crate::limit::Grown;
use crate::limit::{Limit, limit};
use crate::machine::{Exact, Machine};
use crate::native::{COMPARE, DIV as DIV_, LOG2, MOD as MOD_};
use crate::reads::Read;
use crate::shape::{APPLIES, is_closure};
use crate::term::{DIM, Labels, Name, Node, SYM as READS, Tm};
use crate::value::*;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
} }
