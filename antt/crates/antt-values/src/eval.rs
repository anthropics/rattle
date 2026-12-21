













































                            && let Some(v) = self.unrolled(env, t)
                            ..env
                            _ => self.eval(env, f),
                            Args::Terms(env, &ts[k..=k]),
                            let args = self.values(Args::Terms(env, args));
                            Mode::Direct => self.head(env, f, mode),
                            return self.call(d, lv, args);
                            return v;
                            self.strictly(env, x)
                            strict.unbounded_shr(k as u32),
                            top: self.sp,
                        && m.terms.loose(ts[k]) > 0
                        && m.terms.var(ts[k]).is_none()
                        );
                        ..env
                        _ => self.head(env, r, mode),
                        _ => self.later(env, x),
                        _ if self.terms.mask(body) & 1 == 0 => Val::NONE,
                        at += 2;
                        env = self.on_top(env, t);
                        Env {
                        former + data.sorts.len() + data.cons.len() + 1,
                        go(self.bind(env, x), body)
                        go(self.let_rooted(env, t, body, x, entry), body)
                        id,
                        if mode != Mode::Direct {
                        if mode == Mode::Direct && self.get(env, x).as_unmade().is_some() =>
                        if mode == Mode::Unrolled
                        inner,
                        Kind::Elim,
                        let f = match mode {
                        let f = self.fetch(env, x);
                        let lv = self.lenv_of(env.lv, f, ls);
                        Mode::Direct if self.forced(body, env.lv.held()) & 1 == 1 => {
                        Mode::Folded | Mode::Unrolled => self.principal(env, r),
                        None => self.later(from, t),
                        return self.close(Kind::Cases, env, t);
                        return self.direct_beta(f, inner, now);
                        self.apply(f, Args::Terms(env, args), mode)
                        self.apply(f, Args::Terms(env, args), mode)
                        self.declared(env, f, args, mode)
                        self.direct_call(d, lv, Run::EMPTY, Args::Terms(env, args))
                        self.elim_text(env, f, Args::Terms(env, args), mode)
                        self.later(env, x)
                        self.push(Val::NONE);
                        self.push(Val::unmade_text(ARGUMENT, at));
                        self.push_strictly(
                        self.put_aside(env, t);
                        self.recur(env, x, Args::Terms(env, args))
                        Some(x) => self.pass_on(from, x),
                        top: self.sp,
                        unreachable!()
                        Val::unmade_text(CASES, x.0 as usize)
                        {
                        }
                        }
                        }
                        },
                        };
                    && self.con_row(c).takes as usize > fields.len()
                    && self.kind(parts.get(1)) == Kind::Cases
                    &[parts.get(0)],
                    (f, args) = (body, rest);
                    )
                    ),
                    ..env
                    _ => (
                    _ => {
                    args,
                    args,
                    con.data.0,
                    data.params.len() + (con.fields + dims) as usize,
                    DefId(header.aux()),
                    DefId(header.aux()),
                    Env {
                    f = body;
                    go(
                    header.aux(),
                    if aside(self, k) {
                    if aside(self, k) {
                    if rest.len() == 0 {
                    if self.terms.rooted(inner) {
                    if self.terms.rooted(t) {
                    inner,
                    kind,
                    Kind::DataPart => (former, Kind::Data, id),
                    Kind::PathCon,
                    Lenv::of(parts.get(0)),
                    Lenv::of(parts.get(0)),
                    let (now, rest) = args.split(lams as usize);
                    let cases = mode == Mode::Direct && self.terms.cases(x).is_some();
                    let f = self.call(d, lv, now);
                    let f = self.force(f);
                    let f = self.inner(mode, |_| go(env, inner));
                    let f = self.inner(mode, |m| m.direct_beta(f, inner, now));
                    let fields = self.values(Args::Terms(env, fields));
                    let fields = self.values(Args::Terms(env, fields));
                    let lv = self.lenv_of(env.lv, t, ls);
                    let Node::Lam(_, body) = self.terms.node(f) else {
                    let now = self.values(now);
                    let part = self.elim_part(f, None);
                    let r = match mode {
                    let v = match self.terms.var(t) {
                    let v = self.later(env, t);
                    let x = if cases {
                    let x = match mode {
                    mode,
                    Node::App(..) if self.terms.cases(f).is_some() => {
                    Node::Data(..) | Node::Elim(..) | Node::Record(..) | Node::PathCon(..) => {
                    Node::Def(d, ls) => {
                    Node::Elim(.., shared, _) if args.len() == shared as usize => {
                    Node::Var(x)
                    Node::Var(x) => {
                    None => self.ill_typed("what is projected has no such field"),
                    on
                    on
                    parts.from(1),
                    parts.from(1),
                    return go(env, t);
                    return self.apply(f, rest, mode);
                    return self.apply(f, rest, mode);
                    return self.apply(part, args, mode);
                    return self.call(d, lv, Run::EMPTY);
                    return self.con(c, fields);
                    return self.elim_on(header.aux(), parts.get(1), parts.from(2), on, args, mode);
                    return self.mk(Kind::Rec, labels.0, fields.iter());
                    return self.proj(r, label);
                    self.declared(env, t, &[], mode)
                    self.force(on)
                    self.force(on)
                    self.ill_typed("what is applied is no function")
                    self.ill_typed("what is projected is no record")
                    self.methods.put(key, f.0);
                    self.push(v);
                    self.push(v);
                    self.push(Val(v.get()));
                    self.push(x);
                    self.push_args(Args::Terms(env, at));
                    self.pushed(from),
                    self.recur(env, x, Args::NONE)
                    Some(k) => self.part(r, k),
                    strict.unbounded_shr(k as u32) & 1 == 0
                    top: self.sp,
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
                    } else {
                    } else {
                    } else {
                    },
                    };
                    };
                    };
                    };
                    };
                (
                (a, b) => a.or(b),
                (Some(a @ 1..), Some(b)) => Some(a | b),
                )
                )
                ));
                );
                );
                .checked_sub(args.len() as u32)
                .map_or(0, |k| forced >> k),
                // (a step of a recursion is remembered with its arguments; else the function is found once)
                0 => done(m.call(d, lv, before)),
                [lv, sort] => self.make_of((Kind::Data, Tag::Data, id), own, [lv, sort], args),
                _ => m.direct_call(d, lv, before, now),
                _ => return self.eval_cube(env, t),
                _ => self.force(f),
                _ => self.make_of((Kind::Record, Tag::Obj, id), own, [front[0]], args),
                _ => self.push_args(now),
                _ => {
                Args::Terms(from, ts) if mode == Mode::Direct => ts.iter().for_each(|&t| {
                Args::Values(self.pushed(from + 1)),
                body,
                Env { top: self.sp, lv },
                Err(known) => return done(known),
                Err(more) => (env, t) = more,
                for &t in ts {
                for (k, &t) in ts.iter().enumerate() {
                for _ in 0..now.len() {
                for k in 0..ts.len() {
                for v in vs.0 {
                go(
                if !f.neutral() {
                if !r.neutral() {
                if args.len() <= indices {
                if before.is_empty() && ts.iter().all(|&t| self.terms.loose(t) == 0) =>
                if let Some((c, fields)) = self.as_con(on)
                if mode == Mode::Direct && args.len() >= lams as usize {
                if mode == Mode::Folded && (self.is_put_off(f) || self.keeps_its_type(f)) =>
                if rest.len() == 0 {
                if self.methods.get(key) == 0 {
                let (env, _) = self.enter(f);
                let (env, t) = self.enter(f);
                let (env, t) = self.enter(f);
                let (indices, on) = (all.to(arity - 1).from(shared), all.get(arity - 1));
                let (lams, inner) = self.terms.lams(Tm(header.aux()));
                let (now, rest) = args.split(indices + 1);
                let (sort, indices, _) = self.terms.cases(Tm(header.aux())).expect("cases");
                let a = self.values(first).get(0);
                let all = parts.from(1).iter().chain(args.iter());
                let args = self.pushed(from + 1);
                let args = self.values(args);
                let args = self.values(args);
                let args = self.values(args);
                let aside = |m: &Self, k: usize| {
                let cases = self.make(kind, Tag::Lam, id, sym, parts(all.to(shared)));
                let con = self.con_ref(ConId(id));
                let data = self.data(con.data);
                let data = self.data(DataId(id));
                let dims = data.cons[con.at as usize].dims;
                let env = Env {
                let f = self.force(f);
                let f = self.force(f);
                let f = self.open(f);
                let former = data.params.len() + data.sorts[sort()].indices.len();
                let from = self.sp;
                let front = [parts.get(0), parts.get(1)];
                let key = [lv.word().0, env.lv.word().0, d.0.into(), texts];
                let labels = self.terms.labels(Labels(self.aux(r)));
                let mark = self.sp;
                let mut at = std::mem::replace(&mut from, self.sp);
                let now = self.values(now);
                let on = if mode < Mode::Eager {
                let on = if mode < Mode::Eager {
                let on = now.get(indices);
                let on = self.force(parts.get(0));
                let shared = arity - 1 - self.data(DataId(id)).sorts[sort()].indices.len();
                let tag = if f.stuck() { Tag::Ne } else { Tag::Flex };
                let texts = u64::from(ts[0].0) << 32 | u64::from(a.0);
                let v = self.call_anew(d, lv, args);
                let v = self.path_con(ConId(id), Lenv::of(front[0]), all);
                let v = self.run(Env { top: mark, lv }, t, Mode::Folded);
                match kind {
                match labels.iter().position(|&l| l == label) {
                Mode::Direct,
                Mode::Folded => self.step(f),
                Node::App(f, args) => match self.terms.node(f) {
                Node::Big(_) | Node::Str(_) => return self.literal_text(t),
                Node::Blank(id) => return self.blank_in(env, id, t),
                Node::Char(c) => return Val::imm(Imm::Char, c.into()),
                Node::Con(c, fields) => {
                Node::Data(..) | Node::Elim(..) | Node::Record(..) | Node::PathCon(..) => {
                Node::Def(d, ls) => {
                Node::Delay(x) => return self.delay(env, x),
                Node::Ext(..) => return self.close(Kind::Ext, env, t),
                Node::Lam(..) => return self.close(Kind::Clo, env, t),
                Node::Later(x) => return self.close(Kind::Thunk, env, x),
                Node::Let(_, x, body) => {
                Node::Let(_, x, body) if is_closure(self.terms, x) => {
                Node::Moved(inner, at) => {
                Node::Nat(n) => return Val::nat(n),
                Node::Pi(..) => return self.close(Kind::Pi, env, t),
                Node::Proj(r, label) => {
                Node::Rec(labels, fields) => {
                Node::RecTy(..) => return self.close(Kind::RecTy, env, t),
                Node::The(_, x) | Node::Both(x, _) => go(env, x),
                Node::Type(l) => return self.universe(l, env.lv.levels()),
                Node::Var(x) => return self.fetch(env, x),
                Node::Var(x) if mode == Mode::Direct && self.get(env, x).as_unmade().is_some() => {
                None
                Ok(from) => from,
                Ok(v) => return v,
                return done(self.call(
                return done(self.close(Kind::Clo, env, f));
                return done(self.direct_op(d, row, lv, before, &args));
                return done(self.make_of((Kind::App, tag, 0), 0, [f], args));
                return done(self.mk(Kind::Put, 0, [f].into_iter().chain(args.iter())));
                return done(self.mk_frame(Kind::App, 0, parts.get(0), all));
                return go(env, inner);
                return self.apply(f, args, mode);
                return self.apply(f, args, mode);
                return self.apply(f, args, mode);
                return self.apply(f, args, Mode::Direct);
                return self.beta(env, t, args, mode);
                return self.direct_call(
                return self.elim_on(sort, f, now.to(indices), on, rest, mode);
                return self.saturate(
                return self.saturate(kind, header.aux(), &front, parts.from(2), args, mode);
                return self.whole_call((d, lv), row, body, before, &args);
                self.apply(v, rest, mode)
                self.closed_values.put(key, v.0);
                self.closed_values.put(key, v.0);
                self.elim_on(sort() as u32, cases, indices, on, rest, mode)
                self.enter_body(*row, lv.held())
                self.frame(lv, [lv.word()].into_iter().chain(before.iter()));
                self.frame(lv, [lv.word()].into_iter().chain(before.iter()));
                self.inner(mode, |_| go(env, t))
                self.inst_cube(f, a)
                self.later(env, t)
                self.mk_frame(Kind::Proj, label.0, r, [])
                self.push_args(args);
                self.push_args(Args::Values(args));
                self.push_args(Args::Values(parts.from(1)));
                self.push_args(first);
                self.push_strictly(args, strict);
                self.sp = mark;
                self.strictly(env, t)
                unreachable!()
                v
                v
                Val(self.methods.get(key))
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
                } else {
                } else {
                }),
                },
                };
                };
                };
                };
            && let (takes, sym) = self.former_row(id, sort)
            && let Some((other, under, None)) = self.see_through(row, *lv)
            && takes == args.len()
            (*d, *lv, row) = (other, under, shaped(self, other, under));
            (_, b) => match (self.still_names(env, a), b) {
            (_, Some(0)) => Some(0),
            (d, lv, before) = (DefId(self.aux(f)), Lenv::of(parts.get(0)), parts.from(1));
            (f.tag() == Tag::Lam && m.kind(f) == Kind::Clo).then_some(f)
            (lams, inner) if lams == row.takes.into() => go(Env { top: self.sp, lv }, inner),
            (Node::And(..), b) => Some(b? | self.still_names(env, a)?),
            ),
            .and_then(|(f, args)| Some((closure(self, f)?, args)))
            .app(t)
            .forced_by_body(inner, Lenv::of(self.part(f, 0)).held())
            .reverse_bits();
            .terms
            // such a body takes one case: what that does not use is not made
            0
            32u32
            _ => done(self.make(whole, whole.tag(), id, sym, parts(all))),
            _ => m.shaped(d, lv.held()),
            _ => self.beta(
            _ => self.inner(Mode::Direct, |m| match before.len() + now.len() {
            _ => unreachable!(),
            _ => {
            _ => {
            _ => {
            _ => {
            _ if mode == Mode::Direct && f.waits() => {
            args,
            Args::Terms(_, ts) => ts.len(),
            Args::Terms(env, ts @ (&[a] | &[_, a]))
            Args::Terms(env, ts) => (Args::Terms(env, &ts[..k]), Args::Terms(env, &ts[k..])),
            Args::Terms(env, ts) => {
            Args::Terms(env, ts) if body.is_some() && row.chooses() => {
            Args::Values(parts.from(1)),
            Args::Values(vs) => (Args::Values(vs.to(k)), Args::Values(vs.from(k))),
            Args::Values(vs) => vs.len(),
            Args::Values(vs) => {
            b = self.past_a_hypothesis(env, a, inner, b);
            body,
            Env { top: self.sp, lv },
            env.top = self.sp;
            Err((env, Tm(self.place as u32)))
            Err(known) => done(known),
            false => from,
            false => self.open(r),
            if !matches!(self.kind(f), Kind::Call | Kind::Rigid) || !self.takes_more(f) {
            if body.is_none() || all == takes {
            if now.len() < lams as usize {
            if rest.len() == 0 {
            if row.op != 0 && all == arity(row.op) {
            kind @ (Kind::ElimPart | Kind::DataPart) => {
            kind @ (Kind::RecordPart | Kind::PathConPart) => {
            Kind::App => {
            Kind::Call
            Kind::Call | Kind::Rigid if mode == Mode::Direct && self.takes_more(f) => {
            Kind::Cases => {
            Kind::Clo => {
            Kind::Delay => self.uncover(parts.get(0)),
            Kind::DimClo | Kind::Native => {
            Kind::Elim => {
            Kind::Elim if mode == Mode::Direct && f.waits() && self.cell(f) == Val::NONE => {
            Kind::Line => {
            Kind::Op
            Kind::PathCon => {
            Kind::PathConPart => {
            Kind::RecordPart => (self.record(RecId(id)).params.len(), Kind::Record, id),
            Kind::Rigid
            Kind::Rigid | Kind::Call => {
            Kind::Thunk | Kind::Moved | Kind::Put => {
            Kind::Thunk | Kind::Put
            known => known,
            known => known,
            l
            let (all, takes) = (before.len() + args.len(), usize::from(row.takes));
            let (env, t) = self.enter(pi);
            let (lams, inner) = self.terms.lams(f);
            let (now, rest) = args.split(args.len().min(lams as usize));
            let a = self.eval(env, a);
            let args = self.values(Args::Terms(env, args));
            let body = if row.op == 0 && all >= takes {
            let f = m.fetch(env, m.terms.var(f)?);
            let f = match mode {
            let f = self.call(d, lv, parts.from(1).to(takes));
            let f = self.function_of((d, lv), takes, before, &mut args);
            let flags = call.flags() & (SYM | META);
            let it = self.atomic(env, phi);
            let mark = self.sp;
            let next = match self.terms.node(t) {
            let next = self.apply(f, Args::Values(self.pushed(mark + 1)), Mode::Folded);
            let Node::Pi(a, _) = self.terms.node(t) else {
            let own = self.lv_bit(Lenv::of(front[0])) | sym;
            let parts = self.parts(f);
            let row = &self.behind_aliases(&mut d, &mut lv);
            let v = if strict & 1 == 1 {
            let v = self.finish(next, Mode::Folded);
            ls
            lv: Lenv::of(self.word),
            match next.get() {
            match now {
            match self.terms.node(inner) {
            mode,
            Node::Data(d, sort, ls) => (Kind::DataPart, d.0, ls, Some(sort)),
            Node::Elim(d, sort, ls, ..) => (Kind::ElimPart, d.0, ls, Some(sort)),
            Node::PathCon(c, ls) => (Kind::PathConPart, c.0, ls, None),
            Node::Record(r, ls) => (Kind::RecordPart, r.0, ls, None),
            Ok(from) => {
            Ok(self.word)
            other,
            return (it != Val::BOT).then_some(it.flags() & ATOMS);
            return b;
            return b;
            return b;
            return done(f);
            return done(match *front {
            return done(self.call(d, lv, self.pushed(from + 1)));
            return done(self.make(kind, Tag::Lam, id, sym, parts(all)));
            return done(self.make(Kind::Rigid, Tag::Ne, d.0, flags, parts.iter()));
            return self.apply(f, Args::Values(parts.from(1 + takes)), mode);
            return self.call_anew(d, lv, args);
            return self.eval(env, t);
            return self.eval_closed(env.lv, t);
            return self.push_args(args);
            return vs;
            row if row.op != 0 => row,
            self.inst_level(l, args)
            self.inst_levels(ls, lv.levels())
            self.lenv_of(env.lv, t, ls).word(),
            self.lenv_of(lv, reference, ls),
            self.push(v);
            self.set_cell(folded, head);
            self.set_cell(key, v);
            self.set_cell(pi, a);
            self.sp = mark;
            self.strict(row, lv.held())
            self.tick();
            star.then_some(Val::STAR),
            strict >>= 1;
            Tag::Cell if self.is_put_off(r) => self.mk(Kind::Put, label.0 + 1, [r]),
            Tag::Rec => {
            top: (self.place >> 32) as usize,
            true => match self.begin_call(Kind::Call, d.0, row.sym() | self.lv_bit(lv), from) {
            true => r,
            unreachable!()
            v => v,
            v if v.tag() == Tag::Ne => self.folded_for(env, t, v),
            Val::nat(sort.unwrap_or(0).into()),
            Val::NONE => {
            Val::NONE => {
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
            } else {
            } else {
            }),
            });
            },
            },
            };
            };
            };
            };
            };
        &args: &Args<'h>,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &row: &DefRow,
        (d, lv): (DefId, Lenv),
        (d, lv): (DefId, Lenv),
        (now, *args) = args.split(takes - before.len());
        )
        ))
        );
        // (operations nest through here, so that the frame stays small)
        ];
        args: &mut Args<'h>,
        args: Args<'h>,
        assert!(pi.tag() == Tag::Pi);
        assert!(pi.tag() == Tag::Pi);
        b
        before: Run<'h>,
        before: Run<'h>,
        before: Run<'h>,
        body: Option<Tm>,
        call.stuck() || self.cell(call) == Val::NONE && self.awaits_more(call)
        else {
        folded
        for &t in ts {
        front: &[Val],
        id: u32,
        if !args.is_empty() {
        if all.len() < arity {
        if arg == Val::STAR {
        if args.len() == 0 {
        if folded.waits() && self.cell(folded) == Val::NONE {
        if let Args::Values(vs) = args {
        if matches!(kind, Kind::DataPart | Kind::RecordPart)
        if named.is_some_and(|it| it == 0 || it & self.close(Kind::Thunk, inner, b).flags() == 0) {
        if parts.len() > 1 + takes && row.op == 0 {
        if self.cell(key) == Val::NONE {
        if self.cell(pi) == Val::NONE {
        if self.place == 0 {
        if self.terms.loose(b) == 0 || matches!(self.terms.node(b), Node::Var(_) | Node::Blank(..))
        if self.terms.loose(t) == 0 {
        kind: Kind,
        Lenv::new(levels, lv.held())
        let (arity, whole, owner) = match kind {
        let (d, parts) = (DefId(self.aux(call)), self.parts(call));
        let (env, t) = self.enter(pi);
        let (first, rest) = args.split(1);
        let (header, parts) = (self.header(f), self.words_of(f));
        let (kind, id, ls, sort) = match self.terms.node(t) {
        let (Node::And(a, b) | Node::Or(a, b)) = self.terms.node(phi) else {
        let (now, rest) = args.split(args.len().min(arity - before.len()));
        let (other, ls) = self.terms.def(reference)?;
        let (reference, star) = referent(self.terms, body)?;
        let all = self.pushed(from);
        let Args::Terms(env, ts) = args else {
        let b = self.run(inner, b, Mode::Folded);
        let body = self.enter_body(row, lv.held())?;
        let closure = |m: &mut Self, f| {
        let entry = self.sp;
        let env = Env {
        let f = match now {
        let f = self.peek(f);
        let folded = self.later(env, t);
        let folded = self.open(folded);
        let forced = self
        let from = match row.remembered() {
        let from = self.sp;
        let from = self.sp;
        let from = self.sp;
        let front = &front[..1 + usize::from(sort.is_some())];
        let front = [
        let g = match header.kind() {
        let inner = self.bind(env, arg);
        let key = [lv.word().0, 1 << 32 | u64::from(d.0)];
        let key = [lv.word().0, t.0.into()];
        let key = self.mk(Kind::Unrolled, 0, self.pushed(mark).iter());
        let kind = if row.op != 0 && args.len() >= arity(row.op) {
        let l = if args == Levels::NONE {
        let levels = if open {
        let lv = Lenv::of(parts.get(0));
        let lv = Self::trim(lv, self.terms.flags(t));
        let lv = Self::trim(lv, self.terms.flags(t));
        let mark = self.sp;
        let mark = self.sp;
        let mark = self.sp;
        let mark = self.sp;
        let mut from = self.sp;
        let mut row = shaped(self, *d, *lv);
        let named = self.still_names(env, phi);
        let next = self.apply(f, Args::Values(self.pushed(mark)), Mode::Folded);
        let Node::Pi(a, mut b) = self.terms.node(t) else {
        let Node::PrfSort(phi) = self.terms.node(a) else {
        let now;
        let open = lv.levels() != Levels::NONE;
        let own = row.sym() | self.lv_bit(lv);
        let parts = |run: Run<'h>| front.iter().copied().chain(run.iter());
        let phi = self.shift(phi, 1);
        let r = match r.tag() == Tag::Cell && self.is_put_off(r) {
        let row = self.def_row(d);
        let row = self.shaped(d, lv.held());
        let shaped = |m: &mut Self, d, lv: Lenv| match m.def_row(d) {
        let Some((f, args)) = self
        let Some(body) = body else {
        let Some(body) = self.enter_body(row, lv.held()) else {
        let sort = || front[1].as_nat().expect("a sort") as usize;
        let strict = if body.is_some() {
        let strict = strict.unbounded_shr(before.len() as u32);
        let sym = self.lv_bit(Lenv::of(front[0])) | if self.sym(owner) != 0 { SYM } else { 0 };
        let takes = usize::from(row.takes);
        let thunk = self.later(Env { top: self.sp, lv }, ty);
        let ty = self.type_text(d);
        let v = self.finish(next, Mode::Folded);
        let v = self.run(env, t, Mode::Folded);
        loop {
        loop {
        loop {
        match (self.terms.node(phi), self.still_names(env, b)) {
        match args {
        match args {
        match r.tag() {
        match self {
        match self {
        match self.begin_call(Kind::Memo, self.aux(f), 0, from) {
        match self.head(env, t, Mode::Direct) {
        match self.terms.lams(body) {
        match Val(self.closed_values.get(key)) {
        match Val(self.closed_values.get(key)) {
        match whole {
        mode: Mode,
        mut args: Args<'h>,
        mut before: Run<'h>,
        mut d: DefId,
        mut lv: Lenv,
        next.get().unwrap_or_else(|(env, t)| self.run(env, t, mode))
        place: (env.top as u64) << 32 | u64::from(t.0),
        row
        self.apply(g, rest, mode)
        self.apps(f, [a])
        self.beta(
        self.cell(key)
        self.cell(pi)
        self.deeper();
        self.eval(Env { top: self.sp, lv }, t)
        self.frame(Lenv::NONE, args);
        self.make_of((kind, kind.tag(), d.0), own, [lv.word()], args)
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.open(thunk)
        self.out().mk(Node::Sys(&[[phi, b]]))
        self.peek(f)
        self.push(f);
        self.push(f);
        self.push_args(args);
        self.push_args(Args::Terms(env, args));
        self.push_args(Args::Values(before));
        self.push_args(now);
        self.push_strictly(
        self.pushed(from)
        self.saturate(kind, id, front, Run::EMPTY, Args::Terms(env, args), mode)
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.tick();
        self.universe_at(l)
        Some((
        takes: usize,
        v
        v
        while row.alias()
        word: env.lv.word(),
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
        } else if row.op == 0 && self.unfolds_here(row, lv.held()) {
        } else {
        } else {
        } else {
        } else {
        } else {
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
    #[cold]
    #[cold]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline]
    ) -> Next {
    ) -> Next {
    ) -> Next {
    ) -> Val {
    /// A call in the last place of a direct run, at the values `before` and further arguments.
    /// A closed term under level arguments and symbols.
    /// A closure at all its arguments, in the last place of a direct run.
    /// A declared constant as it is written.
    /// A declared constant that has the arguments `before` is given more.
    /// A folded call's body at its arguments.
    /// A reference at arguments, folded.
    /// In a direct run: the texts that `strict` names are forced.
    /// It holds all its arguments: its body has not been read.
    /// Its codomain at an argument. Behind a hypothesis that does not hold it is stuck, if the face may change what it means.
    /// nothing is unfolded or forced
    /// The arguments as values, on the stack if they were texts.
    /// The call at so many arguments, which leave `args`.
    /// The domain of a Π type in head form.
    /// the environment's top over the term; 0 for a value
    /// the head form is wanted, so what stands in its way is forced; a call in the last place is handed back folded
    /// The head form; if that is stuck, the folded value, which knows it.
    /// The reference that the body of an alias is, where it has a body.
    /// The result may wait. The stack is left as it is.
    /// The same of a closed term, which is kept for the task.
    /// The same of what is to be eliminated: a closure at arguments is run once.
    /// the same, but a hypothesis at arguments is carried out
    /// the same, but calls are entered at once, and the arguments that they force are forced first
    /// The text `b`, as a system on the face of `a` if that may change what it means.
    /// The text `f`, in an environment on top of the stack, at arguments.
    /// The type of a reference.
    /// The value of a term, with calls folded.
    /// the value, or the environment's levels and symbols
    /// The variables on which a formula turns. None: it is false.
    /// What the reference `t`, written with the levels `ls`, is read under.
    /// With no more arguments than the body binds, if there is one.
    Direct,
    Eager,
    fn behind_aliases(&mut self, d: &mut DefId, lv: &mut Lenv) -> DefRow {
    fn call_anew(&mut self, d: DefId, lv: Lenv, args: Run<'h>) -> Val {
    fn declared(&mut self, env: Env, t: Tm, args: &'h [Tm], mode: Mode) -> Next {
    fn direct_beta(&mut self, f: Val, inner: Tm, args: Args<'h>) -> Next {
    fn eval_closed(&mut self, lv: Lenv, t: Tm) -> Val {
    fn folded_for(&mut self, env: Env, t: Tm, head: Val) -> Val {
    fn function_of(
    fn get(self) -> Result<Val, (Env, Tm)> {
    fn saturate(
    fn see_through(&mut self, row: DefRow, lv: Lenv) -> Option<(DefId, Lenv, Option<Val>)> {
    fn still_names(&mut self, env: Env, phi: Tm) -> Option<u64> {
    fn takes_more(&mut self, call: Val) -> bool {
    fn whole_call(
    Folded,
    Next {
    Next { place: 0, word: v }
    place: u64,
    pub fn app(&mut self, f: Val, a: Val) -> Val {
    pub fn apps(&mut self, f: Val, args: impl IntoIterator<Item = Val>) -> Val {
    pub fn call(&mut self, d: DefId, lv: Lenv, args: Run<'h>) -> Val {
    pub fn closed(&mut self, lv: Lenv, t: Tm) -> Val {
    pub fn def_type(&mut self, d: DefId, lv: Lenv) -> Val {
    pub fn eval(&mut self, env: Env, t: Tm) -> Val {
    pub fn lenv_of(&mut self, lv: Lenv, t: Tm, ls: Levels) -> Lenv {
    pub fn pi_cod(&mut self, pi: Val, arg: Val) -> Val {
    pub fn pi_dom(&mut self, pi: Val) -> Val {
    pub fn proj(&mut self, r: Val, label: Name) -> Val {
    pub fn universe(&mut self, l: Level, args: Levels) -> Val {
    pub(crate) const NONE: Args<'static> = Args::Values(Run::EMPTY);
    pub(crate) fn apply(&mut self, f: Val, args: Args<'h>, mode: Mode) -> Next {
    pub(crate) fn beta(&mut self, mut env: Env, mut f: Tm, mut args: Args<'h>, mode: Mode) -> Next {
    pub(crate) fn direct_call(
    pub(crate) fn finish(&mut self, next: Next, mode: Mode) -> Val {
    pub(crate) fn len(self) -> usize {
    pub(crate) fn past_a_hypothesis(&mut self, env: Env, a: Tm, inner: Env, b: Tm) -> Tm {
    pub(crate) fn principal(&mut self, env: Env, t: Tm) -> Val {
    pub(crate) fn push_args(&mut self, args: Args<'h>) {
    pub(crate) fn push_strictly(&mut self, args: Args<'h>, mut strict: u32) {
    pub(crate) fn run(&mut self, mut env: Env, mut t: Tm, mode: Mode) -> Val {
    pub(crate) fn split(self, k: usize) -> (Args<'h>, Args<'h>) {
    pub(crate) fn strictly(&mut self, env: Env, t: Tm) -> Val {
    pub(crate) fn unfold(&mut self, call: Val, mode: Mode) -> Next {
    pub(crate) fn values(&mut self, args: Args<'h>) -> Run<'h> {
    Terms(Env, &'h [Tm]),
    Unrolled,
    Values(Run<'h>),
    word: Val,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd)]
#[inline(always)]
#[inline(always)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Evaluation. A call stays folded until its head form is asked for.
/// Arguments: texts still to evaluate, or values.
/// How far a term is evaluated.
/// What an elimination comes to: a value, or a term to go on with. Two words, to be handed back in registers.
impl Next {
impl<'h> Args<'h> {
impl<'h> Machine<'h> {
pub(crate) enum Args<'h> {
pub(crate) enum Mode {
pub(crate) fn done(v: Val) -> Next {
pub(crate) fn go(env: Env, t: Tm) -> Next {
pub(crate) struct Next {
use crate::globals::{ConId, DataId, DefId, RecId};
use crate::machine::Machine;
use crate::native::arity;
use crate::shape::{DefRow, is_closure, referent};
use crate::term::{Labels, Level, Levels, Name, Node, Tm};
use crate::value::*;
}
}
}
}
}
}
}
}
