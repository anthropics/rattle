





































                                    && (1..LOG2).contains(&self.def_row(d).op) =>
                                    false => self.later(env, y),
                                    true => self.head(env, y),
                                if mode == Mode::Eager
                                let x = self.head(env, x);
                                let y = match Self::is_literal(x) {
                                self.push(x);
                                self.push(y);
                                };
                            && let Some(v) = self.next_step(env, x, args)
                            && let Some(v) = self.unrolled(env, t)
                            && self.eval(env, on).waits()
                            && self.terms.def(head(on)).is_some()
                            (mode, self.terms.closed(t), args.get(indices))
                            ..env
                            // an operation's arguments are forced from the left as long as they are numerals
                            [x, y]
                            _ => self.eval(env, f),
                            _ => self.push_args(Args::Terms(env, args)),
                            Mode::Eager if self.terms.app(f).is_none() => self.head(env, f),
                            return self.eval(env, t);
                            return v;
                            return v;
                            top: self.sp,
                            {
                            }
                        // (at a call that waits its folded value runs nothing, and is shared with all who meet this text)
                        _ => self.head(env, r),
                        Env {
                        false => self.later(env, x),
                        former + data.sorts.len() + data.cons.len() + 1,
                        id,
                        if let (Mode::Eager, true, Some(&on)) =
                        if mode == Mode::Eager
                        if mode == Mode::Unrolled
                        inner,
                        Kind::Elim,
                        let (lv, from) = (self.lenv_of(env.lv, f, ls), self.sp);
                        let f = match mode {
                        let f = self.fetch(env, x);
                        let head = |on| self.terms.app(on).map_or(on, |it| it.0);
                        match *args {
                        Mode::Folded | Mode::Unrolled => self.principal(env, r),
                        return self.call(d, lv, self.pushed(from));
                        return self.close(Kind::Cases, env, t);
                        self.apply(f, Args::Terms(env, args), mode)
                        self.apply(f, Args::Terms(env, args), mode)
                        self.declared(env, f, args, mode)
                        self.elim_text(env, f, Args::Terms(env, args), mode)
                        true => Val::NONE,
                        unreachable!()
                        {
                        {
                        {
                        }
                        }
                        }
                        }
                        },
                        };
                    &[parts.get(0)],
                    (f, args) = (body, rest);
                    )
                    ),
                    ..env
                    _ => (
                    _ => {
                    args,
                    con.data.0,
                    data.params.len() + (con.fields + dims) as usize,
                    DefId(header.aux()),
                    env = self.on_top(env, t);
                    f = body;
                    false => self.open(f),
                    go(
                    go(self.bind(env, x), body)
                    header.aux(),
                    kind,
                    Kind::DataPart => (former, Kind::Data, id),
                    Kind::PathCon,
                    Lenv::of(parts.get(0)),
                    let f = self.run(env, inner, mode);
                    let fields = self.values(Args::Terms(env, fields));
                    let fields = self.values(Args::Terms(env, fields));
                    let lv = self.lenv_of(env.lv, t, ls);
                    let Node::Lam(_, body) = self.terms.node(f) else {
                    let part = self.elim_part(f, None);
                    let r = match mode {
                    let v = self.later(env, t);
                    let x = match self.terms.mask(body) & 1 == 0 && !cfg!(antt_plain_way) {
                    let x = self.later(env, x);
                    mode,
                    Node::App(..) if let Some((_, indices, _)) = self.terms.cases(f) => {
                    Node::Data(..) | Node::Elim(..) | Node::Record(..) | Node::PathCon(..) => {
                    Node::Def(d, ls) => {
                    Node::Elim(.., shared, _) if args.len() == shared as usize => {
                    Node::Var(x) => {
                    on
                    on
                    parts.from(1),
                    return go(env, t);
                    return self.apply(f, rest, mode);
                    return self.apply(part, args, mode);
                    return self.call(d, lv, Run::EMPTY);
                    return self.con(c, fields);
                    return self.mk(Kind::Rec, labels.0, fields.iter());
                    return self.proj(r, label);
                    self.declared(env, t, &[], mode)
                    self.force(on)
                    self.force(on)
                    self.push(v);
                    self.push(x);
                    self.push_args(Args::Terms(env, at));
                    self.pushed(from),
                    top: self.sp,
                    true => self.force(f),
                    }
                    }
                    }
                    }
                    }
                    }
                    };
                    };
                    };
                #[cfg(antt_lower_at_once)]
                && (row.sealed() || !self.waits(row) && self.reads.has(Read::Body, d.0))
                && args.len() > MAX_ARGS
                && f.waits()
                && kind != Kind::Call =>
                (
                (Kind::Cases, t) => 1 + self.terms.cases(t).expect("cases").1,
                (Kind::Clo, t) => args.len().min(self.terms.lams(t).0 as usize),
                )
                ));
                );
                _ => return self.eval_cube(env, t),
                _ => self.force(f),
                _ => usize::MAX,
                _ => {
                assert!(f.neutral(), "a function");
                assert!(r.neutral(), "a record");
                assert!(rest.len() == 0, "a type is no function");
                done(self.make(whole, whole.tag(), id, sym, parts(all)))
                Err(more) => (env, t) = more,
                for &t in ts {
                for _ in 0..now.len() {
                Header::new(kind, args.len() + 1, d.0),
                if args.len() <= indices {
                if rest.len() == 0 {
                kept(SYM, v);
                kept(SYM, v);
                kind.tag() as u64 | row.sym(),
                let (env, t) = self.enter(f);
                let (env, t) = self.enter(f);
                let (indices, on) = (all.to(arity - 1).from(shared), all.get(arity - 1));
                let (now, rest) = args.split(indices + 1);
                let (now, rest) = args.split(takes);
                let (sort, indices, _) = self.terms.cases(Tm(header.aux())).expect("cases");
                let a = self.values(first).get(0);
                let all = parts.from(1).iter().chain(args.iter());
                let args = self.values(args);
                let args = self.values(args);
                let args = self.values(args);
                let call = self.mk(Kind::Put, 0, [f].into_iter().chain(now.iter()));
                let cases = self.make(kind, Tag::Lam, id, sym, parts(all.to(shared)));
                let con = self.g.con(ConId(id));
                let data = self.data_decl(con.data);
                let data = self.data_decl(DataId(id));
                let dims = data.cons[con.at as usize].dims;
                let env = Env {
                let f = match mode == Mode::Eager {
                let f = self.force(f);
                let former = data.params.len() + data.sorts[sort()].indices.len();
                let from = self.sp;
                let front = [parts.get(0), parts.get(1)];
                let k = labels.iter().position(|&l| l == label).expect("a field");
                let labels = self.terms.labels(Labels(self.aux(r)));
                let mark = self.sp;
                let now = self.values(now);
                let now = self.values(now);
                let on = if mode < Mode::Eager {
                let on = if mode < Mode::Eager {
                let on = now.get(indices);
                let shared = arity - 1 - self.data_decl(DataId(id)).sorts[sort()].indices.len();
                let v = self.call_anew(d, lv, args);
                let v = self.path_con(ConId(id), Lenv::of(front[0]), all);
                let v = self.run(Env { top: mark, lv }, t, Mode::Folded);
                match kind {
                Mode::Folded if f.waits() => self.step(f),
                Node::App(f, args) => match self.terms.node(f) {
                Node::Big(_) | Node::Str(_) => return self.literal_text(t),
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
                Node::The(_, x) => go(env, x),
                Node::Type(l) => return self.universe(l, env.lv.levels()),
                Node::Var(x) => return self.fetch(env, x),
                Ok(v) => return v,
                return answer;
                return answer;
                return done(self.call(
                return done(self.close(Kind::Clo, env, f));
                return done(self.mk(Kind::Put, 0, [f].into_iter().chain(args.iter())));
                return done(self.mk_frame(Kind::App, 0, f, args.iter()));
                return done(self.mk_frame(Kind::App, 0, parts.get(0), all));
                return go(env, inner);
                return self.apply(call, rest, mode);
                return self.apply(f, args, mode);
                return self.apply(f, args, mode);
                return self.beta(env, t, args, mode);
                return self.elim_on(sort, f, now.to(indices), on, rest, mode);
                return self.saturate(
                return self.saturate(kind, header.aux(), &front, parts.from(2), args, mode);
                self.apply(v, rest, mode)
                self.audit(Val::NONE, lv.held(), v);
                self.closed_values.put(key, v.0);
                self.closed_values.put(key, v.0);
                self.elim_on(sort() as u32, cases, indices, on, rest, mode)
                self.inst_cube(f, a)
                self.meter.tick(k as u64 / 64);
                self.mk_frame(Kind::Proj, label.0, r, [])
                self.part(r, k)
                self.push_args(args);
                self.push_args(Args::Values(parts.from(1)));
                self.push_args(first);
                self.run(env, t, mode)
                self.sp = mark;
                self.terms.ahead(ts);
                unreachable!()
                v
                v
                }
                }
                }
                }
                }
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
                },
                };
                };
                };
                };
            && all.len() == arity
            && let Some((d, lv, star)) = self.see_through(row, lv)
            && row.sealed()
            (f.tag() == Tag::Lam && m.kind(f) == Kind::Clo && !cfg!(antt_plain_way)).then_some(f)
            );
            .and_then(|(f, args)| Some((closure(self, f)?, args)))
            .app(t)
            .flatten()
            .terms
            .then(|| self.answer_at_sight(op, other, rest))
            // (an operation short of arguments is a function, which η makes whole)
            // (so many are not to be copied at each step of a recursion that takes them one by one)
            _ => unreachable!(),
            _ => {
            _ => {
            _ => {
            _ => {
            Args::Terms(_, ts) => ts.len(),
            Args::Terms(env, ts) => (Args::Terms(env, &ts[..k]), Args::Terms(env, &ts[k..])),
            Args::Terms(env, ts) => {
            Args::Values(parts.from(1)),
            Args::Values(parts.from(1)).split((parts.len() - 1).min(row.takes.into()));
            Args::Values(vs) => (Args::Values(vs.to(k)), Args::Values(vs.from(k))),
            Args::Values(vs) => _ = self.frame(Lenv::NONE, vs.iter()),
            Args::Values(vs) => vs.len(),
            body,
            Env { top: self.sp, lv },
            env.top = self.sp;
            Err((env, Tm(self.place as u32)))
            if let Some(answer) = self.answer_at_sight(row.op, d, args) {
            if let Some(answer) = self.method_at_sight(d, row, lv, args) {
            if now.len() < lams as usize {
            if rest.len() == 0 {
            if takes <= args.len() {
            kind @ (Kind::ElimPart | Kind::DataPart) => {
            kind @ (Kind::RecordPart | Kind::PathConPart) => {
            kind if mode == Mode::Eager
            Kind::App => {
            Kind::Call
            Kind::Cases => {
            Kind::Clo => {
            Kind::Delay => self.uncover(parts.get(0)),
            Kind::DimClo | Kind::Native => {
            Kind::Elim => {
            Kind::Line => {
            Kind::Op
            Kind::PathCon => {
            Kind::PathConPart => {
            Kind::RecordPart => (self.record_decl(RecId(id)).params.len(), Kind::Record, id),
            Kind::Rigid
            Kind::Rigid | Kind::Call => {
            Kind::Thunk | Kind::Moved | Kind::Put => {
            Kind::Thunk | Kind::Put if mode == Mode::Folded && self.is_put_off(f) => {
            known => known,
            known => known,
            l
            let (env, t) = self.enter(pi);
            let (header, like) = (
            let (header, like) = (Header::new(whole, arity + 1, id), Tag::Obj as u64 | sym);
            let (lams, inner) = self.terms.lams(f);
            let (now, rest) = args.split(args.len().min(lams as usize));
            let a = self.eval(env, a);
            let f = m.fetch(env, m.terms.var(f)?);
            let f = match mode {
            let f = self.call(d, lv, now);
            let from = self.sp;
            let made = self.make_after(header, like, front[0], (arity as u16, all.iter()));
            let made = self.make_after(header, like, lv.word(), (args.len() as u16, args.iter()));
            let mark = self.sp;
            let next = match self.terms.node(t) {
            let next = self.apply(f, Args::Values(self.pushed(mark + 1)), Mode::Folded);
            let Node::Pi(a, _) = self.terms.node(t) else {
            let now = self.values(now);
            let takes = match (self.kind(f), Tm(self.aux(f))) {
            let v = self.call(d, lv, self.pushed(from));
            let v = self.finish(next, Mode::Folded);
            ls
            lv: Lenv::of(self.word),
            match next.get() {
            match self.terms.node(inner) {
            mode,
            Node::Data(d, sort, ls) => (Kind::DataPart, d.0, ls, Some(sort)),
            Node::Elim(d, sort, ls, ..) => (Kind::ElimPart, d.0, ls, Some(sort)),
            Node::PathCon(c, ls) => (Kind::PathConPart, c.0, ls, None),
            Node::Record(r, ls) => (Kind::RecordPart, r.0, ls, None),
            Ok(self.word)
            other,
            r
            return done(f);
            return done(made.expect("made"));
            return done(self.call_anew(d, lv, parts.from(1)));
            return done(self.make(kind, Tag::Lam, id, sym, parts(all)));
            return made.expect("made");
            return None;
            return None;
            return self.apply(f, rest, mode);
            return self.call_anew(d, lv, args);
            return self.eval(env, t);
            return self.eval_closed(env.lv, t);
            return v;
            return vs;
            self.frame(lv, star.into_iter().chain(args.iter()));
            self.inst_level(l, args)
            self.inst_levels(ls, lv.levels())
            self.lenv_of(env.lv, t, ls).word(),
            self.lenv_of(lv, reference, ls),
            self.open(r)
            self.push_args(now);
            self.set_cell(key, v);
            self.set_cell(pi, a);
            self.sp = from;
            self.sp = mark;
            self.tick();
            star.then_some(Val::STAR),
            Tag::Cell if self.is_put_off(r) => self.mk(Kind::Put, label.0 + 1, [r]),
            Tag::Rec => {
            top: (self.place >> 32) as usize,
            unreachable!()
            Val::nat(sort.unwrap_or(0).into()),
            Val::NONE => {
            Val::NONE => {
            {
            || !self.unfolds(row, lv.held())
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            };
        &mut self,
        (op != 0 && rest.len() == arity(op))
        )
        ))
        // (as an object the call is made once, and code can run it)
        // what the body makes of the arguments that it binds is shared
        ];
        args: Args<'h>,
        assert!(pi.tag() == Tag::Pi);
        assert!(pi.tag() == Tag::Pi);
        b
        before: Run<'h>,
        else {
        front: &[Val],
        id: u32,
        if !args.is_empty() || cfg!(antt_plain_way) {
        if !self.unfolds(row, lv.held()) {
        if all.len() < arity {
        if args.len() <= takes || !self.reads.has(Read::Body, d.0) {
        if args.len() == 0 {
        if args.len() >> 14 == 0 {
        if let (Kind::Record, true, ..0x4000) = (whole, args.len() == now.len(), arity)
        if let Args::Values(vs) = args {
        if mode == Mode::Eager && f.tag() == Tag::Lam && self.warm(1) {
        if rest.len() > 0 && row.op == 0 {
        if row.alias()
        if self.cell(key) == Val::NONE {
        if self.cell(pi) == Val::NONE {
        if self.found_wanting(row) {
        if self.place == 0 {
        if self.terms.closed(t) && !cfg!(antt_plain_way) {
        kind: Kind,
        Lenv::new(levels, lv.held())
        let (arity, whole, owner) = self.arity_of(kind, id, front[front.len() - 1]);
        let (d, parts) = (DefId(self.aux(call)), self.parts(call));
        let (env, t) = self.enter(pi);
        let (f, rest) = (self.call(d, lv, args.to(takes)), args.from(takes));
        let (first, rest) = args.split(1);
        let (header, parts) = (self.header(f), self.parts(f));
        let (kind, id, ls, sort) = match self.terms.node(t) {
        let (now, rest) =
        let (now, rest) = args.split(args.len().min(arity - before.len()));
        let (other, ls) = self.terms.def(reference)?;
        let (reference, star) = referent(self.terms, body)?;
        let all = self.pushed(from);
        let b = self.run(env, b, Mode::Folded);
        let body = self.open_body(row, lv.held());
        let body = self.open_body(row, lv.held());
        let closure = |m: &mut Self, f| {
        let env = Env {
        let env = self.bind(env, arg);
        let from = self.sp;
        let from = self.sp;
        let front = &front[..1 + usize::from(sort.is_some())];
        let front = [
        let g = match header.kind() {
        let key = [lv.word().0, 1 << 32 | u64::from(d.0)];
        let key = [lv.word().0, t.0.into()];
        let key = self.mk(Kind::Unrolled, 0, self.pushed(mark).iter());
        let kind = if row.op != 0 && args.len() >= arity(row.op) {
        let known = self.cell(f);
        let l = if args == Levels::NONE {
        let levels = if open {
        let lv = Lenv::of(parts.get(0));
        let lv = Self::trim(lv, self.terms.flags(t));
        let lv = Self::trim(lv, self.terms.flags(t));
        let mark = self.sp;
        let mark = self.sp;
        let mark = self.sp;
        let mark = self.sp;
        let next = self.apply(f, Args::Values(self.pushed(mark)), Mode::Folded);
        let Node::Pi(_, b) = self.terms.node(t) else {
        let op = self.def_row(other).op;
        let open = lv.levels() != Levels::NONE;
        let other = (whole && self.parts(known).len() == 1).then(|| DefId(self.aux(known)))?;
        let parts = [lv.word()].into_iter().chain(args.iter());
        let parts = |run: Run<'h>| front.iter().copied().chain(run.iter());
        let r = if r.tag() == Tag::Cell && self.is_put_off(r) {
        let row = self.def_row(d);
        let row = self.def_row(d);
        let Some((f, args)) = self
        let sort = || front[1].as_nat().expect("a sort") as usize;
        let sort = || sort.as_nat().expect("a sort") as usize;
        let sym = if self.g.sym(owner) != 0 { SYM } else { 0 };
        let takes = usize::from(row.takes);
        let thunk = self.later(Env { top: self.sp, lv }, ty);
        let ty = self.g.def(d).reference_type(self.terms);
        let v = self.finish(next, Mode::Folded);
        let v = self.run(env, t, Mode::Folded);
        let whole = known.tag() == Tag::Ne && self.kind(known) == Kind::Rigid;
        loop {
        loop {
        match args {
        match kind {
        match r.tag() {
        match self {
        match self {
        match Val(self.closed_values.get(key)) {
        match Val(self.closed_values.get(key)) {
        match whole {
        mode: Mode,
        next.get().unwrap_or_else(|(env, t)| self.run(env, t, mode))
        place: (env.top as u64) << 32 | u64::from(t.0),
        self.apply(g, rest, mode)
        self.apply_now(f, args, mode)
        self.apps(f, [a])
        self.beta(
        self.cell(key)
        self.cell(pi)
        self.eval(Env { top: self.sp, lv }, t)
        self.frame(Lenv::NONE, args);
        self.make(kind, kind.tag(), d.0, row.sym(), parts)
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.open(thunk)
        self.push(f);
        self.push_args(args);
        self.push_args(Args::Terms(env, args));
        self.push_args(Args::Values(before));
        self.push_args(now);
        self.pushed(from)
        self.reads.note(Read::Text, d.0);
        self.saturate(kind, id, front, Run::EMPTY, Args::Terms(env, args), mode)
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.tick();
        Some((
        v
        v
        Val::imm(Imm::Type, l.0)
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
        } else if row.op != 0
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
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(never)]
    #[inline]
    ) -> Next {
    /// A closed term under level arguments and symbols.
    /// A declared constant as it is written.
    /// A declared constant that has the arguments `before` is given more.
    /// A folded call's body at its arguments.
    /// A reference at arguments, folded.
    /// Its codomain at an argument.
    /// nothing is unfolded or forced
    /// Of a constant that is short of arguments: how many it takes, what it is then, and its declaration.
    /// The answer of a call that is known to give an operation, as a method of an instance does.
    /// The arguments as values, on the stack if they were texts.
    /// The domain of a Π type in head form.
    /// the environment's top over the term; 0 for a value
    /// the head form is wanted, so what stands in its way is forced; a call in the last place is handed back folded
    /// The reference that the body of an alias is, where it has a body.
    /// The result may wait. The stack is left as it is.
    /// The same of a closed term, which is kept for the task.
    /// The same of what is to be eliminated: a closure at arguments is run once.
    /// the same, but a hypothesis at arguments is carried out
    /// The same, but that a closure is entered in any case.
    /// The text `f`, in an environment on top of the stack, at arguments.
    /// The type of a reference.
    /// The value of a term, with calls folded.
    /// the value, or the environment's levels and symbols
    /// What the reference `t`, written with the levels `ls`, is read under.
    Eager,
    fn call_anew(&mut self, d: DefId, lv: Lenv, args: Run<'h>) -> Val {
    fn declared(&mut self, env: Env, t: Tm, args: &'h [Tm], mode: Mode) -> Next {
    fn eval_closed(&mut self, lv: Lenv, t: Tm) -> Val {
    fn get(self) -> Result<Val, (Env, Tm)> {
    fn method_at_sight(&mut self, d: DefId, row: DefRow, lv: Lenv, args: Run<'h>) -> Option<Val> {
    fn saturate(
    fn see_through(&mut self, row: DefRow, lv: Lenv) -> Option<(DefId, Lenv, Option<Val>)> {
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
    pub fn pi_cod(&mut self, pi: Val, arg: Val) -> Val {
    pub fn pi_dom(&mut self, pi: Val) -> Val {
    pub fn proj(&mut self, r: Val, label: Name) -> Val {
    pub fn universe(&mut self, l: Level, args: Levels) -> Val {
    pub(crate) const NONE: Args<'static> = Args::Values(Run::EMPTY);
    pub(crate) fn apply(&mut self, f: Val, args: Args<'h>, mode: Mode) -> Next {
    pub(crate) fn apply_now(&mut self, f: Val, args: Args<'h>, mode: Mode) -> Next {
    pub(crate) fn arity_of(&mut self, kind: Kind, id: u32, sort: Val) -> (usize, Kind, u32) {
    pub(crate) fn beta(&mut self, mut env: Env, mut f: Tm, mut args: Args<'h>, mode: Mode) -> Next {
    pub(crate) fn finish(&mut self, next: Next, mode: Mode) -> Val {
    pub(crate) fn len(self) -> usize {
    pub(crate) fn lenv_of(&mut self, lv: Lenv, t: Tm, ls: Levels) -> Lenv {
    pub(crate) fn principal(&mut self, env: Env, t: Tm) -> Val {
    pub(crate) fn push_args(&mut self, args: Args<'h>) {
    pub(crate) fn run(&mut self, mut env: Env, mut t: Tm, mode: Mode) -> Val {
    pub(crate) fn split(self, k: usize) -> (Args<'h>, Args<'h>) {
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
use crate::native::{LOG2, arity};
use crate::reads::Read;
use crate::shape::{DefRow, is_closure, referent};
use crate::term::{Labels, Level, Levels, MAX_ARGS, Name, Node, Tm};
use crate::value::*;
}
}
}
}
}
}
}
}
