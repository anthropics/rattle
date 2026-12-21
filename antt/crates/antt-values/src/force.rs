

























































                                &self.data(row.data).info().cons[row.at as usize],
                                cases,
                                fields,
                                k,
                                row.data,
                            ),
                            _ => self.hypothesis(
                            cases = self.close(Kind::Cases, env, text);
                            cases = self.close(Kind::Cases, env, text);
                            Ok(_) => Val::unmade(cases, row.sort),
                        hypothesis = match info {
                        if cases == Val::NONE && takes > fields.len() {
                        if cases == Val::NONE {
                        self.eval(env, f)
                        }
                        }
                        };
                    (m.lazily, m.by_turns) = (lazily, true);
                    .put(head_of(kind, aux), head & (KEPT | REMEMBERED));
                    0
                    [cases].into_iter().chain(indices.iter()),
                    _ => self.force(on),
                    _ => self.set_cell(thunk, v),
                    continue;
                    continue;
                    Err(known) => return done(known),
                    if mask >> left.min(63) & 1 == 1 {
                    if v.flags() & OPEN != 0 || v.payload() < self.older || self.keeps_folded =>
                    Kind::Elim,
                    left -= 1;
                    let f = self.fetch(env, x);
                    let mark = self.sp;
                    let mut hypothesis = Val::NONE;
                    let next = self.force_cube(v);
                    let v = self.head(outer, t, mode);
                    m.force_slow(v)
                    Mode::Direct if kind == Kind::App => on,
                    Mode::Folded if on.waits() => self.step(on),
                    needed = self.meter.unpaid;
                    next = done(self.open_cell(v));
                    next = done(self.step(v));
                    None => self.apply(on, Args::Values(parts.from(1)), mode),
                    Ok(from) => rest = Args::Values(self.pushed(from + 2)),
                    on,
                    return form;
                    return self.apply(f, all, mode);
                    self.apply(f, args, Mode::Direct)
                    self.base,
                    self.conv.grounding,
                    self.floor,
                    self.force(on)
                    self.forced_by_cases(cases, rest.len())
                    self.keep(key);
                    self.older,
                    self.open(on)
                    self.outer_calls,
                    self.push(hypothesis);
                    self.set_cell(v, next);
                    self.settle_argument(at.payload(), v);
                    self.sp = mark;
                    self.sp,
                    self.unrolling,
                    Some(label) => done(self.proj(on, Name(label))),
                    sort,
                    Tag::Cell => self.pending.push(thunk),
                    v
                    |(env, f, _)| {
                    |f| f,
                    |info| info.recs[k].is_some(),
                    |recs| recs >> k.min(31) & 1 == 1 && (k < 31 || self.recurs_at(row, k)),
                    }
                    },
                !any_node(m.terms, t, &mut seen, |_| false) && seen.contains(&Tm(it))
                (
                (new, from, 3.min(run + 1))
                (new, new, 0)
                ) = frames;
                ) {
                ),
                );
                ..env
                // (nobody reads the slot again if its frame is this drive's own)
                // (whoever reads it later finds its calls folded)
                1 => self.strictly(env, t),
                [cases].into_iter().chain(indices.iter()),
                _ => self.pending.push(v),
                _ => self.unrolled(env, t).unwrap_or_else(|| self.later(env, t)),
                _ => {
                Args::NONE,
                aux,
                began,
                break;
                break;
                c,
                Err((outer, t)) => {
                Err((outer, t)) if args.len() == 0 && cases.payload() >= self.base => go(outer, t),
                Err(payload.downcast_ref() == Some(&Limit::Nesting))
                failed + u32::from(value.is_none()),
                false => self.elim_cube(sort, cases, indices, on),
                fields,
                fields.get(k),
                flags,
                from: floor,
                go(env, t)
                head,
                header.aux(),
                if info.map_or_else(
                if keep {
                if lazily {
                if let Some(form) = run {
                if rest.len() == 0 {
                if self.cell(v) == Val::NONE {
                kind,
                Kind::Coe | Kind::HCom | Kind::TCoe if self.lazily => {
                Kind::Elim,
                Kind::Thunk | Kind::Moved | Kind::Put
                Kind::Thunk | Kind::Moved | Kind::Put => thunk = v,
                known
                left -= 1;
                let (env, t) = self.enter(v);
                let (on, parts) = (self.part(v, 0), self.parts(v));
                let all = Args::Values(self.pushed(from));
                let cases = self.close(Kind::Cases, env, head);
                let f = other.map_or_else(
                let f = self.inner(mode, |m| m.apply(f, all, mode));
                let from = self.sp;
                let from = self.sp;
                let hypothesis = self.hypothesis(cases, d, info, fields, k);
                let info = info();
                let key = self.between(it.from, it.to).iter();
                let key = self.make(it.kind, it.kind.tag(), it.aux, it.flags, key);
                let next = self.compute(v, Mode::Folded);
                let on = if mode == Mode::Folded {
                let on = match mode {
                let on = self.part(v, 0);
                let run = self.trial(work, |m| {
                let strict = if rest.len() > 0 && self.ends(on) {
                let unmet = (known % KEPT + 1).min(IN_VAIN);
                match self.aux(v).checked_sub(1) {
                match self.begin_call(Kind::Memo, self.aux(cases), 0, from) {
                match v.tag() {
                mode,
                mode,
                new
                Ok(v) => self.force(v),
                on,
                parts.from(2),
                parts.get(1),
                rec.sort,
                rest,
                return Err(known);
                return new;
                return new;
                return None;
                return self.apply(cases, args, mode);
                return self.apply(f, rest, mode);
                return self.cell(v);
                return v;
                self.blanks.ended.put([from.0], v.0);
                self.calls.truncate(calls);
                self.finish(next, Mode::Folded)
                self.frame(Lenv::NONE, [cases, on]);
                self.heads
                self.heads.put(head, known & KEPT | REMEMBERED | unmet);
                self.keep(it);
                self.meter.back_to((self.meter.mark().0, meter.1));
                self.meter.look();
                self.meter.probe();
                self.meter.probe();
                self.meter.unpaid = 0;
                self.need.felt = self.need.felt.or(Some(Limit::Steps));
                self.open_cell(new)
                self.pending.truncate(cells);
                self.push(field);
                self.push(hypothesis);
                self.push_fields(cases, row.data, info, fields);
                self.push_unrolled(rest, strict);
                self.reading.stopped(reading);
                self.replay_next(v, on, mode)
                self.ring_back_to(ring);
                self.set_cell(key, v);
                self.tick();
                self.tick();
                Shared::Text(here, shared),
                spent + self.meter.spent() - began,
                to,
                top: env.top - 1 - x as usize,
                true => self.mk_frame(
                unreachable!()
                unreachable!()
                v = (Val(self.blanks.ended.get([from.0])).some()).unwrap_or(v);
                v = known;
                v = self.cell(v);
                Val::NONE,
                work += needed;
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
                } else {
                } else {
                });
                };
                };
                };
            && args.len() == arity(row.op)
            && header.len() <= self.shaped(DefId(header.aux()), held).takes.into()
            && let row = self.def_row(d)
            && let Some((d, ls)) = self.terms.def(f)
            && let Some(literal) = self.fold_computed(c, fields)
            && row.op != 0
            (m.open_body(row, face)).is_some_and(|t| any_node(terms, t, &mut Set::default(), it))
            (self.base, self.floor, self.outer_calls, self.older),
            (v, from, run) = if free {
            )
            ),
            );
            );
            ..env
            .unwrap_or(cases)
            // (what a lazy run asks for is needed, so no turn is taken that cannot pay the charge that ended this one)
            // a thunk keeps the folded form, unless that is another thunk
            // trials take no more than four times the other work, and one that fails doubles the next
            65536 => self.meter.tick_steps(1),
            _ => *turns += 1,
            _ => [self.cell(v), Val(self.stepped(v).get())],
            _ => done(self.replay_cube(frame, on)),
            _ => false,
            _ => None,
            _ => self.drive(mode, |m| m.recur(env, x, Args::NONE)),
            _ => self.head(inner, texts[indices], mode),
            _ => self.head_slow(env, t, mode),
            _ => {
            _ => {}
            all,
            Args::Terms(inner, texts) if texts.len() > indices => (inner, texts),
            body.is_some_and(|t| {
            c,
            cases
            cases,
            Err(payload) => {
            Err(payload) if !payload.downcast_ref().is_some_and(ends_it) => resume_unwind(payload),
            f = body;
            false => Mode::Folded,
            false => self.mk(Kind::Con, c.0, fields.iter()),
            fields,
            fields.iter().for_each(|v| self.push(v));
            for (k, field) in fields.iter().enumerate() {
            for lazily in [true, false] {
            if !v.waits() || function && self.awaits_more(v) {
            if info.recs[k].is_some() {
            if keep && k < cells + 2 * AT_ONCE {
            if keep || now - it.began >= WORTH[0] << (known % KEPT / 32) {
            if known != Val::NONE && known.tag() != Tag::Cell {
            if known != Val::NONE {
            if mode == Mode::Direct && row.takes as usize > fields.len() {
            if new == v {
            if new.stale() {
            if new.stale() {
            if run == 2 {
            if run > 2 && !(free && new != v && new.stale()) {
            if spent + work > 4 * (began.saturating_sub(spent) + TRIAL) {
            if thunk != Val::NONE {
            if work < needed && needed < self.meter.left().saturating_sub(work) {
            key.iter().for_each(|v| self.push(v));
            kind => {
            Kind::App => self.apply(on, Args::Values(parts.from(1)), mode),
            Kind::Call => self.unfold(v, mode),
            Kind::Coe | Kind::HCom | Kind::TCoe => {
            Kind::Elim => self.elim_on(
            Kind::ElimPart,
            Kind::Moved | Kind::Coe | Kind::HCom | Kind::TCoe => done(self.force_cube(v)),
            Kind::Op => self.operate(v, mode),
            Kind::Proj => done(self.proj(on, Name(header.aux()))),
            Kind::Put => {
            Kind::Thunk => {
            Kind::Thunk | Kind::Moved | Kind::Put => return self.open(v),
            left = lams;
            let (_, shared) = self.terms.app(t).expect("cases");
            let (began, (spent, failed)) = (self.meter.spent(), self.unrolled);
            let (c, fields) = self.as_con(on).expect("a constructor");
            let (env, t) = self.enter(cases);
            let (env, t) = self.enter(cases);
            let (env, t) = self.enter(v);
            let (mark, lv) = (self.sp, self.lenv_of(env.lv, f, ls));
            let (mask, info) = (self.terms.mask(inner), row.plain.ok_or_else(info));
            let (row, face, mut seen) = (m.def_row(d), m.face_of(d), Set::default());
            let (row, face, terms) = (m.def_row(d), m.face_of(d), m.terms);
            let (to, began) = (self.sp, self.meter.spent());
            let body = m.open_body(row, face);
            let e = self.eval(env, e);
            let free = self.meter.left() == left;
            let head = head_of(it.kind, it.aux);
            let here = self.on_top(env, head);
            let indices = self.values(Args::Terms(env, &rec.indices));
            let it = self.calls[k];
            let it = self.pending[k];
            let it = |node: Node| matches!(node, Node::Def(d, _) if d == of);
            let key = self.pushed(from);
            let known = self.cell(v);
            let known = self.heads.get(head);
            let known = self.result_of(kind, aux, self.pushed(from), dear);
            let left = self.meter.left();
            let mark = self.sp;
            let mut v = self.finish(next, mode);
            let new = self.peek_on(v, &mut turns);
            let new = self.peek_on(v, &mut turns);
            let new = self.resolved(v);
            let next = self.apply(e, Args::Terms(env, shared), Mode::Folded);
            let next = self.elim_on(sort, cases, Run::EMPTY, on, rest, Mode::Unrolled);
            let Node::App(e, shared) = self.terms.node(t) else {
            let Node::Lam(_, body) = self.terms.node(f) else {
            let other = self.elim_part(part, Some(sort as u32));
            let outer = Env {
            let rest = Args::Values(self.pushed(mark + 2));
            let row = self.con_row(c);
            let v = match on.neutral() {
            let v = match strict & 1 {
            let v = self.direct_op(d, &row, lv, Run::EMPTY, &Args::Terms(env, args));
            let v = self.finish(next, Mode::Unrolled);
            let value = self.eval(env, t);
            let value = self.trial(work, |m| m.unroll(env, x, cases, sort, args));
            let work = TRIAL << failed.min(40);
            Limit::Nesting => lowered,
            Limit::Steps => trial != 0,
            m.force(v)
            m.lazily = false;
            match self.kind(v) {
            mode,
            Mode::Folded | Mode::Unrolled => self.principal(inner, texts[indices]),
            next = self.compute(v, mode);
            None => self.drive_text(env, t, mode),
            Ok((env, f, (lams, inner))) if lams as usize >= takes => (env, f, lams, inner),
            Ok(forms) => Ok(forms),
            other => {
            part.flags() & (SYM | META),
            rest,
            return go(env, inner);
            return known;
            return literal;
            return match self.put_off(cases.payload()) {
            return None;
            return None;
            return numeral;
            return part;
            return self.apply(v, rest, mode);
            return self.drive_text(env, t, mode);
            return self.drive_to(mode, true, start);
            return self.elim_text(outer, Tm(cases.payload() as u32), args, Mode::Direct);
            return self.force(v);
            return self.force_by_turns(v);
            return self.iota(
            return self.iota(Shared::Text(env, shared), t, cases, c, fields, rest, mode);
            return self.mk_frame(Kind::Elim, rec.sort, fields.get(k), [cases]);
            return self.open(v);
            return self.peek(Val(self.stepped(v).get()));
            return self.push_args(args);
            return Some(DefId(it));
            return v;
            return Val::nat(n);
            return value;
            self.aux(part),
            self.base,
            self.calls.len(),
            self.calls.push(Activation {
            self.closed_values.put(self.by_its_arguments(part), cases.0);
            self.conv.grounding,
            self.eval(env, rec.hypothesis)
            self.finish(next, Mode::Folded)
            self.floor = to;
            self.floor,
            self.force_again(v)
            self.hand_out(v, cells, began);
            self.last_kept = (now, cost);
            self.meter.probe();
            self.meter.set_aside(work),
            self.mk_frame(
            self.older = self.heap_top();
            self.older,
            self.one_more_turn(turns);
            self.open_cell(v)
            self.outer_calls,
            self.pending.len(),
            self.pending.push(v);
            self.push(field);
            self.push(other);
            self.push(v);
            self.set_cell(it, v);
            self.set_cell(key, v);
            self.set_cell(v, value);
            self.sp = floor;
            self.sp = mark;
            self.sp = mark;
            self.sp = mark;
            self.sp = self.floor;
            self.sp,
            self.sp,
            self.unrolled = (
            self.unrolling,
            Shared::Text(env, shared) => Ok((env, shared[row.method as usize])),
            Shared::Values(self.parts(cases).from(2)),
            Shared::Values(shared) => Err(shared.get(row.method as usize)),
            Some((at, ARGUMENT)) => match self.put_off(at.payload()) {
            Some(x) => self.head_unmade(env, x, mode),
            Some(x) if self.get(env, x).as_unmade().is_none() => self.force(self.get(env, x)),
            strict >>= 1;
            Tag::Cell => [self.cell(v), Val::NONE],
            Tag::Con => Some((ConId(self.aux(v)), self.parts(v))),
            Tag::Con0 => Some((ConId(v.payload() as u32), Run::EMPTY)),
            Tag::Imm if v.payload() & 15 != Imm::Char as usize => None,
            Tag::Lam,
            Tag::Nat | Tag::Lit | Tag::Imm => Some(self.peel(v)),
            thunk = Val::NONE;
            Tm(0),
            top: self.sp,
            true => Mode::Unrolled,
            true => Val::con0(c.0),
            v
            v
            v = if known == Val::NONE {
            v = if new.tag() == Tag::Cell {
            v = self.force_once(new);
            while v.waits() && self.cell(v) != Val::NONE {
            work = work.saturating_mul(4);
            |&v: &Val| (v.tag() == Tag::Con && self.header(v).len() == 1).then(|| self.part(v, 0));
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if work < needed && self.meter.has_only_the_limit() {
            } else {
            } else {
            } else {
            })
            });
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
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (
        (first..self.pending.len()).for_each(|k| self.set_cell(self.pending[k], v));
        (self.base, self.floor, self.outer_calls) = (mark, mark, self.calls.len());
        (self.lazily, self.by_turns) = how;
        (work, deep): (u64, u32),
        )
        )
        ) = (mark, outer);
        );
        );
        // (a tactic is to meet the call that the hypothesis takes apart)
        // (what is broken off at depth is dear to leave)
        // of a nest of calls that end together not each is kept
        // The method's λs take the fields in this frame. A hypothesis is made when it is used.
        [hash | 1, 4 << 32 | u64::from(self.aux(part))]
        all.into_iter().min_by_key(|&d| self.rank(d))
        all.into_iter().min_by_key(|&d| self.rank(d))
        all.retain(|&d| !self.is_an_axiom(d) && holds(self, d));
        all.retain(|&d| d != of && !self.is_an_axiom(d) && names(self, d));
        assert!(!form.waits());
        aux: u32,
        c: ConId,
        cases: Val,
        cases: Val,
        d: DataId,
        fields: Run<'h>,
        fields: Run<'h>,
        flags: u64,
        for &t in ts {
        for (k, field) in fields.iter().enumerate() {
        for _ in 0..takes {
        for k in cells..self.pending.len() {
        for k in self.outer_calls..self.calls.len() {
        for sort in 0..data.sorts.len() * usize::from(rec.doms > 0) {
        form
        from: usize,
        function: bool,
        header.kind() == Kind::Call
        if !v.waits() {
        if floor < from {
        if head & if dear { KEPT } else { KEPT | REMEMBERED } != 0 {
        if keep {
        if kind == Kind::Call {
        if known != Val::NONE && !known.waits() {
        if lazily && !self.by_turns {
        if left == 0 && rest.len() == 0 {
        if let Some((f, args)) = self.terms.app(t)
        if let Some(n) = self.terms.nat(t) {
        if let Some(numeral) = self.fold(c, fields) {
        if matches!(on.tag(), Tag::Con0 | Tag::Con | Tag::Nat) {
        if mode != Mode::Direct {
        if mode == Mode::Direct {
        if rec.doms == 0 && rec.indices.is_empty() {
        if self.calls.len() < self.outer_calls + AT_ONCE {
        if self.cell(key) == Val::NONE {
        if self.cell(v) == Val::NONE {
        if self.keeps_folded
        if self.keeps_folded && rec.doms > 0 && self.kind(cases) == Kind::Cases {
        if self.keeps_folded && self.to_call(self.get(env, x + 1)).waits() {
        if self.kind(cases) == Kind::Cases {
        if self.older == 0 {
        if self.pending.len() > cells || self.calls.len() > self.outer_calls {
        if self.stepped(v).get() != Val::NONE.0 {
        if self.unrolling == 0 {
        if sort == ARGUMENT {
        if sort == CASES {
        if sort >= ARGUMENT || self.unrolling == UNROLLED {
        if takes == fields.len() {
        if v.stale() { self.force_again(v) } else { v }
        if v.stale() { self.open_again(v) } else { v }
        if v.tag() != Tag::Cell || self.kind(v) != Kind::Thunk {
        indices: Run<'h>,
        info: &'h ConInfo,
        k: usize,
        kind: Kind,
        last.is_some_and(|v| matches!(v.tag(), Tag::Nat | Tag::Con0))
        last.or_else(|| self.pending.get(cells..)?.iter().rev().find_map(call))
        let (cases, mark) = (self.open(cases), self.sp);
        let (cases, mark) = (self.open(cases), self.sp);
        let (cases, sort) = self.get(env, x).as_unmade().expect("not made");
        let (cases, sort) = self.get(env, x).as_unmade()?;
        let (cells, calls, trial) = (
        let (cost, (at, last)) = (now - began, self.last_kept);
        let (data, mark) = (self.data(d), self.sp);
        let (env, f, lams, inner) = match text_of.map(|(env, f)| (env, f, self.terms.lams(f))) {
        let (f, args) = self.terms.app(t)?;
        let (header, parts) = (self.header(frame), self.words_of(frame));
        let (how, reading) = ((self.lazily, self.by_turns), self.reading.mark());
        let (inner, texts) = match args {
        let (kind, it) = self.recurring?;
        let (mark, cells, began) = (self.sp, self.pending.len(), self.meter.spent());
        let (mark, first) = (self.sp, self.pending.len());
        let (mut from, mut run) = (v, 0);
        let (mut work, mut needed) = (TRIAL, 0);
        let (on, mark) = (self.force(self.get(env, x + 1)), self.sp);
        let (on, rest) = (self.open(on), args.split(indices + 1).1);
        let (parts, Some(sort)) = (self.parts(part), sort) else {
        let (sort, indices, shared) = self.terms.cases(head).expect("cases");
        let all = front.into_iter().chain(parts.from(2).iter());
        let Args::Terms(env, ts) = args else {
        let below =
        let call = |&v: &Val| Some((self.kind(v), self.aux(v))).filter(|it| it.0 == Kind::Call);
        let cases = self.close(Kind::Cases, env, head);
        let dear = head % KEPT == IN_VAIN;
        let ends_it = |limit: &Limit| match limit {
        let env = Env {
        let env = self.frame(lv, fields.iter());
        let floor = self.floor;
        let form = self.drive(mode, |_| done(v));
        let forms = catch_unwind(AssertUnwindSafe(|| what(self)));
        let frames = (
        let front = [parts.get(0), Val::nat(sort.into())];
        let hash = words.fold(self.part(part, 0).0, mix);
        let head = self.heads.get(head_of(kind, aux));
        let header = self.header(v);
        let held = Lenv::of(self.part(v, 0)).held();
        let holds = |m: &mut Self, d: DefId| {
        let indices = self.values(args.split(indices).0);
        let info = || &self.data(row.data).info().cons[row.at as usize];
        let keep = cost >= WORTH[1] && (now.saturating_sub(at) >= WORTH[1] / 2 || cost >= 2 * last);
        let key = self.mk(Kind::Unrolled, 0, self.pushed(mark).iter());
        let known = self.cell(v);
        let last = self.calls.get(calls..)?.last().map(|it| (it.kind, it.aux));
        let last = std::iter::successors(Some(on), below).take(64).last();
        let lazily = self.lazily && (v.flags() & OPEN != 0 || !self.keeps_folded);
        let lowered = (meter.1 / 3).saturating_add(deep) < most;
        let lv = Lenv::of(self.part(part, 0));
        let mark = self.sp;
        let mark = self.sp;
        let meter = self.meter.mark();
        let mix = |h: u64, it: Val| (h.rotate_left(23) ^ it.0).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        let mode = if lazily { Mode::Eager } else { Mode::Direct };
        let most = self.meter.nests_no_more_than(deep);
        let mut all = Vec::from_iter(self.reads.bodies().map(DefId));
        let mut all = Vec::from_iter(self.reads.bodies().map(DefId));
        let mut f = f;
        let mut left = lams - row.takes;
        let mut thunk = Val::NONE;
        let mut turns = 0;
        let mut turns = 0;
        let names = |m: &mut Self, d: DefId| {
        let next = self.compute(v, Mode::Folded);
        let next = self.elim_on(sort, cases, indices, on, Args::NONE, Mode::Folded);
        let next = self.finish(next, self.folding());
        let next = self.replay_next(frame, on, Mode::Folded);
        let next = start(self);
        let next = start(self);
        let now = self.meter.spent();
        let on = match mode {
        let on = self.force(self.get(env, x + 1));
        let on = self.open(on);
        let outer = (self.base, self.floor, self.outer_calls, self.older);
        let part = (self.kind(cases) == Kind::ElimPart).then(|| self.by_its_arguments(cases));
        let part = if self.kind(cases) == Kind::Cases {
        let part = self.elim_part(cases, None);
        let rec = info.recs[k].as_ref().expect("a recursive field");
        let ring = self.ring_mark();
        let row = self.con_row(c);
        let Some((c, fields)) = self.as_con(on) else {
        let takes = row.takes as usize;
        let text_of = match shared {
        let v = if rec.doms > 0 {
        let v = if v.stale() && !function {
        let v = if v.tag() == Tag::Cell {
        let v = match self.get(env, x).as_unmade() {
        let v = self.drive_on(next, mode, function);
        let v = self.finish(next, Mode::Folded);
        let v = self.finish(next, self.folding());
        let v = self.force_once(v);
        let words = self.parts(part).from(2).iter();
        let x = self.terms.var(f)?;
        loop {
        loop {
        match *turns {
        match fields.is_empty() {
        match forms {
        match header.kind() {
        match self.keeps_folded {
        match self.kind(v) {
        match self.kind(v) {
        match self.terms.var(t) {
        match self.terms.var(t) {
        match v.tag() {
        match v.tag() {
        matches!(self.kind(cell), Kind::Thunk | Kind::Put) && self.cell(cell) == Val::NONE
        mode: Mode,
        mode: Mode,
        mode: Mode,
        mut cases: Val,
        mut rest: Args<'h>,
        next
        Ok(floor)
        on: Val,
        part.and_then(|it| Val(self.closed_values.get(it)).some())
        rest: Args<'h>,
        self.assert_kind(cases, |it| it == Kind::ElimPart);
        self.assert_kind(part, |it| it == Kind::ElimPart);
        self.beta(env, f, rest, mode)
        self.calls.truncate(self.outer_calls);
        self.cell(key)
        self.cell(v)
        self.cell(v) != Val::NONE || v.tag() != Tag::Cell && self.stepped(v).get() != 0
        self.drive(mode, |_| go(env, t))
        self.drive_to(mode, false, start)
        self.elim_on(sort, cases, indices, on, rest, mode)
        self.elim_on(sort, cases, Run::EMPTY, on, args, Mode::Direct)
        self.finish(next, mode)
        self.force_slow(v)
        self.frame(Lenv::NONE, [cases, on]);
        self.frame(lv, self.parts(part).from(2).to(data.params.len()).iter());
        self.iota(
        self.make(
        self.meter.enters();
        self.meter.leaves();
        self.meter.nests_at_most(most);
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.take_back(trial);
        self.meter.toll(6);
        self.peek_on(v, &mut 0)
        self.pending.truncate(cells);
        self.pending.truncate(first);
        self.push_unrolled(Args::Terms(env, args), 0);
        self.shallow_trial((work, u32::MAX), what).ok()
        self.slot(env.top - 1 - x as usize).set(v.0);
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.stepped(v).set(next.0);
        self.trial(work, |m| {
        self.unrolling += 1;
        self.unrolling -= 1;
        shared: Shared<'h>,
        Some(self.unroll(env, x, cases, sort, args))
        sort: u32,
        start: impl FnOnce(&mut Self) -> Next,
        text: Tm,
        v
        v
        v
        v
        v
        v
        v
        v
        v
        what: impl FnOnce(&mut Self) -> T,
        while v.stale() {
        while v.stale() {
        while v.stale() {
        while v.tag() == Tag::Cell && matches!(self.kind(v), Kind::Thunk | Kind::Moved | Kind::Put)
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
        }
        }
        }
        }
        }
        } else {
        } else {
        } else {
        } else {
        } else {
        })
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
    #[allow(clippy::too_many_arguments)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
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
    ) -> Next {
    ) -> Next {
    ) -> Result<T, bool> {
    ) -> Result<usize, Val> {
    ) -> Val {
    ) -> Val {
    /// `function`: or a call that is short of arguments.
    /// `head` is an eliminator at its shared arguments.
    /// A call in the last place of a direct run, whose key has been pushed from `from` on: what it came to if that
    /// A cell that stands for a value which no one has asked for yet.
    /// A definition that has been unfolded and whose body names `of`.
    /// A key for an `ElimPart` of any sort. (After a collision the kernel would refuse what a tactic has made of it.)
    /// A lazy run meets each argument anew, so a long one takes turns with a direct run, which computes arguments first
    /// A tactic follows a recursion to its end, so hypotheses at arguments are carried out once.
    /// A value that waits has been taken further.
    /// and remembers calls.
    /// Arguments of a recursion. One that applies a hypothesis would, as a thunk, be a new key at each call.
    /// Goes on until there is a head form, and gives it to all that waited for it.
    /// If `t` applies a hypothesis, and a trial is due and ends: its value, with calls folded.
    /// Is it a numeral, or a short run of constructors of one field that is seen to end?
    /// Of an `ElimPart` that was made for a hypothesis under `keeps_folded`: the `Cases` of which it came. Else the value itself.
    /// Of what was under way from these places of `pending` and `calls` on: the innermost call, or cases.
    /// One step toward the head form of a value that waits.
    /// Pushes the fields, each recursive one followed by its hypothesis.
    /// Solutions that come to each other on a face form a ring, so a long way through them is counted.
    /// The constructor and the fields of a head form, a literal too.
    /// The declaration and levels of a `Cases` or an `ElimPart`, and its arguments as an `ElimPart` of this sort.
    /// The definition that was recurring when the limit of nesting was last met: the innermost call, or the body that holds
    /// The elimination `frame`, made on `on` in place of its part 0.
    /// The eliminator at the recursive field `k`, put off.
    /// The eliminator of this sort at all its arguments.
    /// The head form by a direct run, if that takes no more than `work`.
    /// The head form of a term's value.
    /// The head form. A literal stays as it is: `peel` takes a constructor off it.
    /// the innermost cases.
    /// The method of constructor `c` at its fields and hypotheses. `cases` is `NONE` until it is made from `text`.
    /// The same, which also ends where it nests so deep. Err: whether it ended there.
    /// The value that a thunk stands for, folded; any other value as it is.
    /// Through the blanks that have been solved; nothing is unfolded. A long run of steps that count nothing is gone once.
    /// was kept, else where the key lies now.
    /// What a thunk's text gives, which may be put off in its turn; any other value opened.
    /// What an evaluation gives, if it takes no more than so much work. What was finished on the way stays in its cells.
    /// What has not been made for the variable `x`, at arguments, in a direct run.
    /// What is not in the last place: a function that awaits further arguments.
    /// What it has been taken to: as a whole, and by one step.
    /// What waits, taken further: by one unfolding if `mode` is `Folded`.
    aux: u32,
    began: u64,
    flags: u64,
    fn by_its_arguments(&self, part: Val) -> [u64; 2] {
    fn compute(&mut self, v: Val, mode: Mode) -> Next {
    fn drive(&mut self, mode: Mode, start: impl FnOnce(&mut Self) -> Next) -> Val {
    fn drive_on(&mut self, mut next: Next, mode: Mode, function: bool) -> Val {
    fn drive_text(&mut self, env: Env, t: Tm, mode: Mode) -> Val {
    fn drive_to(
    fn ends(&self, on: Val) -> bool {
    fn folding(&self) -> Mode {
    fn force_again(&mut self, mut v: Val) -> Val {
    fn force_by_turns(&mut self, v: Val) -> Val {
    fn force_once(&mut self, v: Val) -> Val {
    fn force_slow(&mut self, v: Val) -> Val {
    fn hand_out(&mut self, v: Val, cells: usize, began: u64) {
    fn head_slow(&mut self, env: Env, t: Tm, mode: Mode) -> Val {
    fn head_unmade(&mut self, env: Env, x: u32, mode: Mode) -> Val {
    fn hypothesis(
    fn iota(
    fn one_more_turn(&mut self, turns: &mut u32) {
    fn open_again(&mut self, mut v: Val) -> Val {
    fn peek_on(&mut self, mut v: Val, turns: &mut u32) -> Val {
    fn push_unrolled(&mut self, args: Args<'h>, mut strict: u32) {
    fn replay_next(&mut self, frame: Val, on: Val, mode: Mode) -> Next {
    fn unroll(&mut self, env: Env, x: u32, cases: Val, sort: u32, args: &'h [Tm]) -> Val {
    from: usize,
    kind: Kind,
    pub fn as_con(&mut self, v: Val) -> Option<(ConId, Run<'h>)> {
    pub fn cases_as_written(&self, cases: Val) -> Val {
    pub fn con(&mut self, c: ConId, fields: Run<'h>) -> Val {
    pub fn elim(&mut self, sort: u32, cases: Val, indices: Run<'h>, on: Val) -> Val {
    pub fn elim_part(&mut self, cases: Val, sort: Option<u32>) -> Val {
    pub fn force(&mut self, v: Val) -> Val {
    pub fn force_directly(&mut self, v: Val, work: u64) -> Option<Val> {
    pub fn is_put_off(&self, cell: Val) -> bool {
    pub fn open(&mut self, v: Val) -> Val {
    pub fn peek(&mut self, v: Val) -> Val {
    pub fn push_fields(&mut self, cases: Val, d: DataId, info: &'h ConInfo, fields: Run<'h>) {
    pub fn recurred_in(&mut self) -> Option<DefId> {
    pub fn replay(&mut self, frame: Val, on: Val) -> Val {
    pub fn step(&mut self, v: Val) -> Val {
    pub fn taken_to(&self, v: Val) -> [Val; 2] {
    pub fn uncover(&mut self, v: Val) -> Val {
    pub fn unfolded_to(&mut self, of: DefId) -> Option<DefId> {
    pub fn was_asked(&self, v: Val) -> bool {
    pub(crate) fn awaits_more(&mut self, v: Val) -> bool {
    pub(crate) fn begin_call(
    pub(crate) fn elim_on(
    pub(crate) fn elim_text(&mut self, env: Env, head: Tm, args: Args<'h>, mode: Mode) -> Next {
    pub(crate) fn head(&mut self, env: Env, t: Tm, mode: Mode) -> Val {
    pub(crate) fn inner(&mut self, mode: Mode, start: impl FnOnce(&mut Self) -> Next) -> Val {
    pub(crate) fn open_cell(&mut self, mut v: Val) -> Val {
    pub(crate) fn recur(&mut self, env: Env, x: u32, args: Args<'h>) -> Next {
    pub(crate) fn shallow_trial<T>(
    pub(crate) fn trial<T>(&mut self, work: u64, what: impl FnOnce(&mut Self) -> T) -> Option<T> {
    pub(crate) fn under_way(&self, [cells, calls]: [usize; 2]) -> Option<(Kind, u32)> {
    pub(crate) fn unrolled(&mut self, env: Env, t: Tm) -> Option<Val> {
    Text(Env, &'h [Tm]),
    to: usize,
    Values(Run<'h>),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Head forms: forcing what waits, one step of unfolding, and the eliminator's rule at constructors.
/// A call under way in a direct run, for which no object has been made. Its key lies on the stack.
/// An eliminator's parameters, motives and methods: a text in its environment, or values.
/// And how much work that may take at first.
/// Every 32 calls remembered in vain double the first, up to the second.
/// How many calls, each in the last place of the one before, may be remembered.
/// How many hypotheses are carried out one inside the other, before it is known that they are needed.
/// In `heads`, above their count: such a call has been remembered.
/// The work from which a call's head form is remembered, and from which it is kept until the task ends.
const AT_ONCE: usize = 8;
const IN_VAIN: u64 = 6 * 32;
const REMEMBERED: u64 = 2 * KEPT;
const TRIAL: u64 = 1 << 13;
const UNROLLED: u32 = 1 << 17;
const WORTH: [u64; 2] = [32, 2048];
enum Shared<'h> {
impl<'h> Machine<'h> {
pub(crate) struct Activation {
use crate::data::{ConInfo, any_node};
use crate::eval::{Args, Mode, Next, done, go};
use crate::globals::{ConId, DataId, DefId};
use crate::hash::Set;
use crate::limit::Limit;
use crate::machine::{KEPT, Machine, head_of};
use crate::native::arity;
use crate::term::{Name, Node, Tm};
use crate::value::*;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
}
}
}
