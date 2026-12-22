





























































                        (1..len).for_each(|k| all[k].set(all[k + row.needs()].get()));
                        .at(at + 2)
                        .find(|&x| !self.at_hand(x).is_some_and(Self::is_literal)),
                        .set(u64::from(self.aux(r)) << 32 | k as u64);
                        _ => self.later(env, t),
                        all[0].set(f.0);
                        EVAL => self.eval(env, t),
                        if reads { SYM } else { 0 },
                        Kind::Thunk,
                        let all = &self.memory().all()[self.r.floor + RECORD..];
                        let f = self.call(d, lv, args.to(row.needs()));
                        let len = self.lay_parts(v, self.r.floor + RECORD) - row.needs();
                        parts,
                        return go(self, 2, 0);
                        return self.fixed(APPLIED, Val::nat(len as u64).0);
                        self.open_body(row, lv.held());
                        self.update(v);
                        t.0,
                        Tag::Cell,
                    (self.part(r, k), 2)
                    )
                    .0
                    .arity_of(Kind::ElimPart, header.aux(), self.part(f, 1))
                    // what the body makes of the arguments that it binds is shared
                    0
                    _ => (kind == Kind::Put || v.tag() == Tag::Flex).then_some(on),
                    _ => 0,
                    _ => self.at_literals(op, d, lv, first, second),
                    _ if !literal(second) || !literal(first) && first.tag() != Tag::Call => {
                    _ if op == MOD => self.digits(op, d, lv, first, second),
                    assert!(at == 0);
                    Equal if row.op == 0 && row.takes > 0 => self.hot(Entry::Body, d.0, lv, 0),
                    Greater if self.unfolds(row, lv.held()) => {
                    Kind::Op => (self.parts(v).from(1).iter())
                    let all = self.terms.labels(Labels(self.aux(r)));
                    let env = self.lay(t, false, Lenv::of(lv), |m, k, _| part(m, k));
                    let k = all.iter().position(|l| l.0 == w(1) as u32);
                    let k = k.expect("a field");
                    let parts = [lv].into_iter().chain(parts);
                    let parts = Vec::from_iter((0..n).map(|k| part(self, k)));
                    let reads = self.terms.flags(t) & term::SYM != 0;
                    match how {
                    None => 0,
                    QUOTIENT => self.quotient(op, d, lv, first, second),
                    return go(self, 1, 0);
                    return self.fixed(CHOSEN, Val::nat(2).0);
                    return Val(fp[0].get());
                    self.forced_by_held(x(self, w(1)), (w(1) >> 32) as usize)
                    self.make(
                    self.meter.tick(k as u64 / 64);
                    self.slot(self.r.floor + RECORD + 1).set(on.0);
                    self.slot(self.r.floor + RECORD).set(second.0);
                    self.text
                    self.text.at(at + 3).set(w(3) + (1 << 48));
                    self.update(v);
                    Some(x) => return self.once_known(x, LOOK, v.0, 1),
                    SOON => return pc.on(2),
                    }
                    }
                    }
                $(i if i == NATIVE + native::$op as u64 => self.native(native::$op, pc, fp),)*
                && header.len() + len - 2 == row.takes.into()
                && k < len
                && let entry @ 1.. = self.hot(Entry::Body, header.aux(), lv, 0) =>
                && let k = wants + 2 - header.len()
                && let wants = self
                && row.op == 0
                && self.at_hand(Val(all[k].get())).is_none() =>
                (answer, 4)
                (self.call(d, lv, self.pushed(to)), 2 + pairs)
                (self.con(ConId(w(1) as u32), self.pushed(to)), 1)
                (self.r.floor, self.r.once) = ((below >> 32) as usize, began >> 12 & 15);
                (self.try_unroll(w(1) as u32, to, due), 1 + pairs)
                (v, 1)
                (v, 2 + pairs)
                (v, 2 + pairs)
                .filter(|it| len >= it.1 + 2)
                .map(|it| (f, Val(all[1 + it.1].get()), 2 + it.1)),
                0 => {
                _ => (self.proj(first, Name(w(1) as u32)), 2),
                _ => 0,
                _ => self.other(pc, fp),
                _ if i == PROJ => (self.mk_frame(Kind::Proj, w(1) as u32, first, []), 2),
                all[0].set(cases.0);
                all[1].set(on.0);
                APPLY => self.applied((fp[0].get() >> 1) as usize),
                CALL => self.call_body(pc, fp),
                CASE => self.case(pc, fp),
                CHOOSE => self.chosen((fp[0].get() >> 1) as usize),
                ENTER => self.enter_function(pc, fp),
                false => (from..len).for_each(one),
                FORCE => self.force_operand(pc, fp),
                GIVE => self.give(self.operand(fp, pc.a())),
                HYP => self.hyp(pc, fp),
                if w(3) >> 56 == 0 && self.strict_in_cases(t, Lenv::of(Val(w(4))), further).1 {
                JUMP => self.jump(pc, fp),
                let (cases, k) = (x(self, w(1)), (w(1) >> 32) as usize);
                let (d, args) = (DefId(header.aux()), self.parts(v).from(1));
                let (d, lv) = (DefId(w(1) as u32), Lenv::of(Val(w(2))));
                let (d, lv) = (DefId(w(3) as u32), Lenv::of(Val(w(4))));
                let (it, own) = (Header(w(1)), Val(w(2)));
                let (k, held) = self.select(w(1), first);
                let (op, d, lv) = ((i - NATIVE) as u8, DefId(w(3) as u32), Lenv::of(Val(w(4))));
                let (t, further) = (Tm(w(3) as u32), (w(3) >> 32 & 0xffff) as usize);
                let (t, how, lv) = (Tm(w(1) as u32), w(1) >> 32, Val(w(2)));
                let answer = match w(1) >> 32 & 255 {
                let answer = self.at_literals(COMPARE, d, lv, first, x(self, w(1)));
                let due = self.recurs_at(x(self, w(1) >> 32));
                let first = match kind {
                let fp = mem.from(first as u32 as usize >> 2);
                let info = &self.g.data(row.data).info().cons[row.at as usize];
                let k = answer.payload() - self.def_row(d).answer(Less).payload();
                let k = strict.trailing_zeros().min(8) as usize;
                let known = go(self, 2, 0);
                let len = self.lay_parts(v, self.r.floor + RECORD);
                let len = shift(1, header.len());
                let len = shift(from, 2);
                let parts = Vec::from_iter((0..n).map(|k| part(self, k)));
                let plain = |m: &Self, f: Val| f.tag() == Tag::Lam && !m.is_line_of_values(f);
                let row = self.con_row(ConId(self.aux(first)));
                let row = self.def_row(d);
                let second = x(self, w(1));
                let strict = if sure {
                let sure = self.ends(first) && self.recurs_at(first);
                let target = self.target(entry + 3, 0, above + len);
                let v = if how > LATER && plain(self, part(self, (how - LATER - 1) as usize)) {
                let v = self.hypothesis(cases, row.data, info, self.parts(first), k);
                let v = self.make(it.kind(), own.tag(), it.aux(), own.flags(), parts);
                MAKE => self.object(pc, fp),
                match args.len().cmp(&row.needs()) {
                match first.filter(|&x| self.at_hand(x).is_none()) {
                None => return self.once_known(on, LOOK, v.0, 1),
                NUMERAL | ENDS => self.numeral(pc, fp),
                ORDER => self.compare(pc, fp),
                pc.on(n.div_ceil(2).wrapping_add(3)),
                PROJ | PICK => self.field(pc, fp),
                record[0].set(v.0);
                record[0].set(v.0);
                RECUR => self.recur(pc, fp),
                return (0, record);
                return (code_of(first), fp);
                return go(self, 2 + k, k);
                return go(self, 2 + k, k);
                return go(self, 5 + k, k);
                return known;
                return self.begun(entry, target, len);
                return self.chosen(len);
                return self.enter_function(pc, fp);
                return self.fixed(APPLIED, Val::nat(len as u64).0);
                return self.once_known(x, APPLIED, again, RECORD + len);
                return Val::NONE;
                return Val::NONE;
                self.lay_parts(f, above);
                self.memory().place(fp),
                self.push(first);
                self.push(held);
                self.set_cell(Val(last), v);
                self.sp = self.lay_out(pc, fp, 2, 0) + n;
                self.sp = self.lay_out(pc, fp, 3, 0) + n;
                self.text.at(at + 1).set(w(2));
                self.text.at(at).set(JUMP);
                self.update(v);
                self.worth_it(first == UPDATE, last, v, cost);
                Some((self.part(f, 1), self.part(f, 0), 1))
                Some(on) if built(on) => {
                Some(r) if r.tag() == Tag::Rec => {
                true => (from..len).rev().for_each(one),
                Val(all[k].get())
                }
                }
                }
                }
                }
                }
                } else {
                } else {
                };
                };
                };
                };
            && let entry @ 1.. = self.hot(Entry::Closure, header.aux(), lv, len - 1)
            (at, fp) = natives!(ADD MUL SUB DIV MOD POW MIN MAX AND OR XOR SHL SHR);
            (entry, n.into()),
            (self.aux(v), v.0)
            (self.r.floor, self.r.once) = (above.wrapping_add(len), self.r.once + 1);
            (self.r.floor, self.r.once) = (above.wrapping_add(n.into()), 1);
            (self.w(pc, 1) >> 32) as usize,
            (suc.wrapping_sub(u32::from(v.0 == 1)), v.0.wrapping_sub(2))
            (v.payload() as u32, v.0)
            );
            ..0x1_0000_0000 => self.other(pc, fp),
            .memory()
            .min((self.w(pc, 1) >> 32) as u32) as u16;
            .place(fp)
            .wrapping_add(usize::from(pc.to()) + past);
            .wrapping_sub(self.w(pc, 1) as u32)
            // (one in 64 is looked for all the same: a find begins the count again)
            // what eval.rs would force first
            0
            0 => kept < 3 * AT_ONCE || matches!(below & 3, RETURN | BASE),
            _ => (u32::MAX, v),
            _ => None,
            _ => None,
            _ => return self.by_rule(f, None, above + 1),
            _ => self.between(from, from + len).iter(),
            _ => self.lay_parts(v, self.r.floor),
            _ => self.other(pc, fp),
            _ => self.set_cell(v, came),
            _ => {
            _ if !thunk => {}
            _ if cfg!(antt_plain_way) => 0,
            _ if cost < WORTH[1] => false,
            _ if f.waits() && takes.is_none_or(|row| header.len() > row.needs()) => f,
            _ if header.kind() == Kind::ElimPart
            _ if let Some(row) = takes
            above.wrapping_sub(RECORD),
            c.wrapping_sub(cons as u32).min((cons >> 32) as u32) as usize,
            CASE => {
            code_of(target)
            ENDS if self.ends(first) => return pc.on(2),
            FOLD => {
            fp[usize::from(pc.to())].set(known.0);
            frame[usize::from(first)].set(known.0);
            Header(self.text.at(entry + 1).get() & !SYM),
            HELD => {
            held,
            HYP_OF => {
            i @ (PROJ | PICK) => match self.at_hand(first) {
            i @ NATIVE.. => {
            if !dear {
            if first & 3 == RETURN {
            if first == UPDATE && cost < WORTH[1] {
            if passed >> 58 != 0 {
            if self.w(pc, 2) == u64::MAX {
            kind => {
            kind @ (Kind::App | Kind::Put) if kind == Kind::App || header.aux() == 0 => {
            Kind::Call => Some(self.def_row(DefId(header.aux()))),
            Kind::Call => {
            Kind::Cases => (self.terms.cases(Tm(header.aux())))
            Kind::Elim if f.waits() && self.kind(self.part(f, 1)) == Kind::Cases => {
            Kind::Elim if self.kind(second) == Kind::Cases => match self.at_hand(on) {
            Kind::Thunk => 1,
            Kind::Thunk => self.hot(Entry::Thunk, header.aux(), lv, 0),
            len + to - from
            let (next, at) = (
            let [first, below, began, last] = [0, 1, 2, 3].map(|k| record[k].get());
            let at = self.memory().place(fp);
            let cost = (began >> 16).wrapping_sub(self.meter.left()) % (1 << 48);
            let data = self.at_hand(v).filter(|&v| built(v));
            let first = self.text.at(entry + 2).get() as u16;
            let one = |k: usize| all[k + to - from].set(all[k].get());
            let passed = state.wrapping_add(1 << 58);
            let pc = At(at, text.at(at).get());
            let record = mem.from(self.r.wp);
            let Some(known) = self.at_hand(x) else {
            let target = m.target(at + word, k, m.sp);
            let target = self.target(entry + 3, 0, above + len);
            let target = self.target(pc.on(2), 0, live);
            let worth = || cost >> (self.text.at(last as usize).get() % KEPT / 32) >= WORTH[0];
            let x = Val(frame[usize::from(first)].get());
            macro_rules! natives { ($($op:ident)*) => { match pc.1 & 255 {
            MAKE => {
            match from < to {
            mem.place(fp),
            mem.place(fp).wrapping_add(pc.to().into()),
            next,
            next.1[usize::from(pc.a() as u16)].set(held.0);
            None => self.apply_now(f, args, Mode::Eager),
            NUMERAL | ENDS | RECURS | JUMP => return go(self, 1, 0),
            ORDER => return go(self, 2, 0),
            ORDER if literal(first) && literal(x(self, w(1))) => {
            pc.a() as u16,
            pc.on(n.div_ceil(2).wrapping_add(at)),
            RECURS if self.ends(first) && self.recurs_at(first) => {
            return (code_of(target), fp);
            return (code_of(target), fp);
            return (next, fp);
            return (pc.on(2), fp);
            return self.begun(entry, target, len);
            return self.begun(entry, target, n.into());
            return self.by_rule(cases, Some(on), above + 2);
            return self.compute_here(pc, fp, v);
            return self.fixed(GIVEN, known.0);
            return self.give(v);
            return self.other(pc, fp);
            return self.other(pc, fp);
            return self.put(self.part(r, seen as u32 as usize), pc, 3, fp);
            return self.remember(self.r.wp, last as usize, cost, v);
            return self.stepped_on(v);
            return Val::NONE;
            self.down(above, n);
            self.down(above, n);
            self.keep(v, cost);
            self.keep_some(record, key, cost);
            self.last_kept = (now, cost, if now == at { kept + 1 } else { 0 });
            self.lay_out(pc, fp, at, RECORD),
            self.lower(at, k as u32);
            self.memory(),
            self.outermost = Some((v, cost));
            self.part(Val(slot), (x / (4 * MOST_SLOTS)) as usize)
            self.peeled(v)
            self.r.wp = below as u32 as usize;
            self.record(self.r.floor, MEMO, len, entry as u64);
            self.ret(next, at, above.wrapping_sub(2 * RECORD), (0, 0));
            self.ret(pc.on(1), at, at.wrapping_add(pc.to().into()), (0, 0));
            self.slot(from + k).set(data.unwrap_or(v).0);
            self.sp = live;
            self.text.at(entry + 2).get(),
            self.text.at(entry),
            self.text.at(entry).get()
            self.text.at(entry).set(passed);
            self.tick();
            self.update(v);
            since => since >= WORTH[1] / 2 || cost >= 2 * last,
            Some(((_, on, _), None)) => on,
            Some(((cases, _, from), Some(on))) if built(on) && (from > 1 || self.recurs_at(on)) => {
            Some(n) if p & q & 1 == 1 => self.put(Val(n << 1 | 1), pc, (word >> 40) as u16, fp),
            Some(on) => self.elim_on(0, f, Run::EMPTY, on, args, Mode::Eager),
            state.set(state.get() | KEPT);
            SUC => {
            Tag::Cell => self.update(v),
            Tag::Con => (self.aux(v), v),
            Tag::Con if self.aux(v) == self.zero.0 + 1 => (self.zero.0 + 1, self.part(v, 0)),
            Tag::Con0 => (v.payload() as u32, v),
            Tag::Nat => (self.zero.0 + u32::from(v.0 != 1), Val(v.0.wrapping_sub(2))),
            Tag::Nat | Tag::Con0 => self.key(from, len).iter(),
            target => (code_of(target), fp),
            UNROLL => {
            v
            Val(self.text.at((x >> 2) as usize).get())
            Val(slot)
            Val::NONE
            x(self, n as u64)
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
            } else if first == BASE {
            } else if first == UPDATE || last != 0 && worth() {
            } } }
            },
            },
            };
        !cfg!(antt_plain_way) && (cfg!(antt_lower_at_once) || self.meter.spent() >= WARM / part)
        (
        (0..len).for_each(|k| self.slot(to + k).set(self.part(v, k).0));
        (0..n).for_each(|k| on(to, k).set(on(from, k).get()));
        (0..pc.a() as u16).for_each(|k| to[usize::from(k)].set(self.operand(fp, half(xs, k)).0));
        (code_of(target), fp)
        (code_of(target), mem.from(above))
        (code_of(target), self.memory().from(above))
        (code_of(target), self.memory().from(self.r.floor))
        (k, floor)
        (next, fp)
        (pc.on(size), fp)
        (self.1 >> 16) as u16
        (self.1 >> 32) as u32
        (self.r.floor, self.r.once) = (at.wrapping_add(RECORD), 0);
        (self.r.wp, self.r.floor, self.r.once) = (mark, mark + RECORD, 0);
        (self.sp, self.r) = (mark, outer);
        )
        );
        );
        );
        );
        );
        // (a result that is one word holds no cell)
        // a thunk keeps the folded form, unless that is another thunk
        // cases, what they look at, and the place of the first argument after that
        // the places from `from` on, moved to begin at `to`
        assert!((k as u64) < cons >> 32);
        at + 1 + size
        con.is_some_and(|(c, fields)| self.con_row(c).takes as usize > fields.len())
        first
        floor[0].set(v);
        for (k, v) in key.iter().enumerate().filter(|it| it.1.waits()) {
        fp[usize::from(pc.to())].set(held);
        fp[usize::from(pc.to())].set(v.0);
        frame[0].set(f.0);
        head
        if !of_cell {
        if !pc.last() {
        if !thunk {
        if cost >= WORTH[1] {
        if entry != 0 && self.r.once < AT_ONCE {
        if entry != 0 {
        if entry == 0 {
        if entry == 0 {
        if header.kind() == Kind::Clo
        if k as u64 == cons >> 32 {
        if keep {
        if known != Val::NONE {
        if known != Val::NONE {
        if n >> 14 != 0 {
        if next.0 as u64 == target >> 32 {
        if p & q & 1 == 1 && target >> 32 != 0 {
        if pc.last() {
        if pc.last() {
        if pc.last() {
        if r.0 & 31 == Tag::Rec as u64 && u64::from(self.aux(r)) == seen >> 32 {
        if self.text.at(at).get() >> 32 == 0 {
        if state & if dear { KEPT } else { KEPT | REMEMBERED } == 0 {
        if target >> 32 == 0 || !plain && v.0 & 1 == 0 {
        if v.0 & 1 == 1 || v.0 & 31 == Tag::Lit as u64 {
        if v.waits() {
        if x & 3 == 1 {
        key
        known
        len
        let (at, to) = (pc.0, mem.place(fp) + usize::from(pc.to()));
        let (c, held) = if v.0 & 31 == Tag::Con as u64 {
        let (c, held) = match v.tag() {
        let (cases, on) = (Val(self.slot(above).get()), Val(self.slot(above + 1).get()));
        let (cons, live) = (
        let (entry, next) = (
        let (frame, again) = (self.memory().from(above), (len as u64) << 1 | 1);
        let (from, flags) = (record + RECORD, self.text.at(entry + 1).get() & SYM);
        let (head, key) = (Header(head), self.key(from, len));
        let (header, lv) = (self.header(f), Lenv::of(self.part(f, 0)));
        let (header, lv) = (self.header(f), Lenv::of(self.part(f, 0)));
        let (header, part) = (self.header(v), |k| self.part(v, k));
        let (k, held) = self.select(cons, on);
        let (k, held) = self.select(cons, self.operand(fp, (self.w(pc, 3) >> 32) as u32));
        let (made, size) = match w(0) & 255 {
        let (mark, outer) = (self.sp, self.r);
        let (mem, entry) = (self.memory(), self.w(pc, 1) as u32 as usize);
        let (mem, n, above) = (
        let (mem, to) = (self.memory(), self.r.floor.wrapping_add(RECORD));
        let (mem, w, n) = (self.memory(), |k| text.at(pc.on(k)).get(), pc.a() as usize);
        let (n, above) = (pc.a() as u16, self.lay_out(pc, fp, 3, 2 * RECORD));
        let (n, xs) = (pc.a(), self.text.from(pc.on(3)));
        let (now, (at, last, kept)) = (self.meter.spent(), self.last_kept);
        let (on, lv, second) = (part(0), Lenv::of(part(0)), part(1));
        let (pc, floor) = (self.fixed(k, v).0, self.r.floor);
        let (state, head) = (
        let (state, head) = (self.text.at(entry), self.text.at(entry + 1).get() & !SYM);
        let (v, suc) = (self.operand(fp, pc.a()), self.zero.0.wrapping_add(1));
        let (xs, to) = (self.text.from(pc.on(at)), self.memory().from(first));
        let [on, cases] = [pc.a(), self.w(pc, 1) as u32].map(|x| self.operand(fp, x));
        let [p, q] = [pc.a(), self.w(pc, 1) as u32].map(|x| self.operand(fp, x).0);
        let [p, q] = [pc.a(), word as u32].map(|x| self.operand(fp, x).0);
        let above = self.r.floor + RECORD;
        let above = self.r.floor + RECORD;
        let above = self.r.floor.wrapping_add(RECORD);
        let above = self.r.floor.wrapping_add(RECORD);
        let all = &self.memory().all()[above..];
        let args = Args::Values(self.between(from, self.sp));
        let below = self.slot(self.slot(record + 1).get() as u32 as usize).get();
        let came = self.finish(step, Mode::Eager);
        let came = self.finish(step, Mode::Eager);
        let cases = match header.kind() {
        let con = if built(on) { self.as_con(on) } else { None };
        let cons = self.text.at(entry + 2).get();
        let counted = matches!(w(0) & 255, MAKE | FOLD | UNROLL | TREE | JUMP);
        let dear = state % KEPT == IN_VAIN;
        let entry = if target & 1 == 1 { entry } else { 0 };
        let entry = if target & 1 == 1 { entry } else { 0 };
        let entry = match header.kind() {
        let entry = self.hot(Entry::Cases, self.aux(cases), lv, len - 2);
        let f = self.furthest(Val(frame[0].get()));
        let first = (pc as u64) << 32 | (fp as u64) << 2 | RETURN;
        let first = if counted {
        let first = match cases.map(|it| (it, self.at_hand(it.1))) {
        let first = self
        let floor = self.memory().from(self.r.floor);
        let go = |m: &mut Self, word: usize, k: usize| {
        let head = self.steps(self.fixed(LOOK, v.0));
        let k = c
        let keep = match now - at {
        let key = match v.tag() {
        let key = self.between(from, from + len);
        let key = self.make(head.kind(), head.kind().tag(), head.aux(), flags, key);
        let known = self.recalled(entry, above, len);
        let known = self.recalled(entry, above, n.into());
        let known = self.result_of(head.kind(), head.aux(), key);
        let len = (self.slot(record + 2).get() & 0xfff) as usize;
        let len = self.header(v).len();
        let literal = |v: Val| matches!(v.tag(), Tag::Nat | Tag::Lit);
        let live = self.memory().place(fp).wrapping_add(pc.to().into());
        let lv = Lenv::of(self.part(cases, 0));
        let mem = self.memory();
        let n = match header.kind() {
        let next = self.called((pc, 3), fp, target);
        let next = self.seldom(pc, fp);
        let on = |at: usize, k: u16| mem.at(at.wrapping_add(k.into()));
        let pairs = n.div_ceil(2);
        let part = |m: &Self, k: usize| x(m, m.text.at(at + 3 + k / 2).get() >> (k % 2 * 32));
        let part = |m: &Self, k| m.operand(fp, half(xs, k));
        let plain = v.0 & 31 == Tag::Con0 as u64 || v.0 & 31 == Tag::Con as u64 && c != suc;
        let r = if r.waits() { self.cell(r) } else { r };
        let r = self.operand(fp, pc.a());
        let record = self.memory().from(at);
        let seen = self.w(pc, 2);
        let shift = |from: usize, to: usize| {
        let slot = fp[usize::from((x >> 2) as u16 % MOST_SLOTS as u16)].get();
        let Some(known) = self.at_hand(known).filter(|&v| v != Val::NONE) else {
        let state = if entry == 0 {
        let step = match on {
        let step = self.compute(v, Mode::Eager);
        let takes = match header.kind() {
        let target = self.target(entry + 3 + k, k, above + len);
        let target = self.target(entry + 3 + k, k, live);
        let target = self.target(entry + 3, 0, self.r.floor + n);
        let target = self.target(self.w(pc, 1) as u32 as usize + 3, 0, live);
        let target = self.w(pc, 5 + u16::from(p >= q) + u16::from(p > q));
        let target = self.w(pc, k.wrapping_add(2));
        let text = self.text;
        let text = self.text;
        let thunk = matches!(self.kind(v), Kind::Thunk | Kind::Moved | Kind::Put);
        let unmet = (state.get() % KEPT + 1).min(IN_VAIN);
        let v = if matches!(v.tag(), Tag::Lit | Tag::Imm) {
        let v = self.furthest(self.operand(fp, pc.a()));
        let v = self.make_of(self.w(pc, 1), self.w(pc, 2), n as u16, part);
        let v = self.mk_frame(Kind::Elim, (self.w(pc, 1) >> 32) as u32, on, [cases]);
        let v = self.operand(fp, pc.a());
        let word = self.w(pc, 1);
        let x = |m: &Self, x: u64| m.operand(fp, x as u32);
        loop {
        loop {
        match came.tag() {
        match self.w(pc, 1) {
        match short_answer(op, p >> 1, q >> 1) {
        mem.at(to).set(made.0);
        next
        record[0].set(first);
        record[1].set((self.r.floor as u64) << 32 | self.r.wp as u64);
        record[2].set(self.meter.left() << 16 | self.r.once << 12 | len as u64);
        record[3].set(last);
        self.0.wrapping_add(k.into())
        self.1 & 256 != 0
        self.applied(n.into())
        self.applied_other(f, len)
        self.begun(entry, target, len)
        self.called((pc, 2), fp, target)
        self.came_to(entry, above, len)
        self.fixed(LOOK, came.0)
        self.fixed(LOOK, came.0)
        self.fixed(LOOK, x.0)
        self.frame_room(above + len);
        self.frame_room(at);
        self.frame_room(to + len);
        self.keep_some(self.r.wp, Val(last), cost);
        self.look(v)
        self.meter.probe();
        self.meter.probe();
        self.once_known(first, APPLIED, Val::nat(len as u64).0, RECORD + len)
        self.other(pc, fp)
        self.other(pc, fp)
        self.other(pc, fp)
        self.put(v, pc, (n as u16).div_ceil(2) + 3, fp)
        self.put(v, pc, 1, fp)
        self.put(v, pc, 2, fp)
        self.r.floor = self.r.floor.wrapping_add(RECORD);
        self.r.wp = at;
        self.raise_sp(mark + RECORD);
        self.record(at, first, key.1, key.0 as u64);
        self.record(self.r.floor, UPDATE, 0, v.0);
        self.ret(
        self.ret(pc, floor, floor.wrapping_add(kept), (0, 0));
        self.set_cell(key, v);
        self.set_cell(Val(last), v);
        self.slot(above + len).set(held.0);
        self.slot(mark).set(BASE);
        self.slot(self.r.floor).set(v.0);
        self.sp = above + len;
        self.sp = above + len;
        self.sp = above.wrapping_add(len);
        self.sp = self.r.floor;
        self.sp = self.r.floor;
        self.sp = to;
        self.text.at(at).get()
        self.text.from(pc.0)[usize::from(k)].get()
        self.update(v);
        state.set(state.get() & (KEPT | REMEMBERED));
        state.set(state.get() & KEPT | REMEMBERED | unmet);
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
        } else if cost >= WORTH[1] {
        } else if v.0 & 1 == 1 {
        } else if x & 1 != 0 {
        } else {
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
    #[inline(always)]
    #[inline(always)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    (target >> 32) as usize
    (xs[usize::from(k / 2)].get() >> (k % 2 * 32)) as u32
    /// A call in the last place, which lies past the room of a record at the floor, is run unless its result is known.
    /// A call whose operands begin at word `at`.
    /// A step of a recursion is remembered with its arguments; else the function is found once.
    /// A target, lowered now if need be. `live`: the first free place.
    /// A value that waits, and whose cell is empty.
    /// An instruction that leaves the frame where it is.
    /// An operand, or how many follow.
    /// By eval.rs.
    /// Cases at a value, or a function, at the arguments from this place on: by eval.rs.
    /// Cases, a constructor's value and further arguments lie past the room of a record at the floor.
    /// frame has the data too, so the result is made of what the key holds.
    /// Has the task done this part of that work?
    /// If it is where it was last seen.
    /// Of the records that one result ends, the first few and the last; of a nest of calls that end one after the
    /// other, some and the outermost.
    /// So many words go from there past the room of a record at the floor.
    /// The cell is to keep the result.
    /// The constructor's place among those that `cons` names, or their number; and the object with its fields, or the field of `suc`.
    /// The head form of a value that waits.
    /// The key that lies there. A cell that has come to data gives way to it, so that keys meet; before the call the
    /// The operands from word `at` on go to the places from so far past `to` on; the first of these.
    /// The result goes to place `at`, and the code goes on in the frame.
    /// The result of the last record has cost much.
    /// The same of a function and its arguments.
    /// The same when x has its head form, with so many places kept from the floor on.
    /// Until place 0.
    /// What the call came to, if its entry (0: none) says to look and it is known.
    /// What the call with this key came to, if that is known.
    /// Word k of the fixed code, on this value at the floor.
    /// Word k of the instruction.
    floor: usize,
    fn a(self) -> u32 {
    fn applied(&mut self, len: usize) -> Out<'h> {
    fn applied_other(&mut self, f: Val, len: usize) -> Out<'h> {
    fn begun(&mut self, entry: usize, target: u64, len: usize) -> Out<'h> {
    fn by_rule(&mut self, f: Val, on: Option<Val>, from: usize) -> Out<'h> {
    fn call_body(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
    fn called(&mut self, (pc, at): (At, u16), fp: &'h Window, target: u64) -> Out<'h> {
    fn came_to(&mut self, entry: usize, from: usize, len: usize) -> Val {
    fn case(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
    fn chosen(&mut self, len: usize) -> Out<'h> {
    fn compare(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
    fn compute_here(&mut self, pc: At, fp: &'h Window, v: Val) -> Out<'h> {
    fn down(&self, from: usize, n: u16) {
    fn enter_function(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
    fn field(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
    fn fixed(&self, k: usize, v: u64) -> Out<'h> {
    fn force_operand(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
    fn give(&mut self, v: Val) -> Out<'h> {
    fn hyp(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
    fn jump(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
    fn keep_some(&mut self, record: usize, v: Val, cost: u64) {
    fn key(&mut self, from: usize, len: usize) -> Run<'h> {
    fn last(self) -> bool {
    fn lay_out(&self, pc: At, fp: &'h Window, at: u16, past: usize) -> usize {
    fn lay_parts(&mut self, v: Val, to: usize) -> usize {
    fn look(&mut self, v: Val) -> Out<'h> {
    fn native(&mut self, op: u8, pc: At, fp: &'h Window) -> Out<'h> {
    fn numeral(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
    fn object(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
    fn on(self, k: u16) -> usize {
    fn once_known(&mut self, x: Val, k: usize, v: u64, kept: usize) -> Out<'h> {
    fn operand(&self, fp: &'h Window, x: u32) -> Val {
    fn other(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
    fn put(&mut self, v: Val, pc: At, size: u16, fp: &'h Window) -> Out<'h> {
    fn recalled(&mut self, entry: usize, above: usize, len: usize) -> Val {
    fn record(&mut self, at: usize, first: u64, len: usize, last: u64) {
    fn recur(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
    fn remember(&mut self, record: usize, entry: usize, cost: u64, v: Val) {
    fn ret(&mut self, pc: usize, fp: usize, at: usize, key: (usize, usize)) {
    fn seldom(&mut self, pc: At, fp: &'h Window) -> usize {
    fn select(&mut self, cons: u64, v: Val) -> (usize, Val) {
    fn stepped_on(&mut self, v: Val) -> Out<'h> {
    fn steps(&mut self, (mut at, mut fp): Out<'h>) -> Val {
    fn target(&mut self, at: usize, k: usize, live: usize) -> u64 {
    fn to(self) -> u16 {
    fn update(&mut self, v: Val) {
    fn w(&self, pc: At, k: u16) -> u64 {
    fn worth_it(&mut self, of_cell: bool, last: u64, v: Val, cost: u64) {
    once: u64,
    pub(crate) fn execute(&mut self, v: Val) -> Val {
    pub(crate) fn recurs_at(&mut self, on: Val) -> bool {
    pub(crate) fn warm(&self, part: u64) -> bool {
    v.tag() <= Tag::Con
    wp: usize,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy, Default)]
#[inline(always)]
#[inline(always)]
// A record is four words: [place of code and frame to go on at, tag; `floor` and `wp` before it; the work left, `once`
// before it, the length of a key that lies just above; the entry that remembers that key or 0, or a cell].
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! `floor` lie the records, the frames to which they return and the keys that they may remember, and none of it is
//! frame with the operands of a call takes less. `sp` is set above all that is live before other code is called.
//! The machine that runs lowered code (code.rs) to a head form.
//! What waits for a result is a record on the stack; each names the one before, down to the run's first. Below
//! written but a record by its result, and a key by equal values. The stack has room for twice `MOST_SLOTS` words past the last record, and a
/// An instruction's place and first word.
/// Every 32 calls remembered in vain double the first, up to the second.
/// How many calls, each in the last place of the one before, may be remembered.
/// In an entry, above that count: such a call has been kept, or remembered.
/// The instructions. Each gives where to go on.
/// The k-th of the operands, which stand two a word.
/// The last record, where a call in the last place may lay its frame, and how many such calls in a row have records.
/// The places of the fixed code.
/// The work from which a call's head form is remembered, and from which it is kept until the item ends.
/// The work from which on a task is warm: it lowers texts sooner (code.rs `hot`).
/// Where to go on, and in which frame.
const APPLIED: usize = 3;
const AT_ONCE: u64 = 8;
const BASE: u64 = 3;
const CHOSEN: usize = 4;
const GIVEN: usize = 2;
const IN_VAIN: u64 = 6 * 32;
const KEPT: u64 = 1 << 8;
const LOOK: usize = 1;
const MEMO: u64 = 1;
const RECORD: usize = 4;
const REMEMBERED: u64 = 2 * KEPT;
const RETURN: u64 = 0;
const UPDATE: u64 = 2;
const WARM: u64 = 1 << 14;
const WORTH: [u64; 2] = [32, 2048];
fn built(v: Val) -> bool {
fn code_of(target: u64) -> usize {
fn half(xs: &Window, k: u16) -> u32 {
impl At {
impl<'h> Machine<'h> {
impl<'h> Machine<'h> {
pub struct Regs {
struct At(usize, u64);
type Out<'h> = (usize, &'h Window);
use crate::code::*;
use crate::eval::{Args, Mode};
use crate::globals::{ConId, DefId};
use crate::machine::Machine;
use crate::native::{self, COMPARE, MOD, short_answer};
use crate::raw::Window;
use crate::term::{self, Labels, Name, Tm};
use crate::value::*;
use std::cmp::Ordering::{Equal, Greater, Less};
}
}
}
}
}
}
}
