




































































































                + ((self.high - self.context) as u64).saturating_sub(FRAME)),
                .filter(|row| row.0[0] != 0)
                .into_iter()
                .then(|| self.in_tables(first, youngest, h, header, parts).ok())?
                [self.stack.all().len(), 1],
                bytes / 32 + FRAME,
                continue;
                Err(row) => row,
                false => {}
                let at = self.row(row.0);
                let bits = (4 * self.held + (2 << NEAR)).next_power_of_two().ilog2();
                limit(self.ends[1].1)
                Ok(known) => return new.moved_to(known),
                return Err(row);
                return Ok(at);
                self.context,
                self.far.add(self.kept.iter().copied());
                self.far.clear(bits.max(self.far.bits));
                self.far.grow();
                self.far.put(row, h, v.payload());
                self.held += 1;
                self.held = self.kept.len();
                self.kept.push(h & HASH | at as u64);
                self.pass_on_rows(end);
                self.rows[at] = row;
                true => self.hot.clear(FAR),
                true if self.hot.bits < FAR => self.hot.grow(),
                work.extend(self.parts(v).iter().filter(|p| p.offset() != 0));
            && parts.same(Run(&self.heap.all()[at..at + parts.len()]));
            && self.word(at - 1).get() == header.0
            (end, h, flags) = (end + 1, mix(h, p.0), flags | p.flags());
            (first & listed(h) != 0)
            (flags, youngest, unmade) = (0, 0, false);
            (h, flags, youngest) = (mix(h, p.0), flags | p.flags(), youngest.max(p.offset()));
            (h, flags, youngest) = (mix(h, p.0), flags | p.flags(), youngest.max(p.offset()));
            (IDLE, FAR)
            (self.shapes, self.epoch) = (Shapes::new(), 0);
            (USUAL, NEAR + 2)
            ),
            ..env
            ..env
            .enumerate()
            .for_each(|(k, v)| self.word(at + k).set(v.0));
            .iter()
            0
            8 * ((self.top + self.charged) as u64
            [] => return Val::nat(0),
            [n] if n.get() <= Val::MAX_NAT => return Val::nat(n.get()),
            _ => parts.iter().fold(0, |h, p| mix(h, p.0)),
            _ => {}
            _ if (self.bits, self.taken) == (bits, 0) => {}
            at = (at + 1) & last;
            bits: FIRST,
            born: 0,
            by: crate::hash::drawn(),
            charged: 0,
            closed_values: Exact::new(),
            code: 0,
            code: Cells::new((words / 16).clamp(1 << 17, STACK / 4))?,
            commit(&self.heap.all()[end..to]);
            committed: AHEAD,
            context,
            conv: crate::conv::State::default(),
            cp: 0,
            datas: Box::new([const { Cell::new(None) }; 256]),
            end(
            end(0, [self.heap.all().len(), 0], bytes / 8),
            ends: [(0, Limit::Memory); 2],
            entries: Grown::default(),
            epoch: 1,
            far,
            first.set(first.get() | h & BRIEF | at as u64);
            first.set(first.get() | listed(h));
            first: Vec::new(),
            for row in std::mem::replace(&mut self.rows, wider)
            g,
            Header(header),
            header,
            Header::new(Kind::Big, out.len(), 0),
            heap,
            heap: Cells::new(words)?,
            held: 0,
            high: context,
            hot,
            idle: 0,
            if header.len() >= WIDE {
            if it == 0 {
            if let Err(row) = self.find(&self.far, h, header, parts) {
            if let Some(at) = self.is(it, HASH, h, header, parts) {
            if of_use && self.far.bits < FAR {
            if own.replace(own.get() | LASTS) & LASTS != 0 || cfg!(antt_plain_way) {
            if self.near.full() {
            if to > self.ends[1].0 {
            if v.tag() != Tag::Lit {
            included: Exact::new(),
            joined: Exact::new(),
            kept: Grown::default(),
            Kind::Big => limbs_mixed(parts.0),
            last_kept: (0, 0, 0),
            let ahead = near.at(k + 16).get() >> (64 - far.bits);
            let before = self.paid[2];
            let each = 1 + self.terms.levels(args).len() / 16;
            let free = self.places(it).find(|&row| self.rows.at(row).get() == 0);
            let it = table.rows.at(row).get();
            let known = self.find(&self.far, h, header, parts).or(Err(near))?;
            let more = (to - self.paid[of]).next_multiple_of(1 << 16);
            let of_use = std::mem::take(&mut self.met) > others / 256;
            let own = self.first_over(v.payload());
            let p = part(self, k);
            let row = match self.in_tables(first.get(), youngest, h, header, parts) {
            let Some(v) = work.pop() else { break };
            let sp = self.sp;
            let to = (end + (end / 2).clamp(AHEAD / 16, AHEAD)).min(self.ends[0].0);
            let wider = filled(4 * self.rows.len(), ([0; N], 0));
            limit(end_of(self.stack.all().len(), STACK as u64))
            limit(end_of(self.text.all().len(), STACK as u64 / 4))
            limit(self.ends[0].1)
            limit(self.ends[0].1)
            literals: Exact::new(),
            loops: Exact::new(),
            lowered: Lowered::new(),
            marks: 0,
            match self.hot.full() {
            met: 0,
            meter: Meter::default(),
            mix(h, header),
            mix(h, header.0),
            most => (most, end_of(room, [1 << PLACE, STACK as u64][stack])),
            most if (most - from) as u64 > words => (from + words as usize, Limit::Bytes),
            most: FIRST,
            near,
            near.at(k).get()
            near.at(taken).set(row);
            new[usize::from(k)].set(p.0);
            new[usize::from(k)].set(p.0);
            Ok(known)
            ordered: Exact::new(),
            outermost: None,
            paid: [usize::MAX; 3],
            pen: Pen::default(),
            pending: Grown::default(),
            prefetch(far.rows.at(ahead as usize));
            r: Default::default(),
            reads: Reads::default(),
            ready: 0,
            records: Box::new([const { Cell::new(None) }; 256]),
            release(&self.stack.all()[FEW..self.entries.capacity().min(self.context)]);
            release(&table.rows.all()[1 << bits.min(table.most)..1 << table.most]);
            return new.moved_to(known);
            return self.find(&self.near, h, header, parts);
            return self.near.grow();
            return Val::NONE;
            rows => self.rows.all()[..rows].iter().for_each(|r| r.set(0)),
            rows if rows > MAX_ROWS => limit(Limit::Rows),
            rows if rows > self.rows.all().len() => limit(Limit::Memory),
            rows: [rows()?, rows()?, rows()?],
            rows: rows.room(),
            rows: vec![([0; N], 0); 64],
            scalars: Exact::new(),
            self.charge(self.paid[2] - before);
            self.clear();
            self.committed = to;
            self.datas.iter().for_each(|it| it.set(None));
            self.entries = Grown::default();
            self.far.clear(NEAR + 2);
            self.far.grow();
            self.heap_room(end);
            self.high = to;
            self.hot.put(row, h, known);
            self.idle.saturating_add(self.top)
            self.keep(v, cost);
            self.keep_one(v, cost);
            self.lasts(v);
            self.lasts(v);
            self.met += 1;
            self.meter.rent(more);
            self.meter.steps(),
            self.meter.tick(words as u64 / 64 * each as u64);
            self.meter.too_wide()
            self.meter.too_wide()
            self.more_room(end);
            self.near.put(row, h, at);
            self.paid[of] += more;
            self.pay_rent(1, to);
            self.pay_rent(2, bytes / 8);
            self.put(free.unwrap_or(1 << self.bits), it, (it & !HASH) as usize);
            self.raise_sp(from + 2 * MOST_SLOTS as usize);
            self.records.iter().for_each(|it| it.set(None));
            self.room_in_far();
            self.rows.fill(([0; N], 0));
            self.rows.shrink_to(256);
            self.rows.truncate(256);
            self.sp = sp;
            self.taken = 0;
            self.word(end).set(p.0);
            session: 1,
            shapes: Shapes::new(),
            sp: context,
            spans: Map::default(),
            stack,
            stack: Cells::new((words / 4).clamp(1 << 18, STACK))?,
            table.clear();
            table.clear(FIRST);
            table.most = bits.min(table.most);
            tags |= 1u32.wrapping_shl(p.0 as u32);
            tags |= 1u32.wrapping_shl(p.0 as u32);
            taken += 1;
            taken: 0,
            taken: 0,
            terms: &g.terms,
            text: memory.code.room(),
            top: 0,
            top: self.cp,
            top: self.sp,
            unmade |= p.as_unmade().is_some();
            unrolled: (0, 0),
            unrolling: 0,
            usize::from(like & 31 >= Tag::Pi as u64) + usize::from(like & 27 == Tag::Call as u64);
            usize::from(like & 31 >= Tag::Pi as u64) + usize::from(like & 27 == Tag::Call as u64);
            Val(flags).moved_to(at),
            Val::object(at, tag, flags),
            Val::object(at, Tag::Lit, 0),
            wide: Map::default(),
            youngest = youngest.max(p.offset());
            youngest,
            youngest,
            zero: ConId(u32::MAX - 1),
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
            } else {
            };
        #[cfg(antt_lower_at_once)]
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (
        (first..first + PATIENCE).map(move |row| row & last)
        (n, rest): (u16, impl Iterator<Item = Val>),
        (same && !cfg!(antt_plain_way)).then_some(at)
        (self.bits, self.taken, self.most) = (bits, 0, self.most.max(bits));
        (self.born, self.met, self.held, self.outermost) = (0, 0, 0, None);
        (self.find(&self.hot, h, header, parts)).or_else(|row| self.not_hot(row, h, header, parts))
        (self.high, self.unrolling, self.unrolled) = (self.context, 0, (0, 0));
        (self.ready, self.committed) = (0, words.min(self.committed));
        (self.top, self.sp, self.cp) = (0, self.context, 0);
        (self.top..at - 1).for_each(|cell| self.word(cell).set(0));
        (v.tag() >= Tag::Lit).then(|| self.kind(v))
        (words.iter().zip(at..)).for_each(|(&w, at)| self.text.at(at).set(w));
        )
        )
        )
        );
        ];
        all.iter().for_each(|word| word.set(0));
        assert!(!unmade);
        assert!((1 << 19..=1 << PLACE).contains(&(words as u64)));
        assert!(env.top == self.cp);
        assert!(env.top == self.sp);
        assert!(matches!(v.tag(), Tag::Call | Tag::Flex));
        assert!(self.kind_of(v).is_some_and(|kind| kinds.contains(&kind)));
        assert!(tags >> (Val::unmade(Val::NONE, 0).0 & 31) & 1 == 0);
        assert!(v.0 & 1 == 0 && v.0 & 31 >= Tag::Lit as u64, "an object");
        assert!(v.tag() >= Tag::Pi);
        at
        at
        aux: u32,
        aux: u32,
        Env {
        Env {
        Env { top: self.sp, lv }
        Err(1 << table.bits)
        Exact {
        first: u64,
        for (k, p) in (1..=n).zip(rest) {
        for _ in 0..=cost / 1024 {
        for it in rows {
        for k in 0..n {
        for p in parts {
        for row in self.near.all() {
        for row in table.places(h) {
        for table in [&mut self.far, &mut self.hot] {
        for table in [&mut self.joined, &mut self.included, &mut self.literals] {
        for table in [&mut self.near, &mut self.far, &mut self.hot] {
        front: Val,
        h: u64,
        Header(self.word(v.payload().wrapping_sub(1)).get())
        header: Header,
        header: Header,
        header: u64,
        heap.at(words - 2).set(HASH & !BRIEF | (words as u64 - 2));
        if ![&self.near, &self.hot, &self.far].into_iter().any(other) {
        if 2 * self.taken > self.rows.len() {
        if 2 * self.taken >= MAX_ROWS / 16 {
        if at + words.len() > self.text.all().len() {
        if bytes / 8 > self.paid[2] {
        if end > self.committed {
        if end > self.ends[0].0 {
        if end > self.ready {
        if first & !HASH == 0 {
        if first.get() & !HASH == 0 {
        if from + 2 * MOST_SLOTS as usize > self.high {
        if header.len() >= Header::MAX_PARTS - 1 {
        if len >= Header::MAX_PARTS {
        if let Some((v, cost)) = self.outermost.take() {
        if let Some((v, cost)) = self.outermost.take() {
        if self.cp + 1 >= self.context {
        if self.entries.capacity() > FEW {
        if self.epoch == u32::MAX {
        if self.far.bits < NEAR + 2 {
        if self.near.bits < NEAR {
        if self.taken > 0 {
        if self.top + words > self.ends[0].0 {
        if tag == Tag::Lit {
        if to > self.high {
        if to > self.paid[of] {
        if v.payload() < self.born {
        if words >= 64 {
        if youngest >= self.born || first & listed(h) == 0 {
        kept(v.flags(), to);
        kind: Kind,
        kind: Kind,
        known.map_or(Val::NONE, |at| Val(self.word(at - 3).get()))
        let (first, last) = ((h >> (64 - self.bits)) as usize, (1 << self.bits) - 1);
        let (h, header, parts) = (self.hash(v), self.header(v), self.parts(v));
        let (h, header, parts) = (self.hash(v), self.header(v), self.parts(v));
        let (header, new) = (
        let (header, parts) = (self.header(v), self.parts(v));
        let (heap, stack) = (memory.heap.room(), memory.stack.room());
        let (mut end, mut h, mut youngest, mut unmade) = (at, 0, 0, false);
        let (near, far, mut taken) = (self.near.rows, self.far, 0);
        let (new, mut h, mut flags, mut youngest) = (self.heap.from(at), 0, like, 0);
        let (new, mut h, mut flags, mut youngest) = (self.heap.from(at), mix(0, front.0), like, 0);
        let (words, bits) = if self.idle > IDLE {
        let (words, context) = (heap.all().len(), stack.all().len() / 16);
        let [near, far, hot] = memory.rows.each_ref().map(|rows| Table {
        let all = &self.heap.all()[self.top..self.top + n];
        let all = Vec::from_iter(self.all());
        let at = (row & !HASH) as usize;
        let at = new.payload();
        let at = self.code;
        let at = self.row(key);
        let at = self.top + 2 + cells;
        let at = self.top + 2;
        let at = self.top.wrapping_add(2 + cells);
        let at = self.top.wrapping_add(2 + cells);
        let at = self.top;
        let at = v.payload();
        let cells =
        let cells =
        let cells = usize::from(tag >= Tag::Pi) + usize::from(matches!(tag, Tag::Call | Tag::Flex));
        let each = key.into_iter().zip(self.by);
        let end = at + header.len();
        let end = |from: usize, [room, stack]: [usize; 2], words: u64| match room - 64 {
        let first = self.first_over(youngest).get();
        let first = self.first_over(youngest);
        let from = self.sp;
        let h = each.fold(0, |h: u64, (w, by)| h.wrapping_add(w.wrapping_mul(by)));
        let h = match header.kind() {
        let h = mix(parts.iter().fold(0, |h, p| mix(h, p.0)), header.0);
        let header = header | u64::from(n) << 8;
        let header = Header::new(kind, (end - at).min(Header::MAX_PARTS - 1), aux);
        let header = Header::new(kind, parts.len(), aux);
        let known = self.is(first, BRIEF, h, header, parts).or_else(|| {
        let last = self.rows.len() - 1;
        let made = self.terms.build(&mut self.pen).inst_level(l, args);
        let made = self.terms.build(&mut self.pen).inst_levels(ls, args);
        let made = self.terms.build(&mut self.pen).level_max(a, b);
        let made = tags >> (Val::unmade(Val::NONE, 0).0 & 31) & 1 == 0;
        let mut at = (crate::hash::spread(h) >> (last as u64).leading_zeros()) as usize;
        let mut tags = 0;
        let mut tags = 0;
        let mut work = vec![v];
        let needed = 4 * self.top > self.committed;
        let other = |it| (self.find(it, h, header, parts)).is_ok_and(|at| at != v.payload());
        let others = self.far.taken.saturating_sub(self.held);
        let out = &out[..out.iter().rposition(|w| w.get() != 0).map_or(0, |k| k + 1)];
        let out = &self.heap.all()[at..at + len];
        let parts = Run(&self.heap.all()[at..end]);
        let row = self.first_over(v.offset());
        let rows = self.rows.all()[..1 << self.bits].iter().map(Cell::get);
        let rows = |table: &Table| (1usize << table.most).saturating_sub(4 << NEAR);
        let rows = || Cells::new(MAX_ROWS.min(words / 8));
        let same = (row ^ h) & told == 0
        let tag = if on.stuck() { Tag::Ne } else { Tag::Flex };
        let words: usize = made.iter().map(|&l| self.terms.level_words(l).len()).sum();
        let youngest = parts.iter().fold(0, |y, p| y.max(p.offset()));
        like: u64,
        like: u64,
        Limit::Full
        Limit::Memory
        Machine {
        made
        made
        made
        made.then(|| self.commit(header, Val(flags).moved_to(at), mix(h, header.0), youngest))
        match 1 << bits {
        match out {
        mix(h, header.0)
        mut flags: u64,
        n: u16,
        new
        new[0].set(front.0);
        on: Val,
        out.iter().enumerate().for_each(|(k, w)| w.set(limb(k)));
        part: impl Fn(&Self, u16) -> Val,
        parts: impl IntoIterator<Item = Val>,
        parts: Run,
        release(&self.heap.all()[words.min(self.committed)..self.committed]);
        release(&self.stack.all()[(self.context + USUAL / 8).min(self.high)..self.high]);
        release(&self.text.all()[(USUAL / 8).min(self.code)..self.code]);
        rest: impl IntoIterator<Item = Val>,
        row.set(row.get() | marks << KEYED);
        rows.filter(|&r| r != 0)
        Run(&self.heap.all()[at..at + N])
        Run(&self.heap.all()[at..at + self.header(v).len()])
        Run(&self.stack.all()[from..self.sp])
        Run(&self.stack.all()[from..to])
        Run(all)
        self.add(all.into_iter());
        self.audit(v, Held::NONE, to);
        self.born = top;
        self.charged += words;
        self.charged = 0;
        self.clear(self.bits + if self.bits < 16 { 2 } else { 1 });
        self.closed_values.clear();
        self.code += words.len();
        self.code = 0;
        self.commit(
        self.commit(
        self.commit(header, new, mix(limbs_mixed(out), header.0), 0)
        self.committed.saturating_sub(USUAL) + rows(&self.far) + rows(&self.hot)
        self.conv.reset();
        self.count_levels(&[made], args);
        self.count_levels(&[made], Levels::NONE);
        self.count_levels(self.terms.levels(made), args);
        self.cp += 1;
        self.ends = [
        self.ends[0].0 += std::mem::take(&mut self.charged);
        self.ends[0].0 -= words;
        self.epoch += 1;
        self.far.add((0..taken).map(|k| {
        self.find(&self.near, h, header, parts).or_else(|near| {
        self.first_over(v.offset()).get() >> KEYED
        self.header(v).aux()
        self.header(v).kind()
        self.heap.at(at)
        self.heap_room(at + len);
        self.heap_room(at + N);
        self.heap_room(at.wrapping_add(n.into()));
        self.heap_room(at.wrapping_add(usize::from(n) + 1));
        self.heap_room(end);
        self.heap_room(self.top + n);
        self.idle = IDLE + 1;
        self.idle = if needed {
        self.keep_one(v, cost);
        self.kept.clear();
        self.kept.len()
        self.kept.push(h & HASH | v.payload() as u64);
        self.kept.shrink_to(1 << bits);
        self.last_kept = (0, 0, 0);
        self.loops.clear();
        self.lowered.reset();
        self.make(kind, kind.tag(), aux, 0, parts)
        self.make(kind, tag, aux, 0, [on].into_iter().chain(rest))
        self.make(Kind::Var, Tag::Var, level as u32, level_bit(level), [ty])
        self.marks = 0;
        self.meter.begin(steps, floor);
        self.meter.reset();
        self.meter.tick(1);
        self.meter.tick(header.len() as u64 / 8);
        self.meter.tick(len as u64 / 8);
        self.meter.words(self.sp - from);
        self.near.clear(NEAR);
        self.ordered.clear();
        self.paid = [FREE, self.context + FREE / 2, FREE / 2];
        self.parts(v)
        self.pay_rent(0, end);
        self.pen.begin_task(self.terms);
        self.pending.clear();
        self.pending.shrink_to(FEW);
        self.push(v);
        self.put_code(&crate::code::FIXED);
        self.raise_sp(self.sp.wrapping_add(1));
        self.reads.note(Read::Body, d.0);
        self.reads.reset();
        self.ready = self.committed.min(self.ends[0].0).min(self.paid[0]);
        self.ready = self.ready.min(self.ends[0].0);
        self.reset();
        self.reset();
        self.reset();
        self.room_in_far();
        self.rows.at(row).set(h & HASH | at as u64);
        self.rows[at] = (key, value);
        self.rows[self.row(key)].1
        self.scalars.clear();
        self.slot(self.cp).set(v.0);
        self.slot(self.sp).set(v.0);
        self.sp = to;
        self.spans.clear();
        self.spans.shrink_to(FEW);
        self.stack
        self.stack().get(env, ix)
        self.stack.at(at)
        self.taken += 1;
        self.taken += usize::from(self.rows[at].0[0] == 0);
        self.taken == 0
        self.taken >> (self.bits - 1) != 0
        self.top += N;
        self.top += n;
        self.top += n;
        self.top = end;
        self.wide.clear();
        self.wide.shrink_to(FEW);
        self.word(at - 1).set(header.0);
        self.word(v.payload().wrapping_sub(3)).set(to.0);
        self.word(v.payload().wrapping_sub(4))
        self.word(youngest.wrapping_sub(2))
        self.zero = self.bound_zero();
        Some(Memory {
        Stack(self.stack)
        tag: Tag,
        Val(self.0.at(env.top.wrapping_sub(1 + ix as usize)).get())
        Val(self.word(v.payload().wrapping_add(k)).get())
        Val(self.word(v.payload().wrapping_sub(3)).get())
        values
        values.into_iter().for_each(|v| self.push(v));
        while self.rows[at].0 != key && self.rows[at].0[0] != 0 {
        youngest: usize,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if !cfg!(antt_plain_way) {
        } else if 4 * self.held + (2 << NEAR) > 1 << self.far.bits {
        } else if let Some(known) = self.is(first.get(), BRIEF, h, header, parts) {
        } else if others >> (self.far.bits - 1) != 0 {
        } else {
        } else {
        })
        })
        }));
        });
        });
        };
        };
        };
        };
    #[cfg(all(test, target_pointer_width = "64", not(antt_plain_way)))]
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
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(never)]
    #[inline(never)]
    #[inline]
    (h.rotate_left(23) ^ w).wrapping_mul(0x9E37_79B9_7F4A_7C15)
    (lanes.into_iter().chain(rest.iter().map(Cell::get))).fold(0, mix)
    ) -> Option<Val> {
    ) -> Result<usize, usize> {
    ) -> Val {
    ) -> Val {
    ) -> Val {
    // Levels.
    // The heap.
    // The stack.
    /// 0 if there is none.
    /// `flags`: its own, beside those of its parts.
    /// `Globals::epoch` before the part in hand was read, plus one
    /// An elimination of part 0, which is neutral (or, of `Elim`, anything).
    /// An environment of these values, the outermost first. Whoever asks puts `sp` back.
    /// An object with a cell that cost so much to fill is found again until the task ends; and so that it can be
    /// by a wide set and another: 2 if that holds all of it, else 1
    /// By their size, whether they were made now or found.
    /// Conversion's lists take so many bytes. Past their mark they count as values.
    /// Counts words that are held outside the heap as if they lay in it.
    /// For a heap of so many words, a power of two from 2¹⁹ to 2³⁶. It reserves 14 bytes a word and 6 MiB at most.
    /// Forgets the last task, and gives those back.
    /// Forgets the last task.
    /// how many hypotheses are being carried out, one inside the other
    /// how many rows of `far` are there for that alone
    /// how many were found in `far` since it was last full
    /// how two texts that begin alike are ordered: 1, 2 or 3; of two such numerals, 2 if they are equal
    /// its first free place
    /// made again, what it is made of, as far as the cost goes.
    /// Of a call or of an elimination that waits: what one step made of it.
    /// of cases, what their values tell of the argument that is forced (shape.rs)
    /// of numbers, plus one, whether they are those of characters (2) or not; of texts, that all in them are
    /// One more variable, on an environment that is on top of the stack.
    /// over a youngest part is noted beside that part, and the others in the tables.
    /// Room for a frame of lowered code from this place on.
    /// sets of symbols with several greatest members, written out
    /// So many words that are no object.
    /// Steps of the wire, and the most bytes of values that were held.
    /// the checker's context lies below this place of the stack, and evaluation's frames above
    /// the checker's context, beside its part of the stack
    /// the declarations that have been read, by id and task
    /// the definitions to unfold before all others
    /// the first constructor of the numerals' sort
    /// the first free place of evaluation's part of the stack
    /// the first free place of the checker's part
    /// the free variables of `FUZZY` texts (close.rs)
    /// the highest place of the stack so far
    /// The key's row, or the free row where it belongs. A key does not begin with zero.
    /// The kind, if the value is an object.
    /// The limits of the tasks to come: steps of the wire, bytes of values, and the floor of the thread's stack.
    /// the literals that some constructors were found to equal, and the other way round
    /// The lowest two bits are those of `KEYED`. What is no object has both, so it is always looked up.
    /// the most bits since memory was given back
    /// the number of the task
    /// The numeral of these limbs, which are asked for in order; the last ones may be zero.
    /// The object of these parts: one word for equal parts, as far as the table remembers.
    /// The object whose parts have just been written, unless its like is known. The first object that is made
    /// The object's offset, or the row where it belongs.
    /// The object, without its parts, is found again until the task ends, unless the tables have another equal to it.
    /// The offset that a row names, if the object there is this one.
    /// The parts of a value whose kind the rules take for granted.
    /// The row beside an object. Of no object (0): a row that is taken and names nothing.
    /// The rows of the newest objects go to `far` together, in the order in which they will stand there.
    /// the rows that `far` does not forget
    /// The same in the checker's part. Whoever asks puts `cp` back.
    /// The same of all tables; the row is in `near`. `first`: the row beside the youngest part.
    /// The same of n parts, fewer than 2¹⁵. `like`: its tag and its own flags.
    /// The same of one part that is a numeral and then `n` more, fewer than 2¹⁵. None: one of these has not been made.
    /// the unions of sets of symbols
    /// the values of closed texts and of constants
    /// The variable of this de Bruijn level and type.
    /// the words made since a task needed much of what is committed
    /// The words of heap and tables that it holds beyond what a small task needs.
    /// the words that these take
    /// the work that has gone into that, and how many trials of it have failed
    /// Up to this place of the heap (0), of the stack (1) or of those lists (2).
    /// up to where heap, stack and conversion's lists are free or paid for
    /// up to where the heap may grow with no look, and up to where its pages have been asked for
    /// Values side by side that are no object.
    /// What a waiting value came to, which may wait in its turn; of a Π its domain; of a stuck value its type. `NONE` until it is set.
    /// What is kept takes no room from the others, and three quarters of the rows are taken at most.
    /// what is to be kept unless a call around it ends soon, and its cost
    /// What the object of these parts came to, if it is known.
    /// what was made since the heap stood at `born`, and before; and what was found among the latter
    /// What was pushed since `sp` was `from`.
    /// when a call was last kept, what it had cost, and how many were kept at that time
    /// Where a row of this hash may stand. If all are taken it is put past the table, where no one looks, or, if the room ends there, over the first row.
    /// where heap and stack end for this task, and what it is to go past
    1 << (u64::from(PLACE) + (h >> 28 & 255) * 12 / 256)
    bits: u32,
    born: usize,
    by: [u64; N],
    code: Cells,
    code: usize,
    committed: usize,
    context: usize,
    ends: [(usize, Limit); 2],
    far: Table<'h>,
    fn add(&mut self, rows: impl Iterator<Item = u64>) {
    fn all(self) -> impl Iterator<Item = u64> {
    fn clear(&mut self) {
    fn clear(&mut self, bits: u32) {
    fn commit(&mut self, header: Header, new: Val, h: u64, youngest: usize) -> Val {
    fn find(&self, table: &Table, h: u64, header: Header, parts: Run) -> Result<usize, usize> {
    fn first_over(&self, youngest: usize) -> &'h Cell<u64> {
    fn full(&self) -> bool {
    fn grow(&mut self) {
    fn hash(&self, v: Val) -> u64 {
    fn heap_room(&mut self, end: usize) {
    fn in_tables(
    fn is(&self, row: u64, told: u64, h: u64, header: Header, parts: Run) -> Option<usize> {
    fn keep_one(&mut self, v: Val, cost: u64) {
    fn lasts(&mut self, v: Val) {
    fn more_room(&mut self, end: usize) {
    fn not_hot(&mut self, row: usize, h: u64, header: Header, parts: Run) -> Result<usize, usize> {
    fn pass_on_rows(&mut self, top: usize) {
    fn pay_rent(&mut self, of: usize, to: usize) {
    fn places(&self, h: u64) -> impl Iterator<Item = usize> + use<> {
    fn put(&mut self, row: usize, h: u64, at: usize) {
    fn room_in_far(&mut self) {
    fn row(&self, key: [u64; N]) -> usize {
    fn word(&self, at: usize) -> &'h Cell<u64> {
    heap: Cells,
    heap: Room<'h>,
    held: usize,
    high: usize,
    hot: Table<'h>,
    idle: usize,
    if (words as u64) < most {
    kept: Grown<u64>,
    let (fours, rest) = limbs.as_chunks::<4>();
    let lanes = (fours.iter()).fold([0; 4], |h, w| [0, 1, 2, 3].map(|k| mix(h[k], w[k].get())));
    met: usize,
    most: u32,
    near: Table<'h>,
    paid: [usize; 3],
    pub cp: usize,
    pub first: Vec<DefId>,
    pub fn as_kind(&self, v: Val, kinds: &[Kind]) -> Run<'h> {
    pub fn aux(&self, v: Val) -> u32 {
    pub fn begin(&mut self, steps: u64, bytes: u64, floor: usize) {
    pub fn bind(&mut self, env: Env, v: Val) -> Env {
    pub fn cell(&self, v: Val) -> Val {
    pub fn cost(&self) -> (u64, u64) {
    pub fn count_levels(&mut self, made: &[Level], args: Levels) {
    pub fn cx_bind(&mut self, env: Env, v: Val) -> Env {
    pub fn frame(&mut self, lv: Lenv, values: impl IntoIterator<Item = Val>) -> Env {
    pub fn get(&self, env: Env, ix: u32) -> Val {
    pub fn header(&self, v: Val) -> Header {
    pub fn inst_level(&mut self, l: Level, args: Levels) -> Level {
    pub fn inst_levels(&mut self, ls: Levels, args: Levels) -> Levels {
    pub fn keep(&mut self, v: Val, cost: u64) {
    pub fn kept(&self) -> usize {
    pub fn kind(&self, v: Val) -> Kind {
    pub fn kind_of(&self, v: Val) -> Option<Kind> {
    pub fn level_max(&mut self, a: Level, b: Level) -> Level {
    pub fn mk(&mut self, kind: Kind, aux: u32, parts: impl IntoIterator<Item = Val>) -> Val {
    pub fn mk_frame(
    pub fn new(g: &'h Globals, memory: &'h Memory) -> Machine<'h> {
    pub fn new(words: usize) -> Option<Memory> {
    pub fn opened(&mut self, d: DefId) {
    pub fn part(&self, v: Val, k: usize) -> Val {
    pub fn parts(&self, v: Val) -> Run<'h> {
    pub fn push(&mut self, v: Val) {
    pub fn pushed(&self, from: usize) -> Run<'h> {
    pub fn reset(&mut self) {
    pub fn rest(&mut self) {
    pub fn set_cell(&self, v: Val, to: Val) {
    pub fn tick(&mut self) {
    pub fn var(&mut self, level: usize, ty: Val) -> Val {
    pub g: &'h Globals,
    pub meter: Meter,
    pub pen: Pen,
    pub reads: Reads,
    pub sp: usize,
    pub terms: &'h Terms,
    pub(crate) charged: usize,
    pub(crate) closed_values: Exact<2>,
    pub(crate) conv: crate::conv::State<'h>,
    pub(crate) datas: Box<[Noted<'h, Data>; 256]>,
    pub(crate) entries: Grown<crate::check::Entry>,
    pub(crate) epoch: u32,
    pub(crate) fn between(&self, from: usize, to: usize) -> Run<'h> {
    pub(crate) fn charge(&mut self, words: usize) {
    pub(crate) fn frame_room(&mut self, from: usize) {
    pub(crate) fn get(&self, key: [u64; N]) -> u64 {
    pub(crate) fn get(self, env: Env, ix: u32) -> Val {
    pub(crate) fn hold(&mut self, bytes: usize) {
    pub(crate) fn is_empty(&self) -> bool {
    pub(crate) fn keep_row(&mut self, v: Val) {
    pub(crate) fn make(
    pub(crate) fn make_after(
    pub(crate) fn make_of(
    pub(crate) fn mark(&self, v: Val, marks: u64) {
    pub(crate) fn marks_of(&self, v: Val) -> u64 {
    pub(crate) fn memory(&self) -> Room<'h> {
    pub(crate) fn new() -> Self {
    pub(crate) fn put(&mut self, key: [u64; N], value: u64) {
    pub(crate) fn put_code(&mut self, words: &[u64]) -> usize {
    pub(crate) fn raise_sp(&mut self, to: usize) {
    pub(crate) fn raw<const N: usize>(&mut self, values: [Val; N]) -> Run<'h> {
    pub(crate) fn result_of(&mut self, kind: Kind, aux: u32, parts: Run) -> Val {
    pub(crate) fn rows_kept(&self) -> usize {
    pub(crate) fn slot(&self, at: usize) -> &'h Cell<u64> {
    pub(crate) fn stack(&self) -> Stack<'h> {
    pub(crate) fn stepped(&self, v: Val) -> &'h Cell<u64> {
    pub(crate) fn wide(&mut self, len: usize, mut limb: impl FnMut(usize) -> u64) -> Val {
    pub(crate) fn zeros(&mut self, n: usize) -> Run<'h> {
    pub(crate) fn zeros_unwritten(&mut self, n: usize) {
    pub(crate) included: Exact<1>,
    pub(crate) joined: Exact<1>,
    pub(crate) last_kept: (u64, u64, u64),
    pub(crate) literals: Exact<1>,
    pub(crate) loops: Exact<2>,
    pub(crate) lowered: Lowered,
    pub(crate) marks: u64,
    pub(crate) ordered: Exact<2>,
    pub(crate) outermost: Option<(Val, u64)>,
    pub(crate) pending: Grown<Val>,
    pub(crate) r: crate::run::Regs,
    pub(crate) records: Box<[Noted<'h, Record>; 256]>,
    pub(crate) scalars: Exact<1>,
    pub(crate) session: u32,
    pub(crate) shapes: Shapes,
    pub(crate) spans: Map<Held, Span>,
    pub(crate) text: Room<'h>,
    pub(crate) unrolled: (u64, u32),
    pub(crate) unrolling: u32,
    pub(crate) wide: Map<Tm, Run<'h>>,
    pub(crate) zero: ConId,
    ready: usize,
    rows: [Cells; 3],
    rows: Room<'h>,
    rows: Vec<([u64; N], u64)>,
    stack: Cells,
    stack: Room<'h>,
    taken: usize,
    taken: usize,
    top: usize,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What one thread checks with: the heap of values, the stack of environments, and the meter.
/// A row of a table is the upper part of an object's hash over its offset.
/// A search gives up after so many rows, which only numbers that were chosen for their hashes fill.
/// An object of so many parts is not forgotten.
/// beyond `IDLE` at once.
/// From N words, compared whole, to one. It forgets all at once, when it holds very many.
/// it that is in the tables.
/// Lists keep room for so many entries.
/// Objects by their parts, in the first 2^`bits` rows.
/// Rows, as powers of two: of a table at first, of `near` at most, and of the others before they forget.
/// So many words of the heap at most are asked for at a time.
/// So many words of the heap, and half as many of the stack and of conversion's lists, cost no steps.
/// The limit that is met at the end of an array of so many words, where the largest room has `most`.
/// The most words of a stack, whose places run.rs keeps in 30 bits. Code has a quarter of that.
/// The room above a frame of lowered code, which is not charged.
/// The row beside a part has less of the hash, whether the part is kept, and the bit `listed` of each object over
/// Two bits from here on: the object is the first word of a key in `equal`; of one in `yes`.
/// What is used beyond so many words is given back once small tasks have made `IDLE` words without it, and
const AHEAD: usize = 1 << 17;
const BRIEF: u64 = !0 << 51;
const FAR: u32 = 20;
const FIRST: u32 = 10;
const FRAME: u64 = 2 * MOST_SLOTS as u64;
const FREE: usize = 1 << 26;
const HASH: u64 = !0 << PLACE;
const IDLE: usize = 1 << 25;
const KEYED: u32 = 49;
const LASTS: u64 = 1 << 48;
const MAX_ROWS: usize = 1 << 26;
const NEAR: u32 = 14;
const PATIENCE: usize = 256;
const STACK: usize = 1 << 30;
const USUAL: usize = 1 << 17;
const WIDE: usize = 64;
fn end_of(words: usize, most: u64) -> Limit {
fn limbs_mixed(limbs: &[Cell<u64>]) -> u64 {
fn listed(h: u64) -> u64 {
fn mix(h: u64, w: u64) -> u64 {
impl Memory {
impl Stack<'_> {
impl Table<'_> {
impl<'h> Machine<'h> {
impl<const N: usize> Exact<N> {
pub struct Machine<'h> {
pub struct Memory {
pub(crate) const FEW: usize = 1 << 10;
pub(crate) struct Exact<const N: usize> {
pub(crate) struct Stack<'h>(Room<'h>);
struct Table<'h> {
type Noted<'h, T> = Cell<Option<([u32; 2], &'h T)>>;
use crate::code::{Lowered, MOST_SLOTS};
use crate::globals::{ConId, Data, DefId, Globals, Record};
use crate::hash::Map;
use crate::held::{Held, Span};
use crate::limit::{Grown, filled};
use crate::limit::{Limit, Meter, limit};
use crate::raw::{Cells, Room, commit, prefetch, release};
use crate::reads::{Read, Reads};
use crate::shape::Shapes;
use crate::term::{Level, Levels, Pen, Terms, Tm};
use crate::value::*;
use std::cell::Cell;
}
}
}
}
}
}
}
}
}
}
}
}
}
