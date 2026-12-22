










































































































                (self.ends[0], self.ready) = (left as usize, 0)
                .or_else(|| self.find_older(h, header, parts)),
                // (one aside may have been used last on another thread)
                Err(row) => row,
                let at = self.row(row.0);
                m.meter = meter.beside(0);
                m.reset();
                None
                Ok(known) => return new.moved_to(known),
                return Err(row);
                return new.moved_to(known);
                return Ok(at);
                row = (row + 1) & ((1 << self.bits) - 1);
                self.find_older(h, header, parts)
                self.heap_room(new.end + 1);
                self.kept.grow();
                self.meter.rent((2 * more * AHEAD) as u64);
                self.meter.too_wide()
                self.more_stack(to)
                self.next_generation();
                self.paid += more;
                self.rows[at] = row;
            "a value with parts was expected"
            && let Ok(known) = self.find(&self.old, h, header, parts)
            && parts.same(Run(&self.heap.all()[at..at + parts.len()]));
            && self.word(at - 1).get() == header.0
            &mut self.heads,
            &mut self.joined,
            &mut self.literals,
            &mut self.loops,
            &mut self.unread,
            (_, true) => BY_IDENTITY,
            (bytes / 8).min(1 << 40).min(usize::MAX as u64 / 4) as usize,
            (it.flags, it.youngest) = (0, 0);
            (self.shapes, self.epoch) = (Shapes::new(), 0);
            (self.sp, self.high, self.forgotten) = (sp, high, true);
            (self.top, self.born, self.committed, self.given_back) = (top, top, top, top);
            (true, _) => MAX_ROWS.ilog2(),
            ..0x4000 => self.rows[..=self.last].fill(Self::FREE),
            ..env
            ..env
            .chain(rest.iter().map(Cell::get))
            .checked_add(1)
            .enumerate()
            .first_over(parts.iter().fold(0, |y, p| y.max(p.offset())))
            .fold(0, mix);
            .fold([0; 4], |h, w| [0, 1, 2, 3].map(|k| mix(h[k], w[k].get())));
            .for_each(|(k, v)| self.word(at + k).set(v.0));
            .get();
            .into_iter()
            .iter()
            .iter()
            .next_atom
            .unwrap_or_else(|| limit(Limit::Ids));
            // (nothing is collected, so that what is held past a share of the steps counts as work; a tactic has its own bounds)
            0 => 0,
            8 * ((self.top + self.high - CONTEXT) as u64 + self.beside[0]),
            [] => return Val::nat(0),
            [n] if n.get() <= Val::MAX_NAT => return Val::nat(n.get()),
            [Some(r), Some(s)] => r < s,
            _ => *self = Exact::new(),
            _ => ALWAYS,
            _ => r.payload() < s.payload(),
            _ => self.rows[self.row(key)].1,
            _ => {}
            _ if self.taken == 0 => {}
            _ if self.taken == 0 => {}
            again: Exact::new(),
            again_since: 0,
            aside: None,
            aside: OnceCell::new(),
            at = (at + 1) & self.last;
            at,
            audit: Default::default(),
            base: 0,
            beside: [0; 2],
            bits: FIRST,
            blanks: Default::default(),
            born: 0,
            broke: Vec::new(),
            by_identity: false,
            by_turns: false,
            calls: Vec::new(),
            cells: rows,
            checked_in: [Val::NONE; 2],
            closed_values: Exact::new(),
            commit(&self.heap.all()[end..to]);
            committed: AHEAD,
            comparisons_nest: false,
            computes_at_length: false,
            conv: crate::conv::State::default(),
            cp: 0,
            dropped_unheld: 0,
            end,
            ends: [0; 3],
            entries: Vec::new(),
            epoch: 1,
            false => (self.find(&self.young, h, header, parts).ok())
            first.set(h & HASH | at as u64);
            flags,
            floor: 0,
            forgets_late: false,
            forgotten: false,
            g,
            given: Exact::new(),
            given_back: 0,
            given_up_met: None,
            hash,
            Header::new(Kind::Big, out.len(), 0),
            heads: Exact::new(),
            heap,
            heap: Cells::new(1 << 19, most(32, 24))?,
            high: CONTEXT,
            if !self.meter.all_counts {
            if header.len() >= Header::MAX_PARTS - 1 {
            if it == 0 {
            if let Some(at) = self.is(it, h, header, parts) {
            if let Some(known) = known {
            if most.is_none() {
            if much || m.blanks.holds_much() {
            if row.0[0] != 0 {
            if self.kept.full() {
            if self.young.full() {
            if to > self.ends[2] {
            it
            it.pen.smaller = 4;
            joined: Exact::new(),
            keeps_folded: false,
            kept,
            last: Self::FIRST - 1,
            last_kept: (0, 0),
            lasting: Pen::default(),
            lazily: false,
            leaves_matches: false,
            let (top, sp, high) = (self.top, self.sp, self.high);
            let head = head_of(self.kind(v), self.aux(v));
            let it = table.rows.at(row).get();
            let known = if older {
            let more = (self.weighed_at + self.weighed / AHEAD).saturating_sub(self.paid);
            let most = std::mem::replace(&mut table.most, FIRST);
            let much = m.top > USUAL || m.high > CONTEXT + USUAL || m.pen.holds_much();
            let mut it = Box::new(Machine::new(self.g, self.memory.aside.get_or_init(new)));
            let mut row = (it >> (64 - self.bits)) as usize;
            let new = || Box::new(Memory::new(5).unwrap_or_else(|| limit(Limit::Memory)));
            let older = self.old.taken + self.kept.taken > 0;
            let row = match self.find(&self.young, h, header, parts) {
            let row = self.heap.all().len() - 2;
            let row = std::mem::replace(&mut self.rows[k], Self::FREE);
            let to = end + (end / 2).clamp(AHEAD / 16, AHEAD);
            let wider = self.memory.heap.wider(end + AHEAD + 64);
            limit(Limit::Bytes)
            limit(Limit::Bytes)
            limit(Limit::Memory)
            limit(Limit::Memory)
            limit(Limit::Rows)
            literals: Exact::new(),
            loops: Exact::new(),
            m.need.rest();
            memory,
            met_again: 0,
            meter: Meter::default(),
            methods: Exact::new(),
            most: FIRST,
            names_atoms: false,
            names_lines: false,
            need: Default::default(),
            new.add(self, p);
            new.add(self, p);
            new.add(self, Val(p.get()));
            next = m.aside.as_deref_mut();
            next_atom: FIRST_FRESH,
            None => limit(Limit::Bytes),
            of_items: Default::default(),
            old,
            older: 0,
            opened: Default::default(),
            openings_made: 0,
            outer_calls: 0,
            owed: Vec::new(),
            owed_args: Vec::new(),
            owed_first: Vec::new(),
            owed_types: Vec::new(),
            paid: 0,
            pen: Pen::default(),
            pending: Vec::new(),
            reading: Default::default(),
            reads: Reads::default(),
            reads_empty_types: false,
            ready: 0,
            recurring: None,
            refused: (crate::term::Tm(0), 0, [Val::NONE; 2]),
            refused_after: Vec::new(),
            refused_at: (0, Val::NONE),
            refused_by: crate::check::RefusedBy::NOTHING,
            refused_within: Vec::new(),
            release(&self.heap.all()[..self.committed]);
            release(&self.stack.all()[FEW..self.entries.capacity().min(CONTEXT)]);
            release(&table.rows.all()[1 << ALWAYS.min(most)..1 << most]);
            return free;
            return known as Atom;
            return level;
            return new.moved_to(known);
            return self.young.grow();
            return Some(known);
            return Val::NONE;
            row = (row + 1) & ((1 << table.bits) - 1);
            rows => rows.iter().for_each(|r| r.set(0)),
            rows: [rows()?, rows()?, rows()?],
            rows: rows.room(),
            rows: Vec::new(),
            self.by_identity || self.forgets_late,
            self.committed = to;
            self.computes_at_length,
            self.drop_values();
            self.dropped_unheld = (self.owed.len() + self.owed_first.len()) as u32;
            self.entries = Vec::new();
            self.grow();
            self.header(v).0,
            self.heads.put(head, self.heads.get(head) | KEPT);
            self.heap = wider.unwrap_or_else(|| limit(Limit::Memory));
            self.high = to;
            self.holds_beside(more.saturating_mul(4 << 20));
            self.ill_typed("a value is not of the kind that its type says")
            self.kept.put(row, h, v.payload());
            self.kept.taken > 0 && self.heads.get(head_of(header.kind(), header.aux())) & KEPT != 0;
            self.mark_taken_apart(on);
            self.memory.stack.wider(to + 64),
            self.met_again += 1;
            self.meter.steps_with_the_rent(),
            self.meter.tick(header.len() as u64 / 8);
            self.meter.too_wide()
            self.more_room(end);
            self.put(row, it, (it & !HASH) as usize);
            self.rows.resize(Self::FIRST, Self::FREE);
            self.slot(usize::MAX).get(),
            self.stack.all().len() - 64,
            self.weigh();
            self.weighed_at = end / AHEAD;
            self.word(cell).set(0);
            self.word(row).set(row as u64);
            self.words_of(v).iter().fold(0, |h, p| mix(h, p.0)),
            self.written += more;
            self.young.put(row, h, known.unwrap_or(at));
            shapes: Shapes::new(),
            Some(_) => {}
            Some(left) if left < self.ends[0] as u64 => {
            sp: CONTEXT,
            spans: Map::default(),
            stack,
            stack: Cells::new(2 * CONTEXT, most(30, 21))?,
            table.clear();
            table.clear(FIRST);
            taken: 0,
            taken: 0,
            terms: &g.terms,
            top: 0,
            top: self.cp,
            top: self.sp,
            true => self.find(&self.kept, h, header, parts).ok(),
            unread: Exact::new(),
            unrolled: (0, 0),
            unrolling: 0,
            v.0 & 1 == 0 && v.0 & 31 >= Tag::Lit as u64,
            Val::object(at, Tag::Lit, 0),
            weighed: 0,
            weighed_at: 0,
            while self.rows.at(row).get() != 0 {
            wide: Map::default(),
            written: 0,
            written_lines: Map::default(),
            young,
            youngest,
            zero: ConId(u32::MAX - 1),
            }
            }
            }
            }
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
            };
        &mut self,
        &mut self,
        &mut self,
        (
        (kind, tag, aux): (Kind, Tag, u32),
        (row.0[0] != 0).then_some(row.1)
        (self.audit.declares_data, self.audit.holds) = (false, false);
        (self.beside, self.weighed, self.written) = ([0, bytes / 8], 0, 0);
        (self.bits, self.taken, self.most) = (bits, 0, self.most.max(bits));
        (self.end, self.hash) = (self.end.wrapping_add(1), mix(self.hash, p.0));
        (self.ends, self.ready) = (ends, 0);
        (self.ends[0], self.ends[1]) = (usize::MAX, usize::MAX);
        (self.flags, self.youngest) = (self.flags | p.flags(), self.youngest.max(p.offset()));
        (self.forgotten, self.recurring, self.openings_made) = (false, None, 0);
        (self.high, self.unrolling, self.unrolled, self.older) = (CONTEXT, 0, (0, 0), 0);
        (self.last, self.taken) = (Self::FIRST - 1, 0);
        (self.leaves_matches, self.by_identity, self.comparisons_nest) = (false, false, false);
        (self.met_again, self.born) = (0, self.top);
        (self.names_atoms, self.given_up_met, self.forgets_late) = (false, None, false);
        (self.names_lines, self.keeps_folded, self.lazily) = (false, false, false);
        (self.outer_calls, self.last_kept) = (0, (0, 0));
        (self.part(x, 1).0 >> 1) as u32
        (self.reads_empty_types, self.computes_at_length) = (false, false);
        (self.ready, self.committed) = (0, USUAL.min(self.committed));
        (self.recurring, self.lazily) = (None, false);
        (self.top, self.sp, self.cp, self.next_atom) = (0, CONTEXT, 0, FIRST_FRESH);
        (self.unrolled, self.last_kept, self.conv.trees) = ((0, 0), (0, 0), (0, 0));
        (v.tag() >= Tag::Lit).then(|| self.kind(v))
        )
        )
        ) {
        );
        );
        );
        );
        .is_err()
        .try_reserve_exact(len.saturating_sub(rows.len()))
        // (at 32 bits these cannot grow in place, so each is mapped whole, and is smaller)
        // (the row, and two cells at most)
        // (this is entered at other places too, which go by what the worker has done before)
        // an object of the old generation has no part that was made since
        4 * self.taken * (N + 1)
        ] {
        all.clear();
        all.extend(rows.filter(|&r| r != 0));
        all.push([binder, level]);
        assert!(
        assert!(env.top == self.cp);
        assert!(env.top == self.sp);
        assert!(header != 0, "a value that was given back");
        assert!(matches!(v.tag(), Tag::Call | Tag::Flex));
        assert!(self.blanks_made() == [0; 2] && self.pending.is_empty() && self.calls.is_empty());
        assert!(v.tag() != Tag::Lit, "a literal has no values for parts");
        assert!(v.tag() >= Tag::Pi);
        assert!(x.tag() == Tag::Var, "a value of another kind");
        at
        aux: u32,
        aux: u32,
        Begun {
        done
        Env {
        Env {
        Env { top: self.sp, lv }
        Exact {
        Exact::new()
        flags: u64,
        flags: u64,
        for cell in [self.top, (self.top + at) / 2 - 1, at - 2] {
        for it in all {
        for k in new..new + old {
        for p in front {
        for p in parts {
        for p in rest.0 {
        for table in [
        for table in [&mut self.young, &mut self.old, &mut self.kept] {
        front: [Val; N],
        Header(header)
        heap.at(words - 2).set(words as u64 - 2);
        if !self.kind_of(v).is_some_and(|kind| kinds.contains(&kind)) {
        if (header.kind().tag() == Tag::Lit || !parts.iter().any(young))
        if 1 << bits > MAX_ROWS {
        if 2 * self.taken > self.last {
        if binder == 0 {
        if bytes >= 1 << 16 && Vec::<u8>::new().try_reserve_exact(16 * bytes).is_err() {
        if end + AHEAD + 64 > self.heap.all().len() {
        if end / AHEAD > self.weighed_at {
        if end > self.committed {
        if end > self.ends[0] {
        if end > self.ready {
        if first == 0 {
        if first.get() == 0 {
        if free < EXACT {
        if header.len() >= 8 {
        if len >= Header::MAX_PARTS {
        if let Err(row) = self.find(&self.kept, h, self.header(v), self.words_of(v)) {
        if let known @ 1.. = self.opened.0.get(key) {
        if more > 0 {
        if on.stale() && kind != Kind::App {
        if self.cp + 1 >= CONTEXT {
        if self.entries.capacity() > FEW {
        if self.epoch == u32::MAX {
        if self.rows.is_empty() {
        if self.top > MANY_WORDS {
        if self.young.bits < most {
        if tag == Tag::Lit {
        if to > self.ends[1] {
        if to > self.high {
        kept.then(|| self.find(&self.kept, h, header, parts).ok())?
        kind: Kind,
        kind: Kind,
        known.map_or(Val::NONE, |at| Val(self.word(at - 3).get()))
        lengthen(&mut all, self.taken, 0);
        lengthen(&mut self.rows, new + old, Self::FREE);
        let (end, hash, youngest) = (at, 0, 0);
        let (ends, top, due) = (self.ends, self.top, self.meter.weighs_at(u64::MAX));
        let (fours, rest) = out.as_chunks::<4>();
        let (header, new) = (
        let (heap, stack) = (memory.heap.room(), memory.stack.room());
        let (last, wider) = (
        let (meter, mut next) = (self.meter.beside(u64::MAX), Some(self));
        let (words, room) = (
        let [young, old, kept] = memory.rows.each_ref().map(|rows| Table {
        let all = &mut self.opened.1;
        let at = (row & !HASH) as usize;
        let at = new.payload();
        let at = self.row(key);
        let at = self.top + 2 + cells;
        let at = self.top + 2;
        let at = self.top;
        let at = std::mem::replace(&mut self.weighed_at, usize::MAX);
        let at = v.payload();
        let binder = self.new_binder();
        let cells = usize::from(tag >= Tag::Pi) + usize::from(matches!(tag, Tag::Call | Tag::Flex));
        let done = work(self);
        let end = at + header.len();
        let first = self
        let first = self.first_over(youngest);
        let found = self.methods.words() + self.closed_values.words() + self.heads.words();
        let free = (avoid >> 6).trailing_ones();
        let free = steps.clamp(FREE, 1 << 40);
        let from = USUAL.max(std::mem::take(&mut self.given_back));
        let h = lanes
        let h = mix(parts.iter().fold(0, |h, p| mix(h, p.0)), header.0);
        let h = self.hash(v);
        let header = Header::new(kind, (it.end - it.at).min(Header::MAX_PARTS - 1), aux);
        let header = Header::new(kind, parts.len(), aux);
        let header = self.word(v.payload().wrapping_sub(1)).get();
        let kept =
        let key = [u64::from(binder) << 32 | u64::from(level)];
        let known = self.is(first, h, header, parts).or_else(|| match dear {
        let lanes = fours
        let lists = 3 * (size_of_val(&self.calls[..]) / 8 + self.pending.len());
        let lists = lists + self.opened.0.words() + self.opened.1.len();
        let more = (bytes >> 20).saturating_sub(self.written);
        let more = now.saturating_sub(self.weighed);
        let most = match (
        let most = parts.size_hint().1.filter(|&n| n < Header::MAX_PARTS);
        let most = |at_64: u32, at_32: u32| 1 << if wide { at_64 - less } else { at_32 - less / 2 };
        let mut all = Vec::new();
        let mut at = (key.into_iter().fold(0, mix) >> (self.last as u64).leading_zeros()) as usize;
        let mut new = self.begin_object(tag, flags, most.unwrap_or(0));
        let mut new = self.begin_object(tag, flags, N + rest.len());
        let mut row = (h >> (64 - table.bits)) as usize;
        let new = old << if old < 1 << 18 { 2 } else { 1 };
        let new = OPENED.checked_add(all.len() as u32);
        let new = self.opened_once(binder, level);
        let new = Val::object(it.at, tag, it.flags);
        let next = self.weighed_at.saturating_add(1).saturating_mul(AHEAD) - 1;
        let now = now + rows.iter().sum::<usize>() + lists + found;
        let now = self.reading.words() + self.blanks.words() + self.conv.words() + self.pen.words();
        let old = self.last + 1;
        let out = &out[..out.iter().rposition(|w| w.get() != 0).map_or(0, |k| k + 1)];
        let out = &self.heap.all()[at..at + len];
        let parts = [ty, Val::nat(binder.into())];
        let parts = parts.into_iter();
        let parts = Run(&self.heap.all()[at..end]);
        let row = (self.taken > 0).then(|| self.rows[self.row(key)])?;
        let rows = [&self.young, &self.old, &self.kept].map(|it| 1 << it.bits);
        let rows = self.rows.all()[..1 << self.bits].iter().map(Cell::get);
        let rows = || Cells::new(1 << ALWAYS, MAX_ROWS >> if wide { 0 } else { 6 });
        let same = (row ^ h) & HASH == 0
        let tag = if on.stuck() { Tag::Ne } else { Tag::Flex };
        let wide = usize::BITS == 64;
        let wider = self.met_again * 16 > self.young.taken && 2 << self.young.bits <= MAX_ROWS;
        let words = heap.all().len();
        let young = |p: Val| p.tag() >= Tag::Lit && p.payload() >= self.born;
        limit(Limit::Memory)
        loop {
        m.word(self.end).set(p.0);
        Machine {
        match &self.rows.all()[..1 << self.bits] {
        match [r, s].map(|it| self.as_opened(it.atom()?)) {
        match out {
        match self.beside[1].checked_sub(self.beside[0]) {
        match self.last {
        match self.taken {
        mix(
        new
        new
        new.unwrap_or_else(|| limit(Limit::Ids))
        on: Val,
        out.iter().enumerate().for_each(|(k, w)| w.set(limb(k)));
        parts: impl IntoIterator<Item = Val>,
        release(&self.heap.all()[from.min(self.committed)..self.committed]);
        release(&self.stack.all()[(CONTEXT + USUAL / 8).min(self.high)..self.high]);
        rest: impl IntoIterator<Item = Val>,
        rest: Run,
        Run(&self.heap.all()[at..at + N])
        Run(&self.heap.all()[at..at + self.header(v).len()])
        Run(&self.stack.all()[from..self.sp])
        Run(&self.stack.all()[from..to])
        same.then_some(at)
        self.again.clear();
        self.again_since = 0;
        self.as_opened(x).map_or(x, |it| it[1])
        self.aside.take().unwrap_or_else(|| {
        self.beside[0] += bytes as u64 / 8;
        self.blanks.reset();
        self.calls.clear();
        self.calls.shrink_to(FEW);
        self.checked_in = [Val::NONE; 2];
        self.clear(self.bits + 2);
        self.closed_values.clear();
        self.commit(header, new, mix(h, header.0), 0)
        self.commit(header, new, mix(it.hash, header.0), it.youngest)
        self.conv.reset();
        self.cp += 1;
        self.drop_values();
        self.dropped_unheld = 0;
        self.end_object(new, kind, tag, aux)
        self.end_object(new, kind, tag, aux)
        self.ends = [words, CONTEXT + words / 4, room.min(CONTEXT + words / 4)];
        self.ends[0] += self.top - top;
        self.ends[2] = self.ends[1].min(self.stack.all().len() - 64);
        self.epoch += 1;
        self.fits(self.bits + 2);
        self.forgotten
        self.given.clear();
        self.header(v).aux()
        self.header(v).kind()
        self.heap.at(at)
        self.heap_room(at + len);
        self.heap_room(at + N);
        self.heap_room(at + parts);
        self.heap_room(self.top);
        self.holds_beside(8 * more);
        self.holds_beside(bytes);
        self.last = new - 1;
        self.make(kind, kind.tag(), aux, 0, parts)
        self.make(kind, tag, aux, 0, [on].into_iter().chain(rest))
        self.make(Kind::Var, Tag::Var, level as u32, OPEN, parts)
        self.met_again = 0;
        self.meter.begin(steps, floor);
        self.meter.begin(steps, floor);
        self.meter.reset();
        self.meter.tick(1);
        self.meter.tick(len as u64 / 4);
        self.meter.weighs_at(due);
        self.methods.clear();
        self.next_atom
        self.next_atom = self
        self.old.clear(self.young.bits + u32::from(wider));
        self.old.fits(self.young.bits + u32::from(wider));
        self.opened.0.clear();
        self.opened.0.put(key, new.into());
        self.opened.1.clear();
        self.opened.1.get(x.checked_sub(OPENED)? as usize).copied()
        self.opened.1.shrink_to(FEW);
        self.openings_made
        self.openings_made += 1;
        self.owed.clear();
        self.owed_args.clear();
        self.owed_first.clear();
        self.owed_types.clear();
        self.paid = (free * 10 / AHEAD as u64).min(usize::MAX as u64) as usize;
        self.parts(v)
        self.pen.begin_own(self.terms);
        self.pen.count_anew();
        self.pen.give_back(self.terms);
        self.pen.price();
        self.pending.clear();
        self.pending.shrink_to(FEW);
        self.price_terms_anew();
        self.push(v);
        self.raise_sp(self.sp.wrapping_add(1));
        self.reading.reset();
        self.reads.reset();
        self.ready = self.committed.min(self.ends[0]).min(next);
        self.reset();
        self.rows = (self.cells.wider(1 << bits)).unwrap_or_else(|| limit(Limit::Memory));
        self.rows.at(row).set(h & HASH | at as u64);
        self.rows.copy_within(..old, new);
        self.rows[..old].fill(Self::FREE);
        self.rows[at] = (key, value);
        self.shapes.reset();
        self.slot(self.cp).set(v.0);
        self.slot(self.sp).set(v.0);
        self.slot(usize::MAX).set(last);
        self.slot(usize::MAX).set(Val::NONE.0);
        self.sp = to;
        self.spans.clear();
        self.spans.shrink_to(FEW);
        self.stack = wider.unwrap_or_else(|| limit(Limit::Memory));
        self.stack().get(env, ix)
        self.stack.at(at)
        self.taken
        self.taken += 1;
        self.taken += usize::from(self.rows[at].0[0] == 0);
        self.taken >> (self.bits - 1) != 0
        self.terms.build(&mut self.pen).inst_level(l, args)
        self.terms.build(&mut self.pen).inst_levels(ls, args)
        self.top + 1
        self.top += N;
        self.top = end;
        self.var_of(level as usize, ty, binder)
        self.var_of(level as usize, ty, READ)
        self.var_of(level, ty, 0)
        self.weighed += more;
        self.weighed_at = 0;
        self.weighed_at = at.max(self.top / AHEAD);
        self.wide.clear();
        self.wide.shrink_to(FEW);
        self.word(at - 1).set(header.0);
        self.word(v.payload().wrapping_sub(3)).set(to.0);
        self.word(v.payload().wrapping_sub(4))
        self.word(youngest.wrapping_sub(2))
        self.words_of(v)
        self.written_lines.clear();
        self.written_lines.shrink_to(FEW);
        self.zero = self.bound_zero();
        Some(Memory {
        Stack(self.stack)
        std::mem::swap(&mut self.young, &mut self.old);
        tag: Tag,
        Val(self.0.at(env.top.wrapping_sub(1 + ix as usize)).get())
        Val(self.word(v.payload().wrapping_add(k)).get())
        Val(self.word(v.payload().wrapping_sub(3)).get())
        values
        values.into_iter().for_each(|v| self.push(v));
        while let Some(m) = next {
        while self.rows[at].0 != key && self.rows[at].0[0] != 0 {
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
        } else if let Some(known) = self.is(first.get(), h, header, parts) {
        } else {
        })
        })
        });
        });
        };
    #[cold]
    #[cold]
    #[cold]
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
    #[inline(never)]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    (h.rotate_left(23) ^ w).wrapping_mul(0x9E37_79B9_7F4A_7C15)
    ) -> Val {
    ) -> Val {
    ) -> Val {
    /// 0 if there is none.
    /// `flags`: its own, beside those of its parts.
    /// `less`: its heap and stack may come to so many halvings less; at 32 bits, half as many.
    /// a blank that was given up, solved or not, and that `zonk` has met
    /// a call in the last place of a direct run moves its frame down to here
    /// a comparison inside another counts for the nesting
    /// A dimension or cofibration variable that occurs in no value whose flags lie within `avoid`.
    /// a lazy run that takes turns with a direct one is under way
    /// a let whose value is an atom is told from that value
    /// A program is run, which meets its values and calls again much later: the table forgets as late as it can.
    /// A small table grows. Else the old generation is forgotten, and the next is larger if the old was of use.
    /// a stuck eliminator is written as it stands, also where it is all that a function's call has left
    /// A variable like no other, for a context or a binder under which something may be kept.
    /// A writer has so many bytes. They are copied into the part, the frame and the kernel's lists, and then dropped: the most counts.
    /// About the words that its entries take.
    /// After a task: what it has held beyond the usual is given back at once.
    /// An elimination of part 0, which is neutral (or, of `Elim`, anything).
    /// An environment of these values, the outermost first. Whoever asks puts `sp` back.
    /// An object with a cell that cost much to fill: it is found again until the task ends.
    /// by kind and aux: whether such an object was kept, and how such calls were remembered (force.rs)
    /// closed terms too keep their calls folded when they are forced
    /// for a host that prints values: lines carry the names of their dimensions, and cofibrations how they were written
    /// for the machine aside
    /// for what is derived from declarations, and lasts
    /// Forgets the last task.
    /// how many calls were under way when the innermost head form was asked for
    /// how many hypotheses are being carried out, one inside the other
    /// how many of these went with the values
    /// how many times `AHEAD` words the heap had then
    /// if not: the names of the lines that were written
    /// in units of `AHEAD` words: how much of the heap is free or has had its rent paid
    /// many, their pages are given back. Their places are not used again, and to look at one of them is a panic.
    /// no argument is forced before it is needed, so that what is stuck holds its arguments folded
    /// Of a call or of an elimination that waits: what one step made of it.
    /// of an argument or a field among these, by how many had been listed with it: how many equal texts stand before it
    /// of cases that may be seen to force an argument when more is opened: one more than the bodies that were
    /// of cases, what their values tell of the argument that is forced (shape.rs)
    /// of definitions that came with no body: what this task has found, plus one
    /// of the last refusal in a context of the elaborator's: the text, its depth, and what was compared
    /// Of two dimensions: an end comes first, and a variable before those that are bound inside it.
    /// One more variable, on an environment that is on top of the stack.
    /// over a youngest part is noted beside that part, and the others in the tables.
    /// sets of symbols with several greatest members, written out
    /// Steps of the wire, and the most bytes of values that were held.
    /// that text and some around it, with their depths, the innermost first
    /// the checker's context, beside its part of the stack
    /// the first constructor of the numerals' sort
    /// the first free place of evaluation's part of the stack
    /// the first free place of the checker's part
    /// the head forms of calls at one or two closed texts, as of a method at its instance
    /// the highest place of the stack so far
    /// The key's row, or the free row where it belongs. A key does not begin with zero.
    /// The kind, if the value is an object.
    /// The level at which such a variable, or one of a context, was bound.
    /// The limits of more work on what is there.
    /// The limits of the tasks to come: steps of the wire, bytes of values, and the floor of the thread's stack.
    /// the literals that some constructors were found to equal; of a text, its rest
    /// the most bits since the task began
    /// the most MiB that a writer has had
    /// The number of a dimension or cofibration variable that is no context's, from which its level can be told.
    /// the number of the task
    /// the numbers given by binder and level; and each number's binder and level
    /// The numeral of these limbs, which are asked for in order; the last ones may be zero.
    /// The object of these parts: one word for equal parts, as far as the table remembers.
    /// The object whose parts have just been written, unless its like is known. The first object that is made
    /// The object's offset, or the row where it belongs.
    /// The offset that a row names, if the object there is this one.
    /// The parts of a value whose kind the rules take for granted.
    /// The row beside an object. Of no object (0): a row that is taken and names nothing.
    /// The rows wait behind the wider table while they are put in again.
    /// The same in the checker's part. Whoever asks puts `cp` back.
    /// The same of a binder for which no one asks again.
    /// The same of some parts and a run.
    /// The same of what is about to be made: if it is much, the system is asked first.
    /// The same with the number of its binder, by which a reading tells it from others of its level; conversion does not.
    /// The table forgets late, as above, but variables are not shared.
    /// The task has come to hold so many bytes more outside the heap.
    /// The terms that follow are priced as those of a task of their own.
    /// the unions of sets of symbols
    /// the values and types of the context that lies on the checker's stack
    /// the values of closed texts and of constants
    /// The variable of this de Bruijn level and type, for a binder that is opened and under which nothing is kept.
    /// The variable that a reading binds.
    /// the words below have been given back
    /// The words of an object: its parts, or the limbs of a numeral, or the bytes of a text.
    /// the words that the task holds outside the heap, and the most that it may hold in all
    /// the work that has gone into that, and how many trials of it have failed
    /// those past `last`, which is one less than a power of two, are free
    /// two elements of an empty type are compared as those of any other
    /// Two values that are built alike are wanted as one word, so the table of objects forgets late.
    /// up to where the heap may grow with no look, and up to where its pages have been asked for
    /// Values side by side that are no object.
    /// What `work` makes is not weighed, and takes no room from what follows.
    /// What a waiting value came to, which may wait in its turn; of a Π its domain; of a stuck value its type. `NONE` until it is set.
    /// What its tables and terms have come to counts too.
    /// What the object of these parts came to, if it is known. `dear`: only what was kept is looked for.
    /// what was made or met in this generation, and in the one before
    /// What was pushed since `sp` was `from`.
    /// what was said where the code broke
    /// when a call was last kept, and what it had cost
    /// where heap and stack end for this task, and where the stack's room does
    /// where the heap stood when the outermost head form was asked for; 0 if none is
    /// where the heap stood when this generation began
    /// where the stack stood when the innermost head form was asked for
    /// Whoever asks needs no value and no blank that has been made, and goes on with finished terms: if the values are
    /// With room for so many parts.
    [u64::from(aux) << 8 | kind as u64 | 128]
    aside: OnceCell<Box<Memory>>,
    at: usize,
    beside: [u64; 2],
    bits: u32,
    born: usize,
    cells: &'h Cells,
    committed: usize,
    const FIRST: usize = 64;
    const FREE: ([u64; N], u64) = ([0; N], 0);
    end: usize,
    ends: [usize; 3],
    flags: u64,
    fn as_opened(&self, x: Atom) -> Option<[u32; 2]> {
    fn clear(&mut self, bits: u32) {
    fn commit(&mut self, header: Header, new: Val, h: u64, youngest: usize) -> Val {
    fn default() -> Self {
    fn drop(&mut self) {
    fn drop_values(&mut self) {
    fn find(&self, table: &Table, h: u64, header: Header, parts: Run) -> Result<usize, usize> {
    fn find_older(&mut self, h: u64, header: Header, parts: Run) -> Option<usize> {
    fn first_over(&self, youngest: usize) -> &'h Cell<u64> {
    fn fits(&mut self, bits: u32) {
    fn full(&self) -> bool {
    fn grow(&mut self) {
    fn grow(&mut self) {
    fn hash(&self, v: Val) -> u64 {
    fn heap_room(&mut self, end: usize) {
    fn is(&self, row: u64, h: u64, header: Header, parts: Run) -> Option<usize> {
    fn more_room(&mut self, end: usize) {
    fn more_stack(&mut self, to: usize) {
    fn next_generation(&mut self) {
    fn put(&mut self, row: usize, h: u64, at: usize) {
    fn reset(&mut self) {
    fn row(&self, key: [u64; N]) -> usize {
    fn word(&self, at: usize) -> &'h Cell<u64> {
    forgotten: bool,
    given_back: usize,
    hash: u64,
    heap: Cells,
    heap: Room<'h>,
    high: usize,
    if rows
    kept: Table<'h>,
    last: usize,
    memory: &'h Memory,
    met_again: usize,
    most: u32,
    next_atom: Atom,
    old: Table<'h>,
    opened: (Exact<1>, Vec<[u32; 2]>),
    openings_made: u32,
    paid: usize,
    pub broke: Vec<String>,
    pub by_identity: bool,
    pub comparisons_nest: bool,
    pub computes_at_length: bool,
    pub cp: usize,
    pub fn as_kind(&self, v: Val, kinds: &[Kind]) -> Run<'h> {
    pub fn aux(&self, v: Val) -> u32 {
    pub fn between(&self, from: usize, to: usize) -> Run<'h> {
    pub fn bind(&mut self, env: Env, v: Val) -> Env {
    pub fn binder_of(&self, x: Val) -> u32 {
    pub fn cell(&self, v: Val) -> Val {
    pub fn clear(&mut self) {
    pub fn cost(&self) -> (u64, u64) {
    pub fn cx_bind(&mut self, env: Env, v: Val) -> Env {
    pub fn find(&self, key: [u64; N]) -> Option<u64> {
    pub fn forget_values(&mut self) {
    pub fn frame(&mut self, lv: Lenv, values: impl IntoIterator<Item = Val>) -> Env {
    pub fn fresh(&mut self, avoid: u64) -> Atom {
    pub fn fresh_var(&mut self, level: u32, ty: Val) -> Val {
    pub fn get(&self, env: Env, ix: u32) -> Val {
    pub fn get(&self, key: [u64; N]) -> u64 {
    pub fn has_forgotten(&self) -> bool {
    pub fn header(&self, v: Val) -> Header {
    pub fn holds_beside(&mut self, bytes: usize) {
    pub fn inst_level(&mut self, l: Level, args: Levels) -> Level {
    pub fn inst_levels(&mut self, ls: Levels, args: Levels) -> Levels {
    pub fn keep(&mut self, v: Val) {
    pub fn kind(&self, v: Val) -> Kind {
    pub fn kind_of(&self, v: Val) -> Option<Kind> {
    pub fn len(&self) -> usize {
    pub fn level_of_atom(&self, x: Atom) -> u32 {
    pub fn make(
    pub fn mk(&mut self, kind: Kind, aux: u32, parts: impl IntoIterator<Item = Val>) -> Val {
    pub fn mk_frame(
    pub fn new() -> Self {
    pub fn part(&self, v: Val, k: usize) -> Val {
    pub fn parts(&self, v: Val) -> Run<'h> {
    pub fn price_terms_anew(&mut self) {
    pub fn push(&mut self, v: Val) {
    pub fn pushed(&self, from: usize) -> Run<'h> {
    pub fn put(&mut self, key: [u64; N], value: u64) {
    pub fn raise_sp(&mut self, to: usize) {
    pub fn raw<const N: usize>(&mut self, values: [Val; N]) -> Run<'h> {
    pub fn read_var(&mut self, level: u32, ty: Val) -> Val {
    pub fn set_cell(&self, v: Val, to: Val) {
    pub fn slot(&self, at: usize) -> &'h Cell<u64> {
    pub fn tick(&mut self) {
    pub fn var(&mut self, level: usize, ty: Val) -> Val {
    pub fn var_of(&mut self, level: usize, ty: Val, binder: u32) -> Val {
    pub fn will_hold_beside(&mut self, bytes: usize) {
    pub fn words_of(&self, v: Val) -> Run<'h> {
    pub forgets_late: bool,
    pub given_up_met: Option<crate::term::BlankId>,
    pub keeps_folded: bool,
    pub lazily: bool,
    pub leaves_matches: bool,
    pub meter: Meter,
    pub names_atoms: bool,
    pub names_lines: bool,
    pub of_items: crate::kept::Kept,
    pub reads: Reads,
    pub reads_empty_types: bool,
    pub refused: (crate::term::Tm, u32, [Val; 2]),
    pub refused_after: Vec<(usize, usize)>,
    pub refused_within: Vec<(crate::term::Tm, u32)>,
    pub sp: usize,
    pub terms: &'h Terms,
    pub(crate) again: Exact<2>,
    pub(crate) again_since: u32,
    pub(crate) aside: Option<Box<Machine<'h>>>,
    pub(crate) audit: crate::audit::Audit,
    pub(crate) base: usize,
    pub(crate) blanks: crate::blank::Blanks,
    pub(crate) by_turns: bool,
    pub(crate) calls: Vec<Activation>,
    pub(crate) checked_in: [Val; 2],
    pub(crate) closed_values: Exact<2>,
    pub(crate) conv: crate::conv::State<'h>,
    pub(crate) dropped_unheld: u32,
    pub(crate) entries: Vec<crate::check::Entry>,
    pub(crate) epoch: u32,
    pub(crate) floor: usize,
    pub(crate) fn add(&mut self, m: &Machine, p: Val) {
    pub(crate) fn begin(&mut self, steps: u64, bytes: u64, floor: usize) {
    pub(crate) fn begin_again(&mut self, steps: u64, floor: usize) {
    pub(crate) fn begin_object(&mut self, tag: Tag, flags: u64, parts: usize) -> Begun {
    pub(crate) fn comes_first(&self, r: Val, s: Val) -> bool {
    pub(crate) fn end_object(&mut self, mut it: Begun, kind: Kind, tag: Tag, aux: u32) -> Val {
    pub(crate) fn get(self, env: Env, ix: u32) -> Val {
    pub(crate) fn has_written(&mut self, bytes: usize) {
    pub(crate) fn heap_top(&self) -> usize {
    pub(crate) fn make_of<const N: usize>(
    pub(crate) fn new(g: &'h Globals, memory: &'h Memory) -> Machine<'h> {
    pub(crate) fn new(less: u32) -> Option<Memory> {
    pub(crate) fn new_binder(&mut self) -> u32 {
    pub(crate) fn opened_at(&mut self, binder: u32, level: u32) -> Atom {
    pub(crate) fn opened_once(&mut self, binder: u32, level: u32) -> Atom {
    pub(crate) fn rest(&mut self) {
    pub(crate) fn result_of(&mut self, kind: Kind, aux: u32, parts: Run, dear: bool) -> Val {
    pub(crate) fn stack(&self) -> Stack<'h> {
    pub(crate) fn stepped(&self, v: Val) -> &'h Cell<u64> {
    pub(crate) fn take_aside(&mut self) -> Box<Machine<'h>> {
    pub(crate) fn unweighed<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> T {
    pub(crate) fn weigh(&mut self) {
    pub(crate) fn wide(&mut self, len: usize, mut limb: impl FnMut(usize) -> u64) -> Val {
    pub(crate) fn words(&self) -> usize {
    pub(crate) g: &'h Globals,
    pub(crate) given: Exact<1>,
    pub(crate) heads: Exact<1>,
    pub(crate) joined: Exact<1>,
    pub(crate) last_kept: (u64, u64),
    pub(crate) lasting: Pen,
    pub(crate) literals: Exact<1>,
    pub(crate) loops: Exact<1>,
    pub(crate) methods: Exact<4>,
    pub(crate) need: crate::need::Need,
    pub(crate) older: usize,
    pub(crate) outer_calls: usize,
    pub(crate) owed: Vec<crate::hold::Held>,
    pub(crate) owed_args: Vec<Tm>,
    pub(crate) owed_first: Vec<crate::hold::Held>,
    pub(crate) owed_types: Vec<(Tm, crate::scope::Cx, Result<Val, (Tm, crate::Held)>)>,
    pub(crate) pen: Pen,
    pub(crate) pending: Vec<Val>,
    pub(crate) reading: crate::read::Reading,
    pub(crate) recurring: Option<(Kind, u32)>,
    pub(crate) refused_at: (u32, Val),
    pub(crate) refused_by: crate::check::RefusedBy,
    pub(crate) shapes: Shapes,
    pub(crate) spans: Map<Held, Span>,
    pub(crate) unread: Exact<1>,
    pub(crate) unrolled: (u64, u32),
    pub(crate) unrolling: u32,
    pub(crate) wide: Map<(Tm, u32), &'h [u32]>,
    pub(crate) written_lines: Map<u64, crate::term::Name>,
    pub(crate) zero: ConId,
    ready: usize,
    rows.resize(rows.len().max(len), free);
    rows: [Cells; 3],
    rows: Room<'h>,
    rows: Vec<([u64; N], u64)>,
    stack: Cells,
    stack: Room<'h>,
    taken: usize,
    taken: usize,
    top: usize,
    weighed: usize,
    weighed_at: usize,
    written: usize,
    young: Table<'h>,
    youngest: usize,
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[inline(always)]
#[inline(always)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What one thread computes with: the heap of values, the stack of environments, and the meter.
/// A row of a table is the upper half of an object's hash over its offset.
/// Above the level of any variable.
/// An object whose parts are being written.
/// Below so many rows, as a power of two, nothing is forgotten.
/// Free memory is reckoned from the step limit, or from this many steps if the limit is lower: a lower limit makes no step dearer.
/// From N words, compared whole, to one. It forgets nothing within a task.
/// From so many words of values on, `forget_values` gives them back.
/// Lists keep room for so many entries.
/// Marks the number of a variable that `opened_at` has made.
/// Objects by their parts, in the first 2^`bits` rows.
/// So many words of the heap are asked for at a time.
/// The binder of what a reading binds.
/// The checker's context lies below this place of the stack, and evaluation's frames above.
/// The key of `heads`, and the mark there of what was kept.
/// The same where values are told apart by their words.
/// To so many rows at least, if there is room.
/// What is used beyond so many words is given back after the task.
const AHEAD: usize = 1 << 17;
const ALWAYS: u32 = 16;
const BY_IDENTITY: u32 = if usize::BITS > 32 { 22 } else { 20 };
const CONTEXT: usize = 1 << 18;
const FIRST: u32 = 10;
const FIRST_FRESH: Atom = 1 << 24;
const FREE: u64 = 20_000_000;
const HASH: u64 = !0 << 32;
const MANY_WORDS: usize = 1 << 22;
const MAX_ROWS: usize = 1 << 26;
const USUAL: usize = 1 << 17;
fn mix(h: u64, w: u64) -> u64 {
impl Begun {
impl Drop for Machine<'_> {
impl Memory {
impl Stack<'_> {
impl Table<'_> {
impl<'h> Machine<'h> {
impl<const N: usize> Default for Exact<N> {
impl<const N: usize> Exact<N> {
pub struct Exact<const N: usize> {
pub struct Machine<'h> {
pub(crate) const FEW: usize = 1 << 10;
pub(crate) const KEPT: u64 = 1 << 8;
pub(crate) const OPENED: Atom = 1 << 31;
pub(crate) const READ: u32 = u32::MAX;
pub(crate) fn head_of(kind: Kind, aux: u32) -> [u64; 1] {
pub(crate) fn lengthen<T: Clone>(rows: &mut Vec<T>, len: usize, free: T) {
pub(crate) struct Begun {
pub(crate) struct Memory {
pub(crate) struct Stack<'h>(Room<'h>);
struct Table<'h> {
use crate::force::Activation;
use crate::globals::{ConId, Globals};
use crate::hash::Map;
use crate::held::{Held, Span};
use crate::limit::{Limit, Meter, limit};
use crate::raw::{Cells, Room, commit, release};
use crate::reads::Reads;
use crate::shape::Shapes;
use crate::term::{Level, Levels, Pen, Terms, Tm};
use crate::value::*;
use std::cell::{Cell, OnceCell};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
