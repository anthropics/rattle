




















































































                            terms.words.mend(chunk, at, kept)
                        #[allow(unsafe_code)]
                        // SAFETY: no other pen has this node's id yet, and no borrow of its operands is held here.
                        return made;
                        return true;
                        self.pen.reserved -= 1;
                        terms.words.recycle(&mut chunk)
                        unsafe {
                        };
                    #[allow(unsafe_code)]
                    .count();
                    .expect("spare")
                    .iter()
                    .iter()
                    .lock()
                    .map(Chunk::room)
                    .spare
                    .sum();
                    .take_while(|c| !c.since_mark(t as usize))
                    // SAFETY: what named this draft's nodes has ended with its part.
                    0
                    Binder::Cof => (CLAM, &[body]),
                    Binder::Dim => (ILAM, &[body]),
                    Binder::Proof(c) => (LAMP, &[c, body]),
                    Binder::Term => (LAM, &[body]),
                    continue;
                    Err(_) => self.publish(hash(), same, |_| t),
                    Err(other) => row = other,
                    Err(other) if same(other) => other,
                    far.extend((x >= 63 && flags & FUZZY == 0).then_some(x));
                    flags |= tidy(&mut far);
                    if let Some(&kept) = other.get(&terms.words.word(at)) {
                    if some {
                    LEVEL
                    made = make(self.pen);
                    mask |= 1 << x.min(63);
                    Ok(_) => t,
                    Ok(_) => {
                    self.draft.spare.push(chunk);
                    terms.spare.lock().expect("spare").push(chunk);
                    unsafe {
                    }
                    }
                    }
                    };
                && let Some(t) = all.take_while(|&t| t != 0).find(|&t| same(t))
                .copied()
                .get(at as usize & draft.len().wrapping_sub(1))
                .map(|it| it.join())
                .map(|k| s.spawn(move || ids(k * 50_000)))
                .or_else(shared);
                .or_else(|| self.words.chunk(low && !drafted, HEAD + tail.len()))
                // (a few of the usual size keep their pages)
                // (much room in small pieces is no full store: a new session would have it whole)
                // of the variables from 63 on it is known only that they lie below the bound
                all[n as usize] = terms.build(pen).mk(Node::Nat(n));
                at = (at + 1) & last;
                at = if at + 1 < wider.rows.len() { at + 1 } else { 0 };
                chunk.take_back();
                continue;
                far.dedup();
                far.sort_unstable();
                fit.min_by_key(|&k| all[k].room()).map(|k| all.remove(k))
                for at in (plain(tag, len) - inner..len).map(|k| t as usize + HEAD + k) {
                for x in known.iter().filter_map(|x| x.checked_sub(under)) {
                if !some || self.flags(t) & FUZZY == 0 {
                if far.len() > 4 * MAX_FAR {
                if let Some(make) = make.take() {
                if self.draft.spare.len() >= 8 || chunk.room() > 1 << 16 {
                let (n, inner) = self.terms.lams(body);
                let (tag, kids): (_, &[Tm]) = match binder {
                let (tag, len) = (terms.head(t) as u8 & 63, terms.ops(t).len());
                let [low, high] = [1, 2].map(|k| self.words.word(self.behind(t) + k));
                let before = work.len();
                let chunk = filled.get_mut(passed).unwrap_or(&mut self.pen.chunks[2]);
                let fit = (0..all.len()).filter(|&k| all[k].room() >= HEAD + tail.len());
                let full = self.words.ended() && left < LONGEST;
                let inner = usize::from(matches!(tag, LAM | ILAM | CLAM | LAMP));
                let left: usize = self
                let new = u64::from(hash) << 32 | u64::from(made);
                let ones = |n: u32| (1u64 << n) - 1;
                let open = if self.terms.level_scope(l) > 0 {
                let some = self.mask(t) >> lo & !(u64::MAX << (hi - lo)) != 0;
                let t = make(self.pen);
                let t = terms.write(self.pen, true, tag, flags, ops);
                let unknown = 63u32.saturating_sub(under)..l.min(63);
                limit(if full { Limit::Ids } else { Limit::Memory })
                mask |= (m - DEEP).checked_shr(under).unwrap_or(0) | if l > 63 { DEEP } else { 0 };
                mask |= (m - DEEP).checked_shr(under).unwrap_or(0);
                mask |= m.checked_shr(under).unwrap_or(0);
                mask |= ones(unknown.end.max(unknown.start)) - ones(unknown.start);
                match first.compare_exchange(0, t, AcqRel, Acquire) {
                match table.rows[at].compare_exchange(0, new, AcqRel, Acquire) {
                meter.tick((work.len() - before) as u64);
                other.insert(t, kept);
                passed += filled[passed..]
                return t;
                return t;
                return t;
                return t;
                return true;
                same,
                self.pen.draft.lists && (self.pen.draft.open || self.pen.draft_lists(terms))
                self.pen.draft.rows.push(t);
                std::mem::swap(first, &mut self.chunks[2]);
                terms.first_over(kid).store(DRAFT | t, Relaxed);
                Tm(self.intern(ELIM, flags | self.open(l), &[d.0, s, l.0, n, k], &[]))
                Tm(self.intern(tag, 0, &[n + 1, inner.0], w(kids)))
                Tm(self.intern(TYPE, open, &[l.0], &[]))
                u64::from(low) | u64::from(high) << 32
                work.extend(self.kids(t).map(|(c, k)| (c, d + k)));
                youngest,
                |pen| terms.write(pen, false, tag, flags, ops),
                || hash,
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
                };
                };
            && !args.is_empty()
            && before.len() < room(g)
            (f, args) = (g, all);
            (f, args) = (Tm(self.intern(APP, 0, &[f.0], as_words(now))), later);
            (mask, loose) = (1 << first.min(63), first + 1);
            (weight, loose) = (weight.saturating_add(self.weight(c)), loose.max(l));
            );
            *all = [before, args].concat();
            ..=4096 => (self.taken.iter()).for_each(|&at| self.table[at as usize] = 0),
            .chain(0..)
            .collect()
            .filter(|&row| row != 0)
            .filter_map(|at| Rows::node(table.rows[at].load(Acquire), hash));
            .flat_map(|w| w.to_le_bytes())
            .for_each(|t| t.0 = *other.get(&t.0).unwrap_or(&t.0));
            .into_iter()
            .iter()
            .iter()
            .map(|[_, sort, _, _, indices]| (sort, indices as usize, args))
            .map(|[low, high]| u64::from(low) | u64::from(high) << 32)
            .map(|row| row.load(Relaxed))
            .rows
            .take(o[0] as usize)
            // (in this order, since the list may find no room)
            // (the least that is large enough, so that a draft that comes again needs no more)
            0
            0
            0 => {
            [0, 1, 2, 3, 3, 3]
            _ => (0, t),
            _ => (self.table, self.taken) = Default::default(),
            _ => MAX_ARGS,
            _ => self.pen.draft.open && (!kids.is_empty() || matches!(tag, NAT..=STR)),
            _ => self.publish(hash(), same, make),
            _ => self.words.word(self.behind(t)),
            _ => Tm(self.intern(tag, 0, &ops[..plain(tag, ops.len())], as_words(kids))),
            _ => unreachable!("no term"),
            _ => {
            _ => {}
            _ if self.pen.draft.lists => false,
            all
            And(a, b) => go(COFAND, w(&[a, b]), &[]),
            APP => App(o(0), from(1)),
            App(f, args) => self.app(f, args),
            at = if at + 1 < table.rows.len() { at + 1 } else { 0 };
            b.mk(Node::InS(less));
            BIG => Big(as_words(from(0))),
            Big(digits) => go(BIG, digits, &[]),
            Bot => go(COFBOT, &[], &[]),
            BOX => Box(four(), from(4).as_chunks().0),
            Box(o, ts) => go(BOX, w(&o), w(ts.as_flattened())),
            CAP => Cap(four(), from(4).as_chunks().0),
            Cap(o, ts) => go(CAP, w(&o), w(ts.as_flattened())),
            CHAR => Char(char::from_u32(w(0)).unwrap_or_default()),
            Char(c) => Tm(self.intern(CHAR, flags, &[c.into()], &[])),
            CLAM => Lam(Binder::Cof, o(2)),
            COE => Coe(four()),
            Coe(o) => go(COE, w(&o), &[]),
            COFAND => And(o(0), o(1)),
            COFBOT => Bot,
            COFEQ => Eq(o(0), o(1)),
            COFOR => Or(o(0), o(1)),
            CofSort => go(COFTYPE, &[], &[]),
            COFSYM => Sym(SymId(w(0))),
            COFTOP => Top,
            COFTYPE => CofSort,
            CON => Con(ConId(w(0)), from(1)),
            Con(c, ts) => go(CON, &[c.0], w(ts)),
            Data(d, s, l) => Tm(self.intern(DATATY, flags | self.open(l), &[d.0, s, l.0], &[])),
            DATATY => Data(DataId(w(0)), w(1), Levels(w(2))),
            DEF => Def(DefId(w(0)), Levels(w(1))),
            Def(d, l) => Tm(self.intern(DEF, flags | self.open(l), &[d.0, l.0], &[])),
            DELAY => Delay(o(0)),
            Delay(t) => go(DELAY, &[t.0], &[]),
            draft
            drop(alone);
            drop(b);
            ELIM => Elim(DataId(w(0)), w(1), Levels(w(2)), w(3), w(4)),
            Elim(d, s, l, n, k) => {
            Eq(a, b) => go(COFEQ, w(&[a, b]), &[]),
            EXT => Ext(w(0), o(1), from(2).as_chunks().0),
            Ext(n, a, faces) => go(EXT, &[n, a.0], w(faces.as_flattened())),
            EXTAPP => ExtApp(o(0), from(1)),
            ExtApp(t, rs) => go(EXTAPP, &[t.0], w(rs)),
            EXTLAM => ExtLam(o(0)),
            ExtLam(t) => go(EXTLAM, &[t.0], &[]),
            far.extend((first >= 63).then_some(first));
            FCOE => FCoe(four()),
            FCoe(o) => go(FCOE, w(&o), &[]),
            flags &= !FUZZY;
            flags |= DIM;
            flags |= self.flags(c);
            flags |= tidy(&mut far);
            for mut chunk in self.draft.filled.drain(..) {
            for n in (from..200_000).chain(0..from) {
            growing: Mutex::default(),
            HCOM => HCom(four(), from(4).as_chunks().0),
            HCom(o, ts) => go(HCOM, w(&o), w(ts.as_flattened())),
            I0 => Zero,
            I1 => One,
            if !far.is_sorted_by(|a, b| a < b) {
            if !other.is_empty() {
            if far.len() > MAX_FAR { FUZZY } else { 0 }
            if first != Some(0)
            if hi <= 63 {
            if hi == self.loose(t) {
            if kept != t {
            if let Some(first) = self.draft.filled.first_mut() {
            if let Some(t) = first.filter(|&t| t != 0 && same(t)) {
            if let Some(t) = Rows::node(row, hash).filter(|&t| same(t)) {
            if lo >= hi {
            if m < DEEP {
            if row == 0 {
            if seen.insert((t, d)) {
            ILAM => Lam(Binder::Dim, o(2)),
            INS => InS(o(0)),
            InS(t) => go(INS, &[t.0], &[]),
            Interval => go(ITYPE, &[], &[]),
            it => it.unwrap_or_else(|| self.growing.lock().expect("the table")),
            ITYPE => Interval,
            LAM => Lam(Binder::Term, o(2)),
            LAM | ILAM | CLAM | LAMP => (it.word(HEAD), Tm(it.word(HEAD + 1))),
            Lam(binder, body) => {
            LAMP => Lam(Binder::Proof(o(2)), o(3)),
            LATER => Later(o(0)),
            Later(t) => go(LATER, &[t.0], &[]),
            let (c, under) = (Tm(c), binds(tag, first, k));
            let (lo, hi) = (lo + d, (hi + d).min(self.loose(t)));
            let (m, l) = (self.mask(c), self.loose(c).saturating_sub(under));
            let (now, later) = args.split_at(args.len().min(room(f)));
            let (tag, ops) = (terms.head(t) as u8 & 63, terms.ops(t));
            LET => Let(o(0), o(1), o(2)),
            let far = if flags & FUZZY == 0 { &far[..] } else { &[] };
            let first = youngest.map(|&kid| terms.first_over(kid).load(Acquire));
            let full = std::mem::replace(chunk, new.unwrap_or_else(none));
            let kept = self.lasting(youngest, || terms.hash(tag, ops), same, |_| t);
            let least = |all: &mut Vec<Chunk>| {
            let less = b.mk(Node::ExtApp(wide, &vec![zero; 66_000]));
            let mut all = vec![Tm(0); 200_000];
            let mut at = (it >> 32) as usize & last;
            let mut at = wider.home((row >> 32) as u32);
            let mut b = terms.build(pen);
            let mut row = table.rows[at].load(Acquire);
            let new = (spare.flatten())
            let none = || {
            let pen = &mut Pen::default();
            let same = |a: u32| terms.head(a) == terms.head(t) && terms.ops(a) == terms.ops(t);
            let shared = || least(&mut self.spare.lock().expect("spare"));
            let spare = drafted.then(|| least(&mut pen.draft.spare).or_else(shared));
            let wide = b.mk(Node::ExtApp(zero, &vec![zero; 70_000]));
            let wider = filled(4 * (self.taken.len() + 1).next_power_of_two(), 0);
            let youngest = ops[plain(tag, ops.len())..].iter().max();
            Let(a, t, u) => go(LET, w(&[a, t, u]), &[]),
            LEVEL
            limit(Limit::Memory)
            limit(Limit::Rows)
            LIST | MAX => {
            LONGEST
            LONGEST / 2
            MOVED => Moved(o(0), from(1)),
            Moved(t, at) => Tm(self.intern(MOVED, self.terms.flags(t) & !FUZZY, &[t.0], w(at))),
            narrow @ ..WIDE => 32 - narrow.leading_zeros(),
            narrow @ ..WIDE => narrow.into(),
            NAT => Nat(u64::from(w(0)) | u64::from(w(1)) << 32),
            Nat(n) => go(NAT, &[n as u32, (n >> 32) as u32], &[]),
            Node::Elim(.., shared, _) => shared as usize,
            Node::Lam(binder, _) => self.mk(Node::Lam(binder, kids[0])),
            Node::Lam(Binder::Proof(_), _) => self.mk(Node::Lam(Binder::Proof(kids[0]), kids[1])),
            None if fits(7) => return,
            old = std::mem::replace(&mut self.table, wider);
            One => go(I1, &[], &[]),
            Or(a, b) => go(COFOR, w(&[a, b]), &[]),
            OUTS => OutS(o(0)),
            OutS(t) => go(OUTS, &[t.0], &[]),
            PATHCON => PathCon(ConId(w(0)), Levels(w(1))),
            PathCon(c, l) => Tm(self.intern(PATHCON, flags | self.open(l), &[c.0, l.0], &[])),
            pen,
            pen.begin_draft();
            pen.draft.filled.extend(drafted.then_some(full));
            pen.drop_draft(&terms);
            pen.wide = [far, whole];
            pens: AtomicUsize::new(0),
            PI => Pi(o(0), o(1)),
            Pi(a, b) => go(PI, w(&[a, b]), &[]),
            PRF => Star,
            PrfSort(a) => go(PRFTYPE, &[a.0], &[]),
            PRFTYPE => PrfSort(o(0)),
            PRIM => Prim(w(0), from(1)),
            Prim(op, ts) => go(PRIM, &[op], w(ts)),
            PROJ => Proj(o(1), Name(w(0))),
            Proj(t, l) => go(PROJ, &[l.0, t.0], &[]),
            REC => Rec(Labels(w(0)), from(1)),
            Rec(l, ts) => go(REC, &[l.0], w(ts)),
            Record(r, l) => Tm(self.intern(RECORDTY, flags | self.open(l), &[r.0, l.0], &[])),
            RECORDTY => Record(RecId(w(0)), Levels(w(1))),
            RECTY => RecTy(Labels(w(0)), from(1)),
            RecTy(l, ts) => go(RECTY, &[l.0], w(ts)),
            return it as u32;
            return self.lasting(
            return self.publish(hash(), same, make);
            return;
            return;
            return;
            seed: RandomState::new().hash_one(0) as u32,
            self.begin_draft();
            self.chunks[2].take_back();
            self.draft.close();
            self.hold();
            self.hold();
            self.intern(LIST, 0, words, &[])
            self.pen.reserved = BATCH;
            self.pen.seen[row] = (key, make(self));
            self.seen.clear();
            self.table[at] = it;
            self.taken.clear();
            self.taken.push(at as u32);
            Some((_, t)) if same(t) => return t,
            Some((kid, 0)) => {
            spare: Mutex::default(),
            Star => go(PRF, &[], &[]),
            STR => Str(Name(w(0))),
            Str(s) => Tm(self.intern(STR, flags, &[s.0], &[])),
            Sub(a, c, u) => go(SUBTY, w(&[a, c, u]), &[]),
            SUBTY => Sub(o(0), o(1), o(2)),
            Sym(p) => Tm(self.intern(COFSYM, SYM, &[p.0], &[])),
            SYS => Sys(from(0).as_chunks().0),
            Sys(faces) => go(SYS, w(faces.as_flattened()), &[]),
            t if same(t) => t,
            table: None,
            table: std::array::from_fn(|_| Apart(RwLock::new(table.clone()))),
            taken: Apart(AtomicUsize::new(0)),
            TCOE => TCoe(four(), from(4)),
            TCoe(o, ix) => go(TCOE, w(&o), w(ix)),
            terms.reserve(door);
            terms.words.top()
            terms: self,
            THE => The(o(0), o(1)),
            The(a, t) => go(THE, w(&[a, t]), &[]),
            Top => go(COFTOP, &[], &[]),
            TYPE => Type(Level(w(0))),
            Type(l) => {
            V(o) => go(VTY, w(&o), &[]),
            VAR => Var(w(0)),
            Var(ix) => go(VAR, &[ix], &[]),
            VIN => VIn([0, 1, 2, 3, 4, 5].map(o)),
            VIn(o) => go(VIN, w(&o), &[]),
            VPROJ => VProj([0, 1, 2, 3, 4].map(o)),
            VProj(o) => go(VPROJ, w(&o), &[]),
            VTY => V(four()),
            while self.table[at] != 0 {
            while wider.rows[at].load(Relaxed) != 0 {
            whole.clear();
            whole.extend([loose, mask as u32, (mask >> 32) as u32, far.len() as u32]);
            whole.extend_from_slice(far);
            whole.extend_from_slice(ops);
            wider.rows[at].store(row, Relaxed);
            words,
            Zero => go(I0, &[], &[]),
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
            } else if l > 0 {
            } else if let Some(known) = self.far(c) {
            };
            };
        #[allow(unsafe_code)]
        #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
        #[repr(transparent)]
        $(#[$doc])*
        &mut self,
        &mut self,
        ((row >> 32) as u32 == hash || row == 0).then_some(row as u32)
        ((u64::from(hash) * self.rows.len() as u64) >> 32) as usize
        (0..500_000).fold(zero, |t, _| terms.build(other).mk(Node::OutS(t)));
        (0..n).fold(body, |b, _| self.mk(Node::Lam(Binder::Term, b)))
        (all.iter()).for_each(|t| self.words.near(t.0 as usize).fetch());
        (it.word(0) as u8 & 63 == APP).then(|| (Tm(it.word(HEAD)), args()))
        (it.word(0) as u8 & 63 == tag).then(|| std::array::from_fn(|k| it.word(HEAD + k)))
        (ops.iter()).fold(self.seed ^ u32::from(tag), |h, &w| step(h, w))
        (rows.iter()).for_each(|&t| terms.first_over(t).store(0, Relaxed));
        (self.draft.lists, self.draft.asked) = (true, 0);
        (self.flags(t) & FUZZY == 0).then(|| self.words.get(end + 1, self.words.word(end) as usize))
        (self.head(t.0) >> 10) as u8
        (self.head(t.0) >> 6) as u8 & 15
        (wider.rows.iter().step_by(512)).for_each(|row| row.store(0, Relaxed));
        // (each page of 4 KiB is touched before the doors are shut, and the old table is unmapped after they open)
        // (its own first: what another pen adds meanwhile must not give a level a second id here)
        // (no arm can fail, so that a match on a few forms reads those alone)
        // (whatever happens from here on, its room is not used again)
        // A node over a child in the draft can only be in the draft; the first is noted in its youngest drafted child.
        // a pen of their own, which no other list is written with
        // SAFETY: it is a node's third word, which `write` lays before the id is known, and no other reader of this file takes.
        // SAFETY: no id that is in use names the free part of a pen's chunk: it is new, or held a draft that was dropped.
        // What a task derives is apart from what frames write, so that no draft depends on when it was derived.
        _ => 0,
        _ => 0,
        assert!(!self.draft.open);
        assert!((1..=24).all(|n| terms.build(pen).identity(n).stand_for_themselves()));
        assert!(all.into_iter().all(|it| it.expect("no panic") == last));
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(fill)).is_err());
        assert!(wide || loose == 64 - mask.leading_zeros());
        assert_eq!(tops[0], tops[3]);
        BOX => u32::from(k >= 4 && k % 3 == 2),
        Builder {
        doms.iter().rev().fold(cod, |b, &a| self.mk(Node::Pi(a, b)))
        doors.iter_mut().for_each(|door| **door = wider.clone());
        drop(doors);
        EXT => first,
        f
        false
        far.clear();
        for &t in &rows {
        for (k, &c) in ops[plain(tag, ops.len())..].iter().enumerate() {
        for it in old.into_iter().filter(|&it| it != 0).chain([it]) {
        for row in old
        hash: impl Fn() -> u32,
        hash: u32,
        HCOM | CAP => u32::from(k >= 4 && k % 2 == 1),
        HCOM, VTY, VIN, VPROJ, BOX, CAP, LIT, COFSYM, SPEC, NAT, BIG, CHAR, STR, MOVED, DELAY,
        if !drafted {
        if !self.pen.draft.open {
        if 2 * self.taken.len() >= self.table.len() {
        if chunk.room() < HEAD + tail.len() {
        if fits(6) {
        if fits(6) {
        if let Node::App(g, before) = terms.node(f)
        if let Some(it) = found {
        if mask == 0 {
        if matches!(tag, ITYPE..=CAP | COFSYM | PRIM) {
        if ops.len() + HEAD >= most || tag == VAR && first >= (1 << 24) - 1 {
        if over_new.is_none() {
        if self.draft.asked > 1 << 10 || terms.words.low_taken() > 1 << 22 {
        if self.draft.open {
        if self.draft.open {
        if self.pen.reserved == 0 {
        if self.pen.reserved == 0 || self.table.is_none() {
        if self.pen.seen[row].0 != key || cfg!(antt_plain_way) {
        if self.table.is_none() {
        if self.terms.levels(levels).iter().any(open) {
        if tag == VAR {
        if whole.capacity() < 1 << 12 {
        if wide {
        ILAM, CLAM, LAMP, EXT, EXTBODY, EXTLAM, EXTAPP, SUBTY, INS, OUTS, SYS, COE, FCOE, TCOE,
        it.run(HEAD, len(it))
        Labels(self.list(as_words(names)).0)
        LAM | ILAM | CLAM | EXTLAM => 1,
        LAM | ILAM | CLAM | LAMP => 2,
        LATER, PRIM, LIST, BYTES, MAX
        let (all, mut args) = (&mut Vec::new(), args);
        let (e, args) = self.app(t)?;
        let (mut at, mut make, mut made) = (table.home(hash), Some(make), 0);
        let (mut filled, mut passed) = (std::mem::take(&mut self.pen.draft.filled), 0);
        let (mut flags, mut mask, mut loose, mut weight) = (flags, 0, 0, 1u8);
        let (table, draft) = (self.table.as_ref().expect("held"), &self.pen.draft.table);
        let (tag, o) = (self.head(t.0) as u8 & 63, self.ops(t.0));
        let (tag, ops) = (self.terms.head(t.0) as u8 & 63, self.terms.ops(t.0));
        let (tail, low) = (if wide { &whole } else { ops }, matches!(tag, LIST | MAX));
        let (terms, kids) = (self.terms, &ops[plain(tag, ops.len())..]);
        let (terms, mut other) = (self.terms, crate::hash::Map::default());
        let (terms, pen) = (Terms::new(1 << 22), &mut Pen::default());
        let (terms, pen) = (Terms::new(1 << 22), &mut Pen::default());
        let [mut far, mut whole] = std::mem::take(&mut pen.wide);
        let all = (table.home(hash)..table.rows.len())
        let all = std::thread::scope(|s| {
        let alone = match self.growing.try_lock().ok() {
        let apart = self.pen.draft.lists && !kids.is_empty();
        let args = || words_as(it.run(HEAD + 1, len(it).wrapping_sub(1)));
        let chunk = &mut pen.chunks[if drafted { 2 } else { usize::from(low) }];
        let door = *(self.pen.door).get_or_insert_with(|| terms.pens.fetch_add(1, Relaxed) % DOORS);
        let drafted = match tag {
        let each = move |(k, &c)| (Tm(c), binds(tag, first, k));
        let end = self.behind(t) + 3;
        let fill = || (0..1 << 22).fold(zero, |t, _| terms.build(pen).mk(Node::InS(t)));
        let first = o.first().copied().unwrap_or(0);
        let first = ops.first().copied().unwrap_or(0);
        let fits = |eighths| taken * 8 <= len() * eighths;
        let found = own.take_while(|&it| it != 0).find(|&it| is(it));
        let four = || [o(0), o(1), o(2), o(3)];
        let from = |k: usize| words_as::<Tm>(it.run(HEAD + k, len(it).wrapping_sub(k)));
        let hash = terms.hash(tag, ops) ^ if apart { !0 } else { 0 };
        let head = [head | len.min(LONG) << 18, second, link];
        let head = u32::from(tag) | u32::from(flags) << 6 | u32::from(weight) << 10;
        let ids = |from: u64| {
        let is = |it: u64| (it >> 32) as u32 == hash && same(it as u32);
        let it = self.words.near(t as usize);
        let it = self.words.near(t.0 as usize);
        let it = self.words.near(t.0 as usize);
        let it = self.words.near(t.0 as usize);
        let it = self.words.near(t.0 as usize);
        let last = ids(0);
        let last = self.table.len() - 1;
        let len = ops.len() as u32;
        let len = || self.table[door].0.read().expect("the table").rows.len();
        let link = if drafted { DRAFT } else { 0 };
        let most = if matches!(tag, BYTES | BIG) {
        let mut doors = (self.table.each_ref()).map(|door| door.0.write().expect("the table"));
        let mut go = |tag, front: &[u32], rest: &[u32]| Tm(self.intern(tag, 0, front, rest));
        let mut old = Vec::new();
        let mut ops = std::mem::take(&mut self.pen.ops);
        let mut ops = std::mem::take(&mut self.pen.ops);
        let mut rows = std::mem::take(&mut self.pen.draft.rows);
        let mut seen = crate::hash::Set::default();
        let mut work = vec![(t, 0)];
        let name = self.node(BYTES, 0, &ops);
        let new = |kid: &&u32| terms.first_over(**kid).load(Relaxed) >= DRAFT;
        let o = self.ops(n.0);
        let o = |k: usize| Tm(w(k));
        let old = doors[0].clone();
        let open = self.pen.draft.open && !self.pen.draft.lists;
        let open = |&l| self.terms.level_scope(l) > 0;
        let other = &mut Pen::default();
        let over_new = kids.iter().take_while(|_| open).filter(new).max();
        let own = (u64::from(hash)..).map_while(|at| {
        let pen = &mut Pen::default();
        let room = |f| match terms.node(f) {
        let row = step(step(key[0], key[1]), key[2]) as usize % 512;
        let same = |t: u32| terms.head(t) as u8 & 63 == tag && terms.ops(t) == ops;
        let second = if wide { WIDE | len } else { mask as u32 };
        let Some(first) = youngest.map(|&kid| self.terms.first_over(kid)) else {
        let Some(wider) = wider else {
        let t = self.node(tag, flags, &ops);
        let t = terms.write(self.pen, true, tag, flags, ops);
        let t = unsafe { self.words.push(chunk, &head, tail) };
        let table = Rows::new(8 * BATCH).unwrap_or_else(|| limit(Limit::Memory));
        let table = self.table.as_ref().expect("held");
        let taken = self.taken.0.fetch_add(BATCH, Relaxed) + BATCH;
        let terms = &Terms::new(1 << 24);
        let terms = self.terms;
        let terms = self.terms;
        let terms = Terms {
        let tidy = |far: &mut Vec<u32>| {
        let tops = [(); 4].map(|()| {
        let w = as_words::<Tm>;
        let w = |k: usize| it.word(HEAD + k);
        let wide = loose > 31 || len >= LONG;
        let wider = Rows::new(2 * len().max(taken)).or_else(|| Rows::new(taken / 2 * 3));
        let words = Words::new(words);
        let youngest = kids.iter().max().filter(|_| !apart);
        let zero = terms.build(pen).mk(Node::Zero);
        let zero = terms.build(pen).mk(Node::Zero);
        LET | COE | FCOE | TCOE => u32::from(k == 2),
        Level(self.intern(MAX, 0, words, &[]))
        Levels(self.list(as_words(levels)).0)
        LIST | VAR | DEF | TYPE | DATATY | ELIM | PATHCON | RECORDTY | NAT | BIG | CHAR | STR
        List(if words.is_empty() {
        LONG => (it.word(1) % WIDE) as usize,
        loop {
        make: impl FnOnce(&mut Pen) -> u32,
        make: impl FnOnce(&mut Pen) -> u32,
        match first.load(Acquire) {
        match it.word(0) as u8 & 63 {
        match it.word(0) as u8 & 63 {
        match n {
        match over_new.map(|&kid| (kid, terms.first_over(kid).load(Relaxed) - DRAFT)) {
        match self.table.len() {
        match self.terms.node(t) {
        match self.words.word(t.0 as usize + 1) {
        match self.words.word(t.0 as usize + 1) {
        Name(name)
        o[1..]
        o[plain(tag, o.len())..].iter().enumerate().map(each)
        ops.clear();
        ops.clear();
        ops.extend(front.iter().chain(rest));
        ops.extend(spelled(bytes));
        pen.begin_draft();
        pen.drop_draft(&terms);
        PI | LAMP => u32::from(k == 1),
        pub struct $name(pub u32);
        RECORDTY, ITYPE, I0, I1, COFTYPE, COFEQ, COFAND, COFOR, COFTOP, COFBOT, PRFTYPE, PRF, BIND,
        RECTY => k as u32,
        RECTY | REC | PROJ | CON | EXT | MOVED | PRIM => 1,
        roots
        rows.clear();
        same: impl Fn(u32) -> bool,
        same: impl Fn(u32) -> bool,
        self.0 < 1 << 10
        self.chunks[2].mark();
        self.draft.asked += 1;
        self.draft.open
        self.draft.open = true;
        self.drop_draft(terms);
        self.filled.clear();
        self.hold();
        self.loose(t) == 0
        self.mk(Node::Var(ix))
        self.mk_flagged(n, 0)
        self.open = false;
        self.ops(l.0)
        self.ops(l.0)
        self.pen.draft.close();
        self.pen.draft.put(u64::from(hash) << 32 | u64::from(t));
        self.pen.draft.rows = rows;
        self.pen.ops = ops;
        self.pen.ops = ops;
        self.pen.seen.resize(512, ([0; 3], 0));
        self.pen.seen[row].1
        self.rows.clear();
        self.rows.push(it as u32);
        self.table = None;
        self.table = Some(terms.table[door].0.read().expect("the table"));
        self.tagged(e, ELIM)
        self.tagged(t, DEF).map(|[d, ls]| (DefId(d), Levels(ls)))
        self.tagged(t, NAT)
        self.tagged(t, VAR).map(|[x]| x)
        self.taken.clear();
        self.words.word(t as usize)
        short => short as usize,
        t
        t
        t
        t.0 as usize + HEAD + (self.words.word(t.0 as usize + 1) % WIDE) as usize
        terms
        unsafe { self.words.cell(t as usize + 2) }
        use Node::*;
        use Node::*;
        VAR, DEF, LET, THE, TYPE, PI, LAM, APP, RECTY, REC, PROJ, DATATY, CON, ELIM, PATHCON,
        while !args.is_empty() {
        while let Some((t, d)) = work.pop() {
        words_as(self.ops(l.0))
        words_as(self.ops(l.0))
        youngest: Option<&u32>,
        zeroed(len).map(|rows| Arc::new(Rows { rows }))
        {
        {
        | COFSYM | BYTES | MAX => len,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if mask >= DEEP {
        } else {
        } else {
        } else {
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
    #[allow(unsafe_code)]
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
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[test]
    #[test]
    #[test]
    ($($(#[$doc:meta])* $name:ident),*) => { $(
    ) -> u32 {
    ) -> u32 {
    )* };
    );
    // Never read from a frame.
    /// [`crate::globals::Globals::sym`].
    /// [`DIM`], [`SYM`], [`LEVEL`].
    /// `f` applied to `args`; `f` itself if there is none.
    /// A builder. It holds up the table's growth while it lives: keep it for a short run of calls, and never make two.
    /// a node's hash above its id; a power of two of them, and those that are taken
    /// a partial element whose proof takes no index
    /// A reference takes the [`SYM`] flag of what it names, a character or a text that of its sort:
    /// A, φ, u
    /// An interned level (level.rs).
    /// An interned list of levels.
    /// An interned list of names.
    /// An interned list of words, for whoever wants one id for it in all threads.
    /// An interned string: a label, an item's name, or a text literal.
    /// an operation of kan.rs on the values of these
    /// behind each of these doors, so that threads do not meet at one lock
    /// Bit i: the variable i occurs, i < 63. Bit 63: a later one does. Of a [`FUZZY`] node it may have more bits.
    /// body ↑
    /// body ↑; [`Terms::lams`] sees through a run of them
    /// declaration, sort, levels, and how many parameters, motives and methods it takes, and how many indices
    /// domain, codomain ↑
    /// evaluated when its head form is needed
    /// Fetches these nodes into the cache, since they are about to be read.
    /// field k is under the k earlier ones
    /// For a task, which may compute any number of levels and sets of symbols.
    /// for what lasts, for what is low, and for the nodes of a draft
    /// From now on nodes with children, and literals, are a draft.
    /// of a task's pen: its levels and lists are the draft, once it has asked for many
    /// Of a wide node.
    /// Of a λ: how many λs of any class it begins with, and the body under them.
    /// Of an eliminator at arguments: its sort, how many indices it takes, and the arguments.
    /// of the session, so that no text can be written to crowd the table
    /// One more than the largest free variable; 0 if the term is closed.
    /// places of the table that are taken or reserved
    /// Puts a new node into the store.
    /// r, A, B, e
    /// r, A, B, e, t
    /// r, A, B, e, u, v
    /// r, s, A, cap; sides [φ, B ↑, u]
    /// r, s, A, cap; tubes [φ, u ↑]
    /// r, s, A, term; tubes [φ, B ↑]
    /// r, s, line ↑ (a sort at its parameters), term; indices
    /// r, s, line ↑, term
    /// Reserves a batch of places in the table. Once it is three quarters full, one thread makes a wider one, and the others go on up to seven eighths.
    /// room in which a wide node is laid out
    /// Takes hold of the table, with room for a new node.
    /// takes its place, in `roots` too.
    /// The children, each with the number of variables bound over it. (Of `Moved`: the environment alone.)
    /// the chunks that it has written in and left
    /// The constant, then each parameter with its offset; a number is two words.
    /// the digits in base 2³², the least first, the last not zero
    /// The draft's nodes last, and other pens find them. Where another pen has kept the same node meanwhile, that one
    /// The first node that was made to last over this one as its youngest child.
    /// The former of `t`, a text of a frame that has children, over other children.
    /// The free variables from 63 on, in order, of a term that has some; None if it is [`FUZZY`].
    /// The id of the node with this tag and these operands; `flags` are its own, beside its children's.
    /// The id of the node with this tag and these operands; `flags` are its own, beside its children's.
    /// The ids of the draft's nodes will name other nodes.
    /// The list is known to be the first parameters in order: such lists fill the first chunk of the store.
    /// The node that `same` accepts, or else the one that `make` gives: the first over its youngest child is noted
    /// The node that `same` accepts; if the table has none, the one that `make` gives is put into it.
    /// the number of dimensions, and under them the family and the faces [φ, u]
    /// The operands of a node of this tag. (These five read a form or two without the whole match.)
    /// the room of drafts that were dropped, beyond what their pens keep
    /// The row's node, if it may have this hash; 0 of a free row.
    /// The size of the term as a tree, or 255 if that is less.
    /// the term in the environment made of these, outermost first
    /// there, the others in the table.
    /// type, term
    /// type, value, body ↑
    /// What `make` gives, which is a function of the key.
    /// Where the search for a node begins.
    /// Whether a variable in `lo..hi` occurs: exact, whatever the mask says.
    /// With room for so many words.
    /// Π over `doms`, the outermost first.
    [bytes.len() as u32].into_iter().chain(words).chain([last])
    And(Tm, Tm),
    App(Tm, &'a [Tm]),
    asked: u32,
    Big(&'a [u32]),
    Bot,
    Box([Tm; 4], &'a [[Tm; 3]]),
    Cap([Tm; 4], &'a [[Tm; 2]]),
    Char(char),
    chunks: [Chunk; 3],
    Coe([Tm; 4]),
    Cof,
    CofSort,
    Con(ConId, &'a [Tm]),
    Data(DataId, u32, Levels),
    Def(DefId, Levels),
    Delay(Tm),
    Dim,
    door: Option<usize>,
    draft: Draft,
    Elim(DataId, u32, Levels, u32, u32),
    Eq(Tm, Tm),
    Ext(u32, Tm, &'a [[Tm; 2]]),
    ExtApp(Tm, &'a [Tm]),
    ExtLam(Tm),
    FCoe([Tm; 4]),
    filled: Vec<Chunk>,
    fn a_draft_that_comes_again_takes_no_more_room() {
    fn behind(&self, t: Tm) -> usize {
    fn close(&mut self) {
    fn draft_lists(&mut self, terms: &Terms) -> bool {
    fn first_over(&self, t: u32) -> &AtomicU32 {
    fn hash(&self, tag: u8, ops: &[u32]) -> u32 {
    fn head(&self, t: u32) -> u32 {
    fn home(&self, hash: u32) -> usize {
    fn intern(&mut self, tag: u8, flags: u8, front: &[u32], rest: &[u32]) -> u32 {
    fn lasting(
    fn new(len: usize) -> Option<Arc<Rows>> {
    fn node(row: u64, hash: u32) -> Option<u32> {
    fn open(&self, levels: Levels) -> u8 {
    fn ops(&self, t: u32) -> &[u32] {
    fn publish(
    fn put(&mut self, it: u64) {
    fn reserve(&self, door: usize) {
    fn tagged<const N: usize>(&self, t: Tm, tag: u8) -> Option<[u32; N]> {
    fn the_room_of_a_dropped_draft_serves_all() {
    fn threads_find_one_id_while_the_table_grows() {
    fn write(&self, pen: &mut Pen, drafted: bool, tag: u8, flags: u8, ops: &[u32]) -> u32 {
    growing: Mutex<()>,
    HCom([Tm; 4], &'a [[Tm; 2]]),
    InS(Tm),
    Interval,
    Labels,
    Lam(Binder, Tm),
    Later(Tm),
    let (whole, rest) = bytes.as_chunks();
    let last = rest.iter().rev().fold(0, |w, &b| w << 8 | u32::from(b));
    let words = whole.iter().map(|&c| u32::from_le_bytes(c));
    let z = (z ^ z >> 16).wrapping_mul(0x85EB_CA6B);
    let z = h.wrapping_mul(0x9E37_79B1).wrapping_add(x);
    Let(Tm, Tm, Tm),
    Level,
    Levels,
    List
    lists: bool,
    macro_rules! tags { ($($name:ident),*) => { #[allow(clippy::upper_case_acronyms, clippy::enum_variant_names)] enum T { $($name),* } $(pub const $name: u8 = T::$name as u8;)* } }
    match it.word(0) >> 18 {
    match tag {
    match tag {
    Moved(Tm, &'a [Tm]),
    Name,
    Nat(u64),
    One,
    open: bool,
    ops: Vec<u32>,
    Or(Tm, Tm),
    OutS(Tm),
    PathCon(ConId, Levels),
    pen: &'a mut Pen,
    pens: AtomicUsize,
    Pi(Tm, Tm),
    PrfSort(Tm),
    Prim(u32, &'a [Tm]),
    Proj(Tm, Name),
    Proof(Tm),
    pub const NONE: Levels = Levels(0);
    pub fn ahead(&self, all: &[Tm]) {
    pub fn app(&mut self, mut f: Tm, args: &[Tm]) -> Tm {
    pub fn app(&self, t: Tm) -> Option<(Tm, &[Tm])> {
    pub fn begin_draft(&mut self) {
    pub fn begin_task(&mut self, terms: &Terms) {
    pub fn build<'a>(&'a self, pen: &'a mut Pen) -> Builder<'a> {
    pub fn bytes(&self, n: Name) -> Vec<u8> {
    pub fn cases(&self, t: Tm) -> Option<(u32, usize, &[Tm])> {
    pub fn closed(&self, t: Tm) -> bool {
    pub fn def(&self, t: Tm) -> Option<(DefId, Levels)> {
    pub fn drop_draft(&mut self, terms: &Terms) {
    pub fn far(&self, t: Tm) -> Option<&[u32]> {
    pub fn flags(&self, t: Tm) -> u8 {
    pub fn keep_draft<'r>(&mut self, roots: impl IntoIterator<Item = &'r mut Tm>) {
    pub fn kids(&self, t: Tm) -> impl Iterator<Item = (Tm, u32)> {
    pub fn labels(&mut self, names: &[Name]) -> Labels {
    pub fn labels(&self, l: Labels) -> &[Name] {
    pub fn lams(&mut self, n: u32, body: Tm) -> Tm {
    pub fn lams(&self, t: Tm) -> (u32, Tm) {
    pub fn levels(&mut self, levels: &[Level]) -> Levels {
    pub fn levels(&self, l: Levels) -> &[Level] {
    pub fn list(&mut self, words: &[u32]) -> List {
    pub fn list(&self, l: List) -> &[u32] {
    pub fn loose(&self, t: Tm) -> u32 {
    pub fn mask(&self, t: Tm) -> u64 {
    pub fn mentions(&self, meter: &mut Meter, t: Tm, lo: u32, hi: u32) -> bool {
    pub fn mk(&mut self, n: Node<'_>) -> Tm {
    pub fn mk_flagged(&mut self, n: Node<'_>, flags: u8) -> Tm {
    pub fn name(&mut self, bytes: &[u8]) -> Name {
    pub fn nat(&self, t: Tm) -> Option<u64> {
    pub fn new(words: usize) -> Terms {
    pub fn node(&self, t: Tm) -> Node<'_> {
    pub fn pis(&mut self, doms: &[Tm], cod: Tm) -> Tm {
    pub fn remake(&mut self, t: Tm, kids: &[Tm]) -> Tm {
    pub fn stand_for_themselves(self) -> bool {
    pub fn var(&mut self, ix: u32) -> Tm {
    pub fn var(&self, t: Tm) -> Option<u32> {
    pub fn weight(&self, t: Tm) -> u8 {
    pub terms: &'a Terms,
    pub(crate) fn again(&mut self, key: [u32; 3], make: impl FnOnce(&mut Self) -> u32) -> u32 {
    pub(crate) fn hold(&mut self) {
    pub(crate) fn level_node(&mut self, words: &[u32]) -> Level {
    pub(crate) fn level_words(&self, l: Level) -> &[u32] {
    pub(crate) fn node(&mut self, tag: u8, flags: u8, ops: &[u32]) -> u32 {
    Rec(Labels, &'a [Tm]),
    Record(RecId, Levels),
    RecTy(Labels, &'a [Tm]),
    reserved: usize,
    rows: Grown<u32>,
    rows: Table<AtomicU64>,
    seed: u32,
    seen: Vec<([u32; 3], u32)>,
    spare: Mutex<Vec<Chunk>>,
    spare: Vec<Chunk>,
    Star,
    Str(Name),
    Sub(Tm, Tm, Tm),
    Sym(SymId),
    Sys(&'a [[Tm; 2]]),
    table: [Apart<RwLock<Arc<Rows>>>; DOORS],
    table: Option<RwLockReadGuard<'a, Arc<Rows>>>,
    table: Vec<u64>,
    tags!(
    taken: Apart<AtomicUsize>,
    taken: Grown<u32>,
    TCoe([Tm; 4], &'a [Tm]),
    Term,
    The(Tm, Tm),
    Tm,
    Top,
    Type(Level),
    use super::*;
    V([Tm; 4]),
    Var(u32),
    VIn([Tm; 6]),
    VProj([Tm; 5]),
    wide: [Vec<u32>; 2],
    words: Words,
    z ^ z >> 13
    Zero,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[cfg(test)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Default)]
#[derive(Default)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A node is three words (tag, flags, weight and length; the mask of its free variables; a link), then its operands.
//! If it is long, or a variable from 31 on is free, the second word has the length; bound and mask lie behind the operands.
//! Terms: one hash-consed store for all threads. Equal ids are equal terms, and the other way round.
/// A node as it is read and made. ↑: under one more variable. Variables of all classes share one numbering.
/// A node lists its variables from 63 on behind its operands, if they are no more than this.
/// An application has at most this many arguments, or, of an eliminator, its parameters, motives and methods; only with
/// How many more variables are bound over child `k`.
/// How many operands at the front are no children.
/// How many operands the node has.
/// In the link of a node: it is in a draft.
/// In the place of a length that is this or more.
/// In the second word: the node's bound and mask lie behind its operands.
/// Nodes that no other pen can find until they are kept, and whose room is used again if they are not.
/// Numerals below this are [`Node::Nat`], the others [`Node::Big`].
/// One step of a hash.
/// Places that a builder reserves in the table at a time.
/// that many is it the head of another.
/// The mask may hold variables that do not occur, and those past it are not listed.
/// The nodes by their hashes. A row has a node's hash above its id.
/// The operands of a name's node.
/// The tags of nodes: those of the wire, then the store's own.
/// The text holds a former of the cube (a dimension, a face, a Kan operation, an extension type, a subtype or a system).
/// The text names a level parameter.
/// The text names a symbol, or an item that has this flag: a definition, or a declaration that names another item or a literal.
/// What a thread keeps between its builders.
/// What a λ binds.
const BATCH: usize = 1 << 10;
const DOORS: usize = 32;
const DRAFT: u32 = 1 << 31;
const HEAD: usize = 3;
const LONG: u32 = (1 << 14) - 1;
const MAX_FAR: usize = 128;
const WIDE: u32 = 1 << 31;
fn binds(tag: u8, first: u32, k: usize) -> u32 {
fn len(it: Near) -> usize {
fn plain(tag: u8, len: usize) -> usize {
fn spelled(bytes: &[u8]) -> impl Iterator<Item = u32> {
ids!(
impl Builder<'_> {
impl Draft {
impl Levels {
impl Pen {
impl Rows {
impl Terms {
macro_rules! ids {
mod tests {
pub const DEEP: u64 = 1 << 63;
pub const DIM: u8 = 1;
pub const FUZZY: u8 = 8;
pub const LEVEL: u8 = 4;
pub const MAX_ARGS: usize = 64;
pub const SMALL: u64 = 1 << 59;
pub const SYM: u8 = 2;
pub enum Binder {
pub enum Node<'a> {
pub struct Builder<'a> {
pub struct Pen {
pub struct Terms {
pub(crate) fn step(h: u32, x: u32) -> u32 {
pub(crate) mod tag {
pub(crate) use ids;
struct Draft {
struct Rows {
use crate::globals::{ConId, DataId, DefId, RecId, SymId};
use crate::limit::{Grown, filled};
use crate::limit::{Limit, Meter, limit};
use crate::raw::{Apart, Chunk, LONGEST, Near, Table, Words, as_words, words_as, zeroed};
use std::hash::{BuildHasher, RandomState};
use std::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering::*};
use std::sync::{Arc, Mutex, RwLock, RwLockReadGuard};
use tag::*;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
