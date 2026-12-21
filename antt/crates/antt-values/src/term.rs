























































































































                            .map_or_else(|other| other, |_| made),
                        cell.store(made, Relaxed);
                        false => (cell.compare_exchange(0, made, AcqRel, Acquire))
                        return made as u32;
                        return true;
                        self.pen.reserved -= 1;
                        true => made,
                    "a blank out of its depth"
                    (skip..skip + prefix).for_each(|x| _ = is(x));
                    .get(at + k, ((head >> 10) as usize).wrapping_sub(k)),
                    .get(k)
                    .or(rest.get(k.wrapping_sub(front.len())))
                    .unwrap_or(&0)
                    _ => unreachable!(),
                    at = (at + 1) % wider.len();
                    continue;
                    Data(d, s, _) => self.intern(DATATY, flags, &[d.0, s, l.0], &[]),
                    Def(d, _) => self.intern(DEF, flags, &[d.0, l.0], &[]),
                    Def(d, _) if flags & HOLE == 0 => self.leaf(0, DEF, flags, [d.0, l.0, 0], 2),
                    depth == l && self.loose(c) >= under.max(1),
                    Elim(d, s, _, n, k) => self.intern(ELIM, flags, &[d.0, s, l.0, n, k], &[]),
                    Err(other) => it = other,
                    false => self.hashed(k, tag, flags, ops, made),
                    far.extend((x >= 63 && flags & FUZZY == 0).then_some(x));
                    first = match drafted {
                    flags |= if apart { FUZZY } else { tidy(&mut far) };
                    if drafted {
                    if some {
                    let (prefix, skip, _) = self.placing(t);
                    let apart = far.is_sorted_by(|a, b| a > b) || far.is_sorted_by(|a, b| a < b);
                    made = terms.write(&mut self.pen.chunks[k], tag, flags, ops);
                    made = u64::from(hash) << 32 | u64::from(make(self.pen));
                    mask |= 1 << x.min(63);
                    None
                    Ok(_) => {
                    PathCon(c, _) => self.intern(PATHCON, flags, &[c.0, l.0], &[]),
                    Record(r, _) => self.intern(RECORDTY, flags, &[r.0, l.0], &[]),
                    return it as u32;
                    self.far(t)
                    true => first,
                    }
                    }
                    }
                    };
                && !drafted
                && let Some(t) = self.known(tag, front)
                && rest.is_empty()
                (f, args.into())
                (reach, m, known) = self.written(c);
                (self.words.word(at), Tm(self.words.word(at + 1)))
                );
                *front
                .far(t)
                .map(|it| &it[..it.partition_point(|&x| x < under)]),
                .or_else(|| words.chunk(false, need))
                .unwrap_or_default();
                // (variables in a row are told apart at sight)
                // of the variables from 63 on it is known only that they lie below the bound
                0
                assert!(
                at = at.wrapping_add(1);
                at = at.wrapping_add(1);
                behind[0]
                c
                continue;
                continue;
                crate::close::Bits(self.mask(t) & !DEEP).for_each(|x| _ = is(x));
                drop(doors);
                far.into_iter().flatten().for_each(|&x| _ = is(x));
                for x in known.iter().filter_map(|x| x.checked_sub(under)) {
                if !some || self.flags(t) & FUZZY == 0 {
                if far.len() > MAX_FAR && flags & FUZZY == 0 {
                if first == 0 {
                if is(it) {
                if let Some(make) = make.take() {
                if self.tag(t) == BLANK {
                known = self.far(c);
                known.insert(t, size);
                let (least, depth) = root.unwrap_or((u32::MAX, l));
                let (mut first, mut made) = (cell.load(Acquire), 0);
                let at = t.0 as usize + HEAD;
                let cell = terms.words.cell(youngest as usize - 1);
                let far = if self.mask(t) >= DEEP {
                let flags = flags | of_a_declaration | self.terms.open(l);
                let front = [n, self.dimensions(names).0];
                let mut at = row((t >> 32) as u32, &wider);
                let of_a_declaration = if let Def(..) = n { 0 } else { SYM };
                let ones = |n: u32| (1u64 << n) - 1;
                let reach;
                let size = (all.iter()).fold(1, |n: u64, it| n.saturating_add(known[it]));
                let some = self.mask(t) >> lo & !(u64::MAX << (hi - lo)) != 0;
                let t = self.lasting(k, tag, flags, &key[..len]);
                let unknown = 63u32.saturating_sub(under)..l.min(63);
                limit(Limit::Memory)
                mask |= (m - DEEP).checked_shr(under).unwrap_or(0) | if l > 63 { DEEP } else { 0 };
                mask |= (m - DEEP).checked_shr(under).unwrap_or(0);
                mask |= m.checked_shr(under).unwrap_or(0);
                mask |= ones(unknown.end.max(unknown.start)) - ones(unknown.start);
                match first == made || terms.is(first, tag, ops) {
                match table[at].compare_exchange(0, made, AcqRel, Acquire) {
                own &= if known.is_some() { !FUZZY } else { !0 };
                return (most, None);
                return 0;
                return it as u32;
                return t;
                return true;
                return true;
                root = Some((least.min(reach.saturating_sub(under)), l));
                self.lam(Name(ops[2]), Binder::Proof(kids[0]), kids[1])
                self.pen.met.resize(NEAR, 0);
                self.pen.near.resize(NEAR, [0; 5]);
                self.pen.near[at] = [a, b, c, head, t];
                self.words
                t
                Tm(match n {
                Tm(self.intern(EXT, 0, &front, as_words(self.terms.children(t))))
                todo.pop();
                u32::MAX
                while wider[at].load(Relaxed) != 0 {
                wider[at].store(t, Relaxed);
                work.extend(self.kids(t).map(|(c, k)| (c, d + k)));
                work.extend(self.kids(t).map(|(c, k)| (c, d + k)));
                }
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
                };
            && !args.is_empty()
            && !list
            && (!matches!(tag, BIG | BYTES) || self.all_ops(t).len() == ops.len())
            && (matches!(tag, NAT..=MOVED | BLANK) || flags & HOLE != 0);
            && (self.words.get(t as usize + HEAD, ops.len()).iter().zip(ops)).all(|(a, b)| a == b)
            && before.len() < room(g)
            (behind, words) = ([reach, mask as u32, (mask >> 32) as u32, count], 4);
            (f, args) = (g, all);
            (f, args) = (Tm(self.intern(APP, 0, &[f.0], as_words(now))), later);
            (from, self.last) = (0, 4 * self.last + 3);
            (loose, flags) = (depth, flags | FUZZY);
            (mask, loose) = (1 << first.min(63), first + 1);
            (n @ ..4, (a, _)) => return Name(self.leaf(0, BYTES, 0, [n, word(a), 0], 2)),
            (n @ ..8, (a, b)) => return Name(self.leaf(0, BYTES, 0, [n, word(a), word(b)], 3)),
            (own, marks) = (own | a | high >> 31 << 9, marks | b);
            (self.tag(t), &o[..plain(self.tag(t), o.len())])
            (weight, loose) = (weight.saturating_add(self.weight(c)), loose.max(l));
            )
            *all = [before, args].concat();
            *own = first
            *row = u64::from(hash) << 32 | u64::from(t);
            ..10 => self.name(&[b'0' + k as u8]),
            ..=32 => 0,
            .each_ref()
            .filter(|it| (it >> 32) as u32 == hash)
            .get(t as usize + HEAD, (self.head(t) >> 10) as usize)
            .map(|[_, sort, _, _, indices]| (sort, indices as usize, args))
            .map(|[f]| (Tm(f), &words_as(self.ops(t.0))[1..]))
            .map(|[low, high]| u64::from(low) | u64::from(high) << 32)
            .map(|at| table[at].load(Acquire))
            .map(|door| door.0.write().expect("the table"));
            .map(|it| it as u32))
            .table
            .take_while(|&it| it != 0);
            0
            0 => Levels(self.list(as_words(levels)).0),
            0 => self.hashed(k, tag, flags, ops, 0),
            0 => terms.write(&mut pen.chunks[k], tag, flags, ops),
            0,
            1.. if draft.rows.is_empty() => {}
            1..0x1_0000 => draft.table[..=draft.last].fill(0),
            2 * usize::from(drafted),
            6 + HEAD + len + MAX_FAR,
            63 => self.far(t).map_or(63, |it| it[0]),
            64 => u32::MAX,
            [a, b, c, head],
            _ => &[],
            _ => (0, t),
            _ => 0,
            _ => draft.table = vec![0; Draft::LEAST],
            _ => LEVEL | HOLE,
            _ => Levels(self.intern(LIST, HOLE, as_words(levels), &[])),
            _ => MAX_ARGS,
            _ => Name(0),
            _ => self.former(self.terms.tag(t), names, self.terms.children(t)),
            _ => self.name(k.to_string().as_bytes()),
            _ => self.words.word(t as usize + HEAD + (a >> 10) as usize),
            _ => t,
            _ => Tm(self.intern(tag, 0, &ops[..plain(tag, ops.len())], as_words(kids))),
            _ => Tm(self.intern(VAR, 0, &[ix], &[])),
            _ => u8::from(self.levels(ls).iter().any(named)) * LEVEL,
            _ => unreachable!("no term"),
            _ => {
            _ => {}
            _ if plain(tag, ops.len()) == ops.len() => t,
            _ if self.hole(Tm(ls.0)) => LEVEL | HOLE,
            And(a, b) => go(COFAND, w(&[a, b]), &[]),
            APP => App(o(0), from(1)),
            App(f, args) => self.app(f, args),
            assert!(loose <= depth, "a blank out of its depth");
            at = if at + 1 < table.len() { at + 1 } else { 0 };
            b.labels(&names).0
            BIG => Big(self.all_ops(t.0)),
            BIG | BYTES => (self.words.word(at + 1) as usize & 255) - 1,
            Big(digits) => go(BIG, digits, &[]),
            BIND => Nothing(w(0)),
            Binder::Cof => (CLAM, &[body]),
            Binder::Dim => (ILAM, &[body]),
            Binder::Proof(c) => (LAMP, &[c, body]),
            Binder::Term => return Tm(self.above(LAM, 0, &[n + 1, inner.0, x.0, body.0], &[])),
            BLANK => Blank(BlankId(w(0))),
            Blank(_) => unreachable!("a blank's node is made at its place"),
            Bot => go(COFBOT, &[], &[]),
            BOTH => Both(o(0), o(1)),
            Both(a, b) => go(BOTH, w(&[a, b]), &[]),
            BOX => Box(four(1), from(5).as_chunks().0),
            Box(o, ts) => go(BOX, &unnamed(o), w(ts.as_flattened())),
            CAP => Cap(four(1), from(5).as_chunks().0),
            Cap(o, ts) => go(CAP, &unnamed(o), w(ts.as_flattened())),
            CHAR => Char(char::from_u32(w(0)).unwrap_or_default()),
            Char(c) => go(CHAR, &[c.into()], &[]),
            CLAM => Lam(Binder::Cof, o(3)),
            COE => Coe(four(1)),
            Coe(o) => go(COE, &[0], w(&o)),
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
            crate::machine::lengthen(&mut self.table, 4 * self.last + 4, 0);
            DATATY => Data(DataId(w(0)), w(1), Levels(w(2))),
            DEF => Def(DefId(w(0)), Levels(w(1))),
            Def(_, l) | Record(_, l) | PathCon(_, l) | Data(_, _, l) | Elim(_, _, l, ..) => {
            DELAY => Delay(o(0)),
            Delay(t) => go(DELAY, &[t.0], &[]),
            doors.iter_mut().for_each(|door| **door = wider.clone());
            draft.first = (own.places().start as u32, own.places().len() as u32);
            draft.spare.push(chunk);
            ELIM => Elim(DataId(w(0)), w(1), Levels(w(2)), w(3), w(4)),
            Eq(a, b) => go(COFEQ, w(&[a, b]), &[]),
            EXT => Ext(w(0), o(2), from(3).as_chunks().0),
            EXT => self.labels(Labels(self.ops(t.0)[1])),
            Ext(n, a, faces) => go(EXT, &[n, 0, a.0], w(faces.as_flattened())),
            EXTAPP => ExtApp(o(0), from(1)),
            ExtApp(t, rs) => go(EXTAPP, &[t.0], w(rs)),
            EXTLAM => ExtLam(o(1)),
            EXTLAM | COE | FCOE | TCOE | HCOM | CAP | BOX => self.labels(Labels(self.ops(t.0)[0])),
            ExtLam(t) => go(EXTLAM, &[0, t.0], &[]),
            f = g;
            false => self.labels(names),
            false => Some(&[][..]),
            far.clear();
            far.clear();
            far.dedup();
            far.extend((first >= 63).then_some(first));
            far.sort_unstable();
            FCOE => FCoe(four(1)),
            FCoe(o) => go(FCOE, &[0], w(&o)),
            flags &= !FUZZY;
            flags |= DIM;
            flags |= own;
            flags |= tidy(&mut far);
            for t in doors[0].iter().map(|t| t.load(Relaxed)).filter(|&t| t != 0) {
            FUZZY
            hash as usize % NEAR
            HCOM => HCom(four(1), from(5).as_chunks().0),
            HCom(o, ts) => go(HCOM, &unnamed(o), w(ts.as_flattened())),
            hole |= self.hole(c);
            I0 => Zero,
            I1 => One,
            idle.extend((chunk.room() > 0).then_some(chunk));
            idle: Mutex::default(),
            if !drafted || c.wrapping_sub(first) < room {
            if far.len() <= MAX_FAR {
            if hi <= 63 {
            if hi == self.loose(t) {
            if is(it) {
            if it == 0 {
            if lo >= hi {
            if m < DEEP {
            if matches!(tag, BYTES | BIG)
            if met.insert(t) && met.len() as u64 > most {
            if seen.insert((t, d)) {
            if self.flags(t) & FUZZY == 0 {
            if self.loose(t) <= d {
            if self.rooted(c) {
            if self.tag(t) == BLANK && matches!(self.placing(t), (1.., skip, _) if skip < hi) {
            if todo.len() == before {
            ILAM => Lam(Binder::Dim, o(3)),
            INS => InS(o(0)),
            InS(t) => go(INS, &[t.0], &[]),
            Interval => go(ITYPE, &[], &[]),
            ITYPE => Interval,
            LAM => Lam(Binder::Term, o(3)),
            LAM | ILAM | CLAM | LAMP => Name(self.ops(t.0)[2]),
            LAM | ILAM | CLAM | LAMP => {
            Lam(binder, body) => self.lam(Name(0), binder, body),
            LAMP => Lam(Binder::Proof(o(3)), o(4)),
            lasting: AtomicUsize::new(0),
            LATER => Later(o(0)),
            Later(t) => go(LATER, &[t.0], &[]),
            let ([a, b, low], under) = (self.words.three(c as usize), binds(tag, first, k));
            let (before, all) = (todo.len(), self.children(t));
            let (c, under) = (Tm(c), binds(tag, first, k));
            let (lo, hi) = (lo + d, (hi + d).min(self.loose(t)));
            let (mut m, mut known, mut own) = (self.mask(c), None, self.flags(c));
            let (now, later) = args.split_at(args.len().min(room(f)));
            LET => Let(o(1), o(2), o(3)),
            let count = if flags & FUZZY == 0 {
            let draft = &self.pen.draft;
            let first = fits.map(|k| idle.swap_remove(k));
            let fits = idle.iter().position(|it| it.room() == need);
            let high = self.high(c, a, b);
            let l = self.loose(c).saturating_sub(under);
            let mut at = (it >> 32) as usize;
            let mut at = hash as usize;
            let mut idle = terms.idle();
            let mut is = |x: u32| x.checked_sub(d).map(|x| found[x as usize] = true);
            let mut it = table[at].load(Acquire);
            let names = Vec::from_iter((0..n).map(|k| b.position(k)));
            let need = (FIRST[0] >> self.smaller).min(words.most() >> 11);
            let o = self.all_ops(t.0);
            let ones = |n: u32| (1u64 << n.min(63)) - 1;
            let reach = reach.min(depth);
            let Some(wider) = zeroed::<AtomicU64>(taken * 2).map(Arc::new) else {
            let t = terms.write(&mut self.pen.chunks[k], tag, flags, ops);
            let word = |k: usize| {
            Let(a, t, u) => go(LET, &[0, a.0, t.0, u.0], &[]),
            Levels::NONE => 0,
            limit(Limit::Rows)
            limit(Limit::Rows)
            limit(Limit::Rows)
            loose = (b << 2 >> 10).saturating_sub(under).max(loose);
            made => made,
            marks | loose << 8 | weight.min(255),
            mask as u32,
            mask |= (ones(depth) - ones(reach)) | if depth > 63 { DEEP } else { 0 };
            mask |= (u64::from(low) | u64::from(high) << 32).unbounded_shr(under);
            MOVED => Moved(o(0), from(1)),
            Moved(t, at) => Tm(self.intern(MOVED, self.terms.flags(t) & !FUZZY, &[t.0], w(at))),
            NAT => Nat(u64::from(w(0)) | u64::from(w(1)) << 32),
            Nat(n) => go(NAT, &[n as u32, (n >> 32) as u32], &[]),
            NEAR
            Node::App(..) => self.app(kids[0], &kids[1..]),
            Node::Blank(id) => self.blank(id, ops[1], ops[2], kids),
            Node::Elim(.., shared, _) => shared as usize,
            Node::Ext(n, ..) => {
            Node::Lam(binder, _) => self.lam(Name(ops[2]), binder, kids[0]),
            Node::Lam(Binder::Proof(_), _) => {
            Node::Moved(inner, []) => inner,
            Node::Moved(inner, _) => self.mk(Node::Moved(inner, kids)),
            Node::Pi(..) => self.pi(Name(ops[0]), kids[0], kids[1]),
            None => (t, Cow::default()),
            None => self.is_written_with(t, lo, hi),
            None | Some(0) => 0,
            Nothing(levels) => go(BIND, &[levels], &[]),
            One => go(I1, &[], &[]),
            Or(a, b) => go(COFOR, w(&[a, b]), &[]),
            OUTS => OutS(o(0)),
            OutS(t) => go(OUTS, &[t.0], &[]),
            PATHCON => PathCon(ConId(w(0)), Levels(w(1))),
            pen,
            pens: AtomicUsize::new(0),
            PI => Pi(o(1), o(2)),
            PI | LET => Name(self.ops(t.0)[0]),
            Pi(a, b) => self.pi(Name(0), a, b),
            plain(tag, len),
            PRF => Star,
            PrfSort(a) => go(PRFTYPE, &[a.0], &[]),
            PRFTYPE => PrfSort(o(0)),
            PRIM => Prim(w(0), from(1)),
            Prim(op, ts) => go(PRIM, &[op], w(ts)),
            PROJ => Proj(o(1), Name(w(0))),
            Proj(t, l) => go(PROJ, &[l.0, t.0], &[]),
            REC => Rec(Labels(w(0)), from(1)),
            Rec(l, ts) => go(REC, &[l.0], w(ts)),
            RECORDTY => Record(RecId(w(0)), Levels(w(1))),
            RECTY => RecTy(Labels(w(0)), from(1)),
            RecTy(l, ts) => go(RECTY, &[l.0], w(ts)),
            return it as u32;
            return self.above(tag, flags, front, rest);
            return self.leaf(k, tag, flags, [word(0), word(1), word(2)], len);
            return self.mk(Node::Moved(Tm(t), &[])).0;
            return self.write_wide(chunk, tag, flags, ops);
            return t;
            return Tm(self.above(APP, 0, &[f.0], as_words(args)));
            return;
            runs.push(before);
            self.asked += (operands / WIDE) as u64;
            self.held += operands / 2;
            self.hold();
            self.intern(LIST, 0, words, &[])
            self.pen.asks(len);
            self.pen.draft.put(u64::from(hash) << 32 | u64::from(t));
            self.pen.new_chunk(self.terms, k, 16);
            self.pen.new_chunk(terms, k, 6 + HEAD + len);
            self.pen.new_chunk(terms, k, need);
            self.pen.reserved = BATCH;
            self.pen.seen[row] = (key, make(self));
            self.table[..=self.last].fill(0);
            self.table[at & self.last] = it;
            self.words.take(chunk, [(mask >> 32) as u32], 0);
            self.words.take(chunk, [(mask >> 32) as u32], 0);
            Some(&known) if known != Tm(0) => known,
            Some((f, args)) if self.app(f).is_none_or(|it| self.tag(it.0) == ELIM) => {
            Some(..=FIRST_BLANK) => LEVEL,
            Some(it) => it.unbounded_shr(lo) & !u64::MAX.unbounded_shl(hi.saturating_sub(lo)) != 0,
            Some(last) => self.applied_at_length(last),
            Some(row) if row[..4] == key => row[4],
            Star => go(PRF, &[], &[]),
            std::mem::swap(first, own);
            step(step(a ^ head << 12, b), c) as usize % NEAR,
            STR => Str(Name(w(0))),
            Str(s) => go(STR, &[s.0], &[]),
            Sub(a, c, u) => go(SUBTY, w(&[a, c, u]), &[]),
            SUBTY => Sub(o(0), o(1), o(2)),
            Sym(p) => Tm(self.intern(COFSYM, SYM, &[p.0], &[])),
            SYS => Sys(from(0).as_chunks().0),
            Sys(faces) => go(SYS, w(faces.as_flattened()), &[]),
            table: None,
            table: std::array::from_fn(|_| Apart(RwLock::new(table.clone()))),
            taken: Apart(AtomicUsize::new(0)),
            TCOE => TCoe(four(1), from(5)),
            TCoe(o, ix) => go(TCOE, &unnamed(o), w(ix)),
            terms.lasting.fetch_add(new.room(), Relaxed);
            terms.reserve(door);
            terms.words.take_back(&mut chunk, 0);
            terms: self,
            THE => The(o(0), o(1)),
            The(a, t) => go(THE, w(&[a, t]), &[]),
            todo.extend(all.iter().filter(|it| !known.contains_key(it)));
            Top => go(COFTOP, &[], &[]),
            true => Labels(0),
            true => self
            TYPE => Type(Level(w(0))),
            Type(l) => Tm(self.intern(TYPE, self.open(&[l]), &[l.0], &[])),
            u32::from(tag) | u32::from(own & !HOLE | dim) << 6 | (ops.len() as u32) << 10,
            V(o) => go(VTY, w(&o), &[]),
            VAR => Var(w(0)),
            Var(ix) => self.var(ix),
            vars: [Tm(0); 512],
            VIN => VIn([0, 1, 2, 3, 4, 5].map(o)),
            VIn(o) => go(VIN, w(&o), &[]),
            VPROJ => VProj([0, 1, 2, 3, 4].map(o)),
            VProj(o) => go(VPROJ, w(&o), &[]),
            VTY => V(four(0)),
            weight += b & 255;
            while let it @ 1.. = draft.table[at & draft.last] {
            while self.table[at & self.last] != 0 {
            words = 1;
            words.take_back(&mut chunk, 0);
            words: Words::new(words),
            words_as::<Tm>(
            x => x,
            youngest => {
            Zero => go(I0, &[], &[]),
            {
            || !self.draft.filled.is_empty()
            || self.chunks[2].taken() > FIRST[1]
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            } else if let Some(known) = known {
            } else if m >= DEEP {
            } else if seen.insert((t, d)) {
            } else {
            } else {
            };
            };
            };
        #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
        #[repr(transparent)]
        $(#[$doc])*
        &mut self,
        (0..n).fold(body, |b, _| self.mk(Node::Lam(Binder::Term, b)))
        (0..o[0] as usize).map(|k| (o[1 + k / 4] >> (k % 4 * 8)) as u8)
        (f, runs.into_iter().rev().flatten().copied().collect())
        (known.len() as u64, Some(known[&t]))
        (o[1], o[2], words_as(&o[3..]))
        (rows
        (self.asked, self.asked_in_all, self.held)
        (self.asked, self.asked_in_all, self.held) = (0, 0, 0);
        (self.asked, self.asked_in_all, self.held) = than;
        (self.flags(t) & FUZZY == 0).then(|| self.words.get(end + 1, self.words.word(end) as usize))
        (self.head(t.0) >> 6) as u8 & 15
        (self.head(t.0) as u8 & 63 == tag).then(|| std::array::from_fn(word))
        (self.held, self.asked_in_all) = (self.held + 5 * self.asked_in_all as usize, 0);
        (self.words).get(at + HEAD, more * SHORT + (head >> 10) as usize)
        (w(0), u64::from(w(1)) | u64::from(w(2)) << 32, far)
        );
        );
        .find(|&t| ops.len() < LONGEST && terms.is(t, tag, ops))
        // (a closed term whose blanks share its own variables begins an environment of its own)
        // (levels with blanks are no other list)
        // (no arm can fail, so that a match on a few forms reads those alone)
        // (past a million they lie out of the caches, and are memory too)
        // a pen of their own, which no other list is written with
        // the least index that a blank shares, and the depth of this place
        // what lies behind the operands
        ];
        _ => 0,
        _ => 0,
        assert!((0..64).all(|_| name() == first));
        assert!((1..=24).all(|n| terms.build(pen).identity(n).stand_for_themselves()));
        assert!(loose > 32 || mask >> 32 == 0);
        at
        at
        BOX => u32::from(k >= 4 && k % 3 == 2),
        Builder {
        doms.iter().rev().fold(cod, |b, &a| self.mk(Node::Pi(a, b)))
        draft.last = Draft::LEAST - 1;
        draft.rows.clear();
        draft.rows.shrink_to(1 << 14);
        each * std::mem::take(&mut self.asked)
        EXT => 2,
        EXT => first,
        EXTLAM | COE | FCOE | TCOE | HCOM | CAP | BOX => 1,
        f
        false
        far.map_or(under, |far| far.last().map_or(near, |x| x + 1))
        flags &= !HOLE;
        for &it in &self.rows[from..] {
        for (k, &c) in ops[kids..].iter().enumerate() {
        for (k, &c) in ops[plain(tag, ops.len())..].iter().enumerate() {
        for mut chunk in all.chain([own]) {
        for mut chunk in draft.filled.drain(..) {
        hash: u32,
        HCOM | CAP => u32::from(k >= 4 && k % 2 == 1),
        HCOM, VTY, VIN, VPROJ, BOX, CAP, LIT, COFSYM, SPEC, NAT, BIG, CHAR, STR, MOVED, DELAY,
        if !matches!(terms.tag(f), APP | ELIM) && (1..=MAX_ARGS).contains(&args.len()) {
        if !std::mem::replace(&mut draft.open, true) {
        if 2 * from > self.last {
        if drafted {
        if flags & FUZZY != 0 {
        if k != 2 {
        if k == 2 {
        if len <= 3 && !drafted {
        if len >= SHORT && !matches!(tag, BIG | BYTES) {
        if let Node::App(g, before) = terms.node(f)
        if let Some(&it) = self.pen.met.get(near).filter(|&&it| it != 0 && is(it)) {
        if let Some((reach, depth)) = root {
        if let Some(first) = draft.filled.first_mut() {
        if let Some(row) = self.pen.met.get_mut(near) {
        if loose > 32 {
        if loose > 32 {
        if mask == 0 {
        if matches!(tag, ITYPE..=CAP | COFSYM | PRIM) && tag != BIND {
        if need >= LONGEST {
        if operands >= WIDE {
        if own & FUZZY != 0 || matches!(tag, VAR | BLANK | MOVED) {
        if plain(tag, len) < len {
        if self.pen.chunks[k].room() < 16 {
        if self.pen.chunks[k].room() < 6 + HEAD + len {
        if self.pen.chunks[k].room() < need {
        if self.pen.reserved == 0 {
        if self.pen.reserved == 0 || self.table.is_none() {
        if self.pen.seen[row].0 != key {
        if tag == VAR && first >= (1 << 22) - 1 {
        if tag == VAR {
        if taken * 4 <= self.table[door].0.read().expect("the table").len() * 3 {
        if taken * 4 > doors[0].len() * 3 {
        if terms.rooted(Tm(t)) && terms.loose(Tm(t)) == 0 {
        ILAM, CLAM, LAMP, EXT, EXTBODY, EXTLAM, EXTAPP, SUBTY, INS, OUTS, SYS, COE, FCOE, TCOE,
        is: impl Fn(u64) -> bool,
        Labels(self.again([9, n as u32, 0], |b| {
        Labels(self.list(as_words(names)).0)
        LAM | ILAM | CLAM | EXTLAM => 1,
        LAM | ILAM | CLAM | LAMP | BLANK => 3,
        LATER, PRIM, LIST, BYTES, MAX, BLANK, BOTH
        let (all, mut args) = (&mut Vec::new(), args);
        let (draft, words, own) = (&mut self.draft, &terms.words, &mut self.chunks[2]);
        let (e, args) = self.app(t)?;
        let (first, kids) = (ops.first().copied().unwrap_or(0), plain(tag, ops.len()));
        let (first, room) = self.pen.draft.first;
        let (head, at) = (self.head(t), t as usize);
        let (head, at) = (self.head(t.0), t.0 as usize + HEAD);
        let (key, at) = (
        let (kids, k, need) = (
        let (mask, near) = (self.mask(t), under.min(63));
        let (mut at, mut make, mut made) = (row(hash, table), Some(make), 0);
        let (mut behind, mut words) = ([far.len() as u32, 0, 0, 0], 0);
        let (mut flags, mut mask, mut loose, mut weight) = (flags, 0, 0, 1u8);
        let (mut own, mut marks, mut mask, mut loose) = (0, 0, 0, 0);
        let (mut seen, mut work) = (crate::hash::Set::default(), vec![(t, 0)]);
        let (mut todo, mut known) = (vec![t], crate::Map::<Tm, u64>::default());
        let (n, inner) = self.terms.lams(body);
        let (tag, [x, y]) = (self.tag(t), [t, u].map(|t| self.ops(t.0)));
        let (tag, kids): (_, &[Tm]) = match binder {
        let (tag, o) = (self.head(t.0) as u8 & 63, self.ops(t.0));
        let (tag, ops) = (self.terms.head(t.0) as u8 & 63, self.terms.ops(t.0));
        let (terms, len) = (self.terms, front.len() + rest.len());
        let (terms, len, drafted) = (self.terms, front.len() + rest.len(), self.pen.draft.open);
        let (terms, table) = (self.terms, self.table.as_ref().expect("held"));
        let (terms, text) = (Terms::new(1 << 22), vec![b'a'; 1 << 20]);
        let [a, b, low] = self.words.three(t.0 as usize);
        let all = (self.draft.filled.drain(..)).chain(self.draft.spare.drain(..));
        let apart = tag == LIST && flags & HOLE != 0;
        let at = self.words.take(chunk, head, ops.len()) + 1;
        let at = self.words.take(chunk, head, ops.len()) + 1;
        let behind = self.words.lay(chunk, 0, &behind[..words], &far).len();
        let dim = u8::from(matches!(tag, ITYPE..=CAP | COFSYM | PRIM)) * DIM;
        let door = *(self.pen.door).get_or_insert_with(|| terms.pens.fetch_add(1, Relaxed) % DOORS);
        let drafted = self.pen.draft.open
        let each = if self.asked_in_all < 1 << 20 { 3 } else { 16 };
        let each = move |(k, &c)| (Tm(c), binds(tag, first, k));
        let end = self.behind(t);
        let end = self.behind(t);
        let far = (w(3) != u32::MAX).then(|| self.words.get(end + 4, w(3) as usize));
        let far = match under > 63 && mask >= DEEP || self.rooted(t) {
        let first = name();
        let first = o.first().copied().unwrap_or(0);
        let first = ops.first().copied().unwrap_or(0);
        let four = |k: usize| [o(k), o(k + 1), o(k + 2), o(k + 3)];
        let from = |k: usize| {
        let full = std::mem::replace(&mut self.chunks[k], new);
        let hash = if apart { !hash } else { hash };
        let hash = ops.iter().fold(tag.into(), |h, &w| step(h, w));
        let hash = ops.iter().fold(tag.into(), |h, &w| step(h, w));
        let head = [
        let head = [0, head, marks | loose << 8 | u32::from(weight), mask as u32];
        let head = u32::from(tag) | u32::from(flags) << 6 | (ops.len() as u32) << 10;
        let head = u32::from(tag) | u32::from(flags) << 8 | (len as u32) << 16;
        let idle = || (terms.idle()).pop_if(|it| k == 2 && it.room() >= need);
        let is = |it: u64| (it >> 32) as u32 == hash && terms.is(it as u32, tag, ops);
        let k = if drafted { 2 } else { usize::from(list) };
        let list = matches!(tag, LIST | MAX);
        let listed = || self.rooted(t) && self.written(t).2.is_some();
        let marks = (u32::from(hole) * HAS_BLANK) | (u32::from(root.is_some()) * ROOTED);
        let marks = marks & HAS_BLANK | (u32::from(own & HOLE != 0) * HAS_BLANK);
        let more = match head as u8 & 63 {
        let mut doors = self
        let mut far = Vec::new();
        let mut found = vec![false; self.loose(t) as usize];
        let mut from = self.rows.len() - 1;
        let mut go = |tag, front: &[u32], rest: &[u32]| Tm(self.intern(tag, 0, front, rest));
        let mut hole = flags & HOLE != 0 || tag == BLANK || tag == MOVED && self.hole(Tm(first));
        let mut idle = terms.idle();
        let mut met = crate::Set::default();
        let mut ops = std::mem::take(&mut self.pen.ops);
        let mut root = (tag == BLANK && ops[1] > 0).then(|| (ops[2], ops[1] + ops[2]));
        let mut runs = vec![last];
        let mut seen = crate::hash::Set::default();
        let mut terms = Terms {
        let mut weight = 1 + (ops.len() / SHORT) as u32;
        let mut work = vec![(t, 0)];
        let name = self.intern(BYTES, 0, &ops, &[]);
        let name = || terms.build(&mut Pen::default()).name(&text);
        let named = matches!(tag, LAM | ILAM | CLAM | LAMP | PI | LET);
        let named = |&l: &Level| self.level_scope(l) > 0;
        let names = [self.dimensions(names).0];
        let near = 64 - (mask & ((1 << near) - 1)).leading_zeros();
        let near = if ops.len() > 3 {
        let new = (spare.or_else(idle)).or_else(|| terms.words.chunk(k == 1, need));
        let new = new.unwrap_or_else(|| limit(Limit::Memory));
        let o = self.all_ops(n.0);
        let o = self.ops(t.0);
        let o = self.ops(t.0);
        let o = |k: usize| Tm(w(k));
        let ops = (self.terms.words).lay(&self.pen.chunks[k], 1 + HEAD, ops, &[]);
        let ops = terms.words.lay(&self.pen.chunks[k], 1 + HEAD, front, rest);
        let ops = terms.words.lay(&self.pen.chunks[k], 1 + HEAD, front, rest);
        let own = (own >> 6) as u8 & 15 | flags;
        let own = plain(tag, x.len());
        let own = std::mem::take(&mut self.chunks[2]);
        let own = |t: Tm| {
        let pen = &mut Pen::default();
        let room = |f| match terms.node(f) {
        let row = step(step(key[0], key[1]), key[2]) as usize % 1024;
        let rows = (row(hash, table)..table.len()).chain(0..);
        let rows = rows
        let skip = if prefix == 0 { 0 } else { skip };
        let spare = (self.draft.spare).pop_if(|it| k == 2 && it.room() >= need);
        let t = match ops[kids..].iter().map(young).max().unwrap_or(0) {
        let t = match self.terms.node(t) {
        let t = self.mk(node);
        let t = self.publish(hash, is, |pen| match made {
        let table = Arc::new(zeroed(8 * BATCH).unwrap_or_else(|| limit(Limit::Memory)));
        let table = self.table.as_ref().expect("held");
        let taken = self.taken.0.fetch_add(BATCH, Relaxed) + BATCH;
        let terms = self.terms;
        let terms = self.terms;
        let terms = self.terms;
        let tidy = |far: &mut Vec<u32>| {
        let unnamed = |[a, b, c, d]: [Tm; 4]| [0, a.0, b.0, c.0, d.0];
        let w = as_words::<Tm>;
        let w = |k: usize| self.words.word(at + k);
        let w = |k| self.words.word(end + k);
        let word = |bytes: &[u8]| bytes.iter().rev().fold(0, |w, &b| w << 8 | u32::from(b));
        let word = |k| self.words.word(t.0 as usize + HEAD + k);
        let young = |&c: &u32| {
        LET | COE | FCOE | TCOE => u32::from(k == 2),
        Level(self.intern(MAX, 0, &n, rows))
        LIST | VAR | DEF | TYPE | DATATY | ELIM | PATHCON | RECORDTY | NAT | BIG | CHAR | STR
        List(if words.is_empty() {
        loop {
        make: impl FnOnce(&mut Pen) -> u32,
        match (bytes.len() as u32, bytes.split_at(bytes.len().min(4))) {
        match b << 2 >> 10 {
        match draft.last {
        match head as u8 & 63 {
        match k {
        match levels.iter().map(|&l| self.terms.level_scope(l)).max() {
        match ls {
        match n {
        match names.iter().all(|&x| x == Name(0)) {
        match node {
        match self.app(t) {
        match self.exact_mask(t) {
        match self.head(t.0) as u8 & 63 {
        match self.mask(t).trailing_zeros() {
        match self.open(levels) & HOLE {
        match self.pen.near.get(at) {
        match self.tag(t) {
        match self.tag(t) {
        match self.terms.node(t) {
        match self.terms.vars.get(ix as usize) {
        Name(name)
        o[plain(tag, o.len())..].iter().enumerate().map(each)
        ops.clear();
        ops.extend(spelled(bytes));
        own(a) == own(b)
        PI | LAMP => u32::from(k == 1),
        pub struct $name(pub u32);
        RECORDTY, ITYPE, I0, I1, COFTYPE, COFEQ, COFAND, COFOR, COFTOP, COFBOT, PRFTYPE, PRF, BIND,
        RECTY => k as u32,
        RECTY | REC | PROJ | CON | MOVED | PRIM | PI | LET => 1,
        self.0 < 1 << 10
        self.asked += 1;
        self.asked_in_all += self.asked;
        self.draft.filled.extend((k == 2).then_some(full));
        self.draft.last >= 0x1_0000
        self.hashed(k, tag, flags, ops, 0)
        self.hashed(k, tag, flags, ops, 0)
        self.head(t) & !(15 << 6) == u32::from(tag) | (ops.len() as u32) << 10
        self.head(t.0) as u8 & 63
        self.held + 5 * self.asked_in_all as usize
        self.hold();
        self.idle.lock().unwrap_or_else(PoisonError::into_inner)
        self.lasting.load(Relaxed)
        self.loose(t) == depth || self.loose(t) < depth && !self.rooted(t)
        self.mk_flagged(n, 0)
        self.ops(l.0)
        self.ops(l.0)
        self.ops.shrink_to(1 << 10);
        self.pen.asks(len);
        self.pen.ops = ops;
        self.pen.seen.resize(1024, ([0; 3], 0));
        self.pen.seen[row].1
        self.rows.push(it);
        self.spelling(n).collect()
        self.table = None;
        self.table = Some(terms.table[door].0.read().expect("the table"));
        self.tagged(e, ELIM)
        self.tagged(t, APP)
        self.tagged(t, DEF).map(|[d, ls]| (DefId(d), Levels(ls)))
        self.tagged(t, NAT)
        self.tagged(t, VAR).map(|[x]| x)
        self.words
        self.words.take(chunk, [], behind);
        self.words.word(t as usize)
        self.words.word(t.0 as usize + 1) & HAS_BLANK != 0
        self.words.word(t.0 as usize + 1) & ROOTED != 0
        self.words.word(t.0 as usize + 1) << 2 >> 10
        self.words.word(t.0 as usize + 1) as u8
        Some(self.mask(t)).filter(|&it| it < DEEP && (self.flags(t) & FUZZY == 0 || listed()))
        t
        t
        t.0 as usize + HEAD + (self.head(t.0) >> 10) as usize + usize::from(self.loose(t) > 32)
        tag == self.tag(u) && own < x.len() && x.len() == y.len() && (named || x[..own] == y[..own])
        terms
        terms.vars = std::array::from_fn(|ix| terms.build(pen).var(ix as u32));
        Tm(self.above(PI, 0, &[x.0, a.0, b.0], &[]))
        Tm(self.intern(BLANK, LEVEL | SYM, &[id.0, prefix, skip], as_words(at)))
        Tm(self.intern(LET, 0, &[x.0, a.0, t.0, u.0], &[]))
        Tm(self.intern(tag, 0, &[n + 1, inner.0, x.0], as_words(kids)))
        Tm(self.intern(tag, 0, &names[..plain(tag, 1)], as_words(kids)))
        u64::from(low) | u64::from(self.high(t.0, a, b)) << 32
        use Node::*;
        use Node::*;
        VAR, DEF, LET, THE, TYPE, PI, LAM, APP, RECTY, REC, PROJ, DATATY, CON, ELIM, PATHCON,
        Vec::from_iter((0..).zip(found).filter(|it| it.1).map(|it| it.0))
        while !args.is_empty() {
        while let Some(&t) = todo.last() {
        while let Some((g, before)) = self.app(f).filter(|it| self.tag(it.0) != ELIM) {
        while let Some((t, d)) = work.pop() {
        while let Some((t, d)) = work.pop() {
        words.take_back(own, FIRST[1] >> self.smaller);
        words_as(&o[plain(self.tag(t), o.len())..])
        words_as(self.ops(l.0))
        words_as(self.ops(l.0))
        {
        | COFSYM | BYTES | MAX | BIND => len,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if mask >= DEEP && flags & FUZZY == 0 {
        } else if mask >= DEEP {
        } else {
        } else {
        })
        }))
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
    #[inline(never)]
    #[inline(never)]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[test]
    ($($(#[$doc:meta])* $name:ident),*) => { $(
    ((u64::from(hash) * table.len() as u64) >> 32) as usize
    ) -> u32 {
    )* };
    );
    // The kernel gets none of these.
    /// [`DIM`], [`SYM`], [`LEVEL`].
    /// `0`, `1`, …
    /// `f` applied to `args`; `f` itself if there is none.
    /// A blank at a place (place.rs), of which the children are what is written out.
    /// A blank in it shares the variables around the term (then `loose` is the depth of its place), or those that it binds.
    /// A blank of the task in hand.
    /// A blank or a level blank stands in it.
    /// A builder. It holds up the table's growth while it lives: keep it for a short run of calls, and never make two.
    /// A child of a blank's node: it gives nothing for so many levels. It has no value, and goes on the wire as stars.
    /// A form of the cube with names for its dimensions: see [`Terms::dimensions`].
    /// A node whose operands are children, but for the names of its dimensions.
    /// a partial element whose proof takes no index
    /// A reference takes the [`SYM`] flag whatever it names, since nobody may have read that; `flags`: of a definition's.
    /// A small node with no child, which lasts.
    /// A, φ, u
    /// About the words of eight bytes that its own nodes may take. It goes by what was asked for, not by what was there already.
    /// An interned level (level.rs).
    /// An interned list of levels.
    /// An interned list of names.
    /// An interned list of words, for whoever wants one id for it in all threads.
    /// An interned string: a label, an item's name, or a text literal.
    /// an operation of kan.rs on the values of these
    /// and in the whole task
    /// as the table of all, in the rows up to `last`, which is one less than a power of two; the others are zero
    /// At the first `prefix` variables of the context, which has `skip` more here, and then at these terms.
    /// Bit i: the variable i occurs, i < 63. Bit 63: a later one does. Of a [`FUZZY`] node it may have more bits.
    /// body ↑
    /// body ↑; [`Terms::lams`] sees through a run of them
    /// By the tables. `made`: the node, if it has been written.
    /// Chunk `k`, with room for so many words.
    /// declaration, sort, levels, and how many parameters, motives and methods it takes, and how many indices
    /// domain, codomain ↑
    /// evaluated when its head form is needed
    /// field k is under the k earlier ones
    /// For a task: its nodes go when the next begins, and their ids will name others; its levels and lists last.
    /// for what lasts, for what is low, and for the nodes of a draft
    /// how many nodes of its own it has been asked for
    /// How many nodes the term has, and how many written out as a tree; no more than `most` are counted.
    /// How many of the innermost `under` variables reach to the last that it may name.
    /// It is the first in all but that the second goes with it.
    /// It is the node of this tag and these operands.
    /// It may be a term of a context of this depth.
    /// its first room is so many times half the usual
    /// lasting nodes of three operands at most that it has met: those, tag, flags and length, and the id
    /// No free variable is less.
    /// Of a blank's node, as `Builder::blank` was given them.
    /// Of a rooted term: the least index that a blank shares, and the variables that are written out, as `mask` and `far`.
    /// Of a λ: how many λs of any class it begins with, and the body under them.
    /// Of an eliminator at arguments: its sort, how many indices it takes, and the arguments.
    /// of the others, rows of the table of all, by their hashes
    /// Of the task's own nodes since it was last asked.
    /// One former over as many children, whatever their variables are called.
    /// One more than the largest free variable; 0 if the term is closed.
    /// places of the table that are taken or reserved
    /// r, A, B, e
    /// r, A, B, e, t
    /// r, A, B, e, u, v
    /// r, s, A, cap; sides [φ, B ↑, u]
    /// r, s, A, cap; tubes [φ, u ↑]
    /// r, s, A, term; tubes [φ, B ↑]
    /// r, s, line ↑ (a sort at its parameters), term; indices
    /// r, s, line ↑, term
    /// Reserves a batch of places in the table, which grows first if it must.
    /// rows of a node's hash above its id; one table behind several locks, so that threads do not meet at one
    /// Takes hold of the table, with room for a new node.
    /// Takes the node whose operands have been laid into the chunk.
    /// The children alone.
    /// The children, each with the number of variables bound over it. (Of `Moved`: the environment alone.)
    /// the chunks that it has written in and left
    /// The constant, then each parameter with its offset; a number is two words.
    /// the digits in base 2³², the least first, the last not zero
    /// The former of `t`, a text of a frame that has children, over other children.
    /// The free variables from 63 on, in order, of a term that has some; None if it is [`FUZZY`].
    /// The head and all its arguments, over however many nodes; an eliminator at its methods is a head. Of another term: itself, with no argument.
    /// The id of the node with this tag and these operands; `flags` are its own, beside its children's.
    /// The list is known to be the first parameters in order: such lists fill the first chunk of the store.
    /// The mask, if it has the variables that are written out or shared by a blank, and no others.
    /// The name that a Π, λ or let gives its variable; `Name(0)` if there is none.
    /// The names that a form of the cube gives its dimensions, in the order of the children; none if it gives none.
    /// The node that `is` accepts; if the table has none, the one that `make` gives is put into it.
    /// The node, if it lasts already: a long literal that comes again takes no new room.
    /// the number of dimensions, and under them the family and the faces [φ, u]
    /// The operands of a node of this tag. (These five read a form or two without the whole match.)
    /// The operands of any node. The head has no room for the length of a long text or numeral: the rest is in its weight.
    /// the room for drafts of pens that are gone
    /// The same of a node with children.
    /// The same of any node: also of one with variables from 63 on, or with blanks that share variables.
    /// The size of the term as a tree, or 255 if that is less.
    /// the term in the environment made of these, outermost first
    /// The upper half of the mask, which lies behind the operands if a variable from 32 on is free.
    /// The variables that occur, ascending: exact too.
    /// the words of wide nodes, and of those that were counted before
    /// the words that were given out for what lasts
    /// type, term
    /// type, value, body ↑
    /// What `make` gives, which is a function of the key.
    /// What a reference at these levels is told.
    /// What follows is priced as a task of its own.
    /// What lies behind that.
    /// When it is not used again.
    /// where its first chunk begins, and how long it is
    /// Whether a variable in `lo..hi` occurs: exact, whatever the mask says.
    /// With room for so many words.
    /// Π over `doms`, the outermost first.
    [bytes.len() as u32].into_iter().chain(words).chain([last])
    And(Tm, Tm),
    App(Tm, &'a [Tm]),
    asked: u64,
    asked_in_all: u64,
    Big(&'a [u32]),
    Blank(BlankId),
    BlankId
    Bot,
    Both(Tm, Tm),
    Box([Tm; 4], &'a [[Tm; 3]]),
    Cap([Tm; 4], &'a [[Tm; 2]]),
    Char(char),
    chunks: [Chunk; 3],
    Coe([Tm; 4]),
    Cof,
    CofSort,
    Con(ConId, &'a [Tm]),
    const LEAST: usize = 1 << 9;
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
    first: (u32, u32),
    fn a_long_text_that_comes_again_takes_no_room() {
    fn above(&mut self, tag: u8, flags: u8, front: &[u32], rest: &[u32]) -> u32 {
    fn all_ops(&self, t: u32) -> &[u32] {
    fn applied_at_length<'a>(&'a self, (mut f, last): (Tm, &'a [Tm])) -> (Tm, Cow<'a, [Tm]>) {
    fn asks(&mut self, operands: usize) {
    fn behind(&self, t: Tm) -> usize {
    fn dimensions(&mut self, names: &[Name]) -> Labels {
    fn hashed(&mut self, k: usize, tag: u8, flags: u8, ops: &[u32], made: u32) -> u32 {
    fn head(&self, t: u32) -> u32 {
    fn high(&self, t: u32, a: u32, b: u32) -> u32 {
    fn hold(&mut self) {
    fn idle(&self) -> MutexGuard<'_, Vec<Chunk>> {
    fn intern(&mut self, tag: u8, flags: u8, front: &[u32], rest: &[u32]) -> u32 {
    fn is(&self, t: u32, tag: u8, ops: &[u32]) -> bool {
    fn is_written_with(&self, t: Tm, lo: u32, hi: u32) -> bool {
    fn known(&mut self, tag: u8, ops: &[u32]) -> Option<u32> {
    fn lasting(&mut self, k: usize, tag: u8, flags: u8, ops: &[u32]) -> u32 {
    fn leaf(&mut self, k: usize, tag: u8, flags: u8, [a, b, c]: [u32; 3], len: usize) -> u32 {
    fn new_chunk(&mut self, terms: &Terms, k: usize, need: usize) {
    fn open(&self, levels: &[Level]) -> u8 {
    fn open(&self, ls: Levels) -> u8 {
    fn ops(&self, t: u32) -> &[u32] {
    fn publish(
    fn put(&mut self, it: u64) {
    fn reserve(&self, door: usize) {
    fn tagged<const N: usize>(&self, t: Tm, tag: u8) -> Option<[u32; N]> {
    fn write(&self, chunk: &mut Chunk, tag: u8, flags: u8, ops: &[u32]) -> u32 {
    fn write_wide(&self, chunk: &mut Chunk, tag: u8, flags: u8, ops: &[u32]) -> u32 {
    HCom([Tm; 4], &'a [[Tm; 2]]),
    held: usize,
    idle: Mutex<Vec<Chunk>>,
    InS(Tm),
    Interval,
    Labels,
    Lam(Binder, Tm),
    last: usize,
    lasting: AtomicUsize,
    Later(Tm),
    let (whole, rest) = bytes.as_chunks();
    let last = rest.iter().rev().fold(0, |w, &b| w << 8 | u32::from(b));
    let words = whole.iter().map(|&c| u32::from_le_bytes(c));
    let z = (z ^ z >> 16).wrapping_mul(0x85EB_CA6B);
    let z = h.wrapping_mul(0x9E37_79B1).wrapping_add(x);
    Let(Tm, Tm, Tm),
    Level,
    Levels,
    List,
    macro_rules! tags { ($($name:ident),*) => { #[allow(clippy::upper_case_acronyms, clippy::enum_variant_names)] enum T { $($name),* } $(pub const $name: u8 = T::$name as u8;)* } }
    match tag {
    match tag {
    met: Vec<u64>,
    Moved(Tm, &'a [Tm]),
    Name,
    Nat(u64),
    near: Vec<[u32; 5]>,
    Nothing(u32),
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
    pub fn alike_but_children(&self, a: Tm, b: Tm) -> bool {
    pub fn all_free(&self, t: Tm) -> Vec<u32> {
    pub fn app(&mut self, mut f: Tm, args: &[Tm]) -> Tm {
    pub fn app(&self, t: Tm) -> Option<(Tm, &[Tm])> {
    pub fn applied(&self, t: Tm) -> (Tm, Cow<'_, [Tm]>) {
    pub fn binder(&self, t: Tm) -> Name {
    pub fn bytes(&self, n: Name) -> Vec<u8> {
    pub fn cases(&self, t: Tm) -> Option<(u32, usize, &[Tm])> {
    pub fn children(&self, t: Tm) -> &[Tm] {
    pub fn def(&self, t: Tm) -> Option<(DefId, Levels)> {
    pub fn dimensions(&self, t: Tm) -> &[Name] {
    pub fn exact_mask(&self, t: Tm) -> Option<u64> {
    pub fn far(&self, t: Tm) -> Option<&[u32]> {
    pub fn fits(&self, t: Tm, depth: u32) -> bool {
    pub fn flags(&self, t: Tm) -> u8 {
    pub fn hole(&self, t: Tm) -> bool {
    pub fn kids(&self, t: Tm) -> impl Iterator<Item = (Tm, u32)> {
    pub fn labels(&mut self, names: &[Name]) -> Labels {
    pub fn labels(&self, l: Labels) -> &[Name] {
    pub fn lam(&mut self, x: Name, binder: Binder, body: Tm) -> Tm {
    pub fn lams(&mut self, n: u32, body: Tm) -> Tm {
    pub fn lams(&self, t: Tm) -> (u32, Tm) {
    pub fn lasting(&self) -> usize {
    pub fn least(&self, t: Tm) -> u32 {
    pub fn let_in(&mut self, x: Name, a: Tm, t: Tm, u: Tm) -> Tm {
    pub fn levels(&mut self, levels: &[Level]) -> Levels {
    pub fn levels(&self, l: Levels) -> &[Level] {
    pub fn list(&mut self, words: &[u32]) -> List {
    pub fn list(&self, l: List) -> &[u32] {
    pub fn loose(&self, t: Tm) -> u32 {
    pub fn mask(&self, t: Tm) -> u64 {
    pub fn mentions(&self, t: Tm, lo: u32, hi: u32) -> bool {
    pub fn mk(&mut self, n: Node<'_>) -> Tm {
    pub fn mk_flagged(&mut self, n: Node<'_>, flags: u8) -> Tm {
    pub fn name(&mut self, bytes: &[u8]) -> Name {
    pub fn named(&mut self, node: Node<'_>, names: &[Name]) -> Tm {
    pub fn nat(&self, t: Tm) -> Option<u64> {
    pub fn node(&self, t: Tm) -> Node<'_> {
    pub fn pi(&mut self, x: Name, a: Tm, b: Tm) -> Tm {
    pub fn pis(&mut self, doms: &[Tm], cod: Tm) -> Tm {
    pub fn position(&mut self, k: usize) -> Name {
    pub fn positions(&mut self, n: usize) -> Labels {
    pub fn remake(&mut self, t: Tm, kids: &[Tm]) -> Tm {
    pub fn rooted(&self, t: Tm) -> bool {
    pub fn sizes(&self, t: Tm, most: u64) -> (u64, Option<u64>) {
    pub fn spelling(&self, n: Name) -> impl ExactSizeIterator<Item = u8> {
    pub fn stand_for_themselves(self) -> bool {
    pub fn tag(&self, t: Tm) -> u8 {
    pub fn var(&mut self, ix: u32) -> Tm {
    pub fn var(&self, t: Tm) -> Option<u32> {
    pub fn weight(&self, t: Tm) -> u8 {
    pub terms: &'a Terms,
    pub(crate) fn again(&mut self, key: [u32; 3], make: impl FnOnce(&mut Self) -> u32) -> u32 {
    pub(crate) fn asked_no_more(&mut self, than: (u64, u64, usize)) {
    pub(crate) fn asked_so_far(&self) -> (u64, u64, usize) {
    pub(crate) fn begin_own(&mut self, terms: &Terms) {
    pub(crate) fn blank(&mut self, id: BlankId, prefix: u32, skip: u32, at: &[Tm]) -> Tm {
    pub(crate) fn build<'a>(&'a self, pen: &'a mut Pen) -> Builder<'a> {
    pub(crate) fn count_anew(&mut self) {
    pub(crate) fn former(&mut self, tag: u8, names: &[Name], kids: &[Tm]) -> Tm {
    pub(crate) fn give_back(&mut self, terms: &Terms) {
    pub(crate) fn holds_much(&self) -> bool {
    pub(crate) fn innermost_named(&self, t: Tm, under: u32) -> u32 {
    pub(crate) fn level_node(&mut self, n: [u32; 2], rows: &[u32]) -> Level {
    pub(crate) fn level_words(&self, l: Level) -> &[u32] {
    pub(crate) fn new(words: usize) -> Terms {
    pub(crate) fn placing(&self, t: Tm) -> (u32, u32, &[Tm]) {
    pub(crate) fn price(&mut self) -> u64 {
    pub(crate) fn same_former(&self, t: Tm, u: Tm) -> bool {
    pub(crate) fn words(&self) -> usize {
    pub(crate) fn written(&self, t: Tm) -> (u32, u64, Option<&[u32]>) {
    pub(crate) smaller: u32,
    Rec(Labels, &'a [Tm]),
    Record(RecId, Levels),
    RecTy(Labels, &'a [Tm]),
    reserved: usize,
    rows: Vec<u64>,
    seen: Vec<([u32; 3], u32)>,
    spare: Vec<Chunk>,
    Star,
    Str(Name),
    Sub(Tm, Tm, Tm),
    Sym(SymId),
    Sys(&'a [[Tm; 2]]),
    table: [Apart<RwLock<Arc<Table<AtomicU64>>>>; DOORS],
    table: Option<RwLockReadGuard<'a, Arc<Table<AtomicU64>>>>,
    table: Vec<u64>,
    tags!(
    taken: Apart<AtomicUsize>,
    TCoe([Tm; 4], &'a [Tm]),
    Term,
    The(Tm, Tm),
    Tm,
    Top,
    Type(Level),
    use super::*;
    V([Tm; 4]),
    Var(u32),
    vars: [Tm; 512],
    VIn([Tm; 6]),
    VProj([Tm; 5]),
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
//! A node is three words (tag, flags and length; bound and weight; the lower half of the mask of its free variables), then
//! for its youngest child, which is found there and in no table.
//! its operands, then the upper half if that is not zero by the bound. Before it lies a cell for the first node that has it
//! Terms: one store for all threads. What is loaded is hash-consed in one table, and what a task makes in a table of its own.
/// A node as it is read and made. ↑: under one more variable. Variables of all classes share one numbering.
/// A node lists its variables from 63 on behind its operands, if they are no more than this.
/// A task's own nodes, which no other pen finds, and whose room the next task uses: what has children, literals, blanks.
/// An application has at most this many arguments, or, of an eliminator, its parameters, motives and methods; only with
/// How many more variables are bound over child `k`.
/// How many operands at the front are no children.
/// In a node's second word: it holds a blank; it shares its environment with one.
/// Numerals below this are [`Node::Nat`], the others [`Node::Big`].
/// One step of a node's hash, from its tag over its operands.
/// Only a text or a numeral has so many operands.
/// Places that a builder reserves in the table at a time.
/// So many operands are priced as one more node.
/// that many is it the head of another.
/// The mask may hold variables that do not occur, and those past it are not listed.
/// The operands of a name's node.
/// The tags of nodes: those of the wire, then the store's own.
/// The text holds a former of the cube (a dimension, a face, a Kan operation, an extension type, a subtype or a system).
/// The text names a level parameter.
/// The text names a symbol or an item, but for the built-in definitions.
/// Told to a builder: a level blank stands in the node.
/// What a thread keeps between its builders.
/// What a λ binds.
/// Where the search for a node begins.
/// Words of a draft's first chunk, and of those that stay in memory.
const BATCH: usize = 1 << 10;
const DOORS: usize = 32;
const FIRST: [usize; 2] = [1 << 20, 1 << 18];
const HAS_BLANK: u32 = 1 << 31;
const HEAD: usize = 3;
const HOLE: u8 = 16;
const MAX_FAR: usize = 128;
const NEAR: usize = 1 << 12;
const ROOTED: u32 = 1 << 30;
const SHORT: usize = 1 << 22;
const WIDE: usize = 32;
fn binds(tag: u8, first: u32, k: usize) -> u32 {
fn plain(tag: u8, len: usize) -> usize {
fn row(hash: u32, table: &[AtomicU64]) -> usize {
fn spelled(bytes: &[u8]) -> impl Iterator<Item = u32> {
fn step(h: u32, x: u32) -> u32 {
ids!(
impl Builder<'_> {
impl Draft {
impl Levels {
impl Pen {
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
pub mod tag {
pub struct Builder<'a> {
pub struct Pen {
pub struct Terms {
pub(crate) use ids;
struct Draft {
use crate::globals::{ConId, DataId, DefId, RecId, SymId};
use crate::level::FIRST_BLANK;
use crate::limit::{Limit, limit};
use crate::raw::{Apart, Chunk, LONGEST, Table, Words, as_words, words_as, zeroed};
use std::borrow::Cow;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::*};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError, RwLock, RwLockReadGuard};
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
