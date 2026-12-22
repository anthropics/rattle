






















































                        0
                        held,
                        hypotheses: 0,
                        return 0;
                        return None;
                        self.forced_by_call(d, held, args.len())
                        self.shapes.unread = true;
                        strict: 1,
                        sure: true,
                        within: (f, lams),
                    ..under
                    .0
                    .all(picks)
                    .any(|c| c.recs.iter().any(Option::is_some)) =>
                    .cons
                    .eliminated(d)
                    .g
                    .info()
                    .iter()
                    .iter()
                    .iter()
                    .natives
                    .read()
                    .try_fold(1, |all, &a| Some(all + self.light(a)?).filter(|&n| n <= 96));
                    .unwrap_or_else(PoisonError::into_inner))
                    <= row.takes as usize + further
                    _ => 0,
                    at(self, args, which << u32::from(past))
                    at(self, args, which)
                    data.params.len() + data.sorts[k as usize].indices.len()
                    held,
                    held,
                    hypotheses,
                    hypotheses: 0,
                    hypotheses: hypotheses << 1,
                    if (self.terms.lams(method).0 as usize) < takes + more {
                    if cases == Val::NONE {
                    let data = self.g.data(DataId(id));
                    let opened = self.shapes.opened.1.contains_key(&d.0);
                    let past = self.def_row(d).op != 0 && self.terms.nat(args[0]).is_some();
                    let takes = con.recs.len() + con.recs.iter().flatten().count();
                    let under = Under {
                    let which = if sure || opened || self.def_row(d).op != 0 {
                    let which = self.forced_by_value(self.held_at(cases, x - bound), args.len());
                    return false;
                    return None;
                    self.find_forced(inner, under).reverse_bits() >> (32 - args)
                    self.shapes.applies = true;
                    Some((_, n, _)) if n < 32 => at(self, args, 1 << n),
                    strict,
                    strict: 0,
                    sure: one && row.plain != Some(0),
                    sure: true,
                    unreachable!()
                    unreachable!()
                    within: (cases, bound + 1),
                    within: (Val::NONE, 0),
                    within: (within, lams),
                    }
                    }
                    } else {
                    };
                    };
                (lams, inner) if lams as usize == args && args <= 32 => {
                (self
                (t, takes) = (body, takes + 1);
                (u, def.face)
                ..Default::default()
                ..Default::default()
                .checked_sub(1 + x as usize)
                .filter(|_| which != 0);
                .find(|&n| m.every_method_ends(t, n as usize))
                .get(&outer)?;
                .get(which.trailing_zeros() as usize)
                .len()
                .map(|k| binders[k])
                .put(key, u64::from(found.is_none() && m.shapes.unread) * opened);
                .unwrap_or(u32::MAX)
                // (`Val::unmade` has ten bits for the sort)
                // a function that the closure holds
                // a method that is no λ is applied to what it takes
                1
                1 => go(self, x),
                _ => 0,
                _ => 0,
                _ => go(self, f),
                _ => Some(all | 1 << k.min(31)),
                ARGUMENT.. => limit(Limit::Rows),
                binders.push(Err(x));
                binders.push(Ok(takes));
                body,
                for (con, &method) in data.info().cons.iter().zip(shared.get(first..)?) {
                Given::Body(t) => t.0.into(),
                Given::Never => 2,
                Given::Not => 1,
                hypotheses |= (recursive >> field & 1) << left;
                id,
                id,
                if self
                inner => inner >> 1,
                inner,
                left -= 1 + (recursive >> field & 1);
                let (_, indices, shared) = self.terms.cases(f)?;
                let (data, more) = (self.eliminated(d), args.len().saturating_sub(indices + 1));
                let (reference, star) = referent(self.terms, body).expect("an alias");
                let before = header.len() - 1;
                let Elim(d, ..) = self.terms.node(self.terms.app(f)?.0) else {
                let first = data.params.len() + data.sorts.len();
                let Node::Def(d, _) = self.terms.node(reference) else {
                let Node::Elim(d, ..) = terms.node(e) else {
                let Node::Sub(_, _, u) = self.terms.node(def.ty) else {
                let outer = self.g.outer(ItemId(d.0)).1;
                let row = self.con_row(ConId(data.first_con.0 + k));
                Node::App(..) => match self.terms.cases(f) {
                Node::Def(d, _) => {
                Node::Elim(..) => 0,
                Node::Var(x) if sure && strict != 0 && x >= bound => {
                Node::Var(x) if x < 32 && hypotheses >> x & 1 == 1 => at(self, args, strict),
                return args
                return false;
                return None;
                return None;
                self.forced_by_call(d, held, args + usize::from(star)) >> u32::from(star)
                self.forced_by_call(DefId(header.aux()), held, before + args) >> before
                self.opened(d);
                self.terms.lams(shared[row.method as usize]).0 as usize
                self.unfolds_here(row, held)
                shared[shared.len() - self.eliminated(d).cons.len()..]
                Some((_, indices, _)) if indices < args.min(32) => 1 << indices,
                t = body;
                t,
                Under {
                Under {
                Under {
                |k| {
                || self.g.record(RecId(id)).params.len(),
                }
                }
                }
                }
                },
                },
                },
                },
                },
                };
                };
                };
                };
            && (0..data.cons.len() as u32).all(|k| {
            && let Node::App(e, _) = self.terms.node(cases)
            && let Node::Elim(.., n) = self.terms.node(e)
            && let Node::Var(x) = self.terms.node(f)
            && let Some(&on) = args.get(n as usize)
            && let Some(Err(cases)) = binder(x)
            &data.info().cons[con.at as usize].recs,
            (0..16)
            (0..data.cons.len() as u32).map(|k| self.con_row(ConId(data.first_con.0 + k))),
            (m.shapes.applies, m.shapes.unread) = (false, false);
            (of, found) if of == body => found,
            (row.flags, row.shaped) = (row.flags & (SEALED | READS_SYMBOLS), false);
            (row.open, row.strict.0, row.task) = (row.face, Held(u32::MAX), self.epoch);
            (row.takes, row.light) = (0, 0);
            (u8::from(alias) * ALIAS) | (u8::from(thin) * THIN) | (u8::from(chooses) * CHOOSES);
            )
            ) {
            );
            );
            *row = [id, sort.unwrap_or(0), (takes as u32) << 1 | sym, 0];
            .and_then(|cases| terms.app(cases))
            .app(inner)
            .is_some_and(|(e, shared)| {
            .is_some_and(|(f, _)| self.terms.cases(f).is_some());
            .terms
            0
            0
            0 => places[&row.id],
            1 => Given::Not,
            2 => Given::Never,
            _ => 0,
            _ => 0,
            _ => 0,
            _ => 1,
            _ => return (binders, t),
            _ => row.place,
            _ => self.shape_of(body),
            _ => {
            _ if self.terms.flags(t) & DIM != 0 => return None,
            _ if self.terms.weight(t) > 48 => return None,
            all.push((row.id, 0));
            App(f, _) if !matches!(self.terms.node(f), Data(..) | Record(..) | Elim(..)) => {
            App(f, args) if let App(..) = self.terms.node(f) => {
            App(f, args) if let Def(d, _) = self.terms.node(f) => {
            applies: false,
            arg.map_or(0, |&a| go(m, a))
            at: con.at,
            binders
            binders.iter().flatten().count() as u8,
            bits.find(|&strict| m.in_every_case(t, held, strict, within))
            body,
            Body::Axiom => self.open_body(row, held).is_some(),
            Body::Axiom | Body::Late => (Tm(0), Held::NONE),
            Body::Defined(t) => (t, Held::NONE),
            Body::Sealed => self.unfolds_here(row, held),
            Body::Sealed => {
            Body::Withheld(_) => (def.given().map_or(Tm(0), |it| it.0), Held::NONE),
            cons: rows(ConRow {
            data.cons[con.at as usize].sort,
            data: con.data,
            Default::default()
            defs: rows(DefRow {
            earlier,
            Elim(d, ..)
            face,
            flags,
            for field in 0..32 - recursive.leading_zeros() {
            forced = self.find_forced(on, under);
            forced = self.find_forced(t, under);
            forced: rows(Default::default()),
            formers: rows([id; 4]),
            found.unwrap_or(if m.shapes.applies { APPLIES } else { 0 })
            fuel: 0,
            Given::Body(t) => row.body = t,
            Given::Never => {}
            Given::Not => limit(Limit::Body),
            Held(u32::MAX),
            held,
            held,
            hypotheses,
            hypotheses: 0,
            id: c.0,
            id: d.0,
            if op == 0 { 0 } else { self.first_answer(d).0 },
            lasts: body != Tm(0),
            let (lams, inner) = self.terms.lams(shared[row.method as usize]);
            let (recursive, mut hypotheses, mut left) = (row.plain.unwrap_or(0), 0, lams);
            let arg = args
            let forced = self.find_forced(
            let found = find(m, Val::NONE);
            let found = find(self, cases).unwrap_or(0);
            let found = match self.given_now(d) {
            let head = terms.app(inner).map_or(inner, |(f, _)| f);
            let inner = terms.lams(method).1;
            let mut bits = (0..8).map(|k| 1 << k);
            let opened = m.shapes.opened.0.len() as u64 + 1;
            let Some(more) = lams.checked_sub(row.takes).filter(|_| lams < 32) else {
            let sym = u32::from(self.g.sym(id) != 0);
            let takes = sort.map_or_else(
            light: 0,
            m.find_forced(
            m.unread
            matches!(terms.node(e), Node::Elim(.., n, _) if n as usize == args.len())
            method: (data.params.len() + data.sorts.len()) as u32 + con.at,
            more > strict.trailing_zeros() && forced == 1 << (more - 1 - strict.trailing_zeros())
            Node::App(f, args) => match self.terms.node(f) {
            Node::Lam(_, body) if takes < u8::MAX.into() => {
            Node::Let(_, x, body) => match self.find_forced(
            Node::Let(_, x, body) if is_closure(terms, x) => {
            Node::The(_, x) | Node::Both(x, _) | Node::Proj(x, _) => go(self, x),
            Node::Var(x) => 1u32.checked_shl(x).unwrap_or(0),
            None => Some(all),
            of_data: false,
            op,
            open: face,
            opened: Default::default(),
            place: 0,
            plain: recs.iter().enumerate().try_fold(0, bit),
            return 0;
            return 0;
            return 0;
            return 0;
            return by_text;
            return None;
            return row.strict.1;
            return self.def_row(DefId(row.id));
            return self.reads.note(Read::Interface, d.0);
            return u32::from(args == crate::native::arity(row.op));
            row
            row.earlier
            self.first_opened(row);
            self.forced(t, held)
            self.given.put(key, found);
            self.kind_of(f),
            self.light(body).unwrap_or(0),
            self.loops.put([cases.0], (found | APPLIES).into());
            self.may_recur(DefId(row.id), t);
            self.meter.tick(FUEL.into());
            self.new_con_row(c);
            self.new_def_row(d);
            self.owed(row)
            self.reads.note(Read::Interface, id);
            self.reads.note(Read::Native, row.id);
            self.reads.note(Read::Text, row.id);
            self.reads.note(Read::Text, row.id);
            self.shape_mut(row).flags |= ANSWERED;
            self.shape_mut(row).open = held;
            self.shape_now(row, held)
            self.shapes.forced[at] = (key, find(self));
            self.shapes.forced[Self::place_of_known(Tm(t.0 + 1), held)] = Default::default();
            self.shapes.fuel = FUEL;
            self.shapes.fuel = FUEL;
            shaped: false,
            Some(_) => None,
            Some(all + self.light(kid)?).filter(|&n| n <= 96)
            Some(body) if args >= row.takes.into() => self.find_strict(body, held),
            Some(body) if row.alias() => {
            Some(Kind::Call | Kind::Rigid) if header.len() <= 32 => {
            Some(Kind::Cases) => match self.terms.cases(Tm(header.aux())) {
            Some(Kind::Clo | Kind::Call | Kind::Rigid | Kind::Cases)
            Some(Kind::Clo) => match self.terms.lams(Tm(header.aux())) {
            Some(r) if r.doms == 0 && r.indices.is_empty() && r.sort == sort => match sort {
            Some(row.body)
            sort,
            strict,
            strict,
            strict: 0,
            sure,
            sure: true,
            SYM
            t => Given::Body(Tm(t as u32)),
            takes: (recs.len() + recs.iter().flatten().count()) as u32,
            takes: 0,
            task: self.epoch,
            task: self.epoch,
            terms.weight(inner) == 1 || terms.weight(inner) <= 4 && terms.var(head).is_some()
            unreachable!()
            unreachable!()
            unreachable!()
            unread: false,
            within: (cases, bound),
            within: (Val::NONE, 0),
            {
            | (u8::from(owed) * LATE)
            | (u8::from(self.g.sym(d.0) != 0) * READS_SYMBOLS);
            }
            }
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
            }),
            }),
            });
            },
            },
            },
            },
            },
            };
            };
        &mut self.shapes.defs[row.id as usize % ROWS]
        ((row[2] >> 1) as usize, u64::from(row[2] & 1) * SYM)
        (1..=4).contains(&data.cons.len())
        (it.flags, it.place) = (it.flags | OPENED, place);
        (key.0 ^ key.0 >> 12 ^ held.0) as usize % ROWS
        (row.body, row.takes, row.light, row.shaped) = (body, takes, light, true);
        (self.shapes.opened.0.iter().filter(|it| it.1 > 0)).map(|&(d, n)| (self.outer_id(d).1, n))
        ) {
        );
        );
        );
        );
        *row
        // (it is asked again when a body has been opened that may tell more)
        // (no node begins within three words after another)
        // the one method that recurs comes last: what it gives its hypothesis runs, if the others force it
        [takes, light, flags]
        _ => (t, false),
        _ => false,
        all[place as usize].1 += 1;
        arg.and_then(|k| 1u32.checked_shl(k.ok()?)).unwrap_or(0)
        assert!(row.shaped);
        if !matches!(
        if !self.unfolds_here(row, held) {
        if (1..opened).contains(&self.unread.get(key)) {
        if (row.id, row.task) != (c.0, self.epoch) {
        if (row.id, row.task) != (d.0, self.epoch) {
        if by_text != APPLIES {
        if further < self.known(Tm(t.0 + 3), Held::NONE, enough) as usize {
        if let Given::Body(t) = given {
        if let Node::App(f, args) = self.terms.node(t)
        if open {
        if place as usize == all.len() {
        if row.body != Tm(0) {
        if row.body == Tm(0) {
        if row.flags & ANSWERED == 0 {
        if row.flags & OPENED == 0 {
        if row.id == d.0 && row.op == 0 && row.lasts {
        if row.op != 0 {
        if row.shaped {
        if row.strict.0 == held {
        if row[..2] != [id, sort.unwrap_or(0)] {
        if self.flags & READS_SYMBOLS != 0 {
        if self.given.get(key) == 0 {
        if self.loops.get([cases.0]) == 0 {
        if self.shapes.forced[at].0 != key {
        if self.shapes.fuel == 0 {
        if self.shapes.fuel == 0 || self.terms.loose(t) == 0 {
        if self.terms.var(t).is_some() {
        if std::mem::replace(&mut row[3], self.epoch) != self.epoch {
        it
        kids.try_fold(own, |all, (kid, _)| {
        let (all, places) = &mut self.shapes.opened;
        let (all, places) = &mut self.shapes.opened;
        let (at, key) = (Self::place_of_known(key, held), (key, held, self.epoch));
        let (binders, inner) = spine(terms, body);
        let (binders, t) = spine(self.terms, body);
        let (body, face) = match def.body {
        let (e, shared) = self.terms.app(cases).expect("cases");
        let (header, held) = (self.header(f), Lenv::of(self.part(f, 0)).held());
        let (recs, sort) = (
        let (row, [takes, light, flags]) = (self.shape_mut(row), found);
        let (t, held) = (self.text_in(cases), Lenv::of(self.part(cases, 0)).held());
        let (takes, light) = (
        let alias = referent(self.terms, body).is_some();
        let arg = binder(forced.trailing_zeros()).filter(|_| forced != 0);
        let at = |m: &mut Self, args: &[Tm], which: u32| {
        let binder = |x: u32| {
        let bit = |all: u32, (k, rec): (usize, &Option<RecInfo>)| match rec {
        let body = self.open_body(row, held)?;
        let bound = head.and_then(|x| binders.iter().rev().nth(x as usize)?.err());
        let by_text = self.known(Tm(t.0 + 1), held, |m| {
        let chooses = self
        let con = self.g.con(c);
        let data = self.data(con.data);
        let data = self.data(d);
        let data = self.data(d);
        let def = self.def(d);
        let earlier = if row.id == d.0 {
        let enough = |m: &mut Self| {
        let f = self.inner(Mode::Direct, |_| done(f));
        let find = |m: &mut Self, within| {
        let flags =
        let flags = (u8::from(def.body == Body::Sealed) * SEALED)
        let found = match row.earlier {
        let fuel = self.shapes.fuel;
        let given = self.given(DefId(row.id));
        let go = |m: &mut Self, t| m.find_forced(t, under);
        let head = self.terms.app(inner).and_then(|(f, _)| self.terms.var(f));
        let id = u32::MAX;
        let it = self.known(Tm(row.body.0 + 2), held, |m| m.find_strict(row.body, held));
        let it = self.shape_mut(row);
        let kept = if self.shapes.of_data { Tm(0) } else { body };
        let key = [u64::from(d.0) + 1];
        let key = [u64::from(t.0) << 32 | u64::from(held.0)];
        let mut forced = 0;
        let mut kids = self.terms.kids(t);
        let mut rows = Vec::from_iter(
        let Node::App(e, shared) = self.terms.node(cases) else {
        let Node::Elim(d, ..) = self.terms.node(e) else {
        let Node::Elim(d, ..) = self.terms.node(e) else {
        let one = rows.iter().filter(|row| row.plain != Some(0)).count() == 1;
        let op = def.native.load(Relaxed);
        let open = held != Held::NONE && self.includes(held, row.face);
        let open = row.face == Held::NONE || row.open == held || self.opens(row, held);
        let opened = self.shapes.opened.0.len() as u64 + 1;
        let owed = matches!(def.body, Body::Late | Body::Axiom | Body::Withheld(_));
        let own = match self.terms.node(t) {
        let picks = |&method: &Tm| {
        let place = *places.entry(row.id).or_insert(all.len() as u32);
        let place = match row.flags & OPENED {
        let row = &mut self.shapes.defs[d.0 as usize % ROWS];
        let row = &mut self.shapes.formers[(id ^ sort.unwrap_or(0) << 8) as usize % ROWS];
        let row = &self.shapes.cons[c.0 as usize % ROWS];
        let row = &self.shapes.defs[d.0 as usize % ROWS];
        let row = ConRow {
        let row = self.def_row(d);
        let row = self.def_row(d);
        let row = self.def_row(d);
        let row = self.def_row(d);
        let row = self.shape_mut(row);
        let row = self.shaped(d, held);
        let Some(body) = self.open_body(row, held) else {
        let strict = (
        let terms = self.terms;
        let thin = bound
        let under = Under {
        let Under {
        match given {
        match self.def(d).body {
        match self.given.get(key) {
        match self.kind_of(f) {
        match self.open_body(row, held) {
        match self.terms.node(t) {
        match terms.node(t) {
        Node::App(e, args) => {
        Node::Lam(..) => true,
        open
        open && (row.body != Tm(0) || row.flags & LATE != 0)
        row.earlier = (kept, found);
        row.flags |= flags;
        rows.into_iter().all(|row| {
        rows.sort_by_key(|row| row.plain != Some(0));
        self.data(d)
        self.def_row(DefId(row.id));
        self.flags & ALIAS != 0 && self.op == 0
        self.flags & SEALED != 0
        self.flags & THIN != 0 || self.flags & CHOOSES != 0 && self.light != 0
        self.g.data(row.data).info().cons[row.at as usize].recs[k].is_some()
        self.known(t, held, |m| {
        self.light == 0 && self.flags & THIN == 0
        self.loops.get([cases.0]) as u32 & !APPLIES
        self.may_recur(DefId(row.id), row.body);
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.opened(DefId(row.id));
        self.opened.0.clear();
        self.opened.1.clear();
        self.reads.note(Read::Interface, d.0);
        self.shape_mut(row).strict = (held, it);
        self.shapes.cons[c.0 as usize % ROWS]
        self.shapes.cons[c.0 as usize % ROWS] = row;
        self.shapes.defs[d.0 as usize % ROWS]
        self.shapes.defs[d.0 as usize % ROWS] = DefRow {
        self.shapes.forced[at].1
        self.shapes.fuel -= 1;
        self.shapes.fuel -= 1;
        self.shapes.fuel = fuel;
        self.shapes.of_data = false;
        self.shapes.of_data = true;
        Shapes {
        Some((f, &[a])) if matches!(terms.node(a), Node::Star) => (f, true),
        Some(body)
        Some(row.body).filter(|&t| t != Tm(0))
        use Node::*;
        Val::con0(self.strict.1 + (order as i8 + 1) as u32)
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
        } = under;
        } else if self.terms.var(t).is_none() {
        } else {
        } else {
        } else {
        } else {
        } else {
        })
        })
        })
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
        };
        };
        };
        };
    #[cold]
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
    #[inline(never)]
    /// 0, or a bound on the steps that the body takes, besides forcing its arguments
    /// `takes`, `light` and the flags of the body's form are there
    /// a data type or record, its sort, and how many arguments it takes over whether it reads symbols
    /// A data type that a body eliminates. Each task that goes by the body's shape reads it.
    /// Bit k, if a call with so many arguments, which is about to run, forces argument k first.
    /// Bit k, if the body forces its argument k first.
    /// Bit k, if the eliminator at the cases `t`, where no scrutinee is stuck, forces first the k-th of so many further arguments.
    /// Bit k, if this function, which is about to run at so many arguments, forces argument k first.
    /// Bit k: field k is recursive; bit 31: it or a later one. None: some such field has domains or indices, or is of another sort.
    /// Bit x, if x is known to be the variable whose head form `t` needs first, before anything can be stuck.
    /// Does every method force this further argument first, if its hypotheses do?
    /// Field k is recursive.
    /// How many arguments a sort takes, or a record, and the flag of its values.
    /// How many arguments it takes, whether it is light, and its flags.
    /// how many arguments the body binds before it computes
    /// It is not remembered, and takes one case of several.
    /// it was declared with its body
    /// its method's place among the eliminator's arguments, and how many fields and hypotheses that takes
    /// not come. None: it does not unfold here.
    /// Notes that the operation has answered.
    /// once it is opened, its place among those that are
    /// Some constructor is there, and no method's λs take more than the fields and `further` arguments.
    /// that its answer does not turn on what is in the table.
    /// the body of which an earlier task found them from its text alone, and what it found
    /// the closure in whose text this stands, if its values are to be looked at, and how many variables are bound since
    /// The definitions that evaluation has unfolded, by their ids on the wire, with how often.
    /// the definitions that this task has opened, with how often, and their places in that list
    /// The flag of a call.
    /// the last set that was found to include the face
    /// the method that recurs gives its hypothesis what a function of the cases makes
    /// The row with what the body shows, if it is open where these symbols hold. An elaborator's task reads the body for it.
    /// The same for a step of evaluation, which is counted.
    /// The same of a function's body. An argument that is only handed back is left to the caller's loop.
    /// the search passed over a body that has not been opened
    /// the shape that is being found turns on a data declaration
    /// The steps of a small text that applies nothing but operations and recurs nowhere.
    /// the task for which the row was made
    /// the text is about to run, so that a body which it enters first may be opened now
    /// the text that it unfolds to where `face` holds; 0 of an axiom
    /// The text that it unfolds to, by which evaluation comes to every body: the read is noted, also of a body that has
    /// To ask this of what is not sealed is to read whether it has a body.
    /// what `strict` gave under this set; of an operation, the first constructor of the type in which it answers
    /// What is known of `key` where these symbols hold, or is found now. The search asks for no other key, so
    /// What this task takes a late body for: what it was when the task first asked.
    /// Whether a reference unfolds where these symbols hold. One that came with no body is taken to.
    applies: bool,
    body: Tm,
    cons: Box<[ConRow; ROWS]>,
    defs: Box<[DefRow; ROWS]>,
    earlier: (Tm, [u8; 3]),
    face: Held,
    flags: u8,
    fn eliminated(&mut self, d: DataId) -> &'h Data {
    fn every_method_ends(&mut self, cases: Tm, further: usize) -> bool {
    fn find_forced(&mut self, t: Tm, under: Under) -> u32 {
    fn find_strict(&mut self, body: Tm, held: Held) -> u32 {
    fn first_opened(&mut self, row: DefRow) {
    fn forced_by_call(&mut self, d: DefId, held: Held, args: usize) -> u32 {
    fn forced_by_value(&mut self, f: Val, args: usize) -> u32 {
    fn given(&mut self, d: DefId) -> Given {
    fn in_every_case(&mut self, cases: Tm, held: Held, strict: u32, within: Val) -> bool {
    fn known(&mut self, key: Tm, held: Held, find: impl FnOnce(&mut Self) -> u32) -> u32 {
    fn light(&mut self, t: Tm) -> Option<u8> {
    fn new_con_row(&mut self, c: ConId) {
    fn new_def_row(&mut self, d: DefId) {
    fn opens(&mut self, row: DefRow, held: Held) -> bool {
    fn owed(&mut self, row: DefRow) -> Option<Tm> {
    fn place_of_known(key: Tm, held: Held) -> usize {
    fn shape_mut(&mut self, row: DefRow) -> &mut DefRow {
    fn shape_now(&mut self, row: DefRow, held: Held) -> DefRow {
    fn shape_of(&mut self, body: Tm) -> [u8; 3] {
    forced: Box<[(Reading, u32); ROWS]>,
    formers: Box<[[u32; 4]; ROWS]>,
    fuel: u32,
    held: Held,
    hypotheses: u32,
    id: u32,
    id: u32,
    lasts: bool,
    let (f, star) = match terms.app(t) {
    let (mut binders, mut takes) = (Vec::new(), 0);
    light: u8,
    loop {
    match terms.node(t) {
    of_data: bool,
    open: Held,
    opened: (Vec<(u32, u64)>, Map<u32, u32>),
    place: u32,
    pub at: u32,
    pub data: DataId,
    pub fn alias(self) -> bool {
    pub fn answer(self, order: Ordering) -> Val {
    pub fn chooses(self) -> bool {
    pub fn forced(&mut self, t: Tm, held: Held) -> u32 {
    pub fn forced_by_body(&mut self, t: Tm, held: Held) -> u32 {
    pub fn forced_by_cases(&mut self, cases: Val, further: usize) -> u32 {
    pub fn new() -> Shapes {
    pub fn remembered(self) -> bool {
    pub fn sealed(self) -> bool {
    pub fn sym(self) -> u64 {
    pub fn times_opened(&self) -> impl Iterator<Item = (u32, u64)> {
    pub fn unfolds(&mut self, d: DefId, held: Held) -> bool {
    pub method: u32,
    pub op: u8,
    pub plain: Option<u32>,
    pub shaped: bool,
    pub sort: u32,
    pub takes: u32,
    pub takes: u8,
    pub(crate) fn answered(&mut self, d: DefId) {
    pub(crate) fn con_row(&mut self, c: ConId) -> ConRow {
    pub(crate) fn def_row(&mut self, d: DefId) -> DefRow {
    pub(crate) fn enter_body(&mut self, row: DefRow, held: Held) -> Option<Tm> {
    pub(crate) fn former_row(&mut self, id: u32, sort: Option<u32>) -> (usize, u64) {
    pub(crate) fn open_body(&mut self, row: DefRow, held: Held) -> Option<Tm> {
    pub(crate) fn recurs_at(&self, row: ConRow, k: usize) -> bool {
    pub(crate) fn reset(&mut self) {
    pub(crate) fn shaped(&mut self, d: DefId, held: Held) -> DefRow {
    pub(crate) fn strict(&mut self, row: DefRow, held: Held) -> u32 {
    pub(crate) fn unfolds_here(&mut self, row: DefRow, held: Held) -> bool {
    strict: (Held, u32),
    strict: u32,
    sure: bool,
    task: u32,
    task: u32,
    terms.def(f).map(|_| (f, star))
    unread: bool,
    vec![row; ROWS].try_into().ok().expect("so many")
    within: (Val, u32),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What evaluation reads off a declaration or a text again and again, kept in small tables of the thread.
/// A text whose value is a closure over it: to evaluate it twice loses no work.
/// A text, the symbols that hold, and the task.
/// How many nodes are read to find what a text forces.
/// It came with no body. Its calls are folded like any, and come to a rigid form if none comes.
/// Made in place, not on the stack.
/// Of `c` or `c *`: the reference, and whether the proof is there.
/// Of cases: their text does not tell, but their values may.
/// The body ends by applying cases that it has bound, each of which hands back or applies a variable.
/// The body ends in an eliminator as it is written.
/// The body is another reference, perhaps at `*`.
/// This task has opened it.
/// What a body binds before it computes, λs by number and `let`s of closures by text, and what is under them.
/// What a text is read under: the symbols that hold, and the variables that force first the argument that `strict` names.
const ALIAS: u8 = 1;
const ANSWERED: u8 = 128;
const APPLIES: u32 = 1 << 31;
const CHOOSES: u8 = 16;
const FUEL: u32 = 256;
const LATE: u8 = 32;
const OPENED: u8 = 64;
const READS_SYMBOLS: u8 = 8;
const ROWS: usize = 1 << 12;
const SEALED: u8 = 4;
const THIN: u8 = 2;
fn rows<T: Clone>(row: T) -> Box<[T; ROWS]> {
fn spine(terms: &Terms, mut t: Tm) -> (Vec<Result<u32, Tm>>, Tm) {
impl DefRow {
impl Shapes {
impl<'h> Machine<'h> {
pub fn is_closure(terms: &Terms, t: Tm) -> bool {
pub fn referent(terms: &Terms, t: Tm) -> Option<(Tm, bool)> {
pub struct ConRow {
pub struct DefRow {
pub struct Shapes {
struct Under {
type Reading = (Tm, Held, u32);
use crate::data::RecInfo;
use crate::eval::{Mode, done};
use crate::globals::{Body, ConId, Data, DataId, DefId, Given, ItemId, RecId};
use crate::hash::Map;
use crate::held::Held;
use crate::limit::{Limit, limit};
use crate::machine::Machine;
use crate::reads::Read;
use crate::term::{DIM, Node, Terms, Tm};
use crate::value::{ARGUMENT, Kind, Lenv, SYM, Val};
use std::cmp::Ordering;
use std::sync::atomic::Ordering::Relaxed;
use std::sync::PoisonError;
}
}
}
}
}
}
}
}
}
}
}
