













































                            && self.places_fit(cx, c, u, tele, args, v, None)
                            && self.places_fit(cx, c, u, tele, args, v, None)
                        .all(|(&t, v)| self.fits(cx, c, u, t, v, true)),
                        crate::told::blank(it)
                        let dom = self.read(c, p, slot.dom);
                        let it = self.blank(cx, dom, slot.at, what, Role::Free).0;
                        let tele = self.m.type_of_reference(head);
                        let tele = self.m.type_of_reference(head);
                        let ty = self.m.along(ty, theirs.to(k), true);
                        let ty = self.m.function(other).0;
                        return false;
                        self.fit(cx, c, p, dom, ty);
                        self.levels_fit(c, ls, lv.levels(), None)
                        self.levels_fit(c, ls, lv.levels(), None)
                        self.m.solve(it, v, None);
                        self.telescope_fits(cx, c, u, &[a, b], v, &[x, y])
                        self.telescope_fits(cx, c, u, fields, v, theirs)
                    && self.cube_fits(cx, c, u, (family, faces), v)
                    // a field's type may name those before it
                    _ => false,
                    _ => false,
                    _ => false,
                    _ => false,
                    _ => false,
                    c.misses = -32 * KEPT_MISSES as i32;
                    if first && self.differ_for_words(pair) {
                    if self.lacks(c, p, dom) {
                    let (own, ty) = (self.read_under(c, u, t), self.m.function(other).0);
                    let dom = self.slot(c, p).dom;
                    let from = *whole.get_or_insert_with(|| {
                    let p = u.0 - 1 - (x - u.1) as usize;
                    let pair = Pair::at(cx, ty.some(), own, v);
                    let ty = self.m.along(ty, theirs.to(k), true);
                    let ty = self.m.type_of(v);
                    self.fit(cx, c, p, slot.dom, ty);
                    self.fits(cx, c, u, t, v, true)
                    self.tell_as(b, self.origin(b).at, Refined { from, part });
                    self.tell_as(BlankId(from.0), slot.at, what)
                    Some((other, parts)) if other == con => (fields.iter().zip(parts.iter()))
                    true
                    View::Data(e, s, lv, parts) if (e, s, parts.len()) == (d, sort, args.len()) => {
                    View::Pi(x, y) if faceless(a) && faceless(x) => {
                    View::Record(e, lv, parts) if (e, parts.len()) == (r, args.len()) => {
                    View::RecTy(own, theirs) if own == labels => {
                    }
                    }
                    }
                    }
                    }
                    }
                    });
                && (c.found.len() == 1 || self.names_an_open_level(c, t))
                && (c.open.iter().next() < Some(p as usize) || self.m.terms.has_blank(theirs)) =>
                && let Some(x) = self.m.terms.var(t)
                && self.m.terms.flags(t) & LEVEL != 0
                && some.is_some_and(|it| it[1].has(k))
                (at.iter()).fold(self.levels_in(inner), |m, &a| m.or(&self.levels_in(a)))
                (self.m).places_named(tele, args.len() * usize::from(rests.is_empty()), &mut rests);
                *most = all.len();
                // (a refusal shows nothing that was read off behind the place that differs)
                // (few hits: remember nothing for a while)
                _ => false,
                _ => self.fits(cx, c, u, t, v, true),
                _ => {}
                _ if typed && v.neutral() => {
                all.clear();
                at,
                At::Found
                break;
                by,
                call,
                continue;
                continue;
                cx,
                false
                held & (phi == psi && self.fits_under(cx, c, (u, n), [t, other], cube, true))
                if self.wording && forced && !self.lacks_under(c, u, t) {
                if std::mem::take(&mut self.calls.met_again) < KEPT_MISSES / 16 {
                is,
                later.add(k);
                let faceless = |t| !matches!(terms.node(t), Node::PrfSort(_) | Node::CofSort);
                let first = waits.is_empty();
                let v = self.m.force(v);
                let v = self.m.former(v);
                let v = self.m.former(v);
                let v = self.m.former(v);
                let v = self.m.former(v);
                let v = self.m.former(v);
                let v = self.m.former(v);
                match self.m.as_con(v) {
                match self.m.view(v) {
                match self.m.view(v) {
                match self.m.view(v) {
                match self.m.view(v) {
                matches!(self.m.view(v), View::Ext(m, _, theirs) if (m, theirs.len()) == (n, faces.len()))
                matches!(self.m.view(v), View::Type(theirs) if self.level_fits(c, l, theirs))
                Node::Type(l) => self.lies_in(c, l, cx.depth(), v),
                Node::Var(x) if lacks && !self.m.open(v).neutral() => {
                Refined { from, .. } if from.0 >= born => {
                rests[k].meets(&waits)
                return false;
                return None;
                self.assign(cx, c, u.0 - 1 - (x - u.1) as usize, v, typed)
                self.calls.missed.clear();
                self.calls.slots[c.first + u.0 - 1 - (x - u.1) as usize].applied = true;
                self.lacks_under(c, u, t),
                self.m.holds_beside(3 * size_of_val(&(key, now)));
                self.types_give(v);
                Some(b)
                some.is_none_or(|it| it[0].has(k)),
                StatedByCon { part, .. } => {
                waits.add(k);
                waits.add(k);
                waits.add(k);
                waits.remove(k);
                what,
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
            && !self.is_stated_at_a_blocks_level(theirs - FIRST_BLANK)
            && !self.lacks(c, p, slot.dom)
            && (!typed || self.is_read(cx, v))
            && (own.1.iter().zip(faces)).fold(true, |held, (&[phi, t], &[psi, other])| {
            && c.con.is_none()
            && self.m.open(g) == f
            && self.m.open_in(v) == Open::Nothing
            && self.places_fit(cx, c, u, None, args, v, None)
            && self.places_fit(cx, c, u, Some(tele), args, v, places) & held
            && self.wording
            && theirs >= FIRST_BLANK + c.born[1]
            (self.told.found).push(crate::told::FoundByAMatch {
            );
            .eval_with(c.scope, &self.calls.values[c.base..end], t)
            [forced.places, forced.applied, levels]
            _ => (terms.kids(t)).fold(BitSet::NONE, |m, k| m.or(&self.levels_in(k.0))),
            _ => false,
            _ => false,
            _ => None,
            _ => None,
            _ => None,
            _ => return false,
            _ => {
            _ if !args.is_empty() => self.fits_spine(cx, c, u, head, args, v, typed),
            _ if c.levels.bounded
            _ if self.m.names_among_from(t, u.1, &c.unknown, c.len - u.0) => return false,
            all.insert(key, now);
            all[p as usize] = it;
            At::Blank(e) => Some(Err(e)),
            At::Instance(name) => At::Said(name),
            At::Omitted(name) => Some(Ok(name)),
            BitSet::from_iter(parameters.map(|it| it.0 as usize))
            BitSet::NONE
            c.left_out.1 = true;
            c.misses += i32::from(!held);
            c.open.and(&self.levels_in(t))
            c.open.clone()
            c.scope.lv = Lenv::new(levels, c.scope.lv.held());
            el.m.solved_level(own)
            held & self.fits_under(cx, c, (u, k), [t, other], closure, false)
            held &= may && self.level_fits(c, l, m);
            if !fits || self.lacks(c, p, slot.dom) {
            if !held {
            if !self.lacks_under(c, u, args[k]) && self.fits(cx, c, u, args[k], theirs.get(k), true)
            if all.len() == KEPT_MISSES {
            if all.len() > *most {
            if c.misses == MISSES {
            if lacks && !forced {
            if lacks && !waits.is_empty() && tele.is_none_or(rests) {
            if v.tag() != Tag::Call || self.m.precedence(DefId(self.m.aux(v)), d).is_le() {
            let (all, most) = (&mut self.calls.missed, &mut self.calls.most_missed);
            let (at, is) = (slot.at, [self.read(c, p, slot.dom), v]);
            let (dom, at) = (self.read(c, p, slot.dom), self.tree.at(e));
            let (lacks, forced) = (
            let all = el.m.levels(&all);
            let fits = match self.m.node(slot.dom) {
            let forced = self.m.forced_of(d, lv.held(), args.len());
            let held = match self.m.node(t) {
            let held = self.fits_anew(cx, c, u, t, v, typed);
            let it = self.blank(cx, dom, at, BlankOrigin::Written, Role::Free).0;
            let levels = self.m.levels(&self.calls.levels[c.found.clone()]);
            let levels = self.m.lone_parameters(forced.levels);
            let lv = self.instance(c);
            let may = forced.is_none_or(|it| it.has(k)) || !terms.level_pairs(l).any(open);
            let named = ls.iter().flat_map(|&l| terms.level_pairs(l));
            let next = self.m.step(v);
            let open = |x: (u32, u64)| c.open.has(x.0 as usize);
            let own = el.m.inst_level(l, all);
            let own = self.m.level_in(lv, l);
            let own = self.read_under(c, u, t);
            let parameters = named.filter(|it| it.0 < MOST_PARAMETERS);
            let rests = |tele| {
            let Some(b) = young(self, x) else { continue };
            let what = self.of_a_level_left_out(c.head, p as usize);
            let x = self.m.open(x);
            match self.origin(b).what {
            Node::Con(con, fields) => {
            Node::Data(..) | Node::Record(..) if v.waits() && self.by_universes(cx, c, u, t, v) => {
            Node::Data(d, _, ls) => (self.m.data(d).universe, ls),
            Node::Data(d, sort, ls) => {
            Node::Def(_, ls)
            Node::Def(d, ls) => self.fits_call(cx, c, u, d, ls, args, v, typed),
            Node::Ext(n, family, faces) => {
            Node::Moved(inner, at) => {
            Node::Pi(a, b) => {
            Node::Record(r, ls) => (self.m.record(r).universe, ls),
            Node::Record(r, ls) => {
            Node::RecTy(labels, fields) => {
            Node::Type(l) => all(&[l]),
            Node::Type(l) => {
            Node::Var(x) if args.is_empty() => {
            None => c.open.meets(&self.levels_in(t)),
            return BitSet::NONE;
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return held;
            return known.clone();
            return own == v || self.m.open(own) == self.m.open(v);
            return self.m.solved_level(own) == theirs;
            return self.tell_as(b, slot.at, what);
            return true;
            return;
            return;
            self.calls.met_again += 1;
            self.calls.values.resize(end, Val::STAR);
            self.calls.values[c.base + p] = v;
            self.level_by_the_rules(c, l, p, theirs)
            self.m.deeper();
            self.m.solve(it, v, None);
            self.tell_level_as(theirs, c.head_at, what);
            self.told.solved_at.insert(it.0, by);
            Some(known) => c.open.meets(known),
            Some(theirs)
            Sort::Kan(theirs) => self.level_fits(c, l, theirs) && !self.lacks_under(c, u, t),
            Thing::Item(g) if c.levels.bounded => self.bound_at(g, &all[..p as usize]),
            unreachable!()
            v = self.m.open(next);
            View::Blank(b, _) if b.0 >= born && el.role(b) == Role::Free && el.is_open(b) => {
            {
            {
            {
            | Node::Data(_, _, ls)
            | Node::Elim(_, _, ls, ..)
            | Node::PathCon(_, ls)
            | Node::Record(_, ls) => all(terms.levels(ls)),
            || !c.open.is_empty()
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if lacks
            })
            });
            };
            };
            };
        !self.unknown.has(self.index(p))
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (at(self, found) == theirs).then_some(found)
        (c.stale, c.known, c.tells) = (true, c.known + 1, c.tells + 1);
        (held || !self.open_levels(c, head).is_empty())
        (own.iter().zip(theirs).zip(0..)).fold(true, |held, ((&t, &other), k)| {
        (u, n): (Under, u32),
        // (a constructor states a level of its blocks that is open by a blank of its own)
        // (a failure holds until a place, level or blank changes)
        // (at levels that are known and differ the arguments have other types)
        // (for words, a type that is soon computed speaks for itself)
        // (the call's values are the last of the list, and what stands for its own binders is not read)
        [t, other]: [Tm; 2],
        args: &[Tm],
        args: &[Tm],
        args: &[Tm],
        At::Omitted(_) | At::Stated | At::Blank(_) | At::Instance(_)
        c.known += 1;
        c.open.remove(p as usize);
        c.scope.lv
        c.tells += u32::from(c.is_named(p));
        c.unknown.remove(c.index(p));
        c: &mut Call,
        c: &mut Call,
        c: &mut Call,
        c: &mut Call,
        c: &mut Call,
        c: &mut Call,
        c: &mut Call,
        c: &mut Call,
        clippy::disallowed_methods,
        closure: Val,
        closure: Val,
        cube: Val,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        d: DefId,
        for (k, (&l, &m)) in own.iter().zip(theirs).enumerate() {
        for (k, (&t, v)) in args.iter().zip(theirs.iter()).enumerate() {
        for _ in 0..LAYERS {
        for k in later.iter() {
        for x in self.m.parts(v).from(2).iter() {
        forced: Option<&BitSet>,
        found
        head: Tm,
        held
        held
        if !f.stuck() || self.m.blocker(f).is_some() {
        if !held {
        if !may_be_found(slot.is) || hole(self) {
        if !self.lacks_under(c, u, t) {
        if !terms.level_pairs(l).any(open) {
        if !typed || self.lacks(c, p, slot.dom) {
        if (e, parts.len()) != (d, args.len()) || self.m.is_op(d) {
        if c.misses < MISSES {
        if c.open.is_empty() || self.m.terms.flags(t) & LEVEL == 0 {
        if let (At::Blank(e), Some(by), true) = (slot.is, by, self.wording) {
        if let (Some((by, call)), None) = (self.told.matched, c.con)
        if let Some((theirs, 0)) = terms.atom(found)
        if let Some(b) = young(self, v) {
        if let Some(known) = self.calls.levels_in.get(&t) {
        if own == Levels::NONE {
        if self.calls.missed.get(&key) == Some(&now) {
        if self.calls.values.len() < end {
        if self.lacks_under(c, u, head) {
        if self.m.names_inner(t, n as usize) || self.m.names_inner(other, n as usize) {
        if self.wording && (self.m.within(4096, |m| m.force(v))).is_some_and(|it| !it.neutral()) {
        if std::mem::take(&mut c.stale) {
        if terms.flags(t) & LEVEL == 0 {
        if terms.has_blank(found) && p < self.of_its_blocks(c.head).0 {
        if typed && !self.m.shows_read(tele) && !self.is_read(cx, v) {
        if v != Val::NONE {
        is,
        let (head, ref args) = terms.applied(t);
        let (l, ls) = match self.m.terms.node(self.m.terms.head_of(t)) {
        let (mut waits, mut later, mut rests) = (BitSet::NONE, BitSet::NONE, Vec::new());
        let (own, theirs) = (terms.levels(own), terms.levels(theirs));
        let (scope, end) = (self.m.scope_of(closure), self.calls.values.len());
        let (slot, born, v) = (self.slot(c, p), c.born[0], self.m.open(v));
        let (slot, v) = (self.slot(c, p), self.m.to_call(v));
        let (Some((p, _)), None) = (unknown.next(), unknown.next()) else {
        let (terms, theirs) = (self.m.terms, self.m.solved_level(theirs));
        let (terms, v) = (self.m.terms, self.m.open(v));
        let (View::Call(e, lv, parts) | View::Rigid(e, lv, parts)) = self.m.view(v) else {
        let (View::Data(..), mut whole) = (self.m.view(v), None) else {
        let [places, levels] = [&c.unknown, &c.open].map(|it| it.len() as u32);
        let all = |ls: &[Level]| {
        let At::Omitted(name) = slot.is else {
        let bound = match c.head {
        let by = self.told.matched.map(|it| it.0).or(self.told.met);
        let end = c.base + k + d as usize;
        let f = self.m.open(f);
        let f = self.read_under(c, u, head);
        let forced = (!v.stuck() || self.m.lacks_its_body(d)).then(|| {
        let found = if plain {
        let found = match terms.node(t) {
        let found = self.forced_level(own, bound, theirs)?;
        let head = self.m.reference(Node::Def(d, ls));
        let held = self.fits_anew(cx, c, u, t, v, typed);
        let held = self.levels_fit(c, ls, lv.levels(), levels);
        let hole = |el: &mut Self| el.m.blocker(v).is_some_and(|b| el.role(b) == Role::Hole);
        let is = match self.slot(c, p).is {
        let key = ([c.base, u.0], u.1, t, v, typed);
        let l = self.m.level_in(Lenv::new(ls, Default::default()), l);
        let levels = forced.as_ref().map(|it| &it[2]);
        let mut all = self.calls.levels[c.found.clone()].to_vec();
        let mut at = |el: &mut Self, it| {
        let mut held = true;
        let mut unknown = terms.level_pairs(l).filter(|&x| open(x));
        let new = bound.map_or(new, |l| self.m.level_max(l, new));
        let new = self.m.level_param(UNMADE);
        let now = [c.known, self.m.moves(), places, levels];
        let open = |x: (u32, u64)| c.open.has(x.0 as usize);
        let own = at(self, new);
        let places = forced.as_ref().map(|it| [&it[0], &it[1]]);
        let plain = !c.levels.bounded && terms.atom(l) == Some((p, 0)) && !terms.has_blank(theirs);
        let Some(found) = found.filter(|&l| terms.level_constant(l) <= MAX_WRITTEN) else {
        let tele = self.m.type_text(d);
        let terms = self.m.terms;
        let terms = self.m.terms;
        let theirs = self.m.parts(other);
        let theirs = theirs.from(theirs.len() - args.len());
        let ty = self.m.type_of(v);
        let v = self.as_a_solution(v);
        let v = self.m.eval_with(scope, &self.calls.values[end..], other);
        let v = self.m.force(v);
        let v = self.m.kept_for(cx.k, v, Val::NONE, None);
        let v = self.with_helpers_written_out(cx, v);
        let View::App(g, parts) = self.m.view(v) else {
        let View::Ext(n, family, faces) = self.m.view(cube) else {
        let what = self.of_an_omitted(c, name);
        let young = |el: &Self, x: Val| match el.m.view(x) {
        ls: Levels,
        match self.calls.levels_in.get(&t) {
        match self.m.sort_of(cx.depth(), v) {
        match terms.node(head) {
        matches!(self.m.sort_of(depth, ty), Sort::Kan(theirs) if self.level_fits(c, l, theirs))
        mut v: Val,
        other: Val,
        own: &[Tm],
        own: (Tm, &[[Tm; 2]]),
        own: Levels,
        parts.len() == args.len()
        reason = "bindings are in the key of the session"
        self.calls.levels[c.found.start + p as usize] = found;
        self.calls.levels_in.insert(t, found.clone());
        self.calls.slots[c.first + p]
        self.calls.slots[c.first + p].is = is;
        self.calls.slots[c.first + p].was = match self.slot(c, p).is {
        self.calls.values.resize(end + n as usize, Val::ZERO);
        self.calls.values.truncate(end);
        self.calls.values[c.base + p]
        self.fits(cx, c, Under(k, 0), t, v, false)
        self.fits(cx, c, Under(u.0, u.1 + n), t, v, typed)
        self.fits_as_before(cx, c, u, t, v, typed)
        self.fits_under(cx, c, (u, n), [own.0, family], cube, false)
        self.found(cx, c, p, v)
        self.instance(c);
        self.know(c, p, v);
        self.lacks_under(c, Under(k, 0), t)
        self.left_out_as(found);
        self.len - 1 - p
        self.m
        self.m.deeper();
        self.m.is_read(cx.depth(), ty) == antt_values::conv::Reads::Yes
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.meter.walk(found.words() as u64 - 1);
        self.m.names_among_from(t, 0, &c.unknown, c.len - k)
        self.m.names_among_from(t, d, &c.unknown, c.len - k)
        self.m.variables_among_from(t, 0, &c.unknown, c.len - k)
        self.named.has(self.index(p))
        self.read_under(c, Under(k, 0), t)
        self.slot_is(c, p, is);
        self.tell_as_the_place(cx, c, p, v);
        some: Option<[&BitSet; 2]>,
        t: Tm,
        tele: Option<Tm>,
        theirs: &[Tm],
        theirs: Levels,
        to.add_up(&self.m.variables_below(t, k), len - k);
        true
        true
        typed: bool,
        typed: bool,
        typed: bool,
        typed: bool,
        u: Under,
        u: Under,
        u: Under,
        u: Under,
        u: Under,
        u: Under,
        use BlankOrigin::{Refined, StatedByCon};
        v: Val,
        v: Val,
        waits.is_empty()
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
        } else if c.found.len() == 1 {
        } else {
        } else {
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
    #[cold]
    #[expect(
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    )
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    )]
    /// `forced`: the places at which equal levels are implied. None: at all of them.
    /// `some`: the forced places, and those that the head holds applied. None: all are forced, none applied.
    /// `typed`: the two are known to have one type. Else they are types.
    /// A declared type that lacks levels alone, against a type that is not computed: equal types lie in one universe, which may tell them
    /// a part of the type that a constructor states
    /// a term in hand and its type
    /// a text that was inferred: its type has still to meet the domain
    /// A variable, or a field of one, at arguments.
    /// a written `_`
    /// Adds the places that a text under the first `k` of `len` places names, as indices under all.
    /// all.
    /// an implicit argument that is left out
    /// an instance argument for which the match has found what the types say
    /// at the end of the spine: with the implicit place for whose sake it is put in
    /// failed matches, counted up to `MISSES`; negative while remembering is off
    /// For words: a blank of the call's arguments that is found for an omitted place is told as that place, and one that a constructor has
    /// holds len − 1 − p if a later type names place p
    /// holds len − 1 − p if the value at place p is not known
    /// how many blanks and level blanks there were before it
    /// how many of the last ones the text leaves out
    /// how many places and levels have become known
    /// how many places the parameters of the blocks around take
    /// in place of one that is not known stands a level that nothing reads
    /// it is short of fields, and so a function
    /// it was found applied, or where unfolding would meet it so, and is written so
    /// of an instance: a place that its type names, which was not known when it was last asked for
    /// of one that was found: the name that is left out, or the `_`
    /// rises when a level, or a place that a type names, gets a value
    /// some parameter has a bound
    /// stated as a part of it. A written `_` is told as solved.
    /// the application up to the argument that is written here or next
    /// the argument is given by its binder's name
    /// The arguments of one head. No place is run while one that its type names has not held. `tele`: the head's type as it is written.
    /// The families, and then the ends.
    /// The index of place p under all places, and the place of an index.
    /// the kernel finds the result's type from the term, as far as it is compared with a goal
    /// the level arguments that are not known yet
    /// the level arguments that the text leaves out, and whether a blank has been made for one
    /// The level arguments.
    /// The level parameters that a text names.
    /// the match has found its value
    /// the places at which an instance may be owed
    /// the places at which what stands may name a binder that a section or a short constructor takes after it
    /// the places for which a question has needed an unknown, each after those that its type names; and the levels
    /// The text `t` against the text `other` of a closure, both under `n` more binders, if neither names one.
    /// The type `t`, under the first `k` places, against the type `v`. `true`: they are equal.
    /// The type lies in the universe that is written `l`.
    /// The unknown levels that a text of the call names.
    /// The unknown places that a text under the first `k` places names, as indices there.
    /// The value at place `p` is forced to be `v`.
    /// The value of a text under the first `k` places, which names nothing unknown.
    /// they are those of a definition that is derived for the call's head
    /// Types, each under those before it, against the like parts of a closure.
    /// what a walk to the goal needs, as in `named`; and the places whose domains have been read for that
    /// what the texts are read under; `stale`: a level has been found since
    /// where its slots begin in the run's list
    /// where the run's list has them, if some are not known
    /// Whether a text under the first `k` places names something unknown.
    /// Whether conversion looks into the value `v`, which is stuck or a call.
    /// Whether the text names an unknown place.
    BitSet, BlankId, ConId, DefId, Lenv, Level, Levels, Name, Node, Open, Scope, Tag, Tm, Val, View,
    Blank(TmId),
    Done(Tm),
    fn assign(&mut self, cx: Cx, c: &mut Call, p: usize, v: Val, typed: bool) -> bool {
    fn by_universes(&mut self, cx: Cx, c: &mut Call, u: Under, t: Tm, v: Val) -> bool {
    fn cube_fits(
    fn fits(&mut self, cx: Cx, c: &mut Call, u: Under, t: Tm, v: Val, typed: bool) -> bool {
    fn fits_anew(&mut self, cx: Cx, c: &mut Call, u: Under, t: Tm, v: Val, typed: bool) -> bool {
    fn fits_as_before(
    fn fits_call(
    fn fits_spine(
    fn fits_under(
    fn found(&mut self, cx: Cx, c: &mut Call, p: usize, v: Val) -> bool {
    fn is_read(&mut self, cx: Cx, v: Val) -> bool {
    fn lacks_under(&mut self, c: &Call, Under(k, d): Under, t: Tm) -> bool {
    fn level_by_the_rules(&mut self, c: &Call, l: Level, p: u32, theirs: Level) -> Option<Level> {
    fn level_fits(&mut self, c: &mut Call, l: Level, theirs: Level) -> bool {
    fn levels_fit(
    fn levels_in(&mut self, t: Tm) -> BitSet {
    fn lies_in(&mut self, c: &mut Call, l: Level, depth: u32, ty: Val) -> bool {
    fn names_an_open_level(&mut self, c: &Call, t: Tm) -> bool {
    fn places_fit(
    fn read_under(&mut self, c: &mut Call, Under(k, d): Under, t: Tm) -> Val {
    fn telescope_fits(
    fn tell_as_the_place(&mut self, cx: Cx, c: &mut Call, p: usize, v: Val) {
    Found,
    Have(Out, Val),
    Instance(Name),
    matches!(
    Omitted(Name),
    Owed(TmId, Out, Val),
    Proof(Option<crate::skeleton::Implicit>),
    pub all: Levels,
    pub applied: bool,
    pub at: Place,
    pub base: usize,
    pub blocks: u32,
    pub born: [u32; 2],
    pub bounded: bool,
    pub by_name: bool,
    pub cod: Tm,
    pub con: Option<ConId>,
    pub derived: bool,
    pub dom: Tm,
    pub first: usize,
    pub fn fit(&mut self, cx: Cx, c: &mut Call, k: usize, t: Tm, v: Val) -> bool {
    pub fn index(&self, p: usize) -> usize {
    pub fn instance(&mut self, c: &mut Call) -> Lenv {
    pub fn is_known(&self, p: usize) -> bool {
    pub fn is_named(&self, p: usize) -> bool {
    pub fn know(&mut self, c: &mut Call, p: usize, v: Val) {
    pub fn lacks(&mut self, c: &Call, k: usize, t: Tm) -> bool {
    pub fn lacks_a_place(&mut self, c: &Call, k: usize, t: Tm) -> bool {
    pub fn note_places(&mut self, [k, len]: [usize; 2], t: Tm, to: &mut BitSet) {
    pub fn open_levels(&mut self, c: &Call, t: Tm) -> BitSet {
    pub fn read(&mut self, c: &mut Call, k: usize, t: Tm) -> Val {
    pub fn slot(&self, c: &Call, p: usize) -> Slot {
    pub fn slot_is(&mut self, c: &Call, p: usize, is: At) {
    pub fn unknown_in(&mut self, c: &Call, k: usize, t: Tm) -> BitSet {
    pub fn value_at(&self, c: &Call, p: usize) -> Val {
    pub found: std::ops::Range<usize>,
    pub head: Thing,
    pub head_at: Place,
    pub instances: BitSet,
    pub is: At,
    pub known: u32,
    pub lacks: Option<u32>,
    pub left_out: (BitSet, bool),
    pub left_out: u32,
    pub len: usize,
    pub levels: LevelArgs,
    pub misses: i32,
    pub named: BitSet,
    pub open: BitSet,
    pub scope: Scope,
    pub sees: BitSet,
    pub short: bool,
    pub stale: bool,
    pub stand_ins: (Vec<(usize, BlankId)>, BitSet),
    pub states: bool,
    pub tells: u32,
    pub unknown: BitSet,
    pub walked: Option<(BitSet, BitSet)>,
    pub was: Option<Result<Name, TmId>>,
    Said(Name),
    Stated,
    Text(TmId),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A call's telescope, and the match of its texts against types in hand: what the match forces is taken before a blank is made.
//! The match refuses nothing. Where it cannot tell, it stops, blanks are made, and the unifier decides.
/// A telescope, as far as the text shows its binders. Its values lie in the run's list from `base` on.
/// After so many failed matches in one call, failures are remembered.
/// How often the type in hand is unfolded to reach the head that the text has.
/// The level arguments of a constant.
/// The table is emptied at this size.
/// What stands at a place of the telescope.
/// Where a text stands: under so many places, and so many binders of its own, which it does not name. The match opens no binder.
const KEPT_MISSES: usize = 1 << 17;
const LAYERS: u32 = 16;
const MISSES: i32 = 64;
fn may_be_found(is: At) -> bool {
impl Call {
impl<'h> El<'_, 'h> {
pub enum At {
pub struct Call {
pub struct LevelArgs {
pub struct Slot {
struct Under(usize, u32);
use antt_tree::finding::{BlankOrigin, Thing};
use antt_tree::Place;
use antt_tree::syntax::TmId;
use antt_values::level::{FIRST_BLANK, MAX_WRITTEN, MOST_PARAMETERS};
use antt_values::term::LEVEL;
use antt_values::view::Sort;
use antt_values::{
use crate::levels::UNMADE;
use crate::unify::Pair;
use crate::wait::Role;
use crate::{Cx, El, Out};
}
}
}
}
}
}
}
};
