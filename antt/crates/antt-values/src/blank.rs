


































































































































                                let tube = self.app(tube, z);
                                let tube = self.force(tube);
                                let tube = self.subst(tubes.get(k + 1), s);
                                self.blocker(tube)
                            Given::Nothing => {}
                            Given::Shared => all.extend((l < depth).then_some(l)),
                            Given::Term(x) => work.push((x, d)),
                            self.clauses(tubes.get(k)).find_map(|s| {
                            })
                        .any(|link| its(m, link).is_some_and(|x| m.names_open(it, x)))
                        .into_iter()
                        .map(|it| Ok(it.1)),
                        let (z, tubes) = (Val::dim(self.fresh_for(v)), parts.from(4));
                        m.through_solution((1, b), Some(Vec::new()), |m| m.open_behind(b))?,
                        match place.gives(l) {
                        None => found.push(Ok(id)),
                        return (0..tubes.len()).step_by(2).find_map(|k| {
                        self.force(parts.get(3))
                        Some(v) => more.push(Ok(v)),
                        ty
                        }
                        });
                    (n, same) = (n.max(terms.level_constant(to) + k), false);
                    ),
                    [_, cap] if cap.stuck() => cap,
                    [ty, _] if ty.stuck() => ty,
                    _ => false,
                    _ => levels = self.terms.levels_at(t).unwrap_or(levels),
                    _ => self.solution_at(id, at),
                    _ => {
                    _ if !found && !whole => {}
                    all.extend(free.map(|x| d - 1 - x));
                    all.extend(read.into_iter().flatten().filter(live));
                    false => open.extend(
                    false => self.blanks.named.put(key, now | u64::from(found)),
                    for &l in &*self.support(id, open) {
                    found = found.max(self.open_in(part));
                    from = from.min(self.count(self.common(self.row(id).cx.env.list, shared)));
                    if ty.stuck() {
                    let (cx, shared) = (self.row(id).cx, place.shared.min(depth));
                    let free = self.free(t, false).filter(|&x| x >= d - depth);
                    let live = |l: &u32| self.row(id).dead().binary_search(l).is_err();
                    let place = self.place(t);
                    let place = self.place(t);
                    let read = open.then(|| self.bound_from(self.outer(cx, shared), 0));
                    let read = |it: &(u32, Tm)| self.may_read(id, it.0);
                    let shared = self.cut(list, self.place(t).shared);
                    let ty = self.app(parts.get(2), Val::dim(z));
                    let ty = self.force(ty);
                    let z = self.fresh_for(parts.get(2));
                    levels = Lenv::of(self.part(v, 0)).levels();
                    links.push(list);
                    list = m.part(list, 0);
                    more.extend(self.read_by_blanks(v).into_iter().map(Ok));
                    Node::Blank(id) => m.is_named(it, id),
                    Node::Blank(id) => match self.solution(id) {
                    Node::Moved(inner, _) => m.text_names_open(it, inner),
                    Node::Moved(inner, _) => more.push(Err(inner)),
                    Node::Type(l) => one = Some(l),
                    pairs.extend(terms.level_pairs(to).map(|(q, j)| (q, j + k)));
                    return if unsolved { v } else { row.value };
                    return Some(hides);
                    return v;
                    self.placed(id, at.list, shared)
                    Some(m.part(link, 1)).filter(|&x| !m.is_the_let(x, m.count(link)))
                    to = to.max(self.count(shared));
                    true => open.push(b),
                    true => self.blanks.named.put(closed, 1),
                    Val::NONE | Val::DEAD => self.blank(id, at),
                    work.extend(place.terms().filter(read).map(|it| (it.1, d)));
                    || (links.into_iter())
                    || m.kind_of(list) == Some(Kind::Link) && m.count(list) % 16 != 0
                    || m.parts(v).iter().any(|x| m.names_open(it, x))
                    || written.any(|x| m.names_open(it, m.at_index(at, x)))
                    }
                    }
                    }
                    } else {
                    },
                "a solution",
                &[t],
                (more, levels) = self.open_parts(it, false, &mut own);
                );
                // (a solution's term may name one that its value has dropped)
                // (one that was given up may still be shown; taking it up is no move, so nothing is noted of what waits on it)
                _ => unreachable!("a stuck value"),
                _ => work.extend(self.terms.kids(t).map(|(c, more)| (c, d + more))),
                _ => {}
                _ if !self.terms.rooted(t) && !self.terms.hole(t) => {
                _ if v.stuck() => on = Some(self.blocker(v)?),
                continue;
                cx.depth,
                false
                false
                false => return v,
                found
                found = found.max(self.open_in_term(kid));
                found = found.max(self.open_in_term(self.text_in(v)));
                found = self.open_levels(Lenv::of(parts.get(0)).levels());
                found.push(Ok(id));
                if !first {
                if found < Open::Terms {
                if head == v && row.cx.env == self.place_of(v) {
                if let Node::Blank(id) = self.node(t) {
                if let Some(hides) = self.blocker(ty) {
                if self.has_lenv(v) {
                if unsolved && !row.is_narrow() || row.value == Val::DEAD && head != v {
                kind if kind.tag() == Tag::Flex => return self.blocker(v),
                Kind::Blank => return Some(BlankId(self.aux(v))),
                Kind::Rigid => return self.operands_wait(v),
                Kind::StuckCoe => {
                Kind::StuckHCom => match [2, 3].map(|k| self.force(parts.get(k))) {
                Kind::StuckTCoe => self.force(parts.get(3)),
                Kind::Unmet => return None,
                known & 1 == 1
                let (at, rooted) = (m.scope_of(v), m.terms.rooted(t));
                let (found, whole) = self.all_the_way(f);
                let (id, at) = (BlankId(self.aux(v)), self.place_of(v));
                let (mut links, mut list) = (Vec::new(), v);
                let (t, under) = (m.text_in(v), m.kind(v) == Kind::Line);
                let from = m.count(m.common(m.row(id).cx.env.list, at.list));
                let its = |m: &Self, link| {
                let levels;
                let list = m.cut(at.list, m.row(id).cx.depth);
                let mut placed = m.placed(id, list, from).into_iter();
                let mut written = rooted.then(|| m.written(t, under)).into_iter().flatten();
                let next = self.operate(v, Mode::Folded);
                let own = match m.node(t) {
                let row = self.row(BlankId(self.aux(head)));
                let shared = self.count(self.common(self.row(id).cx.env.list, at.list));
                let t = self.bare(id).text();
                let ty = self.force(ty);
                let ty = self.type_of(on);
                let unsolved = row.value == Val::NONE || row.value == Val::DEAD;
                m.is_named(it, id) || placed.any(|x| m.names_open(it, x.1))
                m.names_open(it, list)
                m.text_names_open(it, t)
                match it.is_some() && met == self.blanks.met_open {
                match m.is_wanted(b) {
                match self.row(id).value {
                match self.terms.node(t) {
                more.extend(
                more.extend(self.is_closure(v).then(|| Err(self.text_in(v))));
                more.extend(self.named_by(v).iter().map(Ok));
                more.extend(self.named_in(id, at).into_iter().map(Ok).chain([Err(t)]));
                more.extend(self.terms.children(t).iter().map(|&c| Err(c)));
                Node::Blank(id) => {
                Node::Blank(id) if self.solution(id).is_none() => {
                None => Open::Terms,
                None => pairs.push((p, k)),
                None => self.through_solution((1, id), false, |m| m.solution_names_open(it, id)),
                on => self.replay(v, on),
                on if on == p.get(0) && !matches!(kind, Kind::ExtApp | Kind::OutS) => v,
                own || (m.terms.children(t).iter()).any(|&c| m.text_names_open(it, c))
                own.extend(few.iter().flatten())
                self.blanks.aged.insert(key, (age, None));
                self.blanks.guards.push(id);
                self.blanks.listed.push(id);
                self.blanks.met_open += 1;
                self.blanks.met_open += 1;
                self.blanks.supports.remove(&(user, false));
                self.blanks.supports.remove(&(user, true));
                self.conv.lacking.push((id, since, u64::MAX));
                self.count(at.list),
                self.deeper();
                self.deeper();
                self.finish(next, Mode::Folded)
                self.levels_named(t, self.terms.loose(t), true),
                self.meter.walk(1);
                self.open_levels_of(levels, &mut own);
                self.row_mut(id).lacked = self.conv.lacking.len() as u32;
                self.row_mut(id).users.extend(user);
                Some(open) => open.into_iter().any(|b| self.is_named(it, b)),
                Some(to) => {
                Some(to) if n > 0 => self.out().level_raised(to, k, n),
                Some(v) => self.through_solution((0, id), Open::Nothing, |m| m.open_in(v)),
                Tag::Con => work.extend(made_of(x).iter().copied().zip(self.parts(v).iter())),
                to => to.unwrap_or(l),
                true => v = self.part(v, 0),
                ty,
                while links.is_empty()
                work.extend(self.terms.children(t));
                work.push(user);
                {
                |m| [m.later_in(cx.env, t), value],
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                },
                };
                };
            && !std::mem::replace(&mut self.row_mut(id).hides, true)
            && let Some(on) = self.hides_a_face(v)
            && self.blanks.named.len() > 1 << 18
            && self.names_once(it, u64::from(t.0) << 1 | 1, |m| {
            &mut found,
            &mut |it| seen.insert(it),
            &mut |it| seen.insert(it),
            &mut |it| seen.insert(it),
            (most, many) = (most.max(its), many || few.is_none());
            (None, Val::NONE) if !std::mem::replace(&mut row.named, true) && row.guard => {
            (Open::Levels, false),
            (Open::Levels, false),
            (Open::Terms, false),
            (Some((LISTS, _)), _) => {
            (Some(_), _) => match self.open_behind(id) {
            (Some(it), Val::NONE) => it.0 == id || row.guard,
            );
            );
            .blanks
            .guards
            .is_some()
            .pop_if(|g| self.blanks.rows[g.0 as usize].value != Val::NONE)
            .then_some((id, Scope { list, ..at }))
            0
            1 => return Open::Nothing,
            1 => return Open::Nothing,
            [u64::from(t.0) << 1 | 1],
            _ => (self.blanks.scanned).put(key, now | u64::from(found == Open::Terms)),
            _ => (self.terms.levels_at(t)).map_or(Open::Nothing, |ls| self.open_levels(ls)),
            _ => false,
            _ => m.parts(v).iter().any(|x| m.names_open(it, x)),
            _ => self.blanks.moves,
            _ => {
            _ => {
            _ => {}
            _ => {}
            _ => {}
            _ => {}
            _ if !open || self.blanks.open == [0; 2] => return (0, Some([None; 2])),
            _ if !v.stale() => return None,
            _ if it.is_some() && self.blanks.named.get(closed) != 0 => false,
            _ if m.is_closure(v) => {
            _ if m.kind(v) == Kind::Link => {
            a
            a_name: false,
            age: id.0 + self.blanks.levels.len() as u32,
            all.fold(own, |found, x| found.max(self.open_in(x)))
            args => self.inst_level(l, args),
            born: cx,
            busy: false,
            cost: (0, 0),
            cx,
            dead,
            entered: [0; 5],
            entry: Val::NONE,
            Err(p) => &mut self.blanks.ages[(p - FIRST_BLANK) as usize],
            Err(p) => self.blanks.ages[(p - FIRST_BLANK) as usize],
            Err(p) => self.level_is_open(p),
            Err(t) => (self.open_in_term(t), u64::from(t.0) << 1 | 1),
            Err(t) => (self.terms.hole(t), u64::from(t.0) << 1 | 1),
            Err(t) => {
            Err(t),
            Err(t),
            false => l,
            false => Open::Nothing,
            false => Open::Nothing,
            false => self.peek(v),
            false => value,
            for &b in named.as_ref()? {
            for part in self.named_by(v).iter() {
            for user in std::mem::take(&mut self.row_mut(id).users) {
            found
            found,
            found,
            found.extend(open.map(|it| Err(it.0)));
            found.truncate(if first { 1 } else { usize::MAX });
            frame = self.part(frame, 0);
            guard: false,
            head = if known == 0 { self.part(head, 0) } else { head };
            head: Val::NONE,
            hides: false,
            if found < Open::Terms {
            if let Node::Blank(id) = self.node(t) {
            if matches!(kind, Kind::ExtApp | Kind::OutS) {
            if self.has_lenv(v) {
            if self.is_closure(v) {
            if self.terms.loose(t) <= d - depth || !seen.insert((t, d)) {
            if self.terms.rooted(t) && seen.insert(t) {
            kind => match self.resolved(p.get(0)) {
            Kind::Blank => return Some(BlankId(self.aux(v))),
            Kind::Blank => {
            Kind::Blank => {
            Kind::Rigid if p.len() == 1 + arity(self.def_row(DefId(self.aux(v))).op) => {
            Kind::Rigid if self.def_row(DefId(self.aux(head))).op == 0 => return v,
            Kind::Rigid if self.def_row(DefId(self.aux(v))).op == 0 => return None,
            Kind::Rigid | Kind::Unmet => v,
            Kind::StuckCoe => self.compute_coe(v),
            Kind::StuckHCom => self.compute_hcom(v),
            Kind::StuckTCoe => self.compute_tcoe(p.get(0), p.get(1), p.get(2), p.from(4), p.get(3)),
            Kind::Var => return v,
            Kind::Var | Kind::Rigid if hidden => {}
            known = self.blanks.heads.get([head.0]);
            known => return known,
            known if known & !1 == now => {
            known if known & !3 == now => return [Open::Levels, Open::Terms][(known & 1) as usize],
            known if known & !3 == now => return [Open::Levels, Open::Terms][(known & 1) as usize],
            known if known == still => return v,
            known if matches!(known.as_imm(), Some((Imm::None, n)) if n != 1) => {}
            lacked: 0,
            let (from, stamp) = (self.blanks.listed.len(), self.stamp());
            let (its, few) = self.no_younger_than(it, age);
            let (kind, on) = (self.kind(v), self.part(v, 0));
            let (named, around) = (
            let all = self.named_in(id, at).into_iter();
            let at = p.checked_sub(FIRST_BLANK)? as usize;
            let dead = self.row(id).dead.clone();
            let id = BlankId(self.aux(v));
            let l = self.solved_level(l);
            let mut found = Open::Nothing;
            let mut open = Vec::new();
            let n = terms.level_constant(l);
            let named = named.into_iter().take_while(|&l| l < around);
            let open = self.terms.level_pairs(l).filter(|it| it.0 >= FIRST_BLANK);
            let own = self.through_solution((0, id), Open::Nothing, |m| m.open_in_term(t));
            let parts = self.parts(v);
            let t = self.bare(id).text();
            let to = m.solved_level(to);
            let to = Some(m.blanks.levels[at]).filter(|&to| to != UNKNOWN)?;
            let v = self.force(v);
            Levels::NONE => l,
            list = self.cut(list, self.row(id).cx.depth);
            list = self.deaden(list, &dead);
            list: self.part(v, 0),
            lv: Lenv::of(self.part(v, 1)),
            m.blanks.levels[at] = to;
            m.meter.probe();
            match of(self, p) {
            match self.node(t) {
            match v.tag() == Tag::Ne && self.kind(v).tag() == Tag::Flex {
            match v.tag() {
            META
            most = most.max(self.age(it));
            named: false,
            Node::Blank(id) => match self.solution(id) {
            Node::Moved(inner, _) => self.open_in_term(inner),
            Node::Type(l) => self.open_level(l),
            None => {}
            None if self.is_wanted(id) => {
            of_a_let: false,
            Ok(b) => &mut self.row_mut(b).age,
            Ok(b) => self.row(b).age,
            Ok(id) => self.is_wanted(id),
            Ok(v) => (self.open_in(v), v.0),
            Ok(v) => (v.meta(), v.0),
            Ok(v) => {
            Ok(v) if let Some((id, at)) = self.away(v) => {
            Ok(v) if let View::Blank(id, at) = self.view(v) => {
            Ok(v) if let View::Type(l) = self.view(v) => one = Some(l),
            Ok(v) if self.written_value(v) != v => more.push(Ok(self.written_value(v))),
            Ok(v),
            open.dedup();
            open.sort_unstable();
            Open::Nothing => self.blanks.scanned.put(key, 1),
            Open::Nothing | Open::Levels if !whole => {}
            Open::Terms
            origin,
            own.extend(few.into_iter().flatten().flatten());
            pruned: 0,
            return (known != 1).then_some(BlankId(known as u32));
            return false;
            return known.clone();
            return ls;
            return match of(self, p) {
            return None;
            return None;
            return none;
            return Open::Nothing;
            return Open::Nothing;
            return row.ty;
            return row.value;
            return self.open_level(Level(l));
            return self.parts(v);
            return self.quote_at(cx, v, ty);
            return Some(on);
            return v;
            return v;
            return value;
            return Vec::from_iter((from..).zip(self.entries_from(list, from)));
            return Vec::new();
            return;
            return;
            self.audit(
            self.blanks.ended.clear();
            self.blanks.heads.put([frame.0], head.0);
            self.blanks.hide.push(id);
            self.blanks.large.push((id, steps));
            self.blanks.named.clear();
            self.blanks.ring.1 = self.blanks.ring.1.min(was);
            self.blanks.supports.insert((id, open), named.clone());
            self.blanks.walked += 1;
            self.conv.lacking[k].2 = self.meter.spent();
            self.deeper();
            self.def_row(DefId(self.aux(call))).op,
            self.is_as_old_as(it, age);
            self.meter.walk(1);
            self.meter.walk(1);
            self.meter.walk(1);
            self.meter.walk(1);
            self.open_in(new)
            self.open_levels_of(levels, found);
            self.out().level_max(a, b)
            self.outer(cx, cx.bound),
            self.parts(call).from(1),
            self.peek(v)
            self.row_mut(id).entered[walk] = 0;
            self.set_cell(v, ty);
            self.solution_names_open(None, next);
            self.solution_names_open(Some((LISTS, stamp)), id);
            self.supports_go(id);
            self.through_solution((0, id), Open::Nothing, |m| m.open_in(new))
            self.what_is_open(it, (least, first), new, found);
            self.written_value(v)
            Some(&known) if known.0 <= age => return known,
            Some((_, Some(few))) if few.iter().flatten().all(still) => {
            Some(k) => self.conv.lacking[k].1 = since.min(self.conv.lacking[k].1),
            Some(open).filter(|it| it.len() <= FEW_OPEN)
            Some(self.blanks.listed.split_off(from))
            Some(to)
            std::mem::take(&mut self.row_mut(id).dead),
            taken_apart: false,
            texts: Texts::default(),
            true => Open::Levels,
            true => Open::Levels,
            true => self.part(v, 0),
            true => self.solved_slowly(l),
            true => Val(self.typed(value, self.row(id).ty).0 | META),
            ty,
            u64::from(self.blanks.moves + 1) << 2,
            users: Vec::new(),
            v
            v
            v = match self.kind(v) {
            v = on;
            value: Val::NONE,
            Vec::from_iter(named.map(|l| self.at_level(at, l)))
            Vec::from_iter(self.written(t, under).map(|x| self.at_index(at, x)))
            View::Blank(id, _) if self.solution(id).is_none() => self.row(id).pruned,
            View::Blank(id, at) => {
            View::Var(_) => false,
            void: false,
            waiting: u32::MAX,
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            },
            },
            },
            };
            };
        !self.row(id).named && self.blanks.guards.is_empty()
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self.blanks.rows[id.0 as usize]
        &self.blanks.lacked
        &self.blanks.large
        &self.blanks.news
        &self.blanks.rows[id.0 as usize]
        &self.dead
        (found, low > depth)
        (id, head)
        (least, first): (Open, bool),
        (more, (levels, one))
        (most, few)
        (p, self.level_param(p))
        (row.cx, row.dead, row.texts) = (cx, dead, Texts::default());
        (row.value, row.void) = (value, value != Val::NONE);
        (row.value.flags() & !SYM != 0 && row.cx.env.list != list)
        (self.blanks.ring.0.len(), self.blanks.ring.1)
        (self.conv.lacking.get(k)?.0 == id).then_some(k)
        (self.frozen, self.open, self.moves) = ([0; 2], [0; 2], 0);
        (self.walked, self.hidden, self.taken) = (0, false, 0);
        (v.stale() && self.kind(v) == Kind::Blank).then_some(())?;
        (walk, id): (usize, BlankId),
        );
        );
        );
        );
        );
        );
        *its = age.min(*its);
        // (a large function keeps its type, so that what applies it may be written by its blank)
        // (if it has none, no later reading gets past that variable)
        // (what names a let's value may stand in the text of an older one, which was read meanwhile)
        // (what names nothing open never will)
        // (what was kept under other stamps is not asked for again)
        [self.blanks.rows.len(), self.blanks.levels.len()].map(|n| n as u32)
        all
        all
        all.dedup();
        all.extend(some.filter(|it| it.1 + 16 <= it.2).take(room));
        all.retain(|&id| self.is_wanted(id));
        all.sort_unstable();
        assert!(!self.is_frozen(id) && self.row(id).value == Val::NONE);
        assert!(!self.is_frozen(id) && self.row(id).value == Val::NONE);
        assert!(!self.level_is_frozen(p) && self.blanks.levels[at] == UNKNOWN);
        assert!(!self.level_is_frozen(p));
        assert!(row.value == Val::DEAD);
        assert!(self.is_wanted(id) && !self.is_frozen(id) && !self.row(id).guard);
        assert!(self.row(id).age >= self.blanks.frozen[0]);
        cx.env.lv = Self::for_blank(cx.env.lv);
        dead.dedup();
        dead.retain(|&l| l < cx.depth);
        dead.sort_unstable();
        depth: u32,
        f: impl FnOnce(&mut Self) -> bool,
        f: impl FnOnce(&mut Self) -> T,
        for &it in &own {
        for &kid in self.terms.children(t) {
        for &l in self.terms.levels(levels).iter().chain(&one) {
        for (p, k) in terms.level_pairs(l) {
        for (walk, id) in self.blanks.ring.0.split_off(depth) {
        for _ in 0..4 {
        for it in more {
        for it in more {
        found
        found
        found
        found
        found.pop()
        found.pop()
        found: &mut Vec<Opening>,
        Frozen(std::mem::replace(&mut self.blanks.frozen, ages))
        head
        if !self.blanks.hands_on {
        if !self.is_closure(v) || !self.terms.rooted(self.text_in(v)) {
        if !self.is_closure(v) || !self.terms.rooted(self.text_in(v)) || !self.part(v, 1).meta() {
        if !self.terms.hole(t) {
        if !self.terms.hole(Tm(ls.0)) {
        if !v.meta() || self.blanks.open == [0; 2] {
        if !v.meta() || v.tag() <= Tag::Lit {
        if !v.stale() {
        if a == b {
        if fixed || row.cx.env == at {
        if head != v && !hidden && self.resolved(head) == head {
        if known == 1 || known >> 32 << 32 == now {
        if least == Open::Levels && (!first || found.is_empty()) {
        if let (Some((p, k)), None) = (all.next(), all.next()) {
        if let (Some(t), cx, ty) = (term, self.row(id).cx, self.row(id).ty) {
        if let News::Solved(id) | News::Pruned(id) = news {
        if let Some((id, at)) = away {
        if let Some((Imm::Type, l)) = v.as_imm() {
        if let Some(id) = self.blocker(ty)
        if let Some(k) = self.place_among_the_lacking(id) {
        if let Some(known) = self.blanks.supports.get(&(id, open)) {
        if op == 0 || args.len() != arity(op) {
        if open == Open::Nothing || open < least || enough || !new(key) {
        if own && let Some(value) = self.solution(id) {
        if own {
        if row.cx.env == (Scope { lv, ..at }) || row.ty.flags() == 0 {
        if same { l } else { self.level(n, pairs) }
        if self.blanks.hidden
        if self.count(cx.lets) <= from {
        if self.open_in(v) == Open::Nothing {
        if self.row(id).is_narrow() && list != self.row(id).cx.env.list {
        if self.terms.hole(Tm(lv.levels().0)) {
        if std::mem::replace(&mut self.blanks.stamp, stamp) != stamp
        if steps >= LARGE_SOLUTION {
        if v.flags() & (OPEN | ATOMS) == 0 || !self.strays(cx, v) {
        if v.stale() && self.kind(v) == Kind::Blank {
        if was != 0 {
        if was != Val::NONE {
        if whole {
        into.append(&mut self.blanks.news);
        into.extend(found.into_iter().flatten());
        it: Option<(BlankId, u32)>,
        it: Result<Val, Tm>,
        key: u64,
        let (age, to) = (self.blanks.ages[at], self.solved_level(to));
        let (closed, met) = ([key[0], u64::MAX], self.blanks.met_open);
        let (cx, mut dead) = (
        let (depth, low) = (self.blanks.ring.0.len() as u32, self.blanks.ring.1);
        let (end, mut frame) = (head, v);
        let (found, whole) = self.all_the_way(|m| m.open_anew(v));
        let (found, whole) = self.all_the_way(|m| m.open_in_text(t));
        let (id, _) = self.new_blank(self.outer(cx, cx.bound), ty, u32::MAX);
        let (id, at) = (BlankId(self.aux(v)), self.place_of(v));
        let (id, mut cx) = (BlankId(self.blanks.rows.len() as u32), cx);
        let (key, now) = (
        let (key, now) = ([key, stamp.into()], u64::from(now) << 2 | 2);
        let (kind, parts, away) = (self.kind(v), self.parts(v), self.away(v));
        let (least, mut seen, mut found) = (self.open_in(v), Set::default(), Vec::new());
        let (least, mut seen, mut found) = (self.open_in_term(t), Set::default(), Vec::new());
        let (list, mut work, mut seen) = (self.part(v, 1), vec![t], Set::default());
        let (more, levels) = self.open_parts(it, first, found);
        let (mut all, mut work, mut seen) = (Vec::new(), vec![(t, depth)], Set::default());
        let (mut from, mut to) = (u32::MAX, 0);
        let (mut head, mut known) = (v, 0);
        let (mut levels, mut one, mut more) = (Levels::NONE, None, Vec::new());
        let (mut list, lv) = (at.list, Self::for_blank(at.lv));
        let (mut n, mut pairs, mut same) = (terms.level_constant(l), Vec::new(), true);
        let (mut own, mut more, mut most) = (Vec::new(), Vec::new(), 0);
        let (mut seen, mut found) = (Set::default(), Vec::new());
        let (mut work, mut on) = (Vec::from_iter(all), None);
        let (named, all) = (self.may_name(id), self.placed(id, at.list, from));
        let (named, whole) = self.all_the_way(|m| m.through_solution((3, id), Vec::new(), walk));
        let (now, all) = (self.meter.spent(), &mut self.blanks.lacked);
        let (op, args) = (
        let (open, key) = match it {
        let (open, key) = match it {
        let (open, whole) = self.all_the_way(|m| {
        let (own, ty) = (row.cx.env == Scope { list, lv }, row.ty);
        let (p, mark) = (self.parts(v), self.sp);
        let (row, list) = (self.row(id), self.cut(at.list, self.row(id).cx.depth));
        let (row, lv) = (self.row(id), Self::for_blank(at.lv));
        let (row, moves) = (&mut self.blanks.rows[id.0 as usize], self.blanks.moves);
        let (solution, own) = (self.bare(id).text(), self.row(id).cx.depth);
        let (stamp, now) = it.map_or((0, 0), |it| (it.1, self.blanks.moves + 1));
        let (t, under) = (self.text_in(v), self.kind(v) == Kind::Line);
        let [blanks, levels] = self.blanks_made();
        let [blanks, levels] = self.blanks_made();
        let all = if self.part(v, 1).meta() && self.open_in_term(t) < Open::Terms {
        let all = takes(op).iter().copied().zip(args.iter());
        let all = Vec::from_iter(self.terms.levels(ls).iter().map(|&l| self.solved_level(l)));
        let at = (p - FIRST_BLANK) as usize;
        let at = self.place_in(env, t);
        let at = self.scope_of(v);
        let cx = self.outer(self.row(id).cx, level);
        let cx = self.restate(self.row(id).cx, &dead);
        let cx = self.row(id).cx;
        let dead = self.dead_in(cx);
        let ended = self.conv.lacking.drain(from..);
        let enough = first && !found.is_empty();
        let entry = |l: u32| (l, self.last(self.cut(list, l + 1), l + 1));
        let few = (!many && own.len() < 3).then(|| [0, 1].map(|k| own.get(k).copied()));
        let fixed = row.value.flags() & !SYM == 0 && row.cx.env.lv == at.lv;
        let found = f(self);
        let found = f(self);
        let from = self.count(self.common(self.row(id).cx.env.list, at.list));
        let gone = self.level_param(GONE);
        let gone = self.level_param(GONE);
        let head = if known == 0 { head } else { Val(known) };
        let head = self.blank(id, cx.env);
        let head = self.stuck_head(v);
        let hidden = self.blanks.hidden && head != v;
        let its = match new {
        let k = self.row(id).lacked as usize;
        let kept = if new == v { still } else { new };
        let kept = if whole { &open } else { &named };
        let kept = on.map_or(1, |b| now | u64::from(b.0));
        let known = self.blanks.blocked.get([v.0]);
        let l = self.solved_level(l);
        let levels = self.blanks.levels[from[1] as usize..].iter();
        let levels = self.blanks.levels[from[1] as usize..].iter_mut();
        let ls = self.solved_levels(ls);
        let mut all = std::mem::take(&mut self.blanks.hide);
        let mut all = terms.level_pairs(l);
        let mut dead = [&self.row(id).dead, levels].concat();
        let mut found = match self.terms.node(t) {
        let mut many = false;
        let mut work = vec![id];
        let named = self.blanks.behind.get(&id).cloned().unwrap_or_else(|| {
        let named: Rc<[u32]> = named.into();
        let new = if away.is_some() {
        let new = match self.kind(v) {
        let now = u64::from(self.blanks.moves + 1) << 2;
        let now = u64::from(self.blanks.moves + 1) << 32;
        let of = |m: &mut Self, p: u32| {
        let on = self.operation_waits(v);
        let On::Blank(id) = on else { return };
        let open = !self.blanks.levels.is_empty() && self.terms.has_blank(l);
        let open = levels.filter(|&&l| l == UNKNOWN).count();
        let open = rows.iter_mut().filter(|r| r.value == Val::NONE);
        let outer = std::mem::replace(&mut self.blanks.ring.1, u32::MAX);
        let p = FIRST_BLANK + self.blanks.levels.len() as u32;
        let parts = self.terms.level_pairs(to).filter(|it| it.0 >= FIRST_BLANK);
        let room = MOST_LACKED.saturating_sub(all.len());
        let row = self.row(id);
        let row = self.row(id);
        let row = self.row_mut(id);
        let row = self.row_mut(id);
        let rows = &mut self.blanks.rows[from[0] as usize..];
        let since = match self.view(v) {
        let some = ended.map(|(b, since, until)| (b, since / A_STEP, until.min(now) / A_STEP));
        let steps = self.meter.steps().saturating_sub(since);
        let still = Val::imm(Imm::None, since + 2);
        let still = |it: &Opening| match *it {
        let t = self.bare(id);
        let t = self.bare_type(id);
        let t = self.text_in(v);
        let t = term.or_else(|| self.read_at(&Ren::own(cx), v, ty, cx.depth).ok());
        let tables = self.resolved.words() + self.scanned.words() + self.named.words();
        let tables = tables + self.ended.words();
        let term = term.map(|it| self.give_text(id, it));
        let terms = self.terms;
        let text = (self.kind_of(value) == Some(Kind::Clo)).then(|| self.text_in(value));
        let ty = self.kept_for(cx, ty, Val::NONE, None);
        let typed = v.tag() == Tag::Cell && self.aux(v) == crate::scope::TYPED;
        let v = self.kept_for(cx, v, ty, None);
        let v = self.make(Kind::Blank, Tag::Ne, id.0, META | SYM, [list, lv.word()]);
        let v = self.stuck_head(v);
        let value = match text.is_some_and(|t| self.is_large(t)) {
        let value = self.kept_for(self.row(id).cx, value, self.row(id).ty, term);
        let walk = |m: &mut Self| m.levels_named_for(Some(id), solution, own, open);
        let was = self.row(id).entered[walk];
        let was = std::mem::replace(&mut self.row_mut(id).value, Val::DEAD);
        levels.filter(|l| **l == UNKNOWN).for_each(|l| *l = gone);
        match (it, row.value) {
        match found {
        match it {
        match it {
        match lv.levels() {
        match self.blanks.aged.get(&key) {
        match self.blanks.named.get(key) {
        match self.blanks.scanned.get([v.0]) {
        match self.blanks.scanned.get(key) {
        match self.kind(head) {
        match self.kind(v) {
        match self.place_among_the_lacking(id) {
        match self.terms.has_blank(l) {
        match self.terms.has_blank(l) {
        match self.terms.hole(Tm(ls.0)) {
        match typed && self.kind(v) == Kind::Put {
        match Val(self.blanks.resolved.get([v.0 & !META])) {
        named
        new
        new: &mut dyn FnMut(u64) -> bool,
        None
        None
        none: T,
        on
        on
        open
        open: bool,
        own.dedup();
        own.sort_unstable();
        parts.for_each(|it| self.is_as_old_as(Err(it.0), age));
        row.head
        row.pruned = moves + 1;
        rows.iter_mut().for_each(|r| r.void = !r.of_a_let);
        Scope {
        self.age(Err(p)) < self.blanks.frozen[1]
        self.aged.clear();
        self.aged.shrink_to(FEW);
        self.ages.clear();
        self.assert_kind(v, |_| self.has_lenv(v));
        self.assert_kind_in_tests(v, |it| it == Kind::Blank);
        self.at_place(id, t, at)
        self.at_place(id, t, at)
        self.audit_scope(id, value);
        self.behind.clear();
        self.behind.shrink_to(FEW);
        self.blank(id, at)
        self.blank_node(id, cx)
        self.blank_type_at(BlankId(self.aux(v)), self.place_of(v))
        self.blanks.aged.insert(key, (most, few));
        self.blanks.ages.push(blanks + levels);
        self.blanks.behind.insert(id, kept.clone());
        self.blanks.blocked.put([v.0], kept);
        self.blanks.frozen
        self.blanks.frozen = before.0;
        self.blanks.hands_on = true;
        self.blanks.hide.clone_from(&all);
        self.blanks.levels.push(UNKNOWN);
        self.blanks.levels[(p - FIRST_BLANK) as usize] = self.level_max(least, gone);
        self.blanks.levels[(p - FIRST_BLANK) as usize] == UNKNOWN
        self.blanks.levels[at] = to;
        self.blanks.met_open += u64::from(self.is_wanted(id));
        self.blanks.moves
        self.blanks.moves += 1;
        self.blanks.moves += 1;
        self.blanks.moves += 1;
        self.blanks.moves += 1;
        self.blanks.news.push(news);
        self.blanks.open
        self.blanks.open[0] += 1;
        self.blanks.open[0] += u32::from(value == Val::NONE);
        self.blanks.open[0] -= 1;
        self.blanks.open[0] -= open.map(|r| r.value = Val::DEAD).count() as u32;
        self.blanks.open[0] -= u32::from(was == Val::NONE);
        self.blanks.open[1] += 1;
        self.blanks.open[1] -= 1;
        self.blanks.open[1] -= 1;
        self.blanks.open[1] -= open as u32;
        self.blanks.resolved.put([v.0 & !META], kept.0);
        self.blanks.ring.0.pop();
        self.blanks.ring.0.push((walk, id));
        self.blanks.ring.1 = if low > depth { outer } else { outer.min(low) };
        self.blanks.ring.1 = low;
        self.blanks.rows.push(Blank {
        self.blanks.solved.push(id);
        self.blanks.taken += u32::from(self.row(id).taken_apart);
        self.blocked.clear();
        self.deeper();
        self.deeper();
        self.ended.clear();
        self.entries_from(self.cut(list, to), from.min(to))
        self.far_head(v)
        self.freeze_below([blanks + levels; 2])
        self.guards.clear();
        self.guards.shrink_to(FEW);
        self.hands_on = false;
        self.hands_on_its_age(id, value);
        self.head
        self.heads.clear();
        self.hide.clear();
        self.keep_scanned([v.0], now, found, whole);
        self.keep_scanned(key, now, found, whole);
        self.lacked.clear();
        self.lacking.clear();
        self.large.clear();
        self.let_is_solved(self.row(id).head, value);
        self.levels(&all)
        self.levels.clear();
        self.levels.shrink_to(FEW);
        self.levels_named_for(None, t, depth, open)
        self.listed.clear();
        self.meter.charge(8);
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.walk(1);
        self.meter.walk(1);
        self.meter.walk(1);
        self.moved_on(News::Level(p));
        self.moved_on(News::Pruned(id));
        self.moved_on(News::Solved(id));
        self.named.clear();
        self.names(id, v);
        self.names(id, value);
        self.names_once(it, v.0, |m| match m.view(v) {
        self.news.clear();
        self.news.shrink_to(FEW);
        self.no_younger_than(Ok(v), self.row(id).age);
        self.out().level(n, pairs)
        self.out().level_nat(n)
        self.out().level_param(p)
        self.out().level_succ(l)
        self.out().levels(all)
        self.pruned != 0 || !self.dead.is_empty()
        self.pruned(id, cx, dead);
        self.pruned(id, cx, dead);
        self.resolved.clear();
        self.ring.0.clear();
        self.ring.1 = u32::MAX;
        self.row(id).age < self.blanks.frozen[0] || self.row(id).value == Val::DEAD
        self.row(id).value == Val::NONE
        self.row(id).value.some().filter(|&v| v != Val::DEAD)
        self.row(id).void || self.row(id).value == Val::DEAD
        self.row_mut(id).a_name = true;
        self.row_mut(id).entered[walk] = 0;
        self.row_mut(id).entered[walk] = self.blanks.ring.0.len() as u32;
        self.row_mut(id).head = head;
        self.row_mut(id).value = v;
        self.row_mut(id).value = value;
        self.rows.clear();
        self.rows.len() > 16 * FEW
        self.rows.shrink_to(FEW);
        self.rows[id.0 as usize].value
        self.run_of(&all)
        self.scanned.clear();
        self.short.clear();
        self.solved.clear();
        self.solved.shrink_to(FEW);
        self.solved_levels(Lenv::of(self.part(v, 0)).levels())
        self.sorts.clear();
        self.sp = mark;
        self.stays_a_name(id);
        self.supports.clear();
        self.supports.shrink_to(FEW);
        self.terms.hole(t)
        self.value
        self.what_is_open(
        self.what_is_open(
        self.what_is_open(
        self.what_is_open(Err(t), (least, true), &mut |it| seen.insert(it), &mut found);
        self.what_is_open(Ok(v), (least, true), &mut |it| seen.insert(it), &mut found);
        t.map_or(v, |t| self.later_in(cx.env, t))
        t: Tm,
        tables + self.sorts.words() + self.rows.len() * size_of::<Blank>() / 8
        user: Option<BlankId>,
        v
        Val(Val::imm(Imm::Type, l.0).0 | if open { META } else { 0 })
        Vec::from_iter(all.into_iter().filter(|it| named(it.0)).map(|it| it.1))
        Vec::from_iter(self.bound_from(cx, from).into_iter().map(entry))
        while frame != end {
        while known == 0 && head.tag() == Tag::Ne && self.kind(head).tag() == Tag::Flex {
        while let Some(&next) = self.blanks.solved.get(self.blanks.walked) {
        while let Some((t, d)) = work.pop() {
        while let Some((x, v)) = work.pop() {
        while let Some(id) = work.pop() {
        while let Some(t) = work.pop() {
        while self
        while v.stale() {
        while v.tag() == Tag::Ne && self.kind(v).tag() == Tag::Flex {
        {
        {
        {
        {}
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if kind == Kind::Blank {
        } else if new != v && kind == Kind::Blank {
        } else if new != v {
        } else {
        } else {
        } else {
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
        };
        };
    #[cold]
    #[cold]
    #[inline(always)]
    #[inline(always)]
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
    #[inline]
    #[inline]
    #[track_caller]
    #[track_caller]
    ) -> bool {
    ) -> T {
    ) -> Vec<u32> {
    ) {
    /// `least`: its bound.
    /// `Machine::age`
    /// `META`, if a level blank stands in it.
    /// `open`: with what an open blank may read, which is no let.
    /// `user`: the blank whose solution it is.
    /// `value` is of the blank's own context, and `term` a text of it, if that is in hand.
    /// A blank of this type, and its value in the context. Numbers are not used again within a task.
    /// A blank's node, met in a frame.
    /// A level blank: its number as a parameter, and the level that it is.
    /// A level of a text that is read under `lv`.
    /// A place may give what it does not read.
    /// a solution hands its blank's age on
    /// A term for a value of the context: its reading, if nothing is open in it; else a blank that is solved by it,
    /// After an unwinding.
    /// All of them, but for what `seen` holds; of an open blank's environment, what differs from its own.
    /// an `@` or an `out_s` was put on what had no type yet, so that a solution may let its face fire
    /// An open blank, or else an open level blank, that the value names.
    /// Blanks, and level blanks, below these ages are frozen, in place of what is now.
    /// blanks, and level blanks, below these ages may not be solved
    /// For a task that freezes below an earlier age than the present one.
    /// for each kind of walk that is inside its solution, how deep; else 0
    /// For how long comparisons went on without a blank, in steps.
    /// From now on the blank reads nothing at these levels, which its type does not mention.
    /// Gives up one blank: an open one, or one that `take_up_blank` gave a value.
    /// How many blanks and level blanks had been made before it, or before the first of which it is a part.
    /// How many blanks and level blanks have been made.
    /// how many have been solved that were taken apart
    /// How many of each are not solved.
    /// how often `names_open` has met an open blank
    /// how often one has been solved or pruned
    /// How often one has been solved or pruned: what was found of an open value holds until this changes.
    /// In parts at least as open as `least`. `first`: the first alone.
    /// in the order of their solving; how many of them have been walked, and the values and texts met; the guards among these
    /// It has neither been solved nor given up.
    /// it is among those that have hidden a type
    /// it only names the value of a let
    /// it stands in a solution
    /// it stands in for a value whose check waits: no reading that solves goes past it
    /// it was made as a name for its value
    /// it was made by a trial that failed
    /// its place among what is lacking, if it stands there
    /// Its solution, in its own context.
    /// its term is being read, so that nothing in that is written by it
    /// Its value at an environment with as many entries as its context has, or had.
    /// its value in its own context, as it was made
    /// Its value where it was made.
    /// Makes `new` as old as that, if it is younger.
    /// max(n, αᵢ + nᵢ …) of pairs in any order.
    /// names a whole blank of which the value has a part.
    /// No blank or level blank that has been made so far may be solved until `thaw`.
    /// No solution so far names the blank, nor a guard that is open.
    /// Notes a solution that took long to write: `since` is the count of steps when the writing began.
    /// Notes that a comparison has unfolded two calls, or waits, for want of this blank, from the work `since` on.
    /// Notes the blank on which this type is stuck: the type of something cannot be told without it.
    /// Of a blank's value: the environment at which it stands.
    /// Of a closure over blanks: the entries that they share, as far as these differ from those of their own contexts.
    /// Of a reference or a declared constant at arguments.
    /// Of a solved blank away from its own context: it is the text of its solution in this environment.
    /// Of an operation at all its arguments, unless one of them is no literal under any solution.
    /// of each level blank, as of a blank
    /// of long spines, the head; of stuck operations, the blank for which they wait and the move up to which they did
    /// of solved blanks, blanks through which they name all that is open in them, if those are few
    /// Returns the blank's own value.
    /// solutions that took long to write, with the steps
    /// something that takes it apart was stuck on it
    /// Takes back a blank that was given up: open again, or with this value. No move is counted.
    /// that it names itself are marked. A let counts where it is written.
    /// that let's entry, by which it is written where the let is not given
    /// that text, if it is in hand.
    /// The blank that hides the type of what an `@` or an `out_s` of the spine stands on.
    /// The blank, which is new, stands for the value.
    /// The blanks from these numbers on were made by a trial that failed: they no longer count as open.
    /// The blanks that are open in its solution become as old as it is, so that what freezes it freezes them.
    /// The blanks that were noted so and are still open; the others are dropped.
    /// The comparison that began with so many lacking has ended.
    /// The entries of a place from a level on. A let is no part of it.
    /// The entries that differ from those of its own context, and that its solution may name.
    /// The level with what has been solved put in.
    /// the levels of its context that it may not read, ascending
    /// the levels that a blank may read, and for which one of its places gives nothing
    /// the levels that solutions name
    /// The levels, ascending, that its solution names.
    /// the move that last pruned it; 0: none
    /// The open blank whose solution a stuck value waits for.
    /// The open blanks that a solution names, through those that are solved, if they are few.
    /// The open blanks that a term names, through those that are solved.
    /// The parts in which something may be open, and its own levels. `found`: takes it, if it is an open blank.
    /// The same of a term, whose variables are not looked into.
    /// The same of a term.
    /// The same of a text of this depth, when the solutions are put in.
    /// The same of all levels from this one on.
    /// the same with nothing dead
    /// the solutions that walks are inside, and the least depth of one that was met again
    /// The solved blank is read when the whole term is finished, not a part of it.
    /// The type of a blank's value.
    /// The type of a blank, solved or not, at an environment.
    /// The universe at a level of the declaration in hand.
    /// The value names, through solutions, this blank or a guard that is open; a stamp goes with it. With none, the open blanks
    /// The values that an object names: its parts; of a closure over blanks, what its text names with solutions put in.
    /// those that have hidden a type
    /// those whose supports rest on it
    /// Through solutions, and out of a let's cell.
    /// values that hold an open blank (with the move up to which they did), or none
    /// What `f` finds in the solution of `id`; `none` if this walk is inside that solution already, as it may be where a text
    /// What `f` finds, and whether that is all: it met no solution again that was entered before `f` began.
    /// What `news` will give.
    /// what a stuck value came to, or the number of the move up to which it stayed
    /// What a stuck value has come to, now that blanks have been solved; itself if it is stuck still.
    /// What has happened since the last call.
    /// What is kept for a context: the value, or that of its text if it holds a variable that is not the context's. `term`:
    /// what it costs to write that (share.rs), and the move up to which this holds
    /// What rests on this blank is found anew.
    /// What the frames of a stuck value stand on.
    /// where a long run of `peek` has ended
    /// where it was made; what it may not mention is dead there
    /// Whether an open blank or level blank stands in the value, as it is written: nothing is unfolded.
    /// which is read when the term is finished.
    /// words of the elaborator's own
    age: u32,
    aged: Map<u64, Aged>,
    ages: Vec<u32>,
    behind: Map<BlankId, Option<Vec<BlankId>>>,
    blocked: Exact<1>,
    dead: Vec<u32>,
    entered: [u32; 5],
    fn far_head(&mut self, v: Val) -> Val {
    fn hides_a_face(&mut self, mut v: Val) -> Option<BlankId> {
    fn is_named(&mut self, it: Option<(BlankId, u32)>, id: BlankId) -> bool {
    fn is_narrow(&self) -> bool {
    fn keep_scanned(&mut self, key: [u64; 1], now: u64, found: Open, whole: bool) {
    fn levels_named_for(
    fn moved_on(&mut self, news: News) {
    fn named_by(&mut self, v: Val) -> Run<'h> {
    fn names_once(
    fn no_younger_than(&mut self, it: Result<Val, Tm>, age: u32) -> Aged {
    fn open_anew(&mut self, v: Val) -> Open {
    fn open_behind(&mut self, id: BlankId) -> Option<Vec<BlankId>> {
    fn open_in_text(&mut self, t: Tm) -> Open {
    fn open_level(&mut self, l: Level) -> Open {
    fn open_levels(&mut self, ls: Levels) -> Open {
    fn open_levels_of(&mut self, (levels, one): (Levels, Option<Level>), found: &mut Vec<Opening>) {
    fn open_parts(&mut self, it: Result<Val, Tm>, first: bool, found: &mut Vec<Opening>) -> Parts {
    fn operands_wait(&mut self, call: Val) -> Option<BlankId> {
    fn operation_waits(&mut self, mut v: Val) -> Option<BlankId> {
    fn place_among_the_lacking(&self, id: BlankId) -> Option<usize> {
    fn pruned(&mut self, id: BlankId, cx: Cx, dead: Vec<u32>) {
    fn read_by_blanks(&mut self, v: Val) -> Vec<Val> {
    fn solution_at(&mut self, id: BlankId, at: Scope) -> Val {
    fn solved_slowly(&mut self, l: Level) -> Level {
    fn supports_go(&mut self, id: BlankId) {
    fn what_is_open(
    fn written_value(&mut self, v: Val) -> Val {
    frozen: [u32; 2],
    guards: Vec<BlankId>,
    hands_on: bool,
    heads: Exact<1>,
    hide: Vec<BlankId>,
    hides: bool,
    lacked: u32,
    lacked: Vec<Lacked>,
    large: Vec<(BlankId, u64)>,
    Level(u32),
    Levels,
    levels: Vec<Level>,
    listed: Vec<BlankId>,
    met_open: u64,
    named: bool,
    named: Exact<2>,
    news: Vec<News>,
    Nothing,
    open: [u32; 2],
    Pruned(BlankId),
    pub cx: Cx,
    pub fn age(&self, it: Opening) -> u32 {
    pub fn blank(&mut self, id: BlankId, at: Scope) -> Val {
    pub fn blank_type(&mut self, v: Val) -> Val {
    pub fn blank_type_at(&mut self, id: BlankId, at: Scope) -> Val {
    pub fn blanks_made(&self) -> [u32; 2] {
    pub fn blocker(&mut self, v: Val) -> Option<BlankId> {
    pub fn dead(&self) -> &[u32] {
    pub fn every_open(&mut self, v: Val, seen: &mut Set<u64>, found: &mut Vec<Opening>) {
    pub fn every_open_in_term(&mut self, t: Tm, seen: &mut Set<u64>, found: &mut Vec<Opening>) {
    pub fn first_in_term(&mut self, t: Tm) -> Option<Opening> {
    pub fn first_open(&mut self, v: Val) -> Option<Opening> {
    pub fn freeze(&mut self) -> Frozen {
    pub fn freeze_below(&mut self, ages: [u32; 2]) -> Frozen {
    pub fn frozen_below(&self) -> [u32; 2] {
    pub fn give_up(&mut self, from: [u32; 2]) {
    pub fn give_up_blank(&mut self, id: BlankId) {
    pub fn give_up_level(&mut self, p: u32, least: Level) {
    pub fn hand_ages_on(&mut self) {
    pub fn in_no_solution(&mut self, id: BlankId) -> bool {
    pub fn is_as_old_as(&mut self, new: Opening, age: u32) {
    pub fn is_frozen(&self, id: BlankId) -> bool {
    pub fn is_given_up(&self, id: BlankId) -> bool {
    pub fn is_wanted(&self, id: BlankId) -> bool {
    pub fn kept_for(&mut self, cx: Cx, v: Val, ty: Val, term: Option<Tm>) -> Val {
    pub fn lacked(&self) -> &[Lacked] {
    pub fn large_solutions(&self) -> &[(BlankId, u64)] {
    pub fn level(&mut self, n: u64, pairs: Vec<(u32, u64)>) -> Level {
    pub fn level_in(&mut self, lv: Lenv, l: Level) -> Level {
    pub fn level_is_frozen(&self, p: u32) -> bool {
    pub fn level_is_open(&self, p: u32) -> bool {
    pub fn level_max(&mut self, a: Level, b: Level) -> Level {
    pub fn level_nat(&mut self, n: u32) -> Level {
    pub fn level_param(&mut self, p: u32) -> Level {
    pub fn level_succ(&mut self, l: Level) -> Level {
    pub fn levels(&mut self, all: &[Level]) -> Levels {
    pub fn levels_at(&mut self, v: Val) -> Levels {
    pub fn moves(&self) -> u32 {
    pub fn new_blank(&mut self, cx: Cx, ty: Val, origin: u32) -> (BlankId, Val) {
    pub fn new_level(&mut self) -> (u32, Level) {
    pub fn news(&mut self, into: &mut Vec<News>) {
    pub fn news_so_far(&self) -> &[News] {
    pub fn open_blanks(&self) -> [u32; 2] {
    pub fn open_blanks_of(&mut self, t: Tm, into: &mut Vec<BlankId>) {
    pub fn open_in(&mut self, v: Val) -> Open {
    pub fn open_in_term(&mut self, t: Tm) -> Open {
    pub fn own_value(&self) -> Val {
    pub fn place_of(&self, v: Val) -> Scope {
    pub fn placed(&self, id: BlankId, list: Val, from: u32) -> Vec<(u32, Val)> {
    pub fn prune(&mut self, id: BlankId, levels: &[u32]) {
    pub fn prune_from(&mut self, id: BlankId, level: u32) {
    pub fn row(&self, id: BlankId) -> &Blank {
    pub fn row_mut(&mut self, id: BlankId) -> &mut Blank {
    pub fn solution(&self, id: BlankId) -> Option<Val> {
    pub fn solve(&mut self, id: BlankId, value: Val, term: Option<At>) {
    pub fn solve_level(&mut self, p: u32, to: Level) {
    pub fn solved_level(&mut self, l: Level) -> Level {
    pub fn solved_levels(&mut self, ls: Levels) -> Levels {
    pub fn stays_a_name(&mut self, id: BlankId) {
    pub fn stuck_head(&mut self, mut v: Val) -> Val {
    pub fn support(&mut self, id: BlankId, open: bool) -> Rc<[u32]> {
    pub fn take_up_blank(&mut self, id: BlankId, value: Val) -> Val {
    pub fn term_for(&mut self, cx: Cx, ty: Val, v: Val) -> Tm {
    pub fn thaw(&mut self, before: Frozen) {
    pub fn universe_at(&self, l: Level) -> Val {
    pub fn was_written(&mut self, id: BlankId, since: u64) {
    pub guard: bool,
    pub origin: u32,
    pub ty: Val,
    pub waiting: u32,
    pub(crate) a_name: bool,
    pub(crate) born: Cx,
    pub(crate) busy: bool,
    pub(crate) cost: (u64, u32),
    pub(crate) ended: Exact<1>,
    pub(crate) entry: Val,
    pub(crate) fn all_the_way<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> (T, bool) {
    pub(crate) fn away(&self, v: Val) -> Option<(BlankId, Scope)> {
    pub(crate) fn blank_in(&mut self, env: Env, id: BlankId, t: Tm) -> Val {
    pub(crate) fn hands_on_its_age(&mut self, id: BlankId, v: Val) {
    pub(crate) fn hide_types(&mut self) -> Vec<BlankId> {
    pub(crate) fn hides_a_type(&mut self, ty: Val) {
    pub(crate) fn holds_much(&self) -> bool {
    pub(crate) fn lacks(&mut self, on: On, since: u64) {
    pub(crate) fn lacks_no_more(&mut self, from: usize) {
    pub(crate) fn levels_named(&mut self, t: Tm, depth: u32, open: bool) -> Vec<u32> {
    pub(crate) fn lv_bit(&self, lv: Lenv) -> u64 {
    pub(crate) fn named_in(&mut self, id: BlankId, at: Scope) -> Vec<Val> {
    pub(crate) fn names(&mut self, id: BlankId, v: Val) {
    pub(crate) fn names_open(&mut self, it: Option<(BlankId, u32)>, v: Val) -> bool {
    pub(crate) fn peek_blank(&mut self, v: Val) -> Val {
    pub(crate) fn reset(&mut self) {
    pub(crate) fn resolved(&mut self, v: Val) -> Val {
    pub(crate) fn ring_back_to(&mut self, (depth, low): (usize, u32)) {
    pub(crate) fn ring_mark(&self) -> (usize, u32) {
    pub(crate) fn solved(&self) -> Val {
    pub(crate) fn text_names_open(&mut self, it: Option<(BlankId, u32)>, t: Tm) -> bool {
    pub(crate) fn through_solution<T>(
    pub(crate) fn value_of(&self, id: BlankId) -> Val {
    pub(crate) fn words(&self) -> usize {
    pub(crate) head: Val,
    pub(crate) hidden: bool,
    pub(crate) lacking: Exact<2>,
    pub(crate) moves: u32,
    pub(crate) of_a_let: bool,
    pub(crate) pruned: u32,
    pub(crate) short: Set<(BlankId, u32)>,
    pub(crate) solved: Vec<BlankId>,
    pub(crate) sorts: Exact<2>,
    pub(crate) supports: Map<(BlankId, bool), Rc<[u32]>>,
    pub(crate) taken: u32,
    pub(crate) taken_apart: bool,
    pub(crate) texts: Texts,
    pub(crate) void: bool,
    resolved: Exact<1>,
    ring: (Vec<(usize, BlankId)>, u32),
    rows: Vec<Blank>,
    scanned: Exact<1>,
    Solved(BlankId),
    stamp: u32,
    Terms,
    users: Vec<BlankId>,
    value: Val,
    walked: usize,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Blanks: stuck heads with the environment at which they stand, and levels that are not known yet.
/// A blank for want of which a comparison went on, with the counts of work at which that began and ended.
/// A solution that takes so many steps to write is noted.
/// An age that nothing open in a value or text exceeds, now or when more is solved; what was open in it, if that is little.
/// An open blank, or an open level blank by its number as a parameter.
/// How many of those are kept. One of under 16 steps is not.
/// In the place of the blank that `names_open` looks for: all that are named are listed.
/// What `freeze` hands to `thaw`.
/// What has happened to a blank or a level blank.
/// What is open in a value.
const FEW_OPEN: usize = 8;
const LISTS: BlankId = BlankId(u32::MAX);
const MOST_LACKED: usize = 1 << 16;
const UNKNOWN: Level = Level(0);
impl Blank {
impl Blanks {
impl<'h> Machine<'h> {
pub const LARGE_SOLUTION: u64 = 400;
pub enum News {
pub enum Open {
pub struct Blank {
pub struct Blanks {
pub struct Frozen([u32; 2]);
pub type Lacked = (BlankId, u64, u64);
pub type Opening = Result<BlankId, u32>;
type Aged = (u32, Option<[Option<Opening>; 2]>);
type Parts = (Vec<Result<Val, Tm>>, (Levels, Option<Level>));
use crate::conv::On;
use crate::eval::Mode;
use crate::globals::DefId;
use crate::hash::Map;
use crate::hash::Set;
use crate::level::{FIRST_BLANK, GONE};
use crate::limit::A_STEP;
use crate::machine::{Exact, FEW, Machine};
use crate::native::{arity, made_of, takes};
use crate::place::{At, Given, Texts};
use crate::read::Ren;
use crate::scope::{Cx, Scope};
use crate::term::{BlankId, Level, Levels, Node, Tm};
use crate::value::*;
use crate::view::View;
use std::rc::Rc;
}
}
}
}
}
}
}
