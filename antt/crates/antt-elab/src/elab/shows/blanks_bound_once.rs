













































                            return None;
                        && !self.defined.contains(&(under - 1 - i)) =>
                        && !taken.contains(&i)
                        (field, self.place(s, ty, under + k as u32, None))
                        false => Some(self.renumbered(s, node, under)),
                        false if self.is_a_blank(node) => None,
                        family = under;
                        let (field, ty) = ts.field(fields, k);
                        let Tm::Ext(_, under) = ts.get(family) else {
                        return None;
                        true => Some(variable),
                        };
                    (all.open, all.spine) = (true, Some((m, 0)))
                    (family, dimensions)
                    (ts.field(fields, at).1, earlier.collect())
                    .as_ref()
                    .collect(),
                    .collect();
                    .collect();
                    .map(|(part, more)| self.part(s, part, under + more))
                    .map(|k| {
                    .map(|taken| (next, projected, reach(taken))),
                    .take_while(|place| *place == home || self.places[*place].under >= named)
                    _ => None,
                    all.with_a_face = of(domain).with_a_face || of(codomain).with_a_face
                    false => Tm::RecTy(ts.fields(&types)),
                    for _ in &dimensions {
                    if i < under
                    let (mut family, dimensions) = (ty, ts.ext_app_parts(run).1);
                    let at = (0..fields.len()).find(|k| ts.field(fields, *k).0 == label)?;
                    let earlier = (0..at).map(|k| ts.add(Tm::Proj(whole, ts.field(fields, k).0)));
                    let Tm::ExtBody(family, _) = ts.get(family) else {
                    match node == whole {
                    most = most.saturating_mul(self.zonked_size(ts, sizes, part));
                    projected = true;
                    return None;
                    Some(taken)
                    Some(Vec::new())
                    taken.push(i);
                    Tm::PrfType(face) => Some(face),
                    true => return Some(node),
                    vec![self.part(s, f, under), self.met_a_blank(s, u, under, true)]
                    || holds(ts, blank, &|tm| tm == Tm::Prf)
                    || holds(ts, face, &|tm| matches!(tm, Tm::CofSym(_)))
                    }
                    }
                    })
                    };
                && let Some(meant) = opened(ts, st, ty, over)
                (_, Some(Tm::Var(Ix(i))), Some(mut taken))
                (free_indices(ts, face).0.last()).is_some_and(|i| i + 1 >= between)
                (own.filter(|_| first).into_iter()).for_each(|b| self.blanks[b].from.push(from));
                (Tm::App(_, argument), Tm::Pi(_, _, codomain)) => (codomain, vec![argument]),
                (Tm::ExtApp(run), Tm::Ext(..)) => {
                (Tm::OutS(_), Tm::SubTy(base, ..)) => (base, Vec::new()),
                (Tm::Proj(..), ..) => {
                (Tm::Proj(whole, label), Tm::RecTy(fields)) => {
                .filter(|from| reach <= under - self.places[self.blanks[*from].home].under);
                // (a metavariable that is applied to less than its context is no blank)
                _ => (ts.children_under(node).into_iter())
                _ => None,
                _ => None,
                _ => return None,
                _ => {}
                all.free = all.free.max(of(part).free.saturating_sub(binds));
                all.has_a_place |= of(part).has_a_place && of(part).open;
                all.open |= of(part).open;
                all.unfit |= of(part).unfit;
                around: self.path.last().map(|(place, _)| *place),
                assumes,
                continue;
                continue;
                continue;
                fits &= !matches!(ts.get(node), Tm::Meta(_));
                fits = false;
                for (part, _) in ts.children_under(node) {
                if most > room {
                it.applied |= !projected;
                it.eliminated |= eliminated && !projected && own.is_none();
                it.places += u32::from(first && !projected);
                it.projected |= projected;
                let (ty, value) = (self.part(s, ty, under), self.part(s, value, under));
                let assumes = match ts.get(domain) {
                let body = self.place(s, body, under + 1, None);
                let domain = self.part(s, domain, under);
                let it = &mut self.blanks[from];
                let mut most = self.zonked_size(ts, sizes, ty);
                let part = termmap::shift(ts, st, part, left as u32);
                let types: Vec<_> = (0..fields.len())
                let variable = self.variable_of(from, under);
                lets: Vec::new(),
                match (0..fields.len()).all(|k| ts.field(fields, k) == types[k]) {
                return None;
                return None;
                return None;
                return None;
                return Some(node);
                return Some(node);
                return Some(node);
                return Some(node);
                return Some(self.variable_of((i.0 - MARK) as usize, under));
                return termmap::map_nodes(ts, s, blank, under, false, &mut |s, under, node| {
                self.defined.pop();
                self.defined.push(under);
                self.enter(st, b);
                self.part(s, body, under)
                self.renumbered(s, ty, under),
                self.renumbered(s, value, under),
                std::iter::successors(Some(home), |place| self.places[*place].around)
                Tm::App(_, argument) => Some(self.ts.get(argument)),
                Tm::App(f, u) if self.is_a_blank(u) && eliminates_next(ts, f, self.over) => {
                Tm::App(head, _) => all.spine = of(head).spine.map(|(m, n)| (m, n + 1)),
                Tm::App(self.part(s, f, under), self.met_a_blank(s, u, under, true))
                Tm::ExtApp(args) => all.spine = of(ts.arg(args, 0)).spine,
                Tm::Let(_, _, _, body) => all.with_a_face = of(body).with_a_face,
                Tm::Let(x, ty, value, body)
                Tm::Meta(_) => all.unfit = true,
                Tm::Meta(m) if self.stays_in_a_zonk(m) => {
                Tm::Pi(..) | Tm::Let(..) | Tm::Lam(..) | Tm::ILam(..) | Tm::RecTy(_)
                Tm::Pi(_, domain, codomain) => {
                Tm::Pi(x, domain, self.place(s, codomain, under + 1, assumes))
                Tm::PrfType(_) | Tm::SubTy(..) => all.with_a_face = true,
                Tm::Proj(whole, _) | Tm::OutS(whole) => all.spine = of(whole).spine,
                Tm::Var(i) => all.free = i.0.saturating_add(1),
                ts.get(node),
                ty = meant;
                under = termmap::subst0(ts, st, under, part);
                under,
                variables
                work.extend(parts.into_iter().map(|(part, _)| (part, false)));
                work.push((node, true));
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
                });
                };
            &mut seen,
            &mut |l| named = named.max(l + 1),
            &|_| false,
            (self.assuming.iter().filter(|at| **at > outermost)).map(|at| self.path[*at].0);
            ));
            );
            );
            *known = (known.0 + 1, building.then_some(made));
            .expect("its let stands around this place");
            .laid
            // (a projection from a blank that is bound is written as one from its variable)
            // (antt asks what is eliminated for its type)
            // (each field's type stands under the fields before it)
            // (it is bound outside the binders of the variables that were taken off)
            // (the `let`s that stand inside the variable's own binder)
            // (the last is the innermost binder's; what is put in stands under the binders that are left)
            // (the type under binders, and what is put in for them, the outermost first)
            // (This pass goes by the tree too. Within the bound it is not measured: the guard on the shown term's tree, of which what is put in is a part, is all that limits it.)
            // its own place: the outermost one around this blank's where it is in scope
            _ => None,
            _ => return None,
            _ => self.place(s, body, under, None),
            _ => {}
            again: Map::default(),
            all.has_a_place |= matches!(
            applied: false,
            assuming: Vec::new(),
            at = next;
            blanks: Vec::new(),
            building: false,
            built = self.ts.add(Tm::Let(name, ty, value, built));
            can_be_bound: None,
            crate::hash::room_in_map(known);
            defined: Vec::new(),
            eliminated: false,
            ends_in = under;
            entered: false,
            facts: Map::default(),
            false => self.under_lets(s, t, under, &lets),
            false => ts.add(built),
            fits &= !(level < depth && (self.over.cannot_be_written)(level))
            for (left, part) in put_in.into_iter().enumerate().rev() {
            for (part, binds) in parts {
            found.extend(
            found: Map::default(),
            from: Vec::new(),
            gave_out: false,
            granted: 4 * most_entered(),
            home,
            if !from.into_iter().any(|whole| self.is_bound(st, whole)) && self.is_bound(st, b) {
            if !parts_done {
            if !self.building {
            if !self.facts(node).open {
            if !self.is_a_blank(node) {
            if held { place } else { home }
            if i.0 >= MARK {
            if known.contains_key(&node) {
            if past_the_bound {
            if self.binders_named(node, within) > 0 {
            if self.facts(node).free <= under - innermost || !self.enters(1) {
            if self.facts(node).free <= under || !self.enters(1) {
            kept.granted = granted.saturating_sub(entered + (st.steps() - before));
            kept: &mut *kept,
            known.insert(node, all);
            laid: None,
            laid: Vec::new(),
            left: may_enter,
            let (building, known) = (self.building, self.again.entry(key).or_default());
            let (mut under, put_in) = match (ts.get(node), ts.get(ty)) {
            let argument = match self.ts.get(at) {
            let between = self.places[place].under - self.places[home].under;
            let by = under - self.places[place].under;
            let from = (self.found(s, whole, under))
            let from = self.blanks[b].from.clone();
            let held = self.places[place].assumes.is_some_and(|face| {
            let here = self.lowered(st, node, within);
            let inside = (self.laid.iter().rev()).take_while(|laid| laid.under + i.0 >= under);
            let made = if same { node } else { ts.rebuild(node, &made) };
            let made = match ts.get(node) {
            let more: u32 = inside.map(|laid| laid.count).sum();
            let mut all = Facts::default();
            let mut around: Vec<usize> =
            let named = self.binders_named(here, under);
            let needed = self.found_at(place, there);
            let of = |part: TmId| known.get(&part).copied().unwrap_or_default();
            let outermost = around.pop().expect("its own place is among them");
            let parts = ts.children_under(node);
            let place = self.home(outermost, around.into_iter().rev(), here);
            let reach = |taken: &Vec<u32>| taken.iter().max().map_or(0, |i| i + 1);
            let same = (ts.children_under(node).iter().map(|it| it.0)).eq(made.iter().copied());
            let Some(from) = from else {
            let there = self.lowered(st, here, by);
            let Tm::Pi(_, _, under) = ts.get(ends_in) else {
            let Tm::Var(i) = ts.get(node) else {
            let Tm::Var(i) = ts.get(node) else {
            let ty = self.blanks[b].ty.expect("what is entered has a type");
            let under = under + within;
            let value = self.blanks[b].there;
            m,
            match ts.get(node) {
            met: 0,
            metas: self,
            most.min(granted)
            needs.push(needed);
            needs: Vec::new(),
            None => self.gave_out = true,
            over,
            past_the_bound,
            path: Vec::new(),
            places: 0,
            places: Vec::new(),
            projected: false,
            return 0;
            return b;
            return known;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return self.renumbered(s, t, under);
            return self.variable_of(b, under);
            return Some(made);
            return Some(node);
            return Some(self.met_a_blank(s, node, under, false));
            return Some(self.renumbered(s, node, under));
            return t;
            return t;
            return;
            room: 0,
            self.blanks[b].eliminated |= eliminated;
            self.blanks[b].laid = Some((entry, k as u32));
            self.blanks[b].places += 1;
            self.enter(st, needed);
            self.facts(ty),
            self.laid[entry].count += 1;
            self.metas.zonked_size(ts, &mut self.kept.sizes, ty),
            self.node(s, node, under)
            self.places.push(Place {
            self.room += size;
            self.ts,
            sizes: Map::default(),
            Some(&(_, made @ Some(_))) => return made,
            Some((2.., _)) if !self.building => return Some(node),
            Some(left) => self.left = left,
            Some(ts.add(Tm::Var(Ix(i.0 + more))))
            Some(ts.add(Tm::Var(Ix(i.0 - by))))
            Some(ts.add(Tm::Var(Ix(MARK + needed as u32))))
            t,
            there,
            Tm::App(_, argument) => Some(argument),
            Tm::App(f, u) if self.is_a_blank(u) && eliminates_next(ts, f, self.over) => {
            Tm::ILam(x, body) => Tm::ILam(x, self.under_a_lambda(s, body, under + 1)),
            Tm::Lam(..) | Tm::ILam(..) | Tm::CLam(..) | Tm::LamP(..) | Tm::ExtLam(..) => {
            Tm::Lam(x, body) => Tm::Lam(x, self.under_a_lambda(s, body, under + 1)),
            Tm::Let(x, ty, value, body) => {
            Tm::Pi(x, domain, codomain) => {
            Tm::RecTy(fields) => {
            trees: Walk::over(ts, &ByNumber, &unrenamed),
            true => node,
            true => self.part(s, t, under),
            ts,
            ty = under;
            ty: None,
            u64::MAX
            under,
            until: None,
            variables = match (self.ts.get(at), argument, variables) {
            while self.zonked_size(ts, sizes, ty) <= room
            written.push((
            {
            || !(self.over.reads_bare)(t, self.over.depth)
            || self.places.iter().all(|place| place.lets.is_empty())
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if self.blanks[from].laid.is_some() {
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
        !(self.eliminated || self.projected || self.applied)
        !self.gave_out
        &mut self,
        &mut self,
        &self,
        &self,
        (!self.gave_out).then_some(built)
        (f, given) = (head, given + 1);
        (past_the_bound, over): (bool, &Context<'_>),
        (self.blanks[b].ty, self.blanks[b].needs) = marked.or_else(|| told.then(blank))?;
        (self.building, self.met, self.left) = (true, 0, may_enter);
        (self.entry(m).arity <= applied).then_some(m)
        (self.ts).add(Tm::Var(Ix(under - own.under + (own.count - 1 - k) + later)))
        );
        );
        // (a blank that stands in the type alone may be decided by nothing)
        // (a term that does not read bare keeps its first text, which showed what its stand-ins stand for)
        // (bounded by the tree's size, if that is within the bound, and else by `left`)
        // (taken now, since the blanks of the type take theirs below; given back if this one cannot be bound after all)
        // (the nodes of its spine, the last first)
        // (the type may repeat an argument at each of its nodes)
        // (Where the variable stands only at places that tell its type, the type can be left to antt: `_`.)
        // A term whose tree is within the bound is gone through whatever the walks enter: they look at a blank's own nodes more than once.
        // each blank of the type gives way to its mark
        _ => None,
        all.then_some((Some(ty), needs))
        asked && !self.gave_out && self.can_be_bound(st, b)
        at = head;
        b: usize,
        blank: TmId,
        blank: TmId,
        bound
        built
        built
        can
        eliminated: bool,
        for (k, &b) in lets.iter().enumerate() {
        for (ty, value) in written.into_iter().rev() {
        for (whole, projected, reach) in self.shorter(blank, under) {
        for _ in beyond..spine.len() {
        for b in 0..self.blanks.len() {
        for needed in std::mem::take(&mut self.blanks[b].needs) {
        for node in spine.into_iter().rev() {
        found
        given.insert(0, argument);
        if !facts.open || facts.unfit {
        if !fits || self.gave_out || !(self.over.reads_bare)(ty, depth + under) {
        if !self.building {
        if !self.enters(1) {
        if !self.facts(node).open {
        if !self.facts(t).open {
        if a_sort || facts.with_a_face || facts.unfit || size > self.room {
        if by == 0 {
        if let Some(&b) = self.found.get(&key) {
        if let Some(b) = own.filter(|_| !self.building) {
        if let Some(b) = own.filter(|b| self.building && self.blanks[*b].laid.is_some()) {
        if let Some(known) = self.blanks[b].can_be_bound {
        if marked.is_none() {
        if most > room {
        if past_the_bound && (granted == 0 || !over.past_the_bound) {
        if past_the_bound {
        if plain {
        if self.is_a_blank(node) {
        if self.is_spent(st)
        if self.is_spent(st) {
        if std::mem::replace(&mut self.blanks[b].entered, true) {
        if told && needs.iter().any(|needed| self.blanks[*needed].places == 0) {
        if under == 0 || self.facts(t).free == 0 {
        inside.fold(outermost, |home, place| {
        Kept {
        kept: &mut Kept<'t>,
        known[&t]
        let (entry, k) = self.blanks[b]
        let (facts, size) = (
        let (granted, before) = (kept.granted, st.steps());
        let (m, _) = (self.facts(there).spine).expect("a spine stays one when it is lowered");
        let (m, applied) = self.facts(ts, &mut kept.facts, t).spine?;
        let (m, there) = (self.blanks[b].m, self.blanks[b].there);
        let (most, size) = (most_entered(), self.zonked_size(ts, &mut kept.sizes, t));
        let (mut found, mut at) = (Vec::new(), blank);
        let (mut named, mut seen) = (0, Default::default());
        let (mut needs, mut fits) = (Vec::new(), true);
        let (mut projected, mut variables) = (false, Some(Vec::new()));
        let (room, how) = (self.room, (self.past_the_bound, self.over));
        let a_sort = matches!(ts.get(ty), Tm::IType | Tm::CofType);
        let all = needs.iter().all(|needed| self.can_be_bound(st, *needed));
        let argument = |node| match ts.get(node) {
        let asked = it.eliminated || it.places + u32::from(it.projected) >= 2;
        let beyond = spine.len().saturating_sub(entry.arity as usize);
        let blank = || (Some(ts.add(Tm::Meta(LEFT_OUT))), Vec::new());
        let bound = on.bound(st, t, most);
        let built = match lets.is_empty() {
        let built = match ts.get(node) {
        let built = self.place(st, t, 0, None);
        let can = self.typed(st, b).is_some();
        let depth = self.over.depth;
        let ends_in = self.zonk_to_show(ts, st, ends_in);
        let entered = may_enter - on.left;
        let entry = self.entry(m);
        let entry = self.laid.len();
        let facts = self.facts(ts, &mut kept.facts, t);
        let first = own.is_none_or(|b| self.blanks[b].places == 0);
        let here = self.met;
        let home = self.blanks[b].home;
        let home = self.blanks[b].home;
        let home = self.home(self.path.get(outermost)?.0, inside, blank);
        let inside =
        let it = &self.blanks[b];
        let key = (home, self.kept.trees.term(there));
        let key = (node, under, self.path.last().map_or(0, |it| it.0));
        let later: u32 = self.laid[entry + 1..].iter().map(|laid| laid.count).sum();
        let lets = std::mem::take(&mut self.places[here].lets);
        let marked = self.marked(st, b, ty);
        let may_enter = if past_the_bound {
        let may_enter = if self.past_the_bound { most } else { u64::MAX };
        let most = (self.zonked_size(ts, sizes, ends_in)).saturating_mul(widest.unwrap_or(1));
        let mut built = self.part(s, t, under);
        let mut ends_in = entry.ty_tm();
        let mut on = Binding {
        let mut spine: Vec<TmId> = std::iter::successors(Some(blank), |at| head(ts, *at)).collect();
        let mut ty = termmap::instantiate(ts, st, ends_in, &own);
        let mut work = vec![(t, false)];
        let mut written = Vec::with_capacity(lets.len());
        let name = self.ts.name("b");
        let named = self.binders_named(blank, under);
        let outermost = self.path.partition_point(|(_, under)| *under < named);
        let own = &self.laid[entry];
        let own = self.found(s, blank, under);
        let own: Vec<TmId> = (spine.drain(beyond..).rev().map(argument)).collect::<Option<_>>()?;
        let past_the_bound = size > most;
        let plain = !self.facts(node).has_a_place;
        let sizes = &mut self.kept.sizes;
        let Some(innermost) = written.map(|laid| laid.under) else {
        let there = self.lowered(s, blank, under - self.places[home].under);
        let told = self.blanks[b].is_told();
        let told = self.blanks[b].is_told();
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        let ty = (self.metas).type_of_a_blank(ts, st, sizes, m, there, room, how)?;
        let ty = termmap::map_nodes(ts, st, ty, 0, false, &mut |st, within, node| {
        let under = self.places[home].under;
        let widest = (own.iter().map(|a| self.zonked_size(ts, sizes, *a))).max();
        let written = self.laid.iter().rev().find(|laid| laid.count > 0);
        m != LEFT_OUT && !self.is_solved(m)
        m: MetaId,
        match self.again.get(&key) {
        match self.left.checked_sub(nodes) {
        match self.ts.get(body) {
        named
        on.place(&mut termmap::Uncounted::in_a_task(self.stack), t, 0, None);
        on.room = most.checked_sub(size).unwrap_or(on.left);
        on.until = past_the_bound.then(|| before + (granted - entered));
        over: &Context<'_>,
        return most;
        return None;
        room: u64,
        s.step();
        s.step();
        s: &mut S,
        self.assuming.extend(assumes.map(|_| self.path.len()));
        self.assuming.pop_if(|at| *at == self.path.len());
        self.blanks.len() - 1
        self.blanks.push(Blank {
        self.blanks[b].can_be_bound = Some(can);
        self.blanks[b].can_be_bound = Some(false);
        self.enters(seen.len() as u64);
        self.found.insert(key, self.blanks.len() - 1);
        self.gave_out
        self.gave_out |= self.until.is_some_and(|until| st.steps() >= until);
        self.laid.pop();
        self.laid.push(Laid { under, count: 0 });
        self.met += 1;
        self.metas.blank(self.ts, self.kept, t).is_some()
        self.metas.facts(self.ts, &mut self.kept.facts, t)
        self.path.pop();
        self.path.push((here, under));
        self.places[home].lets.push(b);
        self.renumbered(s, blank, under)
        self.room -= size;
        sizes: &mut Map<TmId, (u64, bool)>,
        Some(())
        Some(match built == ts.get(node) {
        Some(self.found_at(home, there))
        Some(ty)
        spine.pop();
        st.probe_stack();
        st.probe_stack();
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        super::derived::free_levels(ts, ty, depth + under, &mut |level| {
        super::derived::free_levels_once_shown(
        t: TmId,
        termmap::map_nodes(ts, s, t, under, false, &mut |s, under, node| {
        termmap::map_nodes_of_a_graph(ts, s, t, false, &mut |_, under, node| {
        termmap::map_nodes_of_a_graph(ts, s, t, false, &mut |_, within, node| {
        Tm::App(head, _) | Tm::Proj(head, _) | Tm::OutS(head) => Some(head),
        Tm::ExtApp(run) => Some(ts.arg(run, 0)),
        ts: &'t Terms,
        ts: &Terms,
        ty: TmId,
        under: u32,
        use antt_text::print::{free_indices, holds};
        while let Some((node, parts_done)) = work.pop() {
        while let Some(next) = head(self.ts, at) {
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
        } else {
        })
        })
        })
        })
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
    #[cfg(test)]
    ) -> Option<(Option<TmId>, Vec<usize>)> {
    ) -> Option<TmId> {
    ) -> Option<TmId> {
    ) -> TmId {
    /// [`Facts`] of `t`. Each node of its graph is looked at once, in stack that does not grow with the term, and no step is counted.
    /// [`MetaCxt::zonked_size`]'s
    /// [`Place::under`]
    /// `assumes`: [`Place::assumes`].
    /// `body`, the body of a λ. It is a place for a `let` unless it is a λ again: the printer knows the case of an `elim` by the run of λs that binds
    /// `None`: nothing is bound, and `t` is printed as it is.
    /// `t` at a place where `lets` are bound: the `let`s, and `t` under them.
    /// `t`, a part of the shown term under `under` of its binders.
    /// `t`, a term of the shown term's own numbering under `under` of its binders, as it stands among the `let`s that are laid around it. In a type, each
    /// `t`, which stands under `by` binders that it does not name, as a term of the place outside them. A part without a free variable is not entered, and a
    /// `t`, which stands under `under` binders of the shown term where a `let` may stand: the term's root, a function type's codomain, a λ's or a `let`'s body, a field's type.
    /// `ty`, the type of `b`, with a mark for each blank in it, and those blanks. `None`: it cannot be written at the place of `b`, or one of them cannot be
    /// a blank by its place and its tree there
    /// a longer blank is a projection from it
    /// a longer blank is this one at such variables
    /// A place of the blank `blank`, under `under` binders of the shown term. The first walk counts it, also for the shorter blanks. The second gives the variable
    /// a place where a `let` may stand lies in it
    /// A walk would have entered more than it may. From then on it enters nothing, what it gives is not used, and nothing is bound.
    /// an open metavariable stands in it
    /// at how many places of the shown term it stands; a longer blank that is this one at variables of the term's own binders counts as one
    /// beneath it, and would spend at each what the goals' own types need.
    /// binders of all the variables of `φ`: what holds on a face alone decides no blank that may mention them. Nor if it holds a proof, or `φ` a symbol under which definitions unfold.
    /// bound.
    /// Enters the `let` of `b`, which can be bound, at its place, after those of the blanks that its type holds.
    /// first arguments for the telescope's variables; then, for each argument beyond them, the codomain at it, for a path application the family at its dimensions, for a
    /// for such a term, after the first walk: the task's count of steps at which its grant is spent ([`Kept::granted`])
    /// how many arguments a data type's eliminator takes before what it eliminates
    /// how many binders of the term stand around it
    /// how many have been written so far
    /// How many nodes the types of the `let`s may still have. At first: what the term's tree leaves of the bound, or for a term whose tree is past it, what the first
    /// how many nodes the walk in hand may still enter
    /// How many of the `under` binders that stand around `t`, counted from the outermost, must stand around it: up to the innermost that it names. Each node
    /// how many places this walk has met
    /// how many variables it has
    /// is entered once for each number of binders that it is met under: what is built is as shared as `t`.
    /// it is an open metavariable under applications, path applications, projections and `out_s` alone: which, and under how many applications
    /// it is eliminated at one of them
    /// It is plainly a type with a face: a proof's type, a cubical subtype, a function type with one of them on either side, or a `let` around one.
    /// it is the `A` of `[ φ ] → A`: `φ`
    /// its `let` is entered at its place
    /// its fields and hypotheses, and with a `let` inside the run it writes the eliminator in the kernel's form, which antt does not read.
    /// its type as a term of that place, with a mark for each blank in it ([`MARK`])
    /// mark gives way to its blank's variable. A part that names nothing from outside the innermost of those `let`s is not entered, and a node of the graph
    /// node of the graph is entered once for each number of binders that it is met under.
    /// of a definition that unfolds everywhere or a declared record, which is listed as read, if it binds so many arguments: its body under them, or its fields as a record type
    /// Of a node with no place in it, by the binders and the place around it: how often the first walk has entered it, and what the second has made of it.
    /// of its `let`, if it has one, or the rest of its spine on the variable of a shorter one's.
    /// of the graph of `t` is looked at once for each number of binders that it is met under, and counts as entered.
    /// of those, the ones that assume a cofibration, by their positions in `path`
    /// of those, the ones with `let`s
    /// one more than its greatest free index; 0: it has no free variable
    /// projection the field's type, and for an `out_s` the base. `None`: it may have more than `room` nodes, or it is not written so, nor unfolds to that. The first is looked at before each pass
    /// read-back left out.
    /// Something stands in it that the rule does not treat: a metavariable that is solved, so the term was not filled in, or the mark of a part that a
    /// such a term is left as it is, at no cost. So what those terms can add to a declaration's steps is bounded, however many its goals are.
    /// Test hook: the most nodes that a walk enters.
    /// than the greatest index of the variables that were taken off since.
    /// that builds something. For what lies beyond the first arguments that is so only if `past_the_bound`, that is, if the shown term's tree is past the rule's bound.
    /// the blank as a term of that place
    /// The blank that `blank` is, under `under` binders of the shown term, at the outermost place around it where it is in scope. `None`: there is no such place.
    /// The blank that `there` is, a term of the place `home`.
    /// the blanks that are bound here, in the order of their `let`s
    /// the blanks that its type holds
    /// the levels of the term's own `let`s around the part in hand
    /// The metavariable of `t`, if `t` is a blank: an open metavariable applied to its own context at least.
    /// The module's rule, applied to `t`, a term of a goal's record over the context `over`, with what is solved filled in.
    /// the nearest such place around it
    /// the place where its `let` would stand
    /// the places around the part in hand, outermost first, each with [`Place::under`]
    /// The rule's work on `t` after the first walk.
    /// the shorter blanks that may be bound in its place ([`Binding::shorter`])
    /// The shorter blanks that may be bound in the place of `blank`, which stands under `under` binders of the shown term, the longest first: what it projects from; and it, or one of
    /// the shown term's tree has more nodes than the bound
    /// The type of the blank `blank`, a term on the open `m`: what the closed type of `m` ends in below its telescope, or below as much of it as the blank has arguments for, filled in, with the blank's
    /// The variable of the `let` of `b`, under `under` binders of the shown term.
    /// those, without its last arguments, if these are different variables of the term's own binders, but for `let`s'. With each: whether a projection was taken off, and one more
    /// walk has left.
    /// What [`Self::part`] makes of `node`; `None`: it goes on into its parts.
    /// What the rule may still spend, in this task, on the terms whose trees are past its bound: steps, and the nodes that a walk without steps enters. Once it is spent
    /// Where the `let` of `blank` stands: at `outermost`, or beneath a hypothesis `[ φ ] →` among the places `inside` it, the outermost first. It stands above one only outside the
    /// Whether `b` can be bound: it has a type that can be written at its place, and so has each blank in that type.
    /// Whether a term whose tree is past the rule's bound is gone into, at the cost of the task's grant ([`Kept::granted`]). Not a line's value: one value is a line of every goal
    /// whether a term, scoped at the depth that is handed over, printed bare reads as the display would show it (`Elab::reads_bare`)
    /// Whether a walk has given out, or the task's grant for terms past the bound is spent ([`Kept::granted`]), which counts as that.
    /// Whether a zonk leaves `m` as it is.
    /// whether it can be bound, once that has been looked into. (While it is looked into: no, so a type that comes back to its own blank cannot.)
    /// Whether its variable stands only at places that tell its type.
    /// whether no text can write the variable at a level (`antt_text::copy::Variables::cannot_be_written`)
    /// Whether the rule asks for `b` to be bound, and it can be.
    /// Whether the walk in hand may enter `nodes` more ([`Self::left`]), which then count as entered.
    /// while the term is built anew inside its `let`: which entry of [`Binding::laid`], and which of that entry's `let`s
    /// Works out [`Blank::ty`] and [`Blank::needs`] of `b`. `None`: it cannot be bound.
    again: Map<(TmId, u32, usize), (u8, Option<TmId>)>,
    applied: bool,
    around: Option<usize>,
    assumes: Option<TmId>,
    assuming: Vec<usize>,
    blanks: Vec<Blank>,
    building: bool,
    can_be_bound: Option<bool>,
    count: u32,
    defined: Vec<u32>,
    eliminated: bool,
    entered: bool,
    facts: Map<TmId, Facts>,
    fn binders_named(&mut self, t: TmId, under: u32) -> u32 {
    fn blank(&self, ts: &Terms, kept: &mut Kept<'_>, t: TmId) -> Option<MetaId> {
    fn bound(&mut self, st: &mut Reader<'_, '_>, t: TmId, most: u64) -> Option<TmId> {
    fn can_be_bound(&mut self, st: &mut Reader<'_, '_>, b: usize) -> bool {
    fn enter(&mut self, st: &mut Reader<'_, '_>, b: usize) {
    fn enters(&mut self, nodes: u64) -> bool {
    fn facts(&mut self, t: TmId) -> Facts {
    fn facts(&self, ts: &Terms, known: &mut Map<TmId, Facts>, t: TmId) -> Facts {
    fn found<S: Steps>(&mut self, s: &mut S, blank: TmId, under: u32) -> Option<usize> {
    fn found_at(&mut self, home: usize, there: TmId) -> usize {
    fn home(&self, outermost: usize, inside: impl Iterator<Item = usize>, blank: TmId) -> usize {
    fn is_a_blank(&mut self, t: TmId) -> bool {
    fn is_bound(&mut self, st: &mut Reader<'_, '_>, b: usize) -> bool {
    fn is_spent(&mut self, st: &Reader<'_, '_>) -> bool {
    fn is_told(&self) -> bool {
    fn lowered<S: Steps>(&mut self, s: &mut S, t: TmId, by: u32) -> TmId {
    fn marked(
    fn met_a_blank<S: Steps>(
    fn node<S: Steps>(&mut self, s: &mut S, node: TmId, under: u32) -> Option<TmId> {
    fn part<S: Steps>(&mut self, s: &mut S, t: TmId, under: u32) -> TmId {
    fn place<S: Steps>(&mut self, s: &mut S, t: TmId, under: u32, assumes: Option<TmId>) -> TmId {
    fn renumbered<S: Steps>(&mut self, s: &mut S, t: TmId, under: u32) -> TmId {
    fn shorter(&self, blank: TmId, under: u32) -> Vec<(TmId, bool, u32)> {
    fn stays_in_a_zonk(&self, m: MetaId) -> bool {
    fn type_of_a_blank(
    fn typed(&mut self, st: &mut Reader<'_, '_>, b: usize) -> Option<()> {
    fn under_a_lambda<S: Steps>(&mut self, s: &mut S, body: TmId, under: u32) -> TmId {
    fn under_lets<S: Steps>(&mut self, s: &mut S, t: TmId, under: u32, lets: &[usize]) -> TmId {
    fn variable_of(&self, b: usize, under: u32) -> TmId {
    found: Map<(usize, TreeDigest), usize>,
    free: u32,
    from: Vec<usize>,
    gave_out: bool,
    granted: u64,
    has_a_place: bool,
    home: usize,
    if let Some(most) = MOST_ENTERED.get() {
    kept: &'k mut Kept<'t>,
    laid: Option<(usize, u32)>,
    laid: Vec<Laid>,
    left: u64,
    let (mut at, mut given) = (ty, Vec::new());
    let (Tm::Def(_, levels) | Tm::RecordTy(_, levels)) = ts.get(at) else {
    let levels: Vec<_> = (0..levels.len()).map(|k| ts.level_arg(levels, k)).collect();
    let mut given = 0;
    let under = (over.under_its_binders)(at, given.len())?;
    let under = termmap::at_levels(ts, st, under, &levels);
    lets: Vec<usize>,
    m: MetaId,
    match ts.get(t) {
    matches!(ts.get(f), Tm::Elim(sort, _) if (over.eliminated_after)(sort) == Some(given))
    met: usize,
    metas: &'a MetaCxt,
    needs: Vec<usize>,
    open: bool,
    over: &'a Context<'a>,
    past_the_bound: bool,
    path: Vec<(usize, u32)>,
    places: u32,
    places: Vec<Place>,
    projected: bool,
    pub(crate) cannot_be_written: &'a dyn Fn(u32) -> bool,
    pub(crate) depth: u32,
    pub(crate) eliminated_after: &'a dyn Fn(SortRef) -> Option<usize>,
    pub(crate) fn blanks_bound_once<'t>(
    pub(crate) fn over(ts: &'t Terms) -> Kept<'t> {
    pub(crate) past_the_bound: bool,
    pub(crate) reads_bare: &'a dyn Fn(TmId, u32) -> bool,
    pub(crate) sizes: Map<TmId, (u64, bool)>,
    pub(crate) static MOST_ENTERED: std::cell::Cell<Option<u64>> = const { std::cell::Cell::new(None) };
    pub(crate) under_its_binders: &'a dyn Fn(TmId, usize) -> Option<TmId>,
    room: u64,
    Some(termmap::instantiate(ts, st, under, &given))
    spine: Option<(MetaId, u32)>,
    super::SHOWN_STEPS
    there: TmId,
    trees: Walk<'t>,
    ts: &'t Terms,
    ty: Option<TmId>,
    under: u32,
    under: u32,
    unfit: bool,
    until: Option<u64>,
    while let Tm::App(head, _) = ts.get(f) {
    while let Tm::App(head, argument) = ts.get(at) {
    with_a_face: bool,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[cfg(test)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!   `?0 k n` and `?0 k (suc n)` are two blanks, and so are `(?0 k).0` and `(?0 k).1`. What a blank is applied to is not looked into.
//!   bare; but not for a variable that is projected from or eliminated, which needs its type.
//!   function, and they are written `b x`. So `?0 k x` in two fields after `x` is one blank.
//!   metavariable's context it does not unfold to a function type, an extension type, a subtype or a record type), has a face, or is needed and cannot be written; and where no
//!   of that one, and is written `b.0`. The places are the term's, also those in a part that the print leaves out.
//!   one tree there. Where a blank ends in different variables of the term's own binders, the blank without them has a place there too: if it has two, it is bound, as a
//!   place lies between the blank and a binder that it names otherwise (a cubical form's).
//!   shape. It leaves out each `let` whose variable it does not show, and writes `_` for a `T` that holds a mark and is not needed (`antt_text::show`). The term without the `let`s is kept beside the one with them, and where
//!   their variables. `T` is left to antt, `_`, if one of them stands nowhere else or cannot be bound, or if `T` names a variable that no text can write there or does not read
//!   they are printed the text with the `let`s is taken only if it is no worse to paste than the other ([`super::Bound`]).
//!   under the binder of a function type or a `let`, under the last λ of a run of λs, or at a field's type in a record type or a `×`. Two places are places of one blank if they are
//! - `T` is what the metavariable's closed type ends in, along the spine. The blanks that `T` holds are bound first, each at its own outermost place, and `T` names
//! - A BLANK is an open metavariable with its whole spine of arguments, path applications and projections, since that is what antt's reader takes for one `_`:
//! - A blank that cannot be bound is printed as it is, `?N x̄`, at each of its places. That is so where `T` cannot be had (it is too large; beyond the
//! - It is bound if it stands at two places or more, or is what an `elim` eliminates. A projection from a blank that also stands by itself counts as a place
//! - The `let` stands at the outermost place where all that the blank is applied to is in scope, but above a hypothesis `[ φ ] →` only outside the binders of all its variables: at the term's root,
//! - What the printer makes of a term is not seen here: it leaves an implicit argument out, marks an item that cannot be named, knows an `elim` by its
//! [`super::SHOWN_STEPS`] nodes is gone through whole. Of a larger one each walk may enter that many nodes, and a walk that would enter more binds nothing. What is asked of
//! `let`s. A part that holds one is gone over as a tree if it has a place for a `let`, and else twice at most. All that the rule spends in one task on terms past the bound comes out of one grant ([`Kept::granted`]).
//! a node alone is asked once ([`Kept`]). The first walk enters only parts in which an open metavariable stands, and counts no step. The types of the `let`s may
//! An open metavariable that a goal shows at two places or more, or that an `elim` eliminates, is bound ONCE by a typed `let` (spec §7.2, "A blank is
//! antt prints an open metavariable as `?N x̄` and reads that text as `_`. So one blank that is shown at two places
//! blank stands once, at a place where its type is written: `let b : T = ?N x̄ in G[b]`. That adds nothing to what antt reads.
//! bound once").
//! each face's value). No term that is put to the kernel, no verdict and no hash moves.
//! FOR PRINT ALONE, as [`MetaCxt::zonk_to_show`] is: it is applied when the task ends, to the terms of a goal's record that are printed again (the goal, each line's type and value,
//! have together, as trees, what the term's tree leaves of the bound, or what the first walk leaves if the tree is past it. Of a term past the bound, all that goes into a type
//! is measured before the type is built. Only a term in which something is bound is walked again and built anew, at a step for each node that is visited. A part that holds no
//! is read as two blanks, which nothing holds together, and `elim (?N x̄) as …` is refused as `elim _ as …` is. Bound by a `let`, the
//! open metavariable is gone over as a graph, each node once for each number of binders that it is met under, and is not entered at all if it names nothing from outside the
//! THE RULE ([`MetaCxt::blanks_bound_once`]).
//! WHAT IT COSTS. A term is a graph whose tree can be far larger, and what is large in it may be printed short. A term whose tree has at most
/// A place of the shown term where a `let` may stand.
/// In a blank's type, the variable of index `MARK + b` stands for the blank `b`, under however many binders: no term has so many variables.
/// One application of the rule to one shown term. The term is walked twice by the same functions, so that its places get the same numbers: first to find
/// records of a task's goals.
/// The `let`s that stand at one place around the part that is being built.
/// the blanks, then, if some are bound, to build it anew (`building`).
/// The rule's bound: how many nodes a tree may have that is gone through whole, and how many each walk may enter of a larger one ([`Binding::left`]).
/// What `t` applies, projects from or takes out of a subtype, if it is such a form.
/// What `ty` stands for, if it is a definition that unfolds everywhere or a declared record, at its arguments: the body, or the record type with no name that has the fields.
/// What is asked of a node alone, wherever it stands.
/// What the rule is told of the context that a shown term stands over.
/// What this module has worked out of single nodes. It holds good from one shown term to the next while nothing is solved, so one serves for all the
/// Whether `f` is an eliminator that is applied up to what it eliminates.
const MARK: u32 = u32::MAX / 2;
fn eliminates_next(ts: &Terms, mut f: TmId, over: &Context<'_>) -> bool {
fn head(ts: &Terms, t: TmId) -> Option<TmId> {
fn most_entered() -> u64 {
fn opened(ts: &Terms, st: &mut Reader<'_, '_>, ty: TmId, over: &Context<'_>) -> Option<TmId> {
impl Binding<'_, '_, '_> {
impl Blank {
impl MetaCxt {
impl<'t> Kept<'t> {
pub(crate) struct Context<'a> {
pub(crate) struct Kept<'t> {
struct Binding<'a, 'k, 't> {
struct Blank {
struct Facts {
struct Laid {
struct Place {
thread_local! {
use antt_terms::quote::LEFT_OUT;
use antt_terms::syntax::{Ix, MetaId, SortRef, Terms, Tm, TmId};
use crate::elab::shows::kcx::*;
use crate::fillings::tree::{TreeDigest, Walk, unrenamed};
use crate::hash::Map;
use super::meta::MetaCxt;
use super::termmap::{self, Steps};
use super::unify::ByNumber;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
