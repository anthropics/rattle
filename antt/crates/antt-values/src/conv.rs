
































































































































































































                            .under_each(faces, [ty, a, b], |m, [ty, a, b]| m.eq_at(cx, ty, a, b)),
                            Differs => return Done(false),
                            Differs => return Done(false),
                            Holds => {}
                            Holds => {}
                            it
                            it => (it == Reads::AtMostOne).then_some(it),
                            let end = self.sp + k;
                            let it = self.raise(full, t);
                            m.app(a, Val::STAR),
                            m.app(b, Val::STAR),
                            m.pi_cod(ty, Val::STAR),
                            part(cx, p, self.entry_type(b, FIELDS, k, |_, j| earlier[j]));
                            Reads::One => Some(all),
                            self.raise_sp(end);
                            unheld.remove(i);
                            Waits => unheld.push(k),
                            Waits => unheld.push(k),
                        && self
                        && self.under_each(face, [ty, a, b], |m, [ty, a, b]| m.eq_at(cx, ty, a, b)),
                        );
                        .iter()
                        .position(|c| self.subst(c, s) == Val::TOP);
                        .put(ty, way, if one { Val::TOP } else { Val::BOT });
                        .step_by(2)
                        .units
                        [env, other] = [(env, t), (other, u)].map(|(full, t)| {
                        _ => Reads::AtMostOne,
                        _ => true,
                        _ => unreachable!("cases"),
                        break;
                        continue;
                        earlier.push(self.bound(&mut cx, p));
                        Entry::Cof => self.equivalent(x, y),
                        Entry::Dim => false,
                        Entry::Var => self.eq_by(cx, How::Place(a, b, level), x, y),
                        false
                        false => met,
                        if !self.names_one(field, (0, k), &places) {
                        if tried(self, i) {
                        it => all = it,
                        it.0 < base || matches!(it.1, Cut::All | Cut::Dear | Cut::Long)
                        let (cod, a, b) = (
                        let [a, b] = both.map(|pi| m.pi_cod(pi, Val::STAR));
                        let cod = self.pi_cod(there, Val::STAR);
                        let dom2 = self.eval(other, dom2);
                        let id = BlankId(self.aux(v));
                        let id = BlankId(self.aux(x));
                        let p = self.entry_type(a, FIELDS, k, |_, j| earlier[j]);
                        let q = self.entry_type(b, FIELDS, k, |_, j| earlier[j]);
                        let there = self.subst(ty, s);
                        let x = self.bound(&mut cx, dom);
                        m.eq(cx, SORT, a, b)
                        m.eq_at(cx, cod, a, b)
                        match self.place(Cx { ahead: true, ..cx }, SORT, dom, dom2) {
                        match self.place(Cx { ahead: true, ..cx }, SORT, p, q) {
                        match self.reads(cx, cod) {
                        Node::Elim(d, ..) => d.0,
                        None
                        part(cx, self.pi_cod(a, x), self.pi_cod(b, x));
                        passed = passed.or(Some(k));
                        places.push(k);
                        Reads::AtMostOne if all != Reads::One => {}
                        Reads::One => {}
                        Reads::Other if matches!(all, Reads::Open(_)) => {}
                        return Done(false);
                        return self.by_this_type(j, ty);
                        return true;
                        self.assert_kind(cases, |it| it == Kind::ElimPart);
                        self.aux(cases)
                        self.is_wanted(id) || self.is_an_alias(id)
                        self.write_applied(id, dom);
                        true => now,
                        unheld.push(k);
                        unheld.push(k);
                        untried.remove(i);
                        Val::BOT => Reads::One,
                        Val::TOP => Reads::Yes,
                        wait = Wait::Whole;
                        wait = Wait::Whole;
                        }
                        }
                        }
                        }
                        }
                        });
                    && !(solves && self.leaves(it, ty))
                    && (j.cx.flex || j.a.neutral() || j.b.neutral())
                    && (passed.is_empty() || !rests(m))
                    && equal(m, &|m| m.type_of_place(a, l), x, y)
                    && let Some(no) = self.refuted(j, from)
                    && self.cover(cx, x.get(0), x.from(1).to(2), y.from(1).to(2), false),
                    (env, t) = (self.bind(env, x), cod);
                    (env.top, other.top, t, u, k) = (env.top + 1, other.top + 1, cod, cod2, k + 1);
                    (follows.into_iter()).for_each(|it| self.remember(it, true, EMPTY));
                    (self.plain_pi(t), self.plain_pi(u))
                    *rest = ((at, at), self.text_in(ty));
                    ..goal
                    ..goal
                    ..goal
                    .any(|&v| self.parts(v).from(1).iter().any(blank))
                    .find(|v| v.neutral())
                    .into_iter()
                    .into_iter()
                    .is_some_and(|(_, f, g)| self.known_equal(f, g).is_some());
                    .iter()
                    .map(|(on, now, met)| if on.is_some() { now } else { met });
                    .map(|it| it.map_or_else(On::Level, On::Blank)),
                    .map(|it| it.map_or_else(On::Level, On::Blank));
                    .map(|u| c.force(u).as_universe());
                    .map(|v| c.type_of(v))
                    .map(|v| self.open(v))
                    // (a blank that is not given the element takes what stands against it)
                    // (one of them may be a blank)
                    _ => Holds,
                    _ => start,
                    _ => x.meta() && x.tag() == Tag::Cell,
                    _ => {
                    break false;
                    Done(false)
                    Done(false)
                    Done(self.level(cx, Level(l), Level(m)))
                    earlier.push(self.bound(&mut cx, field));
                    earlier.push(self.bound(&mut cx, field));
                    earlier.push(self.bound(&mut cx, p));
                    else {
                    entered
                    failed,
                    false => Done(false),
                    false => Done(false),
                    false => Done(false),
                    false => Done(false),
                    false => self.waits(wait),
                    false => self.waits(wait),
                    false if self.place(cx, SORT, a, b) == Differs => Done(false),
                    for (k, &field) in self.tele(b, FIELDS).iter().enumerate() {
                    given
                    Holds
                    if !names[i].meets(&unheld) {
                    if !self.eq(cx, SORT, dom, other) {
                    if !self.names_one(cod, (0, 1), &[0]) {
                    if all == Reads::Yes {
                    if k >= RUN && k.is_power_of_two() {
                    if let (Some(v), Node::Pi(dom, _)) = (blank, self.terms.node(of)) {
                    if self.conv.cut.is_some_and(|it| {
                    if self.names_one(dom2, (0, k), &unheld) {
                    if self.names_one(field, (0, k), &unheld) {
                    if self.solves_nothing(j) || self.only_element(j.cx.depth, ty).is_some() {
                    if ty.tag() != Tag::Pi {
                    j.looked = true;
                    Kind::Cases => match self.terms.node(self.terms.head_of(self.text_in(cases))) {
                    let (dom, other) = (self.pi_dom(a), self.pi_dom(b));
                    let (mut earlier, mut places) = (Vec::new(), Vec::new());
                    let (on, now) = (self.conv.met[k], self.meter.spent());
                    let (outer, ty) = (m.outer(own, l), m.type_at(own, l));
                    let (ty, args) = self.function(f);
                    let [Some(_), Some((_, cod))] = [a, b].map(|v| self.plain_pi(self.text_in(v)))
                    let body = self.subst(system.get(2 * live.expect("a face holds") + 1), s);
                    let both = [dom, other].map(|it| self.force(it));
                    let cod = self.cheaply(cod);
                    let cod = self.pi_cod(ty, x);
                    let dom = both.into_iter().find(sort).expect("a proof is bound");
                    let dom = self.eval(env, dom);
                    let dom = self.eval(env, dom);
                    let dom = self.pi_dom(a);
                    let each = |all, s| {
                    let end = self.sp + RUN;
                    let entered = self.enter(pi);
                    let face = self.part(dom, 0);
                    let face = self.part(dom, 0);
                    let family = self.cheaply(family);
                    let family = self.family(ty, dims);
                    let field = self.cheaply(field);
                    let field = self.entry_type(ty, FIELDS, k, |_, j| earlier[j]);
                    let field = self.entry_type(ty, FIELDS, k, |_, j| earlier[j]);
                    let fields = self.mk_tuple(fields);
                    let fields = Vec::from_iter(labels.iter().map(|&l| self.proj(v, l)));
                    let goal = self.conv.goals.pop().expect("a goal");
                    let live = system
                    let mut clauses = self.clauses(self.part(dom, 0));
                    let on = (known.0 >> 1).checked_sub(1);
                    let own = pair.and_then(|j| Some((j.cx, m.type_of_pair(j)?)));
                    let p = self.entry_type(a, FIELDS, k, |_, j| earlier[j]);
                    let sort = self.app(c.get(2), r);
                    let sort = self.force(sort);
                    let sort = |&it: &Val| self.kind_of(it) == Some(Kind::ProofSort);
                    let ty = m.folded_reading(&crate::read::Ren::bare(outer), ty, Val::NONE);
                    let ty = self.along(ty, args.to(at), false);
                    let ty = self.force(ty);
                    let ty = self.later(env, ty);
                    let ty = self.type_of(v.get(0));
                    let x = self.bound(&mut cx, dom);
                    let x = self.bound(&mut cx, dom);
                    let x = self.bound(&mut cx, dom);
                    m.names_one(ty, (0, l as usize), &passed)
                    m.uncover(v)
                    match self.reads(cx, field) {
                    Next(j)
                    Next(j)
                    None => self.type_of_place(a, level),
                    now
                    own.is_some_and(|(cx, ty)| m.reads(cx, ty) == Reads::AtMostOne)
                    part(cx, dom, self.pi_dom(b));
                    passed.extend((x != y).then_some(l as usize));
                    Reads::AtMostOne => self.conv.reading.put(ty, way, Val::STAR),
                    Reads::AtMostOne if any || passed.is_some() || free(self) => {
                    Reads::One => self.conv.reading.put(ty, way, Val::BOT),
                    Reads::One | Reads::AtMostOne => Some(Cut::Holds),
                    Reads::Open(b) => self.conv.reading.put(ty, now, Val::nat(u64::from(b.0) + 1)),
                    Reads::Open(on) => Some(Cut::Stands(on)),
                    Reads::Other => self.conv.reading.put(ty, now, Val::nat(0)),
                    Reads::Other => Some(Cut::Eta),
                    Reads::Yes => None,
                    Reads::Yes => self.conv.reading.put(ty, way, Val::TOP),
                    return clauses.try_fold(Reads::One, each).unwrap_or(Reads::Other);
                    return Done(false);
                    return Done(false);
                    return Done(false);
                    return Done(false);
                    return Done(false);
                    return Done(false);
                    return Done(p == q);
                    return Done(self.under_each(face, [a, b], |m, both| {
                    return Done(self.under_each(face, [ty, a, b], |m, [ty, a, b]| {
                    return found;
                    return known == Val::TOP;
                    return match known {
                    return Next(j);
                    return None;
                    return of;
                    return on.map_or(Reads::Other, |b| Reads::Open(BlankId(b as u32)));
                    return Reads::One;
                    return self.after(j, false, |m| [m.force(a), m.force(b)]);
                    return self.by_this_type(j, ty);
                    return self.left();
                    return self.levels_may_meet(levels(self, a), levels(self, b));
                    return self.must_wait(j, from, LEVELS_APART);
                    return self.names_one(dom, (base, at), places);
                    return self.waits(Wait::Whole);
                    return Some(Done(false));
                    return true;
                    return true;
                    self.app(body, arg)
                    self.assert_kind(sort, |it| crate::cube::SORTS.contains(&it));
                    self.by_its_type(it);
                    self.clauses(self.part(dom, 0)).len() == 0
                    self.conv
                    self.conv(depth, ty, x, y)
                    self.conv.apart.put(j.a, j.b, no);
                    self.conv.cut = Some((self.conv.looked, Cut::Holds));
                    self.conv.cut = Some(passed.map_or((k, cut), |first| (first, Cut::Holds)));
                    self.conv.fewer_goals();
                    self.conv.goals.last_mut().expect("a goal").then = Then::Nothing;
                    self.conv.goals.truncate(base);
                    self.conv.no.put(j.a, j.b, no);
                    self.conv.unheld.clear();
                    self.conv.unheld.clear();
                    self.entries_equal(cx, ty, crate::cube::INDICES, x.from(4), y.from(4), |_| {
                    self.eq_at(cx, p(2), x, y)
                    self.eq_at(cx, p(3), x, y)
                    self.every_open(v, &mut Default::default(), &mut open);
                    self.force(ty)
                    self.has_one_element(cx, cod, formers)
                    self.has_one_element(cx, family, formers)
                    self.has_one_element(cx, field, formers)
                    self.host.calls_have_met(j.cx.depth, [a, b]);
                    self.lacks(on, now);
                    self.meter.spent().saturating_add(worth),
                    self.parts(fields)
                    self.places_in(dom, k)
                    self.raise_sp(end);
                    self.settle(goal, answer)
                    self.slot(env.top).set(x.0);
                    self.slot(other.top).set(x.0);
                    self.was_judged([ty, a, b]);
                    Some((_, Cut::All)) => Differs,
                    Some(Kind::Blank) => {
                    Some(neutral) => self.type_of(neutral),
                    sort
                    Tag::Lam => self.apps(start, x.from(4).iter()),
                    then,
                    then: Then::Nothing,
                    then: Then::Nothing,
                    true => Done(true),
                    true => judge(cx, SORT, a, b),
                    true => self.arguments(cx, a, b, 1, x.len() - 1),
                    true => self.fields(cx, j.ty, crate::globals::ConId(self.aux(a)), x, y),
                    true => self.must_wait(j, from, TYPE_NOT_KNOWN),
                    true => self.next(cx, How::Given(whole), x.get(3), y.get(3)),
                    ty = cod;
                    unheld.add(k);
                    v
                    waits.add(k);
                    worth.saturating_mul(2),
                    x.from(1).to(2).same(y.from(1).to(2)) && self.eq(cx, SORT, x.get(3), y.get(3));
                    |now: Val, met: Val| match cx.dry || met.meta() || now.tag() != Tag::Rec {
                    || !self.levels(cx, l, m)
                    || front(self, p) != front(self, q)
                    || match self.entry_at(own, level) {
                    || self.plain_pi(self.text_in(b)).is_none()
                    }
                    }
                    }
                    }
                    }
                    }
                    }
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
                    }) =>
                    }));
                    }));
                    });
                    },
                    };
                    };
                    };
                    };
                !self.is_open(on)
                && !j.cx.dry
                && (self.applied_fields(j))
                && let Some(step) = self.forced_places(j)
                && self.within(GLANCE, |m| (0..xs.len()).all(|k| each(m, k))) == Some(true);
                (_, known) => known,
                (Err(ty), true) => return judge(cx, ty, x, y),
                (how, Val::NONE) => self.folded(how),
                (j.cx.since, j.cx.tries) = (self.moves(), TRIES);
                (Ok(how), true) => return self.next(cx, how, x, y),
                (self.conv.goals).push(Goal {
                (self.conv.walk.1, self.conv.long.1) = (until, until);
                (Some((Imm::Type, l)), Some((Imm::Type, m))) => {
                (Some(_), _) => self.step(v),
                )
                )
                );
                *met = if self.keeps_its_type(given) {
                .all(|&on| self.is_open(on));
                .extend(on.into_iter().flatten().map(On::Blank));
                .for_each(|part| self.keep_whole(part, room));
                .for_each(|v| self.every_open(v, &mut seen, &mut open));
                .into_iter()
                .into_iter()
                .iter()
                .iter()
                .map(|it| it.map_or_else(On::Level, On::Blank));
                .met
                // (a side may come to a blank, which takes the other whole)
                // (a solution may leave a field one element)
                // (of a long chain, the front)
                // (η would go through the same fields, in the same order)
                // as many variables as the type's text binds in a row
                // two frames, each with room for a run of variables, which is doubled when it is full
                [first, second]
                [j.a, j.b] = [(on[0], j.a, j.met[0]), (on[1], j.b, j.met[1])]
                [j.a, j.b] = forms;
                [second, first]
                [Some(Kind::Pi), Some(Kind::Pi)] => {
                [Some(Kind::RecTy), Some(Kind::RecTy)] if self.labels(a) == self.labels(b) => {
                _ => BitSet::first(k),
                _ => break,
                _ => Done(false),
                _ => j.looked = true,
                _ => {
                _ => {}
                _ => {}
                _ => {}
                _ if !is_frame(kind) || self.take_nothing([a, b]) => return true,
                _ if a.stuck() && b.stuck() => found.push(Judgment { a, b, ..j }),
                _ if self.has_one_element(j.cx, ty, &mut { FORMERS }) => {
                _ if self.header(a) != self.header(b) => return false,
                a,
                all
                answer != Differs
                b,
                break;
                break;
                c.names_one(entry, (0, k), unheld)
                continue;
                continue;
                continue;
                continue;
                continue;
                depth,
                Differs => {
                Differs => {
                Differs if self.conv.cut.is_some() => {}
                Done(
                Done(
                Done(_)
                Done(_) if let Some((at, cut)) = self.conv.cut.take() => self.cut_at(at, cut),
                Done(answer) => {
                Done(answer) if self.conv.goals.len() == base => break answer,
                Done(cap && self.cover(cx, Val::NONE, x.from(4), y.from(4), true))
                Done(false)
                Done(false)
                Done(false)
                Done(self.cover(cx, p.get(0), p.from(1).to(2), q.from(1).to(2), false))
                Done(self.eq(cx, SORT, family, other) && self.cover(cx, family, p, q, false))
                env = self.bind(env, x);
                equal(m, &dom, xs.get(k), ys.get(k))
                Err(ty) => self.place(Cx { ahead, ..cx }, ty, x, y),
                false => return false,
                false if self.open_in(v) == Open::Nothing => {}
                for (k, &field) in self.tele(b, FIELDS).iter().enumerate() {
                for i in names[k].and(&untried).iter() {
                for k in (from.met as usize..self.conv.met.len()).filter(|_| open) {
                for k in 0..self.tele(ty, FIELDS).len() {
                for v in [a, b] {
                H::types_first(self, judgment(cx, SORT, a, b));
                Holds => {
                Holds => {}
                if !H::keeps(self, j) {
                if !matches!(self.terms.node(self.text_in(b)), Node::Ext(n, ..) if n as usize == dims.len())
                if !self.holds(params) {
                if !x.to(2).same(y.to(2))
                if *formers > 0 && !ty.meta() || one {
                if [a, b]
                if [p, q].map(|ty| self.kind_of(ty)) != [Some(Kind::Sub); 2] {
                if fold && levels {
                if labels.is_empty() || stuck && self.has_one_element(cx, ty, &mut { u32::MAX }) {
                if let found @ Some(_) = next.and_then(among) {
                if let Some(cut) = cut {
                if let Some(known) = self.conv.reading.recall(ty, now) {
                if let Some(known) = self.conv.reading.recall(ty, way) {
                if let Some(known) = self.conv.units.recall(ty, way) {
                if let Some(no) = self.refuted(j, from) {
                if m.kind(v) == Kind::Thunk {
                if of == Val::NONE || of.neutral() {
                if open && self.caught_up(from) {
                if self.conv.cut.is_some() {
                if self.has_one_element(it.cx, ty, &mut { FORMERS })
                if self.host.is_last() && !self.place_behind(cx, [head, x, y]) {
                if self.kind_of(dom) == Some(Kind::ProofSort) {
                if self.kind_of(dom) == Some(Kind::ProofSort) {
                if self.kind_of(dom) == Some(Kind::ProofSort) {
                if self.names_one(u, (0, k), &unheld) {
                if self.plain_pi(self.text_in(a)).is_none()
                if Self::live(faces).is_some() {
                if work >= WORTH[1]
                if x == y || !named(l) {
                it.met[k] = f(self, met);
                j.b
                j.cx.leave = false;
                j.cx.stops |= fold;
                j.cx.tries = j.cx.tries.saturating_sub(1);
                j.wait = 2 * j.layers + 1;
                judge(Cx { dry: true, ..cx }, SORT, x.get(0), y.get(0))
                k >= front && k - front < count && unheld.binary_search(&(k - front)).is_err()
                Kind::Cap => {}
                Kind::Cap | Kind::StuckHCom | Kind::HCom if kind != self.kind(b) => return false,
                Kind::Rigid | Kind::Call | Kind::Op => {
                Kind::StuckHCom | Kind::HCom => return true,
                l == m || self.terms.level_scope(l).max(self.terms.level_scope(m)) > FIRST_BLANK
                l.zip(m).is_none_or(|(l, m)| c.level(cx, l, m))
                let ((_, x, r), (_, y, s)) = (self.path_parts(a), self.path_parts(b));
                let (a, b) = (self.eval(env, t), self.eval(other, u));
                let (a, b) = (self.out_s(a), self.out_s(b));
                let (family, other) = (self.family(a, dims), self.family(b, dims));
                let (l, m) = (self.solved_level(l), self.solved_level(m));
                let (mut earlier, mut all) = (Vec::new(), Reads::One);
                let (mut earlier, mut unheld, mut wait) = (Vec::new(), Vec::new(), Wait::Parts);
                let (mut env, mut t) = self.enter(ty);
                let (mut unheld, mut wait, mut k) = (Vec::new(), Wait::Parts, 0);
                let (p, tubes) = (|k| parts.get(k), parts.from(4));
                let (ty, args) = self.function(f);
                let [(mut env, mut t), (mut other, mut u)] = [a, b].map(|pi| {
                let [a, a2, e, e2] = [a, a2, e, e2].map(|v| m.app(v, Val::STAR));
                let [a, b] = [a, b].map(|v| self.elim_whole(v, 0));
                let [a, b] = [folded(a, j.met[0]), folded(b, j.met[1])].map(|v| {
                let [faces, _] = self.phi_n(tubes);
                let [l, m] = [a, b]
                let [l, m] = [p, q].map(|v| Lenv::of(self.part(v, 0)).levels());
                let [p, q, start] = [(x, z), (y, z), (x, x.get(0))].map(|(c, r)| {
                let [p, q] = [a, b].map(|v| self.boundary(v, dims));
                let [p, q] = [p, q].map(|ty| self.parts(ty));
                let [p, q] = [x, y].map(|v| {
                let [u, v] = [x, y].map(|system| {
                let [x, y] = [a, b].map(|v| self.at_level(self.place_of(v), level));
                let [x, y] = [a, b].map(|v| self.cap(p(0), p(1), p(3), tubes, v));
                let [x, y] = [a, b].map(|v| self.vproj(p(0), p(1), p(2), p(3), v));
                let among = |it| m.long_among(it, [trial, last], &mut seen);
                let answer = self.premise(cx, ty, u, v);
                let base = self.part(ty, 0);
                let blank = |x: Val| match self.kind_of(x) {
                let cap =
                let cases = self.part(v, 1);
                let cod = self.pi_cod(ty, x);
                let cut = match self.reads(it.cx, ty) {
                let cx = self.begin_attempt(j);
                let d = match self.kind(cases) {
                let dims = self.bound_dims(&mut cx, a);
                let dims = self.bound_dims(&mut cx, ty);
                let dims = self.bound_dims(&mut cx, ty);
                let dims = self.bound_dims(&mut cx, ty);
                let dom = self.pi_dom(ty);
                let dom = self.pi_dom(ty);
                let dom = self.pi_dom(ty);
                let dom = |m: &mut Self| m.along(m.part(f, 1), xs.to(k), true);
                let entry = c.tele(ty, which)[k];
                let equiv = m.equiv_type(a, b);
                let face = self.cof_eq(p(0), Val::ZERO);
                let faces = self.boundary(ty, dims);
                let faces = self.boundary(ty, dims);
                let failed = true;
                let family = self.family(ty, dims);
                let family = self.family(ty, dims);
                let family = self.will_make(How::Given(family));
                let fold = open && !j.cx.late;
                let folded =
                let free = |m: &mut Self| {
                let from = env.top;
                let from = self.conv.marks();
                let from = self.conv.marks();
                let front = [self.now(j.cx), Val::nat(self.conv.why.into())];
                let front = |m: &Self, v| (m.aux(v), m.part(v, 1));
                let further = |m: &mut Self| m.conv_ty(depth as usize, a, b);
                let given = self.peek(*met);
                let hide = self.hide_types().into_iter().map(On::Blank);
                let indices =
                let known = self.mk_tuple(front.into_iter().chain(on));
                let labels = self.terms.labels(self.labels(ty));
                let long = work >= SHARE && self.conv.goals.len() < FRONT;
                let marks = passed | self.empty();
                let met = open
                let mut earlier = Vec::new();
                let mut inner = cx;
                let mut open = Vec::new();
                let now = u64::from(self.moves()) << 1 | u64::from(way != ty);
                let now = Val::nat(now);
                let of = self.force(of);
                let of = self.made(of);
                let ok = same(x, y) || {
                let on = self.conv.met[k];
                let on = self.conv.met_since(from);
                let one = (0..self.tele(ty, FIELDS).len()).all(|k| {
                let open = !j.cx.dry && self.conv.met.len() > from.met as usize;
                let p = |k| parts.get(k);
                let params = self.arguments(inner, p, q, 2, self.params(p).len());
                let part = self.part(if held(k) { a } else { b }, k);
                let parts = self.parts(ty);
                let parts = self.parts(ty);
                let passed = u64::from(j.cx.dry && self.conv.passed != from.passed) * PASSED;
                let pi = self.made(pi);
                let rests = |m: &mut Self| {
                let room = (until.saturating_sub(self.meter.spent()), self.deep());
                let solves = it.cx.flex || !it.cx.dry;
                let stuck = a.stuck() && b.stuck();
                let then = if fold { Then::Fold } else { Then::Nothing };
                let ty = self.conv.types_to_make.get(j.ty.0 as usize);
                let ty = self.glance(it.ty);
                let ty = self.glance(ty);
                let ty = self.made(it.ty);
                let ty = self.subst(ty, s);
                let ty = self.will_make(How::Cod(j.ty, xs));
                let ty = self.will_make(How::Given(start));
                let ty = ty(m);
                let ty = ty.map_or(Val::NONE, |it| it.1);
                let until = 2 * self.meter.spent() - began;
                let way = self.way_at(ty);
                let way = self.way_at(ty);
                let whole = match start.tag() {
                let x = self.bound(&mut cx, dom);
                let xs = self.mk_tuple(xs.iter());
                let xs = self.parts(xs);
                let xs = self.pushed(from);
                let z = self.bound(&mut inner, Val::INTERVAL);
                m.conv(depth as usize, ty, x, y)
                m.entry_at(own, l) == Entry::Var
                m.eq(cx, SORT, a, a2) && m.eq_at(cx, equiv, e, e2)
                m.force(second)
                match !cx.dry {
                match [x, y]
                match all {
                match self.aux(a) == self.aux(b) && r.same(s) {
                match self.conv.cut.take() {
                match self.holds(indices) {
                match self.levels(cx, Lenv::of(x.get(0)).levels(), Lenv::of(y.get(0)).levels()) {
                match unheld.is_empty() {
                match unheld.is_empty() {
                next = m.within_or_unfinished(trial / 8, further).err()?;
                Next(j) => self.take_up(j, std::mem::take(&mut first)),
                Node::Pi(dom, cod) => {
                None => Reads::Yes,
                None => self.premise(cx, ty, a, b),
                ok
                Ok(how) => self.place_by(Cx { ahead, ..cx }, how, x, y),
                one
                open.into_iter()
                rest[2]
                return !a.neutral() && !b.neutral();
                return (!alike).then_some(Done(false));
                return (f != g).then_some((a, f, g));
                return Done(false);
                return Done(false);
                return Done(true);
                return Done(true);
                return found;
                return if self.is_put_off_now() {
                return if self.is_put_off_now() {
                return Next(j);
                return None;
                return self.after(j, false, |m| [m.force(a), m.force(b)]);
                return self.eta(j);
                return self.left();
                return self.left();
                return self.spines(cx, a, b);
                return Some(Done(false));
                return step;
                return true;
                return true;
                return;
                return;
                second
                self.along(pi, xs, false)
                self.along(ty, args.to(k as usize), true)
                self.below(v)
                self.beneath(j, cx, family, |m, v| m.ext_app(v, dims, ty))
                self.beneath(j, cx, ty, |m, v| m.apps(v, xs.iter()))
                self.by_this_type(j, ty)
                self.constants(cx, a, b, 2)
                self.conv.cut = Some((0, Cut::Long));
                self.conv.follows.clear();
                self.conv.goals.last_mut().expect("a goal").then = Then::Unfold;
                self.conv.goals.pop();
                self.conv.goals.push(Goal {
                self.conv.goals.push(Goal {
                self.conv.long.1 *= u64::from(!deep);
                self.conv.met.extend(met.chain(hide));
                self.conv.trials = (
                self.conv.wait = Wait::Whole;
                self.conv.wait = Wait::Whole;
                self.conv.waited.put(j.a, j.b, known);
                self.conv.walk.1 = began + TRIAL;
                self.entries_equal(cx, j.ty, FIELDS, a, b, |_| false)
                self.entry_type(of, which, k as usize, |_, j| entries.get(j))
                self.eq(cx, SORT, x.get(0), y.get(0))
                self.eta(j)
                self.eta(j)
                self.fields(cx, j.ty, c, x, y)
                self.host.park(pair, &met[first as usize..end as usize]);
                self.is_empty(d)
                self.kind_of(v),
                self.meter.walk(xs.len() as u64 / 32);
                self.must_wait(it, from, TYPE_NOT_KNOWN)
                self.must_wait(j, from, TYPE_NOT_KNOWN)
                self.must_wait(j, from, why)
                self.next(cx, How::Given(base), a, b)
                self.note(On::Blank(on));
                self.note(On::Blank(on));
                self.park(j, from);
                self.push(part);
                self.reads(cx, cod)
                self.reads(cx, family)
                self.remember([ty, j.a, j.b], long, marks);
                self.shallow_trial(room, sides)
                self.unfold_pair(j, true)
                self.unfold_pair(j, true)
                self.wait(j, Then::Nothing);
                self.within(2 * GLANCE, |m| m.note_what_follows(first));
                Self::live(faces).is_some() || {
                Some(_) if self.names_one(t, (base, at), places) => return true,
                Some(b) => Reads::Open(b),
                Some(false) => Differs,
                Some(Kind::ExtLam | Kind::InS | Kind::VIn | Kind::Box)
                Some(Kind::Pi | Kind::Ext) if self.solves_nothing(j) => return self.eta(j),
                Some(Node::Pi(_, cod)) => *rest = ((base, at + 1), cod),
                Some(Node::Pi(dom, _)) if at == k => {
                Some(true) => {
                true => work.extend(self.parts(v).iter().filter(|&it| seen.insert(it))),
                ty,
                ty.tag() == Tag::Imm || ty.tag() == Tag::Data && !self.has_equal_elements(ty)
                unheld.add(k);
                unheld.push(k);
                untried.add(k);
                v = known;
                v = self.replay(v, rested);
                v = self.step(v);
                Val::NONE
                wait = Wait::Whole;
                Waits => unheld.push(k),
                Waits => {
                waits |= answer == Waits;
                while let (Some((dom, cod)), Some((dom2, cod2))) =
                while let Some((dom, cod)) = self.plain_pi(t) {
                why,
                x == y
                {
                {
                {
                {
                {
                {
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
                });
                });
                });
                });
                });
                });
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
            && !(v.tag() == Tag::Call && self.precedence(DefId(self.aux(v)), floor).is_le())
            && !j.cx.dry
            && !self.reads_empty_types
            && (m.is_operation(head) || m.lacks_its_body(DefId(m.aux(head))))
            && (self.kind(v) == Kind::Elim || self.kind(v) == Kind::Rigid && self.is_operation(v))
            && (ty == SORT || {
            && (untried.iter()).all(|k| !names[k].meets(&waits) && tried(self, k));
            && (xs.into_iter().zip(ys).zip(from..)).all(|((x, y), level)| {
            && let Some(known) = self.conv.waited.recall(a, b)
            && met.into_iter().any(|k| {
            && self.clauses(region).all(|s| {
            && self.eq(cx, SORT, x.get(2), y.get(2))
            && self.levels(attempt, ls, ms)
            && self.open_in(j.a).max(self.open_in(j.b)) == Open::Terms
            && self.part(known, 0) == self.now(j.cx)
            && self.reads(j.cx, ty) == Reads::AtMostOne
            && self.under_each(face, parts, |m, [a, a2, e, e2, b]| {
            && unheld.less(&untried).less(&waits).is_empty()
            &mut self.apart,
            &mut self.applied,
            &mut self.atoms,
            &mut self.clauses,
            &mut self.forced,
            &mut self.grounds,
            &mut self.heads,
            &mut self.landed,
            &mut self.no,
            &mut self.reading,
            &mut self.shares,
            &mut self.typed,
            &mut self.types,
            &mut self.units,
            &mut self.waited,
            &mut self.yes,
            &self.apart,
            &self.no,
            &self.typed,
            &self.types,
            &self.waited,
            &self.yes,
            (!open.contains(&Ok(stuck))).then_some(())?;
            (&many[..1], 110),
            (&many[..9], 218),
            (&many[..], 110),
            (&many[1..], 209),
            (0..times).for_each(|_| it.met.extend(on(all)));
            (_, e) => [m.descend(a, e.expect("one side is a call")), b],
            (_, on) => Err(on),
            (a, b) = (f, g);
            (a, b) = (self.below(a), self.below(b));
            (a, b) = (self.below(a), self.below(b));
            (at, *first) = (*end, self.met.len() as u32);
            (false, true) => Done(true),
            (Holds, _) => Ok(()),
            (None, None) if (a.tag(), b.tag()) == (Tag::Cell, Tag::Flex) => [a, m.step(b)],
            (None, None) if (a.tag(), b.tag()) == (Tag::Flex, Tag::Cell) => [m.step(a), b],
            (self.conv.cut, self.conv.walk.1) = (None, u64::MAX);
            (self.conv.met).extend(
            (self.conv.met[from.met as usize..].iter()).any(|on| matches!(on, On::Level(_)));
            (self.met).extend(part(at, *first).filter(|on| seen.insert(on.word())));
            (Some(d), e) if e.is_none_or(|e| m.precedence(d, e).is_lt()) => [a, m.descend(b, d)],
            (terms.level_pairs(l).chain(terms.level_pairs(m))).filter(|x| x.0 >= FIRST_BLANK);
            (true, false) if !cx.late => self.waits(Wait::Whole),
            (true, true) => self.waits(Wait::Parts),
            (ty.is_none_or(|ty| self.is_read(j.cx.depth, ty) == Reads::Yes)).then_some(())?;
            (x as usize) < at - base && places.binary_search(&(at - 1 - x as usize)).is_ok()
            )
            ),
            );
            *end = self.met.len() as u32;
            *room -= 1;
            ..
            ..cx
            ..j.cx
            ..part
            ..self
            .all(|(&ty, (x, y))| {
            .conv
            .cut
            .filter(|&(at, cut)| at < goals || matches!(cut, Cut::All | Cut::Dear | Cut::Long));
            .free(t, false)
            .max(least)
            .min(self.until(j.cx).saturating_sub(self.meter.spent()));
            .put(a, b, Val(Val::nat(typed.into()).0 | passed));
            .saturating_mul(u64::from(1 + j.layers).pow(2))
            .take_while(|&x| (x as usize) < at - base);
            .yes
            .zip(a.iter().zip(b.iter()))
            // (a call that does not name the blank does not come to it)
            // (a constant's name and levels fix its boundary)
            // (a question that is long to read takes turns with the comparison)
            // (a variable is its level and its type; a reading binds variables that have none)
            // (field by field, what both sides share would be met along each way to it)
            // (the no holds until a solution shows the type)
            // (under a `vproj` or a `cap` no blank is solved)
            // (what a frame waits for may come to the like of the other side)
            // (with the last solution made, nothing rests on a place any more)
            [a, b]
            [a, b].into_iter().for_each(|v| self.keep_whole(v, &mut 64));
            _ => (1 << 30) + cx.depth,
            _ => (self.still_refuted(j.cx, self.conv.no.recall(j.a, j.b))).then_some(false),
            _ => Done(false),
            _ => Done(false),
            _ => Done(false),
            _ => false,
            _ => match self.conv.types_to_make[j.ty.0 as usize] {
            _ => None,
            _ => Reads::Other,
            _ => self.place_by(cx, How::Given(ty), a, b),
            _ => unreachable!("a neutral"),
            _ => {
            _ => {
            _ if *formers == 0 => false,
            _ if first == second => [m.step(a), m.step(b)],
            _ if let Some(on) = self.blocker(ty) => {
            _ if self.conv.cut.is_some() => Done(false),
            _ if self.conv.cut.is_some() => Done(false),
            _ if ty.stuck() => match self.blocker(ty) {
            a,
            a: j.a,
            again && self.functions(j.cx, f, g)
            ahead,
            ahead: false,
            ahead: true,
            all.chain(parts.to(scrutinee).iter()),
            all.extend(std::iter::from_fn(|| roads.next_if(|it| it.0 <= k)).map(|it| it.1));
            all.push(*goal);
            answer != Differs
            answer = match judged {
            answer = Waits;
            assert!(at <= *first && *first <= *end);
            assert_eq!(it.met.len(), left);
            b,
            b: if rest[..2] == [j.a, j.b] {
            both => both,
            both if both == [a, b] => [m.step(a), m.step(b)],
            c.may_compute(a) || c.domain_names(a, k, unheld, &mut rest)
            calls: [it.it.a, it.it.b],
            conv.gave_up = true;
            Cut::All | Cut::Dear | Cut::Long | Cut::GivesUp => unreachable!(),
            Cut::Eta => self.eta(it),
            Cut::Holds => Done(true),
            Cut::Stands(_) if self.as_they_stand(it) => Done(true),
            Cut::Stands(on) => {
            cx.depth += 1;
            cx.depth += 1;
            DEEP
            depth,
            depth,
            depth,
            depth: 0,
            depth: it.it.cx.depth,
            done = done.max(it.1);
            dry,
            dry: true,
            dry: true,
            elim |= matches!(self.kind(v), Kind::Elim | Kind::Proj);
            Err(Stopped::Limit(Limit::Nesting)) if lowered => None,
            failed: false,
            false
            false => 0,
            false => answer,
            false => Done(false),
            false => Ok(How::Entry(ty, which, k as u32, a)),
            false => self.conv.walk.1 = u64::MAX,
            false => self.premise(cx, ty, a, b),
            false if now < long => self.conv.walk.1 = long,
            false if self.host.may_judge() => {
            flex,
            flex,
            flex: false,
            for k in 0..self.header(b).len() {
            found => found.unwrap_or_else(|stopped| stopped.go_on()),
            free @ ..EXACT => free,
            from,
            from,
            goal.then = Then::Nothing;
            How::Arg(f, k) => {
            How::Cod(pi, xs) => {
            How::Entry(of, which, k, entries) => {
            How::Given(v) => v,
            How::Place(a, b, level) => {
            if !a.neutral() || !b.neutral() {
            if !alike && self.conv.goals.len() > MANY && !some {
            if !cx.dry && met.waits() && !met.meta() && !now.neutral() {
            if !forced.places.has(k) || names[k].meets(&unheld) {
            if !H::keeps(self, j) {
            if !j.cx.flex && j.cx.since != self.moves() {
            if !j.cx.stops && (then == Then::Fold || self.conv.wait == Wait::Whole) {
            if !matches!(met.tag(), Tag::Call | Tag::Flex) {
            if !matches!(then, Then::Nothing | Then::Fold) && !it.looked && it.ty != SORT {
            if !on.waits() {
            if !self.alike(a, b) {
            if !self.levels(cx, x, y) || j.ty == SORT && !universes(self) {
            if !unheld.is_empty() && !same(x, y) && named(self, k, &unheld) {
            if alike && (j.cx.flex || j.cx.tries > 0) {
            if answer == Waits {
            if b.meta() {
            if forced.places.has(k) {
            if it.cx.dry || typed && (ty == Val::NONE || ty.waits()) {
            if j.cx.flex && closed && self.out_of_reach(j.ty, written) {
            if j.cx.flex {
            if j.cx.leave && !j.cx.dry && all.all(|v| self.open_in(v) == Open::Nothing) {
            if j.cx.leaves() && self.is_closed(a) && self.is_closed(b) && !H::keeps(self, j) {
            if kind != Kind::Proj && self.conv.wait == Wait::Parts {
            if known(a) != Val::NONE && same(known(a), known(b)) {
            if let Err(deep) = self.shallow_trial((left, DEEP), |m| [m.open(a), m.open(b)]) {
            if let found @ Some(_) = self.long_among(it, [trial, last], seen) {
            if let Some(known) = self.conv.landed.recall(v, key) {
            if matches!(self.kind(written), Kind::VIn | Kind::Box) && !j.cx.dry && solves(self) {
            if open
            if open && call(a) && call(b) && self.header(a) == self.header(b) {
            if rested != on {
            if rested.waits() {
            if same(both[0], both[1]) || self.one_instance(j.cx.depth, both) {
            if same(xs.get(k), ys.get(k)) || self.conv.cut.is_some() {
            if self.conv.wait == Wait::Parts {
            if self.header(a).len() != self.header(b).len() {
            if self.kind(a) == Kind::App && self.kind(f) == Kind::Proj {
            if self.open_in(j.a).max(self.open_in(j.b)) != Open::Terms {
            if self.reads(cx, ty) != Reads::Yes {
            if self.take_nothing([a, b]) {
            if share.is_none() {
            if then == Then::Eta && it.ty != SORT {
            if typed && then == Then::Eta && self.reads(it.cx, ty) != Reads::Yes {
            if until == self.conv.walk.1 {
            if work >= WORTH[0] && self.conv.owed == from.owed {
            if work >= WORTH[1] && !j.cx.stops && still {
            if written.tag() == Tag::Rec && !solves(self) && self.try_heads(&mut j) {
            it
            it,
            it.calls = it.calls.map(|v| self.step(v));
            it.met.len() as u32
            it.met[first as usize..end as usize].to_vec()
            it.met_once(from);
            it: mut j,
            j.cx.leave = false;
            j.cx.tries == 0
            j.met = both;
            judged,
            k += 1;
            Kind::App => self.arguments(cx, a, b, 1, x.len() - 1),
            Kind::Blank => Done(self.environments(cx, a, b)),
            Kind::Cap => {
            Kind::Data => self.constants(cx, a, b, 2),
            Kind::Elim if !x.from(1).same(y.from(1)) => {
            Kind::ElimPart,
            Kind::Ext => {
            Kind::ExtApp => Done(x.from(1).same(y.from(1))),
            Kind::FCoe => self.coercions(cx, x, y),
            Kind::HComType | Kind::FHCom => Done(self.composites(cx, x, y)),
            Kind::OutS if self.header(x.get(0)).len() > 1 || self.kind(x.get(0)) == Kind::Var => {
            Kind::PathCon => {
            Kind::Pi => {
            Kind::ProofSort => Done(self.equivalent(x.get(0), y.get(0))),
            Kind::Record => self.constants(cx, a, b, 1),
            Kind::RecTy => {
            Kind::RecTy if self.labels(a) != self.labels(b) => Done(false),
            Kind::Rigid | Kind::Call | Kind::Op => {
            Kind::StuckCoe | Kind::Coe => self.coercions(cx, x, y),
            Kind::StuckHCom | Kind::HCom => Done(self.composites(cx, x, y)),
            Kind::StuckTCoe | Kind::TCoe => {
            Kind::Sub => Done(
            Kind::Unmet => Done(x.same(y)),
            Kind::V => Done(self.v_types(cx, x, y)),
            Kind::Var if x.get(0) != Val::NONE && y.get(0) != Val::NONE => {
            Kind::Var | Kind::Proj | Kind::OutS | Kind::Elim => Done(true),
            Kind::VProj => Done(self.v_types(cx, x.from(1), y.from(1))),
            late,
            late: false,
            leave: false,
            let ((base, at), t) = *rest;
            let ((c, x), (d, y)) = (self.as_con(a).expect("data"), self.as_con(b).expect("data"));
            let (_, first, end) = it.parked[k];
            let (call, mut open) = (if j.a.waits() { j.a } else { j.b }, Vec::new());
            let (depth, why, end) = (cx.depth, TYPE_NOT_KNOWN, self.conv.met.len() as u32);
            let (f, g) = (self.below(a), self.below(b));
            let (from, known) = (self.conv.marks(), self.parts(known));
            let (its, mut own) = (part(*first, *end), Set::default());
            let (kind, levels) = (self.kind(a), |m: &Self, v| Lenv::of(m.part(v, 0)).levels());
            let (mut cx, [a, b], from) = (j.cx, j.met.map(|v| self.force(v)), todo.len());
            let (mut seen, mut open) = (Default::default(), Vec::new());
            let (named, own) = (self.may_name(id), self.row(id).cx);
            let (pair, first, end) = self.conv.parked[k];
            let (ty, other) = (m.type_of(f), m.type_of(g));
            let (unheld, mark) = (std::mem::take(&mut self.conv.unheld), self.sp);
            let (x, y) = (a.get(k), b.get(k));
            let (x, y) = (m.force(f), m.force(g));
            let [a, b] = [a, b].map(|v| self.elim_whole(v, 1));
            let [first, second] = if b.meta() { [b, a] } else { [a, b] };
            let [p, q] = if j.cx.ahead { self.conv.walk.0 } else { [a, b] };
            let [x, y] = [ls, ms].map(|at| self.inst_levels(forced.levels, at));
            let [xs, ys] = [x, y].map(|it| self.placed(id, it.list, from));
            let ahead = cx.ahead || k < last;
            let alike = a.waits() && b.waits() && self.alike(a, b);
            let alike = j.a.stuck() && j.b.stuck() && self.alike(j.a, j.b);
            let answer = match how(self, k) {
            let answer = self.host.levels(l, m);
            let atom = self.opened_at(cx.opens, cx.depth - 1);
            let blank = sides.into_iter().flatten().find(blank);
            let blank = |&v: &Val| self.kind_of(v) == Some(Kind::Blank);
            let both = [text(self, j.a), text(self, j.b)];
            let call = |v: Val| self.kind_of(v) == Some(Kind::Call);
            let calls = [x, y].map(|v| self.open(v));
            let closed = other.flags() & (OPEN | META) == 0;
            let cx = Cx { ahead: true, ..cx };
            let depth = self.terms.loose(t);
            let each = |m: &mut Self, k| {
            let first = m.force(first);
            let follows = std::mem::take(&mut self.conv.follows);
            let from = self.count(self.common(x.list, y.list));
            let Goal { it, then, .. } = self.conv.goals[k];
            let held = |k: usize| {
            let it = self.eq(cx, ty, a, b);
            let it = Unfinished { calls, ..it };
            let judged = self.host.judges(&mut share);
            let known = |v: Val| if v.waits() { self.cell(v) } else { v };
            let left = until.saturating_sub(self.meter.spent());
            let marks = passed | self.empty();
            let marks = self.empty();
            let met = open
            let mut all = [a, b, p, q].into_iter();
            let mut each = |m: &mut Self, ((l, x), (_, y)): ((u32, Val), (u32, Val))| {
            let mut part = |cx, a, b| todo.push(judgment(cx, SORT, a, b));
            let mut passed = Vec::new();
            let mut share = Some((self.meter.spent() - began).max(LONG));
            let of = ty;
            let on = if v.tag() == Tag::Flex {
            let on = self.conv.met[k];
            let pair = Pair {
            let parts = self.pushed(mark);
            let passed = u64::from(cx.dry && self.conv.passed != from.passed) * PASSED;
            let rested = self.descend(on, floor);
            let second = if solves && m.blocker(first).is_some() {
            let sides = [xs.get(k), ys.get(k)].map(|v| forced.applied.has(k).then(|| self.open(v)));
            let solves = |m: &mut Self| m.open_in(a).max(m.open_in(b)) == Open::Terms;
            let step = m.unfold_pair(j, true);
            let still = self.conv.met[from.met as usize..]
            let stuck = on[0].or(on[1]).filter(|_| call.tag() == Tag::Call)?;
            let text = |m: &mut Self, v| {
            let ty = c.made(ty);
            let ty = if typed { self.glance(it.ty) } else { Val::NONE };
            let ty = m.type_of(a);
            let ty = self.glance(j.ty);
            let ty = self.made(j.ty);
            let ty = self.type_of_pair(j);
            let ty = self.will_make(how);
            let typed = !it.types() && (then == Then::Eta || !it.a.neutral() && !it.b.neutral());
            let typed = self.mk_tuple([b, ty]);
            let universes = |c: &mut Self| {
            let until = self.meter.spent().saturating_add(patience(j.given_up));
            let values = values.map(|v| self.subst(v, s));
            limit(Limit::Rows)
            m.conv(it.depth as usize, ty, a, b)
            m.decide_above(goals, step)
            m.eq(cx, SORT, ty, other) && m.eq_at(cx, ty, x, y)
            match (how(self, k), k == last && unheld.is_empty()) {
            match (t != Tm(0)).then(|| self.terms.node(t)) {
            match [a, b].map(|v| self.kind_of(v)) {
            match answer {
            match kind {
            match self.goes_on(v) {
            match self.kind_of(ty) {
            match self.place_by(cx, How::Arg(a, k as u32), xs.get(k), ys.get(k)) {
            met: narrow(self.met.len()),
            n => On::Level((n >> 1) as u32),
            n if n & 1 == 0 => On::Blank(BlankId((n >> 1) as u32)),
            names.push(match self.terms.node(ty) {
            Node::Pi(a, b) if !matches!(self.terms.node(a), Node::PrfSort(_)) => Some((a, b)),
            None
            None => {}
            None if due => {
            None if matches!(ty.as_imm(), Some((Imm::Type, _))) => Reads::Yes,
            None if ty == Val::NONE && !cx.dry => {
            None if ty == Val::NONE => {
            note(&mut it, more, 1);
            On::Blank(b) => self.is_wanted(b),
            On::Blank(b) => Val::nat(u64::from(b.0) << 1),
            On::Level(l) => Val::nat(u64::from(l) << 1 | 1),
            On::Level(p) => self.level_is_open(p),
            opens: 0,
            owed: self.owed,
            parked: self.parked.len() as u32,
            passed: self.passed,
            premise(self, values)
            recs[k].as_ref().is_some_and(|r| r.doms == 0)
            return (f, xs.len()) == (g, ys.len())
            return (self.levels_named(t, depth, true).into_iter()).any(|l| is(depth - 1 - l));
            return Differs;
            return Differs;
            return Done(answer == Some(true));
            return Done(false);
            return Done(false);
            return Done(false);
            return Done(false);
            return Done(false);
            return Done(false);
            return Done(false);
            return Done(false);
            return Done(false);
            return Done(false);
            return Done(known);
            return Done(self.equivalent(a, b));
            return Done(self.same_literal(a, b));
            return Done(true);
            return Done(true);
            return Done(true);
            return Done(true);
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return Holds;
            return Holds;
            return Holds;
            return if c == d {
            return known.is_some_and(holds);
            return l == m;
            return match (a.as_imm(), b.as_imm()) {
            return Next(j);
            return None;
            return None;
            return None;
            return None;
            return Ordering::Equal;
            return self.after(j, false, |m| [m.force(a), m.force(b)]);
            return self.by_its_type(j);
            return self.by_their_spines(j);
            return self.constants(cx, a, b, 2);
            return self.conv.cut.map(|_| Done(false));
            return self.conv.wait = Wait::Whole;
            return self.entries_equal(cx, j.ty, FIELDS, self.parts(a), self.parts(b), |_| false);
            return self.eta(j);
            return self.eta(j);
            return self.force(known);
            return self.give_up();
            return self.give_up();
            return self.must_wait(j, from, (known.get(1).0 >> 1) as u8);
            return self.once.push((from.met, done.min(size(self))));
            return self.peek(known);
            return self.settle(goal, false);
            return self.spines(j.cx, a, b);
            return self.unfold_pair(j, alike);
            return self.var_of(cx.depth as usize - 1, ty, cx.opens);
            return self.variable(atom, ty).1;
            return self.waits(Wait::Whole);
            return Some(Done(false));
            return Some(Done(false));
            return Some(Done(false));
            return Some(flex);
            return step;
            return step;
            return true;
            return true;
            return true;
            return ty;
            return Val::NONE;
            return;
            return;
            Said::Again(a, b) => judge(j.cx, j.ty, a, b),
            Said::Eta => {
            Said::GoesOn => return None,
            Said::Is(it) => Done(it),
            Said::Waits(why) => {
            seen.extend(its.clone().map(|on| on.word()));
            self.0.clear();
            self.aux(part),
            self.bound(&mut cx, Val::INTERVAL)
            self.cof_any(x.iter().step_by(2)),
            self.cof_any(y.iter().step_by(2)),
            self.conv
            self.conv.applied.get(f, g),
            self.conv.applied.put(f, g, applied);
            self.conv.attempt = (self.conv.goals.len() - 1, until);
            self.conv.attempt.1
            self.conv.back_to(from);
            self.conv.back_to(from);
            self.conv.back_to(from);
            self.conv.back_to(from);
            self.conv.cut = Some((0, Cut::All));
            self.conv.cut = Some((0, Cut::All));
            self.conv.cut = Some((first, Cut::Holds));
            self.conv.follows.push([ty, it.a, it.b]);
            self.conv.goals.push(goal);
            self.conv.landed.put(start, key, v);
            self.conv.long.1 = 0;
            self.conv.looked += 1;
            self.conv.met.extend(known.from(2).iter().map(On::of));
            self.conv.met.extend(met);
            self.conv.met.extend(open);
            self.conv.met.extend(open.from(2).iter().map(On::of));
            self.conv.met.truncate(from.met as usize);
            self.conv.met.truncate(from.met as usize);
            self.conv.met_once(from);
            self.conv.owed += u32::from(answer == Waits);
            self.conv.parked.push((pair, from.met, end));
            self.conv.read = passed.unwrap_or(k);
            self.conv.rest = [a, b, self.remade(b, parts)];
            self.conv.shares.put(a, b, Val::nat(2 * share));
            self.conv.typed.put(a, typed, Val::NONE);
            self.conv.types_to_make.truncate(ty.0 as usize);
            self.conv.types_to_make[ty.0 as usize].1 = v;
            self.conv.units.put(ty, ty, Val::BOT);
            self.conv.wait = Wait::Parts;
            self.conv.wait = Wait::Parts;
            self.conv.yes.put(f, g, Val(UNTYPED.0 | marks));
            self.conv.yes.put(x, y, Val(UNTYPED.0 | marks));
            self.elim_part(self.part(v, 1), Some(self.aux(v))),
            self.every_open(call, &mut Default::default(), &mut open);
            self.every_open(v, &mut Default::default(), &mut open);
            self.goals.len(),
            self.keep(v);
            self.kind_of(v) == Some(Kind::Elim) && {
            self.known_equal(f, g).is_some(),
            self.lacking.len(),
            self.lacks(on, began);
            self.looked,
            self.met.extend(its.filter(|on| own.insert(on.word())));
            self.meter.enters();
            self.meter.leaves();
            self.meter.spent(),
            self.park(j, from);
            self.park(j, from);
            self.parts(v)
            self.parts(v),
            self.place_of(a),
            self.place_of(b),
            self.read,
            self.remember(met, true, EMPTY);
            self.roads.len(),
            self.row(BlankId(self.aux(a))).cx,
            self.sp = mark;
            self.tick();
            self.tick();
            self.tick();
            self.tick();
            self.tick();
            self.tick();
            self.types_to_make.len(),
            self.wait(j, Then::Eta);
            self.wait(j, Then::Nothing);
            self.wait(j, Then::Nothing);
            self.wait(j, Then::Nothing);
            self.weigh();
            self.will_make(How::Given(Val::NONE))
            self.within(GLANCE, |m| xs.into_iter().zip(ys).all(|it| each(m, it))) == Some(true)
            since: self.moves(),
            Some(_) if j.ty != SORT && self.held_at_its_type(j) => Some(true),
            Some(forms) => {
            Some(Kind::Data) => Reads::Yes,
            Some(Kind::Data) => self.has_equal_elements(ty),
            Some(Kind::Data) if self.has_equal_elements(ty) => Reads::AtMostOne,
            Some(Kind::Data) if self.has_one_element(cx, ty, &mut { 2 }) => {
            Some(Kind::Ext) => {
            Some(Kind::Ext) => {
            Some(Kind::Ext) => {
            Some(Kind::HComType) => {
            Some(Kind::Pi) => {
            Some(Kind::Pi) => {
            Some(Kind::Pi) => {
            Some(Kind::RecTy | Kind::Record) => {
            Some(Kind::RecTy | Kind::Record) => {
            Some(Kind::RecTy | Kind::Record) => {
            Some(Kind::Sub) => self.part(ty, 1) == Val::TOP,
            Some(Kind::Sub) => self.reads(cx, self.part(ty, 0)),
            Some(Kind::Sub) => {
            Some(Kind::Sub) if self.part(ty, 1) == Val::TOP => Done(true),
            Some(Kind::Sub) if self.part(ty, 1) == Val::TOP => Reads::One,
            Some(Kind::V) => {
            Some(UNTYPED) => Some(true),
            SORT => Val::NONE,
            stage,
            stage: 0,
            std::mem::replace(&mut self.conv.walk.1, u64::MAX),
            step = match step {
            stops,
            stops: false,
            table.0.clear();
            Tag::Con | Tag::Data | Tag::Ne | Tag::Call | Tag::Cell
            then,
            then,
            Then::Eta => {
            Then::Layer => {
            Then::Unfold if !j.cx.flex || at_once && j.cx.tries > 0 && !levels => {
            Then::Unfold if gave_up => self.other_road(goal),
            todo[from..].reverse();
            tries,
            tries,
            tries,
            tries: TRIES,
            true => Err(ty),
            true => self.arguments(cx, a, b, front, self.header(a).len() - front),
            true => self.conv.cut = Some((0, Cut::Dear)),
            true => self.new_binder(),
            true => Waits,
            true => {
            true if late && long == 0 => self.conv.walk.1 = u64::MAX,
            true if late => self.conv.walk.1 = now + (now + LONG - long).max(LONG),
            ty
            ty
            ty
            ty == Val::NONE || ty.neutral() || {
            ty,
            ty,
            u32::MAX
            u64::MAX
            u64::MAX => Ok(sides(self)),
            unreachable!()
            used,
            used: all.iter().fold(0, |used, v| used | v.flags()) as u32,
            v = match self.head_call(v) {
            v = self.below(v);
            v = self.below(v);
            v = self.open(v);
            v = self.part(v, 0);
            v.tag(),
            Val::dim(x)
            Val::imm(Imm::CofVar, x)
            Val::NONE => self.place(cx, SORT, a, b),
            Val::STAR
            Val::STAR
            while m.meter.spent() <= last {
            why,
            why,
            work,
            x == y || {
            {
            |m: &mut Self, v| Some(m.type_of(v)).filter(|&ty| m.reads(j.cx, ty) == Reads::Yes);
            || ((a.offset() ^ b.offset()) as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 61 == 0;
            || both.into_iter().all(|(&l, &m)| {
            || matches!(
            || open && self.conv.goals.len() <= MANY
            || then == Then::Unfold
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            })
            })
            })
            })
            });
            });
            });
            },
            },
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
            };
            };
            };
            };
            };
        !j.a.waits() && !j.b.waits()
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        ((v.tag() == Tag::Call).then(|| DefId(self.aux(v))), elim)
        ([j.a, j.b], j.asked) = (both, false);
        (alike && a != b).then_some(())?;
        (answer, found)
        (conv.looked, conv.read) = (conv.goals.len(), conv.goals.len());
        (conv.met, (conv.looked, conv.read), conv.cut) = (met, outer, cut);
        (cx.dry, cx.late, cx.stage, cx.leave) = (false, stage > 0, stage, leave);
        (depth, [a, b]): (u32, [Val; 2]),
        (depth, opens): (u32, u32),
        (head, a, b, count): (Val, Run<'h>, Run<'h>, usize),
        (id, x.lv) == (other, y.lv) && {
        (j.a, j.b) = (self.open(j.a), self.open(j.b));
        (j.cx.tries, j.cx.dry) = (j.cx.tries.saturating_sub(1), true);
        (j.ty != SORT).then(|| self.made(j.ty))
        (known.0 & EMPTY == 0 || !self.reads_empty_types).then_some(Val(known.0 & !EMPTY))
        (self.attempt, self.walk, self.long) = (attempt, walk, long);
        (self.conv.met).extend(open.into_iter().flatten().map(On::Blank));
        (self.conv.trials, self.conv.attempt, self.conv.walk) = ((0, 0), attempt, walk);
        (self.conv.why, self.conv.wait) = (why, Wait::Whole);
        (self.gave_up, self.trials) = (false, (0, 0));
        (self.grounding, self.trees, self.passed_empty) = (false, (0, 0), false);
        (self.listens, self.unfinished) = Default::default();
        (self.looked, self.read, self.cut) = (looked, read, cut);
        (self.looked, self.read, self.cut, self.wait) = (0, 0, None, Wait::Not);
        (self.meter.spent() <= last && seen.insert(it.calls)).then_some(())?;
        (self.meter.spent() <= last).then_some(())?;
        (self.rank_of(d), self.outer_id(d.0).1, d)
        (self.wait, self.rest) = (Wait::Not, Default::default());
        )
        ) && *room > 0
        );
        );
        );
        );
        );
        *formers = formers.saturating_sub(1);
        // (a list that grows holds up to three times its length)
        // (a side that comes to a blank takes the other as it stands)
        // (again only when it has doubled, so that nothing is written more than a few times)
        // (applied fields go down by layers for a while, so that they are met again)
        // (bit 0: by an attempt; bit 1: by spelling)
        // (or the arguments were compared only because two fields are equal as functions)
        // (past the few that have a bit, by the depth, so that comparisons side by side meet the same variables)
        // (so that the count comes before the end of the stack)
        // (terms may be asked of at no type)
        // (what an eliminator takes apart is not in hand)
        // (what has held is not compared again)
        // (what it has woken has failed)
        // (what may be read back goes by levels)
        // (what was stuck on a blank that is solved computes when it is opened)
        // (where a blank hides the type, what stands around it is parked)
        // (whoever had no type for them gave none)
        // of a long chain of last premises some are remembered, the same ones each time
        // what has not held, and what of that has not been tried, by place; a place is run or tried if it names none such
        [trial, last]: [u64; 2],
        [ty, a, b]: [Val; 3],
        ] {
        ] {
        ];
        ];
        a,
        a: Run<'h>,
        a: Run<'h>,
        a: Val,
        all
        all.dedup();
        all.extend(roads.map(|it| it.1));
        all.sort_unstable_by_key(|it| it.0);
        answer
        answer
        asked,
        assert_eq!((it.met.len(), waits(&it, 0)), (10, on(&[9, 9])));
        assert_eq!(all, [on(&[9, 9]), on(&[3, 1]), on(&[5, 3, 9])]);
        assert_eq!(caught(|| narrow((1 << 32) - 1)), Ok(u32::MAX));
        assert_eq!(caught(|| narrow(1 << 32)), Err(Limit::Rows));
        assert_eq!(it.met, on(&[9, 9, 1, 2, 3, 1, 4, 5, 3, 9, 6]));
        assert_eq!(waits(&it, 1), on(&[1, 2, 3, 4, 5, 9, 6, 7]));
        attempt.min(self.conv.walk.1)
        b,
        b: Run<'h>,
        b: Run<'h>,
        b: Val,
        behind: false,
        c: Val,
        Conv { host, heap }
        conv.attempt = (0, u64::MAX);
        conv.back_to(from);
        conv.back_to(from);
        conv.fewer_goals();
        conv.goals.truncate(at + 1);
        conv.goals[at].then = Then::Nothing;
        conv.parked.push((pair, from.met, conv.met.len() as u32));
        conv.parked.truncate(from.parked as usize);
        conv.wait = Wait::Parts;
        Cx {
        Cx {
        cx,
        cx.depth += 1;
        cx.dry = true;
        cx.opens = opens;
        cx.used |= atom_bit(x) as u32;
        cx: Cx,
        cx: Cx,
        cx: Cx,
        depth: usize,
        Done(false)
        Done(false)
        Done(false)
        Done(false)
        Done(true)
        Done(true)
        done.ok_or_else(|| self.conv.unfinished.1.take())
        equal
        equal == Some(true)
        f: impl FnOnce(&mut Self, Judgment) -> T,
        f: Val,
        false
        false
        false
        false
        first: Unfinished,
        for (_, first, end) in &mut self.parked[from.parked as usize..] {
        for (k, (met, now)) in j.met.into_iter().zip([j.a, j.b]).enumerate() {
        for (k, goal) in conv.goals.iter().enumerate() {
        for (met, now) in j.met.iter_mut().zip([j.a, j.b]) {
        for (more, left) in [
        for (x, y) in xs.iter().zip(ys.iter()) {
        for _ in 0..16 {
        for k in 0..=last {
        for k in 0..xs.len() {
        for k in first..self.conv.goals.len().min(first + FRONT) {
        for k in from.met as usize..waits {
        for k in from.parked as usize..self.conv.parked.len() {
        for table in [
        for v in [j.a, j.b] {
        found.filter(|_| at == self.meter.spent())
        free.any(|x| is(x) && self.terms.mentions(t, x, x + 1))
        given_up,
        goal.failed = true;
        goal.it.given_up += 1;
        how: impl Fn(&Self, usize) -> Result<How<'h>, Ty>,
        if !(j.cx.flex && self.leaves(j, ty)) {
        if !a.waits() || !b.waits() {
        if !calls || self.header(a) != self.header(b) || cx.tries == 0 {
        if !if known {
        if !j.cx.dry && until != u64::MAX && (self.goes_on(a) || self.goes_on(b)) {
        if !j.cx.flex {
        if !j.cx.stops {
        if !j.looked && j.ty != SORT && a.neutral() && b.neutral() {
        if !matches!(said, Said::Waits(_) | Said::Is(false)) {
        if !open && j.cx.leaves() {
        if !self.decide(Next(j)) && (self.conv.wait == Wait::Not || self.conv.cut.is_some()) {
        if !self.eq(inner, SORT, p, q) {
        if !self.host.catch_up() {
        if !self.implied() {
        if !self.implied() {
        if !self.meter.ran_out_under(self.conv.listens) || self.conv.unfinished.0 == spent {
        if !ty.waits() || self.cell(ty) == Val::NONE && self.conv.units.get(ty, ty).is_some() {
        if !v.waits() {
        if !x.to(2).same(y.to(2)) {
        if !x.to(2).same(y.to(2)) || !self.eq(cx, SORT, x.get(2), y.get(2)) {
        if (a.tag(), b.tag()) == (Tag::Rec, Tag::Rec) {
        if (long || closed) && self.try_heads(&mut j) {
        if a.stuck() && b.stuck() {
        if a.waits() || b.waits() {
        if alike && let Some(step) = self.as_functions(j) {
        if answer == Some(false) && self.conv.cut.is_none() && !self.solves_nothing(goal.it) {
        if answer {
        if answer.is_some() || self.conv.cut.is_some() {
        if cases || heads.into_iter().any(|it| self.may_compute(it)) {
        if counts {
        if counts {
        if cut == Cut::GivesUp {
        if cx.dry {
        if d == e {
        if data(a) && data(b) {
        if equal && self.meter.spent() - work >= WORTH[0] && self.conv.owed == from.owed {
        if equal == Some(true) && !(f.meta() || g.meta()) {
        if holds { Ok(()) } else { Err(met) }
        if is_frame(kind) && !self.principals(Cx { ahead: true, ..cx }, a, b) {
        if j.a.tag() == Tag::Cell && j.b.tag() == Tag::Cell {
        if j.behind {
        if j.cx.dry {
        if j.cx.flex && self.meter.spent() > self.conv.attempt.1 {
        if j.ty != SORT && !forced.former {
        if j.ty == SORT {
        if kind != other {
        if kind == Kind::Elim && (!self.below(a).neutral() || self.take_nothing([a, b])) {
        if known != Val::NONE {
        if known != Val::NONE {
        if l == m || open.peek().is_none() {
        if let (Some((f, xs)), Some((g, ys))) = (self.as_applied(a), self.as_applied(b)) {
        if let Some(known) = self.recall(j) {
        if let Some(met) = self.within(GLANCE, met) {
        if long {
        if ls != ms {
        if ls == ms && !(0..xs.len()).any(open) {
        if ls == ms && !(0..xs.len()).any(|k| forced.places.has(k) && open(k)) {
        if Machine::is_literal(a) && Machine::is_literal(b) {
        if matches!(
        if met {
        if met.is_none() {
        if moved == Err(true) {
        if none_differs && waits {
        if on == [None; 2] {
        if open
        if open && let Some(step) = self.at_blank(j) {
        if places.is_empty() {
        if same(a, b) {
        if same(a, b) {
        if same(a, b) {
        if same(x, y) || self.known_equal(x, y) == Some(UNTYPED) {
        if self.0.len() >= Self::MOST {
        if self.compare(cx, Val::NONE, a, b, |_| ()).0 == Differs {
        if self.conv.cut == Some((0, Cut::Dear)) {
        if self.conv.goals.len() % (1 << 16) == (1 << 16) - 1 {
        if self.conv.goals.len().max(self.conv.types_to_make.len()) >= MOST {
        if self.conv.met.len() == met {
        if self.conv.wait != Wait::Not {
        if self.conv.wait == Wait::Not || cx.stops || self.conv.cut.is_some() {
        if self.conv.wait == Wait::Whole && !self.conv.unheld.is_empty() {
        if self.conv.wait == Wait::Whole {
        if self.conv.wait == Wait::Whole {
        if self.conv.walk.1 == u64::MAX {
        if self.decide(Next(j)) {
        if self.is_cof(a) {
        if self.is_introduction(a) || self.is_introduction(b) {
        if self.is_introduction(written) {
        if self.look_back() {
        if self.met.len() <= from.met as usize + RUN {
        if self.meter.spent() - work >= WORTH[0] {
        if self.meter.spent() > self.conv.walk.1 && self.is_put_off_now() {
        if self.reads_empty_types {
        if self.still_refuted(cx, apart) {
        if self.terms.hole(t) {
        if size(self) < 2 * done {
        if some {
        if some {
        if still {
        if tubes && cap == Waits {
        if ty != Val::INTERVAL && ty != Val::COF_SORT {
        if ty == Val::INTERVAL {
        if ty == Val::NONE && j.ty != SORT {
        if typed {
        if u64::from(cx.used) & META != 0 {
        if v.stale() && self.kind(v) == Kind::App {
        if x.same(y) {
        is
        it
        it
        it
        it
        it.met_once(from);
        it.met_once(from);
        it.parked.push((pair(0), 0, end));
        it.parked.push((pair(1), first, end));
        it.parked.push((pair(2), first, end));
        it.parked.push((pair(3), from.met, end));
        it.parked.truncate(from.parked as usize);
        j.behind = true;
        j.cx.attempt(if j.cx.flex { j.cx.tries } else { TRIES })
        j.cx.dry = true;
        j.cx.dry || self.open_in(j.a).max(self.open_in(j.b)) == Open::Nothing
        j.cx.dry.then(|| self.mk_tuple(front.into_iter().chain(on)))
        j.layers += u32::from(first == second);
        j.ty = self.will_make(How::Given(ty));
        j.ty = self.will_make(How::Given(ty));
        judge(cx, ty, a, b)
        k: usize,
        layers,
        leave: bool,
        let ((first, elim), (second, other)) = (self.head_call(a), self.head_call(b));
        let ((late, long, first), now) = (self.conv.long, self.meter.spent());
        let ([a, b], until) = ([j.a, j.b], self.conv.walk.1);
        let (a, b) = (j.a, j.b);
        let (a, b) = (j.a, j.b);
        let (a, b, solves) = (j.a, j.b, !j.cx.dry);
        let (applied, f, g) = self.applied_fields(j).filter(|_| !j.asked)?;
        let (at, found) = self.conv.unfinished;
        let (attempt, (flex, tries)) = (self.conv.attempt, (false, TRIES));
        let (attempt, walk, long) = (self.attempt, self.walk, self.long);
        let (conv, found) = (&mut self.conv, of_met(&met[from.met as usize..]));
        let (conv, mut all) = (&self.conv, Vec::new());
        let (d, held) = (DefId(self.aux(a)), Lenv::of(self.part(a, 0)).held());
        let (depth, why, rest) = (j.cx.depth, conv.why, std::mem::take(&mut conv.rest));
        let (flex, dry) = (true, true);
        let (from, j) = (self.conv.marks(), judgment(cx, ty, a, b));
        let (from, least) = self.conv.trials;
        let (from, why) = (self.conv.marks(), self.conv.why);
        let (goals, types) = (self.conv.goals.len(), self.conv.types_to_make.len());
        let (how, known) = self.conv.types_to_make[ty.0 as usize];
        let (kind, x, y) = (self.kind(a), self.parts(a), self.parts(b));
        let (l, m) = (self.solved_level(l), self.solved_level(m));
        let (lacking, attempt, cut) = (conv.lacking.len(), conv.attempt, conv.cut.take());
        let (met, known) = (
        let (mut a, mut b) = (j.a, j.b);
        let (mut j, goals) = (goal.it, self.conv.goals.len());
        let (mut k, mut passed) = (self.conv.read, None);
        let (mut next, last) = (Some(first), self.meter.spent() + trial);
        let (mut seen, mut at) = (Set::default(), from.met);
        let (mut ty, mut names) = (self.type_text(d), Vec::new());
        let (mut unheld, mut wait) = (Vec::new(), Wait::Parts);
        let (mut v, work) = (start, self.meter.spent());
        let (mut work, mut seen) = (vec![v], crate::hash::Set::default());
        let (outer, from) = ((conv.looked, conv.read), conv.marks());
        let (outer, ty) = (self.outer(own, level), self.type_at(own, level));
        let (own, at) = (self.row(BlankId(self.aux(blank))).cx, self.place_of(blank));
        let (p, q) = (self.app(x.get(2), z), self.app(y.get(2), z));
        let (part, parts) = (
        let (region, other) = (
        let (Some((id, x)), Some((other, y))) = (self.away(a), self.away(b)) else {
        let (Some(kind), Some(other)) = (self.kind_of(a), self.kind_of(b)) else {
        let (stops, ahead, late, stage, tries) = (false, true, false, 0, TRIES);
        let (ty, a, b) = (Val::NONE, Val::TOP, Val::BOT);
        let (types, mark) = (self.conv.types_to_make.len(), self.sp);
        let (until, before) = (
        let (work, from) = (self.meter.spent(), self.conv.marks());
        let (work, judged, from) = (self.meter.spent(), self.conv.judged, self.conv.marks());
        let (written, other) = if a.waits() { (b, a) } else { (a, b) };
        let (x, y) = (self.below(a), self.below(b));
        let (x, y) = (self.parts(a), self.parts(b));
        let (x, y, own) = (
        let (xs, ys) = (self.parts(a).from(1), self.parts(b).from(1));
        let (xs, ys) = (self.parts(a).from(front), self.parts(b).from(front));
        let [a, b] = it.calls;
        let [a, b] = self.conv.walk.0;
        let [attempts, layers] = SIDE_BY_SIDE[usize::from(open)];
        let [blanks, levels] = self.frozen_below();
        let [ls, ms] = [a, b].map(|v| self.levels_at(v));
        let [mut unheld, mut untried, mut waits] = [BitSet::NONE; 3];
        let [types, goals, looked, read, roads, lacking] = places;
        let [x, y] = [a, b].map(|v| Lenv::of(self.part(v, 0)).levels());
        let [xs, ys] = [x, y].map(|it| self.entries_from(it.list, from));
        let [xs, ys] = it.calls.map(|v| self.parts(v).from(1));
        let again = goal.it;
        let again = met.is_some_and(|first| first != Val::BOT && first != applied);
        let alike = [a.tag(), b.tag()] == [Tag::Call; 2] && self.header(a) == self.header(b);
        let alike = stuck(self, j.a) && stuck(self, j.b) && self.alike(j.a, j.b);
        let all = [0, 1, 2].map(|k| waits(&it, k));
        let all = all.filter(|it| it.failed && plain(it.it.a) && plain(it.it.b));
        let all = all[usize::from(root)..].iter();
        let all = self.met.split_off(from.met as usize);
        let all = self.parts(part).iter().chain(parts.from(2).iter());
        let answer = crate::view::within(self, |c| c.host.machine_mut(), work, comparison);
        let answer = loop {
        let answer = match ty {
        let answer = self.aside(2 * patience(j.given_up), |m| {
        let apart = self.conv.apart.recall(x, y);
        let arg = if lines {
        let at_once = self.conv.judged - goal.judged <= AT_ONCE
        let attempt = if cx.flex {
        let attempt = self.begin_attempt(j);
        let before = self.moves();
        let began = self.meter.spent();
        let blanks =
        let both = self.terms.levels(x).iter().zip(self.terms.levels(y));
        let both = self.terms.levels(x).iter().zip(self.terms.levels(y));
        let calls = a.tag() == Tag::Call && b.tag() == Tag::Call && self.kind(a) == Kind::Call;
        let cap = self.premise(Cx { ahead: true, ..cx }, x.get(2), x.get(3), y.get(3));
        let cases = self.kind_of(head) == Some(Kind::ElimPart);
        let chosen = on.iter().flatten().all(|&b| self.host.would_be_chosen(b));
        let closed = first.or(second).is_none() && !alike && !open;
        let con = self.con_ref(c);
        let conv = &mut self.conv;
        let conv = &mut self.conv;
        let conv = &mut self.conv;
        let counts = self.comparisons_nest;
        let cx = Cx {
        let cx = Cx {
        let cx = Cx {
        let cx = self.begin_attempt(again);
        let cx = self.begin_attempt(j);
        let cx = self.outermost(depth, [ty, a, b]);
        let data = self.data(DataId(d));
        let data = |v: Val| matches!(v.tag(), Tag::Con | Tag::Con0) || Machine::is_literal(v);
        let deep = self.deep();
        let dims = self.mk_tuple(dims);
        let dims = Vec::from_iter((0..n).map(|_| self.bound(cx, Val::INTERVAL)));
        let done = self.within(units, work);
        let due = j.layers >= j.wait && self.meter.spent() >= from;
        let end = note(&mut it, &[3, 1], 40);
        let end = note(&mut it, &[5, 3, 9], 40);
        let end = note(&mut it, &[7, 1], 40);
        let end = note(&mut it, &[9, 9], 1);
        let equal = self.aside(SHARE, |m| {
        let equal = self.decide(step);
        let equal = |m: &mut Self, ty: &dyn Fn(&mut Self) -> Val, x, y| {
        let face = self.cof_eq(x.get(0), Val::ZERO);
        let failed = j.cx.tries <= TRIES - attempts;
        let first = note(&mut it, &[1, 2], 3);
        let first = note(&mut it, &[3, 4], 2);
        let flex = Val::nat(u64::from(j.cx.flex) | u64::from(spelled) << 1);
        let forced = self.forced_of(d, held, xs.len());
        let found = all.min_by_key(|it| it.it.cx.flex).map(|it| Unfinished {
        let found = self.catch(|m| m.within(LONG, |m| m.conv(depth, ty, a, b)));
        let from = it.marks();
        let from = self.conv.marks();
        let from = self.count(self.common(x.list, y.list));
        let front = [flex, Val::nat(self.moves().into())];
        let gave_up = std::mem::take(&mut self.conv.gave_up);
        let Goal {
        let Goal { it, from, .. } = conv.goals[at];
        let heads = [head, a].map(|v| self.open(v)).map(|v| self.stuck_head(v));
        let heads = |m: &mut Self| {
        let heap = PhantomData;
        let holds = self.premise(cx, ty, a, b) == Holds;
        let holds = |it: Val| it.as_nat().is_some_and(|it| it & !way == 0);
        let how = |_: &Self, k| match own(k) {
        let how = |_: &Self, k| Ok(How::Arg(a, k as u32));
        let is = data.cons.is_empty() && data.derived.get().is_some_and(|it| it.plain);
        let is = |x: u32| {
        let it = ask(self);
        let it = f(self, j);
        let it = self.place(cx, ty, a, b);
        let it = self.within(units, work);
        let Judgment { cx, a, b, .. } = j;
        let Judgment { mut cx, a, b, .. } = j;
        let Judgment { mut cx, a, b, .. } = j;
        let key = Val::nat(floor.0.into());
        let known = (self.known_equal(j.a, j.b)).filter(|it| j.cx.dry || it.0 & PASSED == 0);
        let known = self.conv.yes.recall(a, b)?;
        let levels =
        let list = self.cut(at.list, level);
        let lists = size_of_val(&self.goals[..]) + size_of_val(&self.types_to_make[..]);
        let long = (cx.late, began + LONG, self.conv.goals.len());
        let long = alike && failed || !alike && j.layers > layers.into();
        let long = long && (elim || other) && !soon;
        let long = std::mem::replace(&mut self.conv.long, long);
        let lowered = (self.meter.mark().1 / 3).saturating_add(DEEP) < most;
        let m: &mut Machine = self;
        let many = Vec::from_iter(10..110);
        let met = from.met as usize..self.conv.met.len();
        let met = from.met as usize;
        let met = self.conv.met.len();
        let met = self.conv.met.split_off(met);
        let met = std::mem::take(&mut self.conv.met);
        let met = |m: &mut Self| [ty.some().map_or(ty, |ty| m.force(ty)), m.open(a), m.open(b)];
        let mixed = first.or(second).is_none() && a.tag() != b.tag();
        let most = self.meter.nests_no_more_than(DEEP);
        let moved = match until {
        let mut all = Vec::from_iter(self.met[from.met as usize..].iter().map(|on| on.word()));
        let mut answer = match cx.ahead && !cx.dry {
        let mut cx = self.outermost(depth, [ty, a, b]);
        let mut done = 0;
        let mut elim = false;
        let mut first = true;
        let mut free = self
        let mut inner = cx;
        let mut it = judgment(cx, ty, f(self, j.a), f(self, j.b));
        let mut it = State::default();
        let mut j = judgment(Cx { ahead: true, ..cx }, SORT, a, b);
        let mut open = blanks.map(|x| On::Level(x.0)).peekable();
        let mut open = Vec::new();
        let mut rest = ((0, 0), Tm(0));
        let mut roads = conv.roads.iter().peekable();
        let mut seen = crate::hash::Set::default();
        let mut todo = vec![whole];
        let mut waits = false;
        let Node::Ext(n, ..) = self.terms.node(self.text_in(ext)) else {
        let none_differs = self.equivalent(region, other)
        let note = |it: &mut State, all: &[u32], times| {
        let Ok(both) = moved else {
        let on = [j.a, j.b].map(|v| self.blocker(v));
        let on = self.conv.met_since(from);
        let on = |all: &[u32]| Vec::from_iter(all.iter().map(|&k| On::Blank(BlankId(k))));
        let open = !(self.is_closed(a) && self.is_closed(b));
        let open = (a.flags() | b.flags()) & OPEN != 0;
        let open = (a.meta() || b.meta()) && self.open_blanks() != [0; 2];
        let open = j.cx.dry && self.open_in(j.a).max(self.open_in(j.b)) == Open::Terms;
        let open = self.parts(open);
        let open = |k: usize| xs.get(k) != ys.get(k) && (xs.get(k).meta() || ys.get(k).meta());
        let outer = std::mem::replace(&mut self.conv.listens, self.meter.allowances() + 1);
        let outer = std::mem::replace(&mut self.reads_empty_types, true);
        let pair = Pair {
        let pair = |why| Pair {
        let part = |a: u32, b: u32| all[(a - from.met) as usize..(b - from.met) as usize].iter();
        let parts = [x.get(1), y.get(1), x.get(3), y.get(3), x.get(2)];
        let places = [
        let plain = |v| matches!(self.kind_of(v), Some(Kind::Call | Kind::Proj));
        let read =
        let recs = &self.data(con.data).info().cons[con.at as usize].recs;
        let rest = part(at, from.met + all.len() as u32);
        let rest = self.conv.cut.is_none()
        let root = all.first().is_some_and(|it| it.it.types());
        let said = H::blank(self, Judgment { cx, ..j });
        let share = conv.shares.get(a, b).map_or(SHARE, |it| it.0 >> 1);
        let sides = |m: &mut Machine<'h>| match (first, second) {
        let size = |it: &Self| it.met.len() + it.parked.len() - (from.met + from.parked) as usize;
        let some = [
        let some = first
        let some = self.moves() != before
        let Some(&(how, known)) = self.conv.types_to_make.get(ty.0 as usize) else {
        let Some(last) = (0..count).rposition(|k| !same(a.get(k), b.get(k))) else {
        let Some(open) = known.filter(|it| it.tag() != Tag::Nat) else {
        let Some(passed) = self.implied_but(Some(j), chosen) else {
        let Some(ty) = ty.flatten() else {
        let soon = open && alike && j.layers <= layers.into() && self.applied_fields(j).is_some();
        let sort = |v| self.parts(v).to(front).from(1);
        let spelled = self.reads_empty_types && self.conv.passed_empty;
        let spent = self.meter.spent();
        let start = self.app(x.get(2), x.get(0));
        let step = self.places(cx, (a, xs, ys, count), how, |c, k, unheld| {
        let step = self.spines(cx, x, y);
        let still = cx.dry && holds(open.get(0)) && open.get(1) == Val::nat(self.moves().into());
        let stuck = |m: &mut Self, v: Val| v.stuck() && m.blocker(v).is_none();
        let terms = self.terms;
        let they_do = both.into_iter().all(|v| {
        let trial = steps * crate::limit::A_STEP;
        let trial = |m: &mut Self| m.shallow_trial((worth, deep), heads).ok();
        let tried = self.within(trial, |m| {
        let tried = |c: &mut Self, k| c.eq_by(attempt, How::Arg(a, k as u32), xs.get(k), ys.get(k));
        let tubes = cap != Differs && self.cover(cx, x.get(2), x.from(4), y.from(4), true);
        let ty = alike.then(|| read(self, j.a).or_else(|| read(self, j.b)));
        let ty = if ty == SORT {
        let ty = match j.ty {
        let ty = self.folded_reading(&Ren::bare(outer), ty, Val::NONE);
        let ty = self.force(ty);
        let ty = self.made(j.ty);
        let ty = self.made(j.ty);
        let ty = self.peek(ty);
        let ty = self.will_make(how);
        let ty = self.will_make(how);
        let typed = self.mk_tuple([j.b, ty]);
        let typed = ty != Val::NONE && !a.neutral() && !b.neutral();
        let until = if cx.dry { u64::MAX } else { began + share };
        let until = self.until(j.cx);
        let used = (a.flags() | b.flags()) as u32;
        let v = match how {
        let v = self.cheaply(v);
        let v = self.folded(how);
        let v = self.folded(how);
        let v = self.force(v);
        let waits = self.conv.met.len() * usize::from(answer == Waits);
        let waits = |it: &State, k: usize| {
        let walk = std::mem::replace(&mut self.conv.walk, ([a, b], until));
        let way = u64::from(cx.flex) | u64::from(self.reads_empty_types) << 1;
        let work = self.meter.spent() - goal.work;
        let worth = TRIAL
        let x = match (cx.used >> 6).trailing_ones() {
        let z = self.bound(&mut inner, Val::INTERVAL);
        looked,
        loop {
        m.kind_of(head) == Some(Kind::Rigid)
        Mark(places, self.marks(), attempt, walk, long, self.cut)
        Marks {
        match cut {
        match due.then(|| trial(self)).flatten() {
        match found {
        match kind {
        match kind {
        match known.map(|it| Val(it.0 & !PASSED)) {
        match on {
        match open {
        match self {
        match self.compare(cx, ty, a, b, |met| met.first().copied()) {
        match self.conv.cut.is_none() && std::mem::take(&mut self.conv.wait) != Wait::Not {
        match self.header(a) == self.header(b) && sort(a).same(sort(b)) && self.levels(cx, x, y) {
        match self.kind_of(ty) {
        match self.kind_of(ty) {
        match self.kind_of(ty) {
        match self.terms.node(t) {
        match sides.iter().any(|it| it.meta()) {
        match then {
        match word.0 >> 1 {
        matches!(v.tag(), Tag::Lam | Tag::Rec)
        met: [a, b],
        met: bool,
        mut env: Env,
        mut it: Unfinished,
        mut j: Judgment,
        mut j: Judgment,
        mut named: impl FnMut(&mut Self, usize, &[usize]) -> bool,
        mut premise: impl FnMut(&mut Self, [Val; N]) -> bool,
        Next(it)
        Next(j)
        None
        none_differs && !waits
        note(&mut it, &[2, 6], 40);
        of_met: impl FnOnce(&[On]) -> T,
        own: impl Fn(usize) -> bool,
        places: &[usize],
        rest: &mut ((usize, usize), Tm),
        same(a, b) || Conv::new(self).ask(depth as u32, [ty, a, b]).is_ok()
        same(a, b) || self.holds(judge(Cx { ahead: true, ..cx }, ty, a, b))
        same(a, b) || {
        seen: &mut crate::hash::Set<[Val; 2]>,
        self
        self
        self.0.find([a.0, b.0]).map(Val)
        self.0.put([a.0, b.0], v.0);
        self.after(j, first == second && !mixed, |m| match sides(m) {
        self.assert_kind(call, |it| matches!(it, Kind::Rigid | Kind::Call | Kind::Op));
        self.assert_kind(v, |it| it == Kind::Elim);
        self.back_to(marks);
        self.clauses(c).all(|s| {
        self.compare(cx, ty, a, b, |_| ()).0
        self.conv
        self.conv(depth, Val::NONE, a, b)
        self.conv.applied.put(f, g, Val::BOT);
        self.conv.attempt = attempt;
        self.conv.back_to(from);
        self.conv.cut = self
        self.conv.cut = Some((self.conv.attempt.0, Cut::GivesUp));
        self.conv.cut.is_none().then_some(())?;
        self.conv.cut.is_some()
        self.conv.cut.is_some()
        self.conv.fewer_goals();
        self.conv.gave_up = false;
        self.conv.goals.last_mut().expect("a goal").then = Then::Unfold;
        self.conv.goals.push(Goal {
        self.conv.goals.push(goal);
        self.conv.goals.truncate(goals);
        self.conv.judged += 1;
        self.conv.listens = outer;
        self.conv.long = long;
        self.conv.met.push(on);
        self.conv.met_once(from);
        self.conv.owed += 1;
        self.conv.parked.truncate(from.parked as usize);
        self.conv.passed
        self.conv.passed += u32::from(known.is_some_and(|it| it.0 & PASSED != 0));
        self.conv.passed += u32::from(open);
        self.conv.passed_empty
        self.conv.passed_empty
        self.conv.passed_empty = true;
        self.conv.passed_empty |= is;
        self.conv.roads.pop();
        self.conv.roads.push((goals, goal));
        self.conv.typed.recall(j.a, typed).is_some()
        self.conv.types_to_make.push((how, Val::NONE));
        self.conv.types_to_make.truncate(j.ty.0 as usize);
        self.conv.types_to_make.truncate(ty.0 as usize);
        self.conv.types_to_make.truncate(types);
        self.conv.types_to_make.truncate(types);
        self.conv.types_to_make[ty.0 as usize].1 = v;
        self.conv.unfinished = (spent, found);
        self.conv.unheld = unheld;
        self.conv.unheld.clear();
        self.conv.wait = how;
        self.conv.wait = Wait::Not;
        self.conv.walk.1 = until.saturating_add(self.meter.spent() - before);
        self.conv.why = why;
        self.decide(Next(j))
        self.decide(step) || {
        self.decide_above(self.conv.goals.len(), step)
        self.deeper();
        self.def_row(DefId(self.aux(call))).op != 0
        self.entries_equal(cx, ty, con.at, x, y, |k| {
        self.eq_by(cx, How::Given(ty), a, b)
        self.eval_in(Scope { list, ..at }, ty)
        self.force(ty)
        self.get(a, b).filter(|_| !cfg!(antt_plain_way))
        self.goals.clear();
        self.goals.shrink_to(FEW);
        self.goals.truncate(goals);
        self.heads(j)
        self.host.machine()
        self.host.machine_mut()
        self.implied() && {
        self.implied_but(None, false).is_some()
        self.is_an_empty_type(ty) && !self.reads_empty_types
        self.is_empty(self.aux(ty))
        self.lacking.clear();
        self.lacking.truncate(lacking);
        self.lacks_no_more(lacking);
        self.leave && !self.dry && !self.ahead
        self.looked = self.looked.min(self.goals.len());
        self.met.clear();
        self.met.extend(rest.filter(|on| seen.insert(on.word())));
        self.met.shrink_to(FEW);
        self.met.truncate(from.met as usize);
        self.meter.nests_at_most(most);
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
        self.meter.tick(1 + count as u64 / 8);
        self.mk(
        self.mk_tuple([self.moves(), blanks, levels, cx.stage].map(|n| Val::nat(n.into())))
        self.next(cx, How::Given(start), x.get(3), y.get(3))
        self.once.clear();
        self.once.push((from.met, size(self)));
        self.once.shrink_to(FEW);
        self.open(self.part(frame, 0))
        self.open(v)
        self.parked.clear();
        self.parked.shrink_to(FEW);
        self.parked.truncate(from.parked as usize);
        self.parts(dims)
        self.places(cx, (Val::NONE, a, b, a.len()), how, |c, k, unheld| {
        self.rank(d).cmp(&self.rank(e))
        self.read = self.read.min(self.goals.len());
        self.reads(self.outermost(depth, [ty; 3]), ty)
        self.reads_empty_types = outer;
        self.roads.clear();
        self.roads.truncate(roads);
        self.solves_nothing(j).then_some(())?;
        self.spines(cx, j.a, j.b)
        self.spines(j.cx, j.a, j.b)
        self.tick();
        self.tick();
        self.trial(GLANCE, |m| m.force(ty)).unwrap_or_else(|| {
        self.ty == SORT
        self.types_to_make.clear();
        self.types_to_make.shrink_to(FEW);
        self.types_to_make.truncate(types);
        self.wait(j, Then::Nothing);
        self.wait(Judgment { asked: true, ..j }, Then::Layer);
        self.waits(wait)
        self.walk = ([Val::NONE; 2], u64::MAX);
        self.within(2 * trial, |m| {
        sides: impl FnOnce(&mut Machine<'h>) -> [Val; 2],
        some
        Some(match (!waits.is_empty(), rest) {
        Some(match said {
        Some(passed)
        Some(self.spines(cx, j.a, j.b))
        some.iter().map(|it| it.0.words()).sum::<usize>() + 3 * lists / 8
        stage: u32,
        step
        steps: u64,
        still
        tele.iter()
        tele: &[Tm],
        they_do && !self.reads_empty_types
        tried.is_none().then_some(it)
        true
        true
        true
        tubes && cap == Holds
        Ty(self.conv.types_to_make.len() as u32 - 1)
        ty,
        ty: Ty,
        ty: Val,
        ty: Val,
        u64::from(self.conv.passed_empty && !self.reads_empty_types) * EMPTY
        units: u64,
        units: u64,
        unreachable!()
        unreachable!()
        unreachable!()
        unreachable!()
        unreachable!()
        unreachable!()
        unreachable!()
        use crate::limit::{Limit, caught, narrow};
        v
        v
        v
        v
        v.stale()
        v.tag() == Tag::Var
        values: [Val; N],
        wait,
        Waits
        which: u32,
        while (it.calls.iter()).all(|&v| v.waits() && self.kind(v) == Kind::Proj) {
        while a != b {
        while a.tag() == Tag::Flex && a != b {
        while let Some(&Goal { it, then, .. }) = self.conv.goals.get(k) {
        while let Some(&Goal { it, then, .. }) = self.conv.goals.get(self.conv.looked) {
        while let Some(it) = self.once.pop_if(|it| it.0 >= from.met) {
        while let Some(j) = todo.pop() {
        while let Some(v) = work.pop() {
        while self.conv.cut == Some((0, Cut::Long)) {
        while self.is_frame(a) && self.is_frame(b) && self.header(a) == self.header(b) {
        while self.once.pop_if(|it| it.0 >= from.met).is_some() {}
        while v.tag() == Tag::Flex {
        while v.tag() == Tag::Ne && is_frame(self.kind(v)) {
        while v.waits()
        work: impl FnOnce(&mut Self) -> T,
        work: impl FnOnce(&mut Self) -> T,
        x == y
        x == y || both.into_iter().all(|(&l, &m)| self.level(cx, l, m))
        x.get(0) == y.get(0)
        x.lv == y.lv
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
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = goal;
        } else if j.a.stale() && j.b.stale() && self.one_instance(j.cx.depth, [j.a, j.b]) {
        } else if let (Some(first), None) = (passed, self.conv.cut) {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        } {
        })
        })
        })
        })
        })
        })
        })
        });
        });
        });
        });
        });
        });
        });
        })?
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
    #[cfg(target_pointer_width = "64")]
    #[default]
    #[inline(always)]
    #[inline(always)]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[test]
    #[test]
    #[track_caller]
    #[track_caller]
    ([Val; 2], u64),
    (bool, u64, usize),
    (usize, u64),
    ) -> (Answer, T) {
    ) -> Answer {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> Option<T> {
    ) -> Option<Unfinished> {
    ) -> Option<Unfinished> {
    ) -> Result<T, Option<Unfinished>> {
    ) -> Step {
    ) -> Step {
    ) -> Step {
    ) -> T {
    /// [i, A, B, e]
    /// [r, s, line, argument]
    /// [r, s, type, cap, tubes…]
    /// `a ≡ b : ty` as they stand, where every variable in hand has a level below `depth`.
    /// `a ≡ b : ty`, or with no type as types. What must wait goes to the host.
    /// `as_functions` has not decided these sides
    /// `as_they_stand` of these sides. Err: they differ, until one of these is solved.
    /// `by_its_type`, but that an attempt which would do so is given up.
    /// `env` is on top of the stack; the caller puts `sp` back.
    /// `ground` computes what it meets; the work from which it may again, and how much it may take
    /// `leave`: parts in which no blank stands are left to the kernel.
    /// `met`: they count as the sides that were met.
    /// `opens`: [`Machine::a_comparison`], of this one or of the one of which it is a part.
    /// `share`: the work that the question may take to read; `None` if that was too little.
    /// `stage`: 0 before a horizon; the host's answers turn on it and on the solutions alone.
    /// `within`, with what stood unfinished if the allowance ran out.
    /// A comparison as a trial.
    /// A comparison of its own, whatever is under way.
    /// A comparison that the one in hand implies. If it waits it has been parked.
    /// A fresh variable of this type, 𝕀 or 𝔽.
    /// a level blank, by its parameter
    /// A native operation, or a definition whose body is still to come.
    /// A no, for good or until the next solution.
    /// a place that may solve what is wanted here is still to come
    /// A premise that others follow: if it waits, so does the whole.
    /// A side is an open blank under frames, or is stuck on one.
    /// A tactic would choose it, if it were left open.
    /// After a comparison that was cut short.
    /// after a trial that was cut short: the work before which none begins, and the least that the next may take
    /// agree. `lines`: they take a dimension, else the proof. With no type they are types.
    /// All this takes two trials at most, and a trial is whole or is not begun.
    /// an attempt on its sides has failed
    /// An elimination or operation, with an application at most, in which a blank has stood.
    /// an empty type has been met, here or perhaps by the kernel, so a yes or a no may rest on how its elements were compared
    /// are passed over; so they are for `any` pair. Gives the first of them.
    /// as conversion goes on by itself
    /// As they stand. Err: they differ, with something open on which that rests.
    /// As types, pretypes or binder sorts.
    /// at a horizon (lib.rs): nothing is put off for its cost
    /// At a stop, notes the outermost two calls, or fields of calls, that are being compared; a pair inside an attempt only if there is
    /// Before a blank is solved or waited for: does each congruence under way follow from its pair?
    /// Before anything is computed for congruence's sake: does a goal hold by its type alone?
    /// beneath two calls that were unfolded for want of a blank: the first wait ends the comparison
    /// Both sides go to their head forms, if that is due and cheap enough: the longer they have been unfolded side by
    /// Both sides under one elimination. A call that was opened on the way is still what was met.
    /// Congruence, on two neutrals that are `alike`.
    /// Does η alone make any two elements of this type equal? No claims nothing.
    /// Domain and codomain of a Π over no proof.
    /// Drops repeats from a long list of what was met since `from`. Each parked pair keeps the first of each entry in its own range.
    /// Each frame takes apart an element of an empty type, not always the same one.
    /// Each once.
    /// each with its part of `met`
    /// Enters a place whose type names one that has not held, for the blanks that it solves: its yes does not count yet. `false`: the layer ends here.
    /// entry k of a telescope of the type, at these entries
    /// Equal as they stand, or an open blank stands in them.
    /// equal values; 1 if the comparison read the type, and then `typed` has the second with that type
    /// fields of calls that were met applied: the application, or ⊥ once they have been tried as functions
    /// For a comparison of these as they stand.
    /// For messages: a stop is noted only if at most this many allowances are running.
    /// for what it has noted, for this reason
    /// for words: the blanks without which the comparisons under way have gone on
    /// Has something come of the solutions so far for what was met since?
    /// How deep a step of the comparison in hand may nest before that counts as long.
    /// how many level equations were handed to the host
    /// how many solutions there were when `tries` was whole
    /// How often a comparison that solves nothing has passed a blank at a type with one element.
    /// how often a comparison that solves nothing has passed over a blank at a type with one element
    /// how often an attempt on these sides has been given up
    /// how often the sides have been unfolded side by side, and from when on their head forms are tried again
    /// inside an attempt
    /// It has no constructor and no index, so that any two elements are equal.
    /// it has one at most, and η gives none: an empty type stands in it
    /// it has one element
    /// It holds by its type alone. A blank that is passed over so is counted.
    /// it is long, and nothing in it is open
    /// it is put off, since it costs much and something in it is open
    /// its attempt is given up
    /// its type may come to have one element
    /// Names all on which it turns whether a pair waits.
    /// names what the host may do
    /// No later stage will take up what waits.
    /// no other. Two types at the root are the comparison itself, and are passed over.
    /// no variable in hand has this level or a greater one
    /// No, if that is seen at once.
    /// Notes the first goals from this one on, as far as each follows from those before it, with the types that count.
    /// Nothing is open in it; such an elimination is not run to see that.
    /// Nothing is solved or parked. What a no rests on is noted.
    /// nothing is solved or parked: the sides are compared as they stand
    /// nothing of it is put off any more; the work at which it is long; the place of its first goal
    /// Nothing will be computed with what rests on the pair in hand.
    /// Of a data type in head form, by the rules that are in force.
    /// Of a pair with nothing open that may be left to the kernel: whether it is to be compared all the same.
    /// Of a reference at arguments.
    /// Of a type whose variables have levels below `depth`.
    /// Of a value that waits: the definition at its head, if it is one, and whether an eliminator or a projection waits.
    /// of empty types any heads do.
    /// of record types, whether they were seen to have one element
    /// of the entries at this level of two values of a blank
    /// Of the last stop at the limit.
    /// Of two sides that are alike: the outermost application of a field on the left, and the two fields, if they differ.
    /// of types, what `reads` found
    /// One head under the same kinds of frame. The head may be what an eliminator is about to take apart. Beneath eliminators
    /// One place of a layer that may go on past it. `Differs`: the layer ends here.
    /// One side at least waits, and congruence has not decided.
    /// One solution at two places, or one function that keeps its type at two lists of arguments, which are soon seen to be equal.
    /// Pairs of their arguments come first.
    /// pairs that are equal if the long comparison holds
    /// pairs that waited, until the next solution
    /// Places in order, the last in the loop. `named`: whether the type of place k names one that has not held.
    /// Runs what solutions have let through. No: something of it failed, and the comparison is given up.
    /// See [`Conv::look`].
    /// side, the more it may cost, and the longer the next trial waits.
    /// Sides that are stuck on one head have types of their own, which are equal if the whole holds: if one is read, the spines are equal.
    /// Steps while the head ranks above `floor`. A frame is made again only when what it eliminates has come to rest.
    /// stuck values that congruence does not make equal; 1 if an attempt found that
    /// that shows only under η
    /// The answer in hand rests on this.
    /// The arguments of two applications or constants, which stand from part `front` on; the first `count` of them.
    /// the attempt of the goal on top has been given up
    /// The comparison has spent its share: it waits, or goes on, or is asked of the kernel.
    /// The comparison in hand has been cut short, so its answer is thrown away.
    /// the comparison in hand, and the work at which it is put off; what each may take the next time
    /// the comparison is given up
    /// the domain at argument k of an application or a constant
    /// The eliminator of an `Elim` frame at its arguments, with the scrutinee (1) or without (0).
    /// the flags of the dimension and cofibration variables in hand
    /// The goal on top waits for an attempt.
    /// The goal's attempt has spent its share. The unfoldings get theirs, as the sides stand; then the attempt a greater one.
    /// the goals below this place are not at a type that is seen to have one element
    /// the goals below this place imply the congruences under way
    /// the goals that are on their other road, each with its place among the others
    /// The greater unfolds first.
    /// The head form of a type, if it is cheap.
    /// The head form of a type.
    /// The head form of the type at which the sides are compared; none if they are types.
    /// The head form of the type.
    /// The host's look at two types, of which the pair in hand is a part. It may solve, on a share; it parks and decides nothing.
    /// the host's word for the reason
    /// The judgment on the sides that a move gives; inside an attempt, if it ends within what the attempt may spend.
    /// The judgment that the goal waited for is decided.
    /// The kernel has found them equal.
    /// the kernel will make the same comparison
    /// The kernel's word on the comparison in hand, which is long and has nothing open. None: it is to be made here.
    /// The mark of a yes that is found now.
    /// The number of the binders that a comparison of these opens; 0, if it can keep nothing.
    /// the number of the binders that this comparison opens, if it may keep something
    /// the open blanks and levels on which the answer in hand rests
    /// the outermost attempt's goal, and the work at which it is given up
    /// the pair holds when what was parked beneath it holds
    /// the pair is to be parked in the place of that
    /// The pair waits for what was met since, in the place of what was parked since.
    /// The parts of two types, through records and function types, that name no earlier part and are stuck on both sides.
    /// the places of the layer that waited last which have not held; and that layer's pair, with the right side as it is parked
    /// The rules that go by the type.
    /// the same after the arguments of two fields that are equal as functions
    /// The same for a pair that may be solved. If its type has one element at most, any solution serves, so goals at such types
    /// The same if a few unfoldings give it; else a type that waits.
    /// The same of a data type in head form.
    /// The same of a step that has left goals from `base` on.
    /// The same of a table that only spares work.
    /// The same of the domain at argument k of an application or a constant. `rest`: how far its type's text was read.
    /// The same, beneath frames of one kind.
    /// The same; none, if it is long.
    /// The second key of what is kept of a type.
    /// the sides are stuck, and η may still make them equal
    /// The sides are types.
    /// the sides as the comparison met them
    /// the sides have one type only if a place holds that waits
    /// the sides were unfolded for want of a blank, and wait folded if something beneath waits
    /// The two are equal, at this type if that was read. `long`: they are found again when they are made again.
    /// the type has been looked at, and η does not act yet
    /// The type that the entry at this level has where a blank's value stands.
    /// the types of neutrals that wait
    /// The value is found again when it is made again, as far as so many objects.
    /// The value is stuck on a variable, at a type without η: nothing closed is equal to it, but by an axiom of an empty type.
    /// The work at which the attempt in hand is given up, or the comparison put off.
    /// the work spent at the last stop that was noted, and the two calls that were being compared then
    /// these are compared in its place
    /// To hold by the type alone would leave a blank with nothing to take, since η gives no element here.
    /// Two applications of one declared constant, which has `front` parts before its arguments.
    /// Two calls in `first` whose comparison does not end in a trial of so many steps. If all end, the two types are compared further.
    /// Two calls of one definition have met, and an argument may be an open blank.
    /// Two calls of one definition: the places that its body forces, then the others as they stand.
    /// Two fields of calls that are met again under other arguments are compared once, as functions.
    /// Two head forms, not both stuck.
    /// Two levels that differ, one of them open. If the equation waits, the host keeps it.
    /// Two systems are equal when their faces cover the same and, under each clause, the components that hold there
    /// Two tuples, entry by entry. `own`: the entry is compared at `ty` itself, of which the parameters alone are read.
    /// Two values of one blank.
    /// Under each clause of `c`, with the values moved there.
    /// values that were found different; 1 if an attempt found that
    /// What `ask` gives if two elements of an empty type are told apart: for asking whether a term can be written without a variable.
    /// what `clauses` found
    /// what `descend` came to
    /// What `f` makes of the judgment at another type.
    /// what `forced_of` found
    /// what `greatest_atom` found
    /// what `ground` found
    /// what `principal_of` found under many frames
    /// What a frame eliminates.
    /// what is left of the function type after these arguments
    /// What two frames eliminate.
    /// where `met_once` last ran, ascending, with the size that it left
    /// Whether a text under the places from `base` to `at` names one of `places`, which ascend: those that have not held. A place
    /// Whether two neutrals are found to have one type and to be equal at it, within an allowance.
    /// whose type names one is not compared, and so has not held either.
    /// Work with a bound of its own, which is not taken from the share of the comparison in hand.
    [usize; 6],
    a == b
    Again(Val, Val),
    ahead: bool,
    All,
    apart: Pairs,
    applied: Pairs,
    Arg(Val, u32),
    asked: bool,
    AtMostOne,
    attempt: (usize, u64),
    behind: bool,
    Blank(BlankId),
    Cod(Ty, Run<'h>),
    const MOST: usize = 1 << 21;
    cut: Option<(usize, Cut)>,
    Dear,
    Differs,
    Done(bool),
    dry: bool,
    Entry(Ty, u32, u32, Run<'h>),
    Eta,
    Eta,
    Eta,
    failed: bool,
    flex: bool,
    fn after(
    fn applied_fields(&mut self, j: Judgment) -> Option<(Val, Val, Val)> {
    fn arguments(&mut self, cx: Cx, a: Val, b: Val, front: usize, count: usize) -> Step {
    fn as_functions(&mut self, j: Judgment) -> Option<Step> {
    fn aside(&mut self, work: u64, comparison: impl FnOnce(&mut Self) -> bool) -> Option<bool> {
    fn at_blank(&mut self, mut j: Judgment) -> Option<Step> {
    fn attempt(self, tries: u8) -> Cx {
    fn back_to(&mut self, from: Marks) {
    fn begin_attempt(&mut self, j: Judgment) -> Cx {
    fn beneath(&mut self, j: Judgment, cx: Cx, ty: Ty, f: impl Fn(&mut Self, Val) -> Val) -> Step {
    fn blank(_: &mut Conv<'_, 'h, Self>, _: Judgment) -> Said {
    fn blank(conv: &mut Conv<'_, 'h, Self>, it: Judgment) -> Said;
    fn by_its_type(&mut self, j: Judgment) -> Step {
    fn by_their_spines(&mut self, mut j: Judgment) -> Step {
    fn by_this_type(&mut self, j: Judgment, ty: Val) -> Step {
    fn calls_have_met(&mut self, _depth: u32, _both: [Val; 2]) {}
    fn catch_up(&mut self) -> bool {
    fn catch_up(&mut self) -> bool;
    fn caught_up(&mut self, from: Marks) -> bool {
    fn cheaply(&mut self, ty: Val) -> Val {
    fn coercions(&mut self, cx: Cx, x: Run<'h>, y: Run<'h>) -> Step {
    fn compare<T>(
    fn composites(&mut self, cx: Cx, x: Run<'h>, y: Run<'h>) -> bool {
    fn constants(&mut self, cx: Cx, a: Val, b: Val, front: usize) -> Step {
    fn cover(&mut self, mut cx: Cx, ty: Val, x: Run<'h>, y: Run<'h>, lines: bool) -> bool {
    fn cut_at(&mut self, at: usize, cut: Cut) -> Step {
    fn decide(&mut self, step: Step) -> bool {
    fn decide_above(&mut self, base: usize, mut step: Step) -> bool {
    fn deep(&self) -> u32 {
    fn deref(&self) -> &Machine<'h> {
    fn deref_mut(&mut self) -> &mut Machine<'h> {
    fn domain_names(
    fn empty(&self) -> u64 {
    fn entries_equal(
    fn environments(&mut self, cx: Cx, a: Val, b: Val) -> bool {
    fn eq(&mut self, cx: Cx, ty: Ty, a: Val, b: Val) -> bool {
    fn eq_at(&mut self, cx: Cx, ty: Val, a: Val, b: Val) -> bool {
    fn eq_by(&mut self, cx: Cx, how: How<'h>, a: Val, b: Val) -> bool {
    fn eta(&mut self, j: Judgment) -> Step {
    fn fewer_goals(&mut self) {
    fn fields(&mut self, cx: Cx, ty: Ty, c: crate::globals::ConId, x: Run<'h>, y: Run<'h>) -> Step {
    fn folded(&mut self, how: How<'h>) -> Val {
    fn forced_places(&mut self, j: Judgment) -> Option<Step> {
    fn functions(&mut self, cx: Cx, f: Val, g: Val) -> bool {
    fn give_up(&mut self) -> Step {
    fn goes_on(&mut self, mut v: Val) -> bool {
    fn has_equal_elements(&mut self, ty: Val) -> bool {
    fn has_one_element(&mut self, mut cx: Cx, ty: Val, formers: &mut u32) -> bool {
    fn heads(&mut self, j: Judgment) -> Step {
    fn held_at_its_type(&mut self, j: Judgment) -> bool {
    fn holds(&mut self, step: Step) -> bool {
    fn implied(&mut self) -> bool {
    fn implied_but(&mut self, pair: Option<Judgment>, any: bool) -> Option<Option<usize>> {
    fn is_closed(&mut self, v: Val) -> bool {
    fn is_last(&self) -> bool {
    fn is_put_off_now(&mut self) -> bool {
    fn judges(&mut self, _: &mut Option<u64>) -> Option<bool> {
    fn judges(&mut self, share: &mut Option<u64>) -> Option<bool>;
    fn keep_whole(&mut self, v: Val, room: &mut u32) {
    fn keeps(_: &mut Conv<'_, 'h, Self>, _: Judgment) -> bool {
    fn keeps(conv: &mut Conv<'_, 'h, Self>, it: Judgment) -> bool;
    fn known_equal(&self, a: Val, b: Val) -> Option<Val> {
    fn leaves(&mut self, j: Judgment, ty: Val) -> bool {
    fn leaves(self) -> bool {
    fn left(&mut self) -> Step {
    fn level(&mut self, cx: Cx, l: Level, m: Level) -> bool {
    fn levels(&mut self, _: Level, _: Level) -> Answer {
    fn levels(&mut self, cx: Cx, x: Levels, y: Levels) -> bool {
    fn levels(&mut self, l: Level, m: Level) -> Answer;
    fn long_among(
    fn look_back(&mut self) -> bool {
    fn machine(&self) -> &Machine<'h> {
    fn machine(&self) -> &Machine<'h>;
    fn machine_mut(&mut self) -> &mut Machine<'h> {
    fn machine_mut(&mut self) -> &mut Machine<'h>;
    fn marks(&self) -> Marks {
    fn may_compute(&mut self, head: Val) -> bool {
    fn may_judge(&mut self) -> bool {
    fn may_judge(&mut self) -> bool;
    fn met_once(&mut self, from: Marks) {
    fn met_since(&self, from: Marks) -> Vec<Val> {
    fn must_wait(&mut self, j: Judgment, from: Marks, why: u8) -> Step {
    fn names_one(&mut self, t: Tm, (base, at): (usize, usize), places: &[usize]) -> bool {
    fn next(&mut self, cx: Cx, how: How<'h>, a: Val, b: Val) -> Step {
    fn no_place_passes_32_bits() {
    fn note_what_follows(&mut self, first: usize) {
    fn now(&mut self, cx: Cx) -> Val {
    fn of(word: Val) -> On {
    fn one_instance(&mut self, depth: u32, [a, b]: [Val; 2]) -> bool {
    fn other_road(&mut self, mut goal: Goal) -> Step {
    fn out_of_reach(&mut self, ty: Ty, mut v: Val) -> bool {
    fn park(&mut self, _: Pair, _: &[On]) {
    fn park(&mut self, j: Judgment, from: Marks) {
    fn park(&mut self, pair: Pair, on: &[On]);
    fn place(&mut self, cx: Cx, ty: Ty, a: Val, b: Val) -> Answer {
    fn place_behind(&mut self, cx: Cx, [head, a, b]: [Val; 3]) -> bool {
    fn place_by(&mut self, cx: Cx, how: How<'h>, a: Val, b: Val) -> Answer {
    fn places(
    fn plain_pi(&self, t: Tm) -> Option<(Tm, Tm)> {
    fn principals(&mut self, cx: Cx, a: Val, b: Val) -> bool {
    fn reads(&mut self, mut cx: Cx, ty: Val) -> Reads {
    fn recall(&mut self, j: Judgment) -> Option<bool> {
    fn recall(&self, a: Val, b: Val) -> Option<Val> {
    fn refuted(&mut self, j: Judgment, from: Marks) -> Option<Val> {
    fn remember(&mut self, [ty, a, b]: [Val; 3], long: bool, passed: u64) {
    fn settle(&mut self, goal: Goal, answer: bool) -> Step {
    fn solves_nothing(&mut self, j: Judgment) -> bool {
    fn spines(&mut self, cx: Cx, a: Val, b: Val) -> Step {
    fn still_refuted(&mut self, cx: Cx, known: Option<Val>) -> bool {
    fn take_up(&mut self, mut j: Judgment, first: bool) -> Step {
    fn try_heads(&mut self, j: &mut Judgment) -> bool {
    fn types_first(_: &mut Conv<'_, 'h, Self>, _: Judgment) {}
    fn under_each<const N: usize>(
    fn unfold_pair(&mut self, mut j: Judgment, alike: bool) -> Step {
    fn until(&self, cx: Cx) -> u64 {
    fn v_types(&mut self, cx: Cx, x: Run<'h>, y: Run<'h>) -> bool {
    fn wait(&mut self, it: Judgment, then: Then) {
    fn waits(&mut self, how: Wait) -> Step {
    fn way_at(&self, ty: Val) -> Val {
    fn what_was_met_is_kept_once_for_each_pair_that_waits() {
    fn word(self) -> Val {
    fn would_be_chosen(&self, _: BlankId) -> bool {
    Fold,
    follows: Vec<[Val; 3]>,
    from: Marks,
    gave_up: bool,
    Given(Val),
    given_up: u32,
    GivesUp,
    GLANCE << (2 * given_up).min(40)
    goals: Vec<Goal>,
    GoesOn,
    heap: PhantomData<&'h ()>,
    Holds,
    Holds,
    Is(bool),
    it: Judgment,
    judged: u64,
    judged: u64,
    Judgment {
    kind.tag() == Tag::Flex
    landed: Pairs,
    Layer,
    layers: u32,
    leave: bool,
    let (looked, layers, wait, asked, given_up) = (false, 0, 0, false, 0);
    Level(u32),
    listens: u32,
    Long,
    long: (bool, u64, usize),
    looked: bool,
    looked: usize,
    Marks,
    met: u32,
    met: Vec<On>,
    Next(judgment(cx, ty, a, b))
    Next(Judgment),
    no: Pairs,
    Not,
    Nothing,
    once: Vec<(u32, usize)>,
    One,
    Open(BlankId),
    opens: u32,
    Option<(usize, Cut)>,
    Other,
    owed: u32,
    owed: u32,
    parked: u32,
    parked: Vec<(Pair, u32, u32)>,
    Parts,
    passed: u32,
    passed: u32,
    passed_empty: bool,
    Place(Val, Val, u32),
    pub a: Val,
    pub a: Val,
    pub atoms: Pairs,
    pub b: Val,
    pub b: Val,
    pub calls: [Val; 2],
    pub clauses: Pairs,
    pub cx: Cx,
    pub depth: u32,
    pub depth: u32,
    pub depth: u32,
    pub fn a_comparison(&mut self, sides: [Val; 3]) -> u32 {
    pub fn a_few_steps(&mut self, mut v: Val) -> Val {
    pub fn alike(&mut self, mut a: Val, mut b: Val) -> bool {
    pub fn as_they_stand(&mut self, mut j: Judgment) -> bool {
    pub fn ask(&mut self, depth: u32, [ty, a, b]: [Val; 3]) -> Result<(), Option<On>> {
    pub fn at_type<T>(
    pub fn below(&mut self, frame: Val) -> Val {
    pub fn bound(&mut self, cx: &mut Cx, ty: Val) -> Val {
    pub fn bound_dims(&mut self, cx: &mut Cx, ext: Val) -> Run<'h> {
    pub fn by_spelling<T>(&mut self, ask: impl FnOnce(&mut Self) -> T) -> T {
    pub fn come_to_nothing(&mut self, [mut a, mut b]: [Val; 2]) -> bool {
    pub fn conv(&mut self, depth: usize, ty: Val, a: Val, b: Val) -> bool {
    pub fn conv_tele(
    pub fn conv_ty(&mut self, depth: usize, a: Val, b: Val) -> bool {
    pub fn conv_unless_long(&mut self, depth: usize, [ty, a, b]: [Val; 3]) -> Option<bool> {
    pub fn descend(&mut self, start: Val, floor: DefId) -> Val {
    pub fn elim_whole(&mut self, v: Val, scrutinee: usize) -> Val {
    pub fn former(&mut self, ty: Val) -> Val {
    pub fn get(&self, a: Val, b: Val) -> Option<Val> {
    pub fn glance(&mut self, ty: Ty) -> Val {
    pub fn has_met_an_empty_type(&self) -> bool {
    pub fn head_call(&mut self, mut v: Val) -> (Option<DefId>, bool) {
    pub fn is_an_empty_type(&mut self, ty: Val) -> bool {
    pub fn is_cut(&self) -> bool {
    pub fn is_empty(&mut self, d: u32) -> bool {
    pub fn is_introduction(&self, v: Val) -> bool {
    pub fn is_open(&self, on: On) -> bool {
    pub fn is_operation(&mut self, call: Val) -> bool {
    pub fn is_read(&mut self, depth: u32, ty: Val) -> Reads {
    pub fn look(&mut self, part: Cx, depth: u32, [a, b]: [Val; 2]) {
    pub fn made(&mut self, ty: Ty) -> Val {
    pub fn never_finished(
    pub fn new(host: &'a mut H) -> Self {
    pub fn note(&mut self, on: On) {
    pub fn outermost(&self, depth: u32, all: [Val; 3]) -> Cx {
    pub fn passed(&self) -> u32 {
    pub fn precedence(&mut self, d: DefId, e: DefId) -> Ordering {
    pub fn premise(&mut self, cx: Cx, ty: Val, a: Val, b: Val) -> Answer {
    pub fn put(&mut self, a: Val, b: Val, v: Val) {
    pub fn rank(&mut self, d: DefId) -> (u128, u32, DefId) {
    pub fn reset(&mut self) {
    pub fn stand(&mut self, mut cx: Cx, ty: Val, a: Val, b: Val) -> Result<(), Vec<On>> {
    pub fn stuck_parts(&mut self, whole: Judgment, found: &mut Vec<Judgment>) {
    pub fn take_nothing(&mut self, both: [Val; 2]) -> bool {
    pub fn type_of_pair(&mut self, j: Judgment) -> Option<Val> {
    pub fn type_of_place(&mut self, blank: Val, level: u32) -> Val {
    pub fn types(self) -> bool {
    pub fn unfinished(&self) -> Option<Unfinished> {
    pub fn unify(
    pub fn was_judged(&mut self, [ty, a, b]: [Val; 3]) {
    pub fn will_make(&mut self, how: How<'h>) -> Ty {
    pub fn within_its_own<T>(
    pub fn within_or_unfinished<T>(
    pub grounding: bool,
    pub grounds: Pairs,
    pub host: &'a mut H,
    pub late: bool,
    pub met: [Val; 2],
    pub trees: (u64, u64),
    pub ty: Val,
    pub types: Pairs,
    pub why: u8,
    pub(crate) fn cut_to(&mut self, Mark(places, marks, attempt, walk, long, cut): Mark) {
    pub(crate) fn levels_may_meet(&mut self, x: Levels, y: Levels) -> bool {
    pub(crate) fn mark(&self) -> Mark {
    pub(crate) fn note_the_unfinished(&mut self) {
    pub(crate) fn words(&self) -> usize {
    pub(crate) forced: Pairs,
    pub(crate) heads: Pairs,
    pub(crate) lacking: Vec<crate::blank::Lacked>,
    read: usize,
    reading: Pairs,
    rest: [Val; 3],
    roads: Vec<(usize, Goal)>,
    shares: Pairs,
    since: u32,
    stage: u32,
    Stands(BlankId),
    stops: bool,
    then: Then,
    trials: (u64, u64),
    tries: u8,
    ty: Ty,
    type Target = Machine<'h>;
    typed: Pairs,
    types_to_make: Vec<(How<'h>, Val)>,
    unfinished: (u64, Option<Unfinished>),
    Unfold,
    unheld: Vec<usize>,
    units: Pairs,
    use super::{BlankId, On, Pair, State, Val};
    used: u32,
    wait: u32,
    wait: Wait,
    waited: Pairs,
    Waits(u8),
    Waits,
    walk: ([Val; 2], u64),
    Whole,
    why: u8,
    work: u64,
    Yes,
    yes: Pairs,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq, Debug)]
#[derive(Clone, Copy, PartialEq, Default)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Default)]
#[derive(Default)]
#[inline(always)]
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! after a no waits on a stack of goals.
//! beside it go on if their types do not name it.
//! Conversion. It is typed, but a type is made only where η asks for it or a variable is bound.
//! the later definition is unfolded. The last premise of a rule is taken up in a loop, and what may still decide
//! Two calls of one definition are first compared by their arguments (an attempt, whose no is never the answer); else
//! Where a blank stands in the way the host is asked. A pair that must wait answers no and is parked; the places
/// A comparison that waits. With no type the sides are types.
/// A judgment that holds if the one in hand does, and what to do if that one fails.
/// A mark on a yes that is kept: nothing was solved for it, and it passed over a blank at a type with one element, so a comparison
/// A place in `State::types_to_make`.
/// A table keyed by two words. It forgets all when it is full.
/// After so many attempts that failed, or layers unfolded side by side, head forms are tried: soon if the sides are
/// Attempts on a path beneath one that failed.
/// closed, later if not, since these may meet above what the head forms would open.
/// Does conversion tell the elements of a type apart, now and under every solution?
/// From so many goals on, not every unfolded pair is remembered.
/// How long `met` and `parked` were, and the counts of `owed` and `passed`.
/// How many formers a look for a type's one element goes through.
/// Inside an attempt, two calls whose arguments are refused within so many judgments are unfolded where they stand.
/// Of a long comparison, this many first goals are remembered.
/// that may solve has to be made anew.
/// The reasons that conversion gives itself; the host's lie above.
/// The room for binders in a row with which a comparison of function types begins.
/// The room for goals, and for types to make.
/// The same of how deep one of its steps nests.
/// The same: it may rest on an empty type.
/// The two sides are types.
/// The work after which a comparison with nothing open is asked of the kernel.
/// The work after which an attempt is given up, if it has been so often before.
/// The work from which a yes, and an attempt's no, is remembered.
/// The work that a comparison in which something is open may take at first while the text is read. Two fields get as much
/// The work that a first trial of head forms may take.
/// The work that a look at a type may take where it may turn out not to be needed.
/// to be found equal as functions, and two sides that took as much are kept in the tables.
/// Two calls of one definition whose arguments were not found equal.
/// What a comparison may wait for.
/// What a no means.
/// What becomes of a goal, whatever is under way above it.
/// What the host says of a pair in which a blank heads or blocks a side.
/// Where the type of a judgment is to be had.
/// Whoever compares values in which blanks may stand.
/// With no host a blank is compared as it stands.
const AT_ONCE: u64 = 64;
const DEEP: u32 = 100_000;
const EMPTY: u64 = 8;
const FORMERS: u32 = 256;
const FRONT: usize = 64;
const GLANCE: u64 = 1 << 12;
const LONG: u64 = 1 << 19;
const MANY: usize = 1 << 12;
const MOST: usize = 1 << 26;
const PASSED: u64 = 4;
const RUN: usize = 32;
const SHARE: u64 = 1 << 16;
const SIDE_BY_SIDE: [[u8; 2]; 2] = [[2, 4], [16, 16]];
const TRIAL: u64 = 1 << 14;
const TRIES: u8 = 64;
const UNTYPED: Val = Val(1);
const WORTH: [u64; 2] = [8, 8];
enum Cut {
enum Step {
enum Then {
enum Wait {
fn is_frame(kind: Kind) -> bool {
fn judge(cx: Cx, ty: Ty, a: Val, b: Val) -> Step {
fn judgment(cx: Cx, ty: Ty, a: Val, b: Val) -> Judgment {
fn patience(given_up: u32) -> u64 {
fn same(a: Val, b: Val) -> bool {
impl Cx {
impl Judgment {
impl On {
impl Pairs {
impl State<'_> {
impl<'a, 'h, H: Host<'h>> Conv<'a, 'h, H> {
impl<'h, H: Host<'h>> Deref for Conv<'_, 'h, H> {
impl<'h, H: Host<'h>> DerefMut for Conv<'_, 'h, H> {
impl<'h> Host<'h> for Machine<'h> {
impl<'h> Machine<'h> {
mod tests {
pub const LEVELS_APART: u8 = 1;
pub const SORT: Ty = Ty(u32::MAX);
pub const TYPE_NOT_KNOWN: u8 = 0;
pub enum Answer {
pub enum How<'h> {
pub enum On {
pub enum Reads {
pub enum Said {
pub struct Conv<'a, 'h, H> {
pub struct Cx {
pub struct Judgment {
pub struct Pair {
pub struct Pairs(Exact<2>);
pub struct State<'h> {
pub struct Ty(pub u32);
pub struct Unfinished {
pub trait Host<'h>: Sized {
pub(crate) struct Mark(
struct Goal {
struct Marks {
use Answer::*;
use crate::bitset::BitSet;
use crate::blank::Open;
use crate::cube::FIELDS;
use crate::globals::{DataId, DefId};
use crate::hash::Set;
use crate::level::FIRST_BLANK;
use crate::limit::{Limit, limit, narrow};
use crate::machine::{Exact, FEW, Machine};
use crate::read::Ren;
use crate::scope::{Entry, Scope};
use crate::term::{BlankId, Level, Levels, Node, Tm};
use crate::value::*;
use crate::view::Stopped;
use std::cmp::Ordering;
use std::marker::PhantomData;
use std::ops::{Deref, DerefMut};
use Step::*;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
