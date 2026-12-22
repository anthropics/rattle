










































































































                                    let [a, b] = both.map(|pi| m.pi_cod(pi, Val::STAR));
                                    m.eq(cx, SORT, a, b)
                                [a, b],
                                [a, b].map(|v| self.entry_type(v, FIELDS, k, |_, j| earlier[j]));
                                m.app(a, Val::STAR),
                                m.app(b, Val::STAR),
                                m.pi_cod(ty, Val::STAR),
                                self.as_kind(dom, &[Kind::ProofSort]).get(0),
                                |m, both| {
                                },
                            && !j.cx.flex
                            && self.meter.spent() >= self.conv.rest)
                            && self.under_each(
                            ),
                            );
                            .under_each(faces, [ty, a, b], |m, [ty, a, b]| m.eq_at(cx, ty, a, b)),
                            earlier.push(self.bound(&mut cx, p));
                            equal
                            let (cod, a, b) = (
                            let [p, q] =
                            let equal = self.eq(cx, SORT, p, q);
                            m.eq_at(cx, cod, a, b)
                        && !matches!(self.terms.node(f), Node::Def(..))
                        && (0..self.tele(a, FIELDS).len()).all(|k| {
                        && self
                        && self.under_each(face, [ty, a, b], |m, [ty, a, b]| m.eq_at(cx, ty, a, b)),
                        (self.plain_pi(t), self.plain_pi(u))
                        .1
                        .conv
                        .is_some_and(|at| at >= base && at + 1 >= self.conv.goals.len()) =>
                        .iter()
                        .needed
                        .position(|c| self.holds_under(c, s));
                        .put(ty, ty, if one { Val::TOP } else { Val::BOT });
                        .step_by(2)
                        .units
                        [ty, a, b],
                        assert!(kind == Kind::ElimPart);
                        break;
                        DataId(self.aux(cases))
                        let ty = self.subst(ty, s);
                        return Done(false);
                        return Done(true);
                        self.eq(cx, SORT, dom, other)
                        self.eq_at(cx, ty, u, v)
                        self.part(dom, 0),
                        |m, [ty, a, b]| {
                        || self.conv.soft
                        }),
                        },
                    && !j.resumed =>
                    && (gave_up
                    && self.cover(cx, x.get(0), x.from(1), y.from(1), false),
                    (env, t) = (self.bind(env, x), cod);
                    (env.top, other.top, t, u) = (env.top + 1, other.top + 1, cod, cod2);
                    ));
                    );
                    ..goal
                    ..goal
                    ..goal
                    [a, b].map(|v| self.vproj(p(self, 0), p(self, 1), p(self, 2), p(self, 3), v));
                    _ => {
                    assert!(self.aux(of) == d.0);
                    assert!(self.part(v, usize::from(kind == VProj)).atom().is_some());
                    break false;
                    continue;
                    Done(answer)
                    earlier.push(self.bound(&mut cx, field));
                    else {
                    entered
                    false => Done(false),
                    false => Done(false),
                    false => j.cx.tries = j.cx.tries.saturating_sub(1),
                    if !self.eq(cx, SORT, dom, dom2) {
                    if self
                    if self.has_one_element(cx, ty, &mut formers) {
                    j.cx.calls > 0
                    j.cx.tries > 0
                    kind => {
                    Kind::Cases => self.owner(Tm(self.aux(cases))),
                    let (dom, dom2) = (self.eval(env, dom), self.eval(other, dom2));
                    let (dom, other) = (self.pi_dom(a), self.pi_dom(b));
                    let (Some((dom, cod)), Some((dom2, cod2))) =
                    let began = self.meter.spent();
                    let body = self.subst(system.get(2 * live.expect("a face holds") + 1), s);
                    let cod = self.cheaply(cod);
                    let cod = self.pi_cod(ty, x);
                    let dom = self.eval(env, dom);
                    let entered = self.enter(pi);
                    let family = self.cheaply(family);
                    let family = self.family(ty, dims);
                    let far = !cx.flex && !cx.apart && 8 * self.conv.sought <= began;
                    let field = self.cheaply(field);
                    let field = self.entry_type(ty, FIELDS, k, |_, j| earlier[j]);
                    let fields = self.mk_tuple(fields);
                    let fields = Vec::from_iter(labels.iter().map(|&l| self.proj(v, l)));
                    let goal = self.conv.goals.pop().expect("a goal");
                    let live = system
                    let mut formers = if far { u32::MAX } else { short };
                    let short = if cx.flex { FORMERS } else { FORMERS / 8 };
                    let sort = self.app(c.get(2), r);
                    let sort = self.force(sort);
                    let ty = self.force(ty);
                    let ty = self.later(env, ty);
                    let ty = self.type_of(v.get(0));
                    let typed = self.mk_tuple([j.b, ty]);
                    let x = self.bound(&mut cx, dom);
                    let x = self.bound(&mut cx, dom);
                    let x = self.bound(&mut cx, dom);
                    m.uncover(v)
                    matches!(self.terms.node(x), Node::Var(0))
                    return Done(
                    return Done(false);
                    return Done(false);
                    return Done(false);
                    return Done(self.under_each(
                    return known == Val::TOP;
                    return true;
                    said = (answer, self.cost());
                    self.app(body, arg)
                    self.as_kind(of, SORTS);
                    self.as_kind(sort, SORTS);
                    self.as_kind(ty, &[Kind::Sub])
                    self.clauses(self.part(dom, 0)).len() == 0
                    self.conv
                    self.conv(depth, ty, x, y)
                    self.conv.attempt.1 = self.meter.spent() + ATTEMPT;
                    self.conv.cut = Some((self.conv.looked, true));
                    self.conv.gave_up = !answer;
                    self.conv.goals.truncate(at + 1);
                    self.conv.goals.truncate(base);
                    self.conv.looked = self.conv.looked.min(self.conv.goals.len());
                    self.conv.needed = ([Val::NONE; 2], None);
                    self.conv.no.put(j.a, j.b, Val::nat(j.cx.flex.into()));
                    self.conv.sought += if far { self.meter.spent() - began } else { 0 };
                    self.conv.typed.put(j.a, typed, Val::NONE);
                    self.conv.types_to_make[j.ty.0 as usize].1
                    self.entries_equal(cx, ty, (INDICES, None), x.from(4), y.from(4), |_| false);
                    self.eq_at(cx, p(self, 2), x, y)
                    self.eq_at(cx, p(self, 3), x, y)
                    self.has_one_element(cx, cod, formers)
                    self.has_one_element(cx, family, formers)
                    self.has_one_element(cx, field, formers)
                    self.keep(v, (now - at).min(8 * DEAR));
                    self.labels(a) == self.labels(b)
                    self.meter.spent().saturating_add(worth),
                    self.parts(fields)
                    self.raise_sp(self.sp + RUN);
                    self.settle(goal, answer)
                    self.slot(env.top).set(x.0);
                    self.slot(other.top).set(x.0);
                    sort
                    step
                    then: Then::Nothing,
                    then: Then::Nothing,
                    then: Then::Nothing,
                    true => j.cx.calls = j.cx.calls.saturating_sub(1),
                    true => judge(cx, ty, x.get(3), y.get(3)),
                    true => self.fields(cx, j.ty, crate::globals::ConId(self.aux(a)), x, y),
                    v
                    Val::NONE
                    Val::NONE => self.eq(cx, SORT, u, v),
                    worth.saturating_mul(2),
                    x.from(1).to(2).same(y.from(1).to(2)) && self.eq(cx, SORT, x.get(3), y.get(3));
                    || self.plain_pi(Tm(self.aux(b))).is_none()
                    }
                    }
                    }
                    }
                    };
                && (self.applied_fields(j)).is_some_and(|(_, f, g)| self.was_yes(f, g).is_some());
                (goal.then, goal.it.resumed) = (Then::Unfold, self.conv.for_good);
                (j.cx.flex || !tried).then_some(false)
                (j.layers, j.wait) = (j.layers + 1, 0);
                (m.conv.marked, m.conv.resumed, runs) = (true, true, runs + 1);
                (self.conv.dies, self.conv.for_good) = (!for_good, for_good);
                )
                )
                )
                );
                ..j.cx
                .filter(|r| r[0] != Val::NONE && old.len() < Self::MOST);
                .iter()
                // (outside attempts the look goes as far as η would, while those in vain are an eighth of all work)
                // as many variables as the type's text binds in a row
                // two frames, each with room for a run of variables
                _ => continue,
                _ => j.looked = self.conv.unseen.is_none(),
                _ if self.conv.cut.is_some() => Done(false),
                _ if self.has_one_element(j.cx, ty, &mut { FORMERS }) => return Done(true),
                assert!(self.aux(a) < cx.depth, "a variable in scope");
                body => matches!(body, Node::Rec(..)),
                both => both,
                both if both == [a, b] => [m.step(a), m.step(b)],
                break;
                break;
                continue;
                Done(
                Done(
                Done(
                Done(_)
                Done(_) if let Some((at, answer)) = self.conv.cut.take() => {
                Done(_) if self.conv.cut.is_some_and(|(at, _)| at < base) => {
                Done(answer) => {
                Done(answer) if self.conv.goals.len() == base => break answer,
                Done(cap && self.cover(cx, Val::NONE, x.from(4), y.from(4), true))
                Done(false)
                Done(false)
                Done(self.cover(cx, p.get(0), p.from(1), q.from(1), false))
                Done(self.eq(cx, SORT, family, other) && self.cover(cx, family, p, q, false))
                due[1] |= self.conv.resumed;
                earlier.get_or_insert_with(Reads::new).add(&self.reads);
                env = self.bind(env, x);
                Err(Limit::Memory)
                exact,
                false => Next(j),
                flex,
                for _ in 0..RUN {
                for v in [j.a, j.b].into_iter().filter(lasts) {
                if !matches!(self.terms.node(Tm(self.aux(b))), Node::Ext(n, ..) if n as usize == dims.len())
                if !self.decide(params) {
                if !x.to(2).same(y.to(2)) || front(self, p) != front(self, q) {
                if *formers > 0 && self.conv.unseen.is_none() || one {
                if a.stuck() && b.stuck() {
                if let gave_up = std::mem::take(&mut self.conv.gave_up)
                if let Some(d) = owner {
                if let Some(known) = self.conv.units.get(ty, ty) {
                if m.kind(v) == Kind::Thunk {
                if m.recurs(a) {
                if self.has_one_element(it.cx, ty, &mut { FORMERS }) {
                if self.kind_of(dom) == Some(Kind::ProofSort) {
                if self.kind_of(dom) == Some(Kind::ProofSort) {
                if self.plain_pi(Tm(self.aux(a))).is_none()
                if ty != Val::NONE {
                if whole || !ended(&answer) {
                if work >= WORTH[1] && (j.cx.flex || j.a.neutral() || j.b.neutral()) {
                j.wait = 2 * j.layers + 1;
                judge(cx, SORT, a, b)
                judge(cx, SORT, x.get(0), y.get(0))
                let ((_, x, r), (_, y, s)) = (self.path_parts(a), self.path_parts(b));
                let (a, b) = (self.apps(a, xs.iter()), self.apps(b, xs.iter()));
                let (a, b) = (self.eval(env, t), self.eval(other, u));
                let (a, b) = (self.ext_app(a, dims, ty), self.ext_app(b, dims, ty));
                let (a, b) = (self.out_s(a), self.out_s(b));
                let (family, other) = (self.family(a, dims), self.family(b, dims));
                let (mut env, mut t) = self.enter(ty);
                let (ty, args) = self.function(f);
                let [(mut env, mut t), (mut other, mut u)] = [a, b].map(|pi| {
                let [a, a2, e, e2] = [a, a2, e, e2].map(|v| m.app(v, Val::STAR));
                let [a, b] = [a, b].map(|v| self.elim_whole(v, 0));
                let [a, b] = [a, b].map(|v| {
                let [faces, _] = self.phi_n(tubes);
                let [p, q, start] = [(x, z), (y, z), (x, x.get(0))].map(|(c, r)| {
                let [p, q] = [a, b].map(|v| self.boundary(v, dims));
                let [p, q] = [x, y].map(|v| {
                let [u, v] = [x, y].map(|system| {
                let [x, y] =
                let [x, y] = [a, b].map(|v| self.cap(p(self, 0), p(self, 1), p(self, 3), tubes, v));
                let answer = task(self);
                let before = self.rows_kept();
                let cap =
                let cases = self.part(v, 1);
                let cx = self.begin_attempt(j.cx);
                let d = match self.kind(cases) {
                let dims = self.bound_dims(&mut cx, a);
                let dims = self.bound_dims(&mut cx, ty);
                let dims = self.bound_dims(&mut cx, ty);
                let dom = self.pi_dom(ty);
                let dom = self.pi_dom(ty);
                let equiv = m.equiv_type(a, b);
                let face = self.cof_eq(p(self, 0), Val::ZERO);
                let faces = self.boundary(ty, dims);
                let family = self.family(ty, dims);
                let field = self.open(field);
                let from = env.top;
                let front = |m: &Self, v| (m.aux(v), m.part(v, 0), m.part(v, 1));
                let goal = self.conv.goals.last_mut().expect("a goal");
                let indices =
                let labels = self.terms.labels(self.labels(ty));
                let mut earlier = Vec::new();
                let mut earlier = Vec::new();
                let mut inner = cx;
                let of = self.made(of);
                let ok = same(x, y) || {
                let one = (0..self.tele(ty, FIELDS).len()).all(|k| {
                let params = self.arguments(inner, p, q, 2, self.params(p).len());
                let pi = self.made(pi);
                let rest = if whole { 0 } else { self.meter.narrow() };
                let tried = self.conv.no.get(j.a, j.b)? != Val::nat(0);
                let tubes = self.parts(ty).from(4);
                let ty = if typed {
                let ty = self.glance(it.ty);
                let ty = self.will_make(How::Given(start));
                let typed = !j.a.neutral() && !j.b.neutral() && j.ty != SORT;
                let whole = early && for_good;
                let xs = self.mk_tuple(self.pushed(from).iter());
                let xs = self.parts(xs);
                let z = self.bound(&mut inner, Val::INTERVAL);
                m.eq(cx, SORT, a, a2) && m.eq_at(cx, equiv, e, e2)
                match !j.cx.flex && self.recurs(j.a) {
                match self.aux(a) == self.aux(b) && self.one_instance(a, b) && r.same(s) {
                match self.decide(indices) {
                match ty {
                Next(j) => self.take_up(j, std::mem::take(&mut first)),
                Node::App(f, &[.., x]) => {
                ok
                one
                parts.get(ends) != parts.get(ends + 1) && self.live(parts.from(faces)).is_none()
                return !a.neutral() && !b.neutral();
                return (f != g && g.neutral() && self.one_layer(f, g)).then_some((a, f, g));
                return Done(false);
                return Done(false);
                return Done(true);
                return Done(true);
                return like;
                return Next(j);
                return self.after(j, |m| [m.force(a), m.force(b)]);
                return self.eta(j);
                return self.spines(cx, a, b);
                self.along(pi, xs, false)
                self.along(ty, args.to(k as usize), true)
                self.arguments(cx, a, b, 1, x.len() - 1)
                self.below(v)
                self.charge(5 * (self.rows_kept() - before));
                self.constants(cx, a, b, 2)
                self.conv.apart.put(j.a, j.b, Val::nat(j.cx.flex.into()));
                self.conv.compared += work;
                self.conv.found.put(j.a, j.b, Val::nat(0));
                self.conv.gave_up = false;
                self.conv.goals.pop();
                self.conv.goals.push(Goal {
                self.conv.goals.push(Goal {
                self.conv.goals.push(Goal {
                self.conv.kept = (now, work);
                self.conv.rest = 0;
                self.conv.soft |= then == Then::Unfold;
                self.conv.soft |= tried && j.cx.flex;
                self.conv.trials = (
                self.conv.trials.1 = self.conv.trials.1.max(TRIAL << (2 * j.layers));
                self.conv.wasted[0] += self.meter.spent() - from;
                self.entries_equal(cx, j.ty, (FIELDS, None), a, b, |_| false)
                self.entry_type(of, which, k as usize, |_, j| entries.get(j))
                self.eq(cx, SORT, x.get(0), y.get(0))
                self.eq(cx, ty, x, y)
                self.eq_by(cx, how, x, y)
                self.eta(j)
                self.fields(cx, j.ty, c, x, y)
                self.is_empty(d)
                self.kind_of(field) == Some(Kind::Proj) && self.below(field) == other
                self.kind_of(v),
                self.live(faces).is_some() || {
                self.meter.widen(rest);
                self.next(cx, How::Cod(j.ty, xs), a, b)
                self.next(cx, How::Given(family), a, b)
                self.next(cx, How::Given(p(self, 0)), a, b)
                self.note_yes(j.a, j.b, Val::nat((ty != Val::NONE).into()));
                self.other_road(goal, gave_up)
                self.reset();
                self.try_heads(&mut j);
                self.unfold_pair(j, true)
                self.unfold_pair(j, true)
                Some(Box) => (0, 3),
                Some(Cap) => (1, 4),
                Some(kind @ (V | VIn | VProj)) => {
                Some(Kind::ExtLam | Kind::InS | Kind::VIn | Kind::Box)
                Some(Kind::Pi | Kind::Ext) => return self.eta(j),
                Some(StuckCoe | Coe | StuckTCoe | TCoe | FCoe) => (0, self.header(v).len()),
                Some(StuckHCom | HCom | HComType | FHCom) => (0, 4),
                table.clear(Pairs::FIRST);
                table.rows.shrink_to(FEW);
                tries,
                true => self.eta(j),
                v = known;
                v = self.replay(v, rested);
                v = self.step(v);
                Val::NONE
                while let Some((dom, cod)) = self.plain_pi(t).filter(|_| env.top - from < RUN) {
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
            #[cfg(antt_lower_at_once)]
            && !(v.tag() == Tag::Call && self.precedence(DefId(self.aux(v)), floor).is_le())
            && !cfg!(antt_plain_way)
            && (ty == SORT || matches!(self.glance(ty).tag(), Tag::Data | Tag::Imm))
            && self.clauses(region).all(|s| {
            && self.conv.dies
            && self.conv.found.get(j.a, j.b).is_some_and(work)
            && self.conv.goals.get(at).is_some_and(again)
            && self.cover(cx, x.get(2), x.from(4), y.from(4), true)
            && self.eq(cx, SORT, x.get(2), y.get(2))
            && self.eq(cx, SORT, x.get(2), y.get(2))
            && self.eq_at(cx, x.get(2), x.get(3), y.get(3))
            && self.under_each(face, parts, |m, [a, a2, e, e2, b]| {
            && until != u64::MAX
            &mut self.apart,
            &mut self.atoms,
            &mut self.clauses,
            &mut self.found,
            &mut self.grounds,
            &mut self.landed,
            &mut self.met,
            &mut self.no,
            &mut self.piles,
            &mut self.typed,
            &mut self.types,
            &mut self.units,
            &mut self.yes,
            (_, e) => [m.descend(a, e.expect("a definition")), b],
            (a, b) = (f, g);
            (a, b) = (self.below(a), self.below(b));
            (None, None) if (a.tag(), b.tag()) == (Tag::Cell, Tag::Flex) => [a, m.step(b)],
            (None, None) if (a.tag(), b.tag()) == (Tag::Flex, Tag::Cell) => [m.step(a), b],
            (self.conv.attempt, self.conv.soft) = ((self.conv.goals.len() - 1, until), false);
            (self.conv.dear, self.conv.marked) = ([j.a, j.b], true);
            (self.conv.needed.1, self.conv.attempt.1) = (Some(self.conv.goals.len()), u64::MAX);
            (Some(d), e) if e.is_none_or(|e| m.precedence(d, e).is_lt()) => [a, m.descend(b, d)],
            )
            ),
            );
            ..cx
            ..cx
            ..goal.it
            .all(|(&ty, (x, y))| {
            .apart
            .conv
            .flatten()
            .get(x, y)
            .is_some_and(|flex| cx.flex || flex == Val::nat(0))
            .max(least);
            .saturating_mul(u64::from(1 + j.layers).pow(2))
            .then(|| self.trial(worth, |m| both.map(|v| m.force(v))))
            .zip(a.iter().zip(b.iter()))
            // (a cell under a frame may have been computed since; under stuck frames there is none)
            // (a closed call is soon computed again, and then to a numeral where this walk has left a chain)
            // (a constant's name and levels fix its boundary)
            // (an operation was refused: no turn helps)
            // (one variable has one type)
            // (the tables forget by counts: made again, a call would have another word; what was given up is no such work)
            // (what a frame waits for may come to the like of the other side)
            _ => Done(false),
            _ => Done(false),
            _ => false,
            _ => matches!(answer, Err(Limit::Steps | Limit::Bytes | Limit::Stack)),
            _ => None,
            _ => true,
            _ => true,
            _ => unreachable!("a neutral"),
            _ => {
            _ => {
            _ => {}
            _ if *formers == 0 => false,
            _ if first == second => [m.step(a), m.step(b)],
            _ if kind != other => Done(false),
            _ if self.header(a) != self.header(b) => false,
            again && self.functions(j.cx, f, g)
            all.chain(parts.to(scrutinee).iter()),
            apart,
            apart: false,
            assert!(
            assert!(cx.flex);
            assert!(numeral(a) == numeral(b) && (a.tag() == Tag::Imm) == (b.tag() == Tag::Imm));
            assert!(said.0.is_err() && runs == wanted);
            assert!(self.header(a) == self.header(b));
            at = (at + 1) & (self.rows.len() - 1);
            at = (at + 1) & (self.rows.len() - 1);
            calls: TRIES,
            Cx {
            depth: depth as u32,
            elim |= matches!(self.kind(v), Kind::Elim | Kind::Proj);
            Err(Limit::Full) => true,
            Err(Limit::Memory) => last,
            exact,
            exact: false,
            false => Done(false),
            false => j.cx.tries = j.cx.tries.saturating_sub(1),
            false => self.next(cx, How::Entry(ty, which, last as u32, a), x, y),
            false => worth,
            flex,
            flex: false,
            flex: true,
            How::Arg(f, k) => {
            How::Cod(pi, xs) => {
            How::Entry(of, (which, owner), k, entries) => {
            How::Given(v) => v,
            if !a.neutral() || !b.neutral() {
            if !alike && self.conv.goals.len() > MANY && !some {
            if !found && self.conv.wasted[0] - self.conv.wasted[1] >= ATTEMPT / 2 {
            if !if own(k) {
            if !like || !is_frame(self.kind(a)) || self.take_nothing([a, b]) {
            if !on.waits() {
            if !self.alike(a, b) {
            if alike && (j.cx.flex || may(self)) {
            if due[usize::from(for_good)] && ended(&said.0) {
            if j.cx.flex && other.flags() & OPEN == 0 && self.out_of_reach(j.ty, written) {
            if j.cx.flex {
            if j.resumed {
            if known(a) != Val::NONE && same(known(a), known(b)) {
            if let Some(known) = self.conv.landed.get(v, key) {
            if rested != on {
            if rested.waits() {
            if same(text(self, j.a), text(self, j.b)) {
            if self.found_dear(j) {
            if self.kind(a) == Kind::App && self.kind(f) == Kind::Proj {
            if self.try_heads(&mut j) {
            if table.taken > 0 {
            if then != Then::Nothing && !it.looked && it.ty != SORT {
            if work >= DEAR && !j.resumed && due && (lasts(&j.a) || lasts(&j.b)) {
            if work >= WORTH[0] {
            it
            it,
            it: mut j, then, ..
            j.a,
            j.b,
            j.cx.tries == 0
            judged,
            kept.for_each(|&it| self.write(it));
            kept.for_each(|r| self.write(r[0], r[1], r[2]));
            kind @ (Kind::Cap | Kind::StuckHCom | Kind::HCom) => kind == self.kind(b),
            Kind::App | Kind::Rigid | Kind::Call | Kind::Op => {
            Kind::Cap => {
            Kind::Clo => match self.terms.node(self.terms.lams(Tm(self.aux(written))).1) {
            Kind::Data => self.constants(cx, a, b, 2),
            Kind::Elim if !x.from(1).same(y.from(1)) || cfg!(antt_plain_way) => {
            Kind::ElimPart,
            Kind::Ext => {
            Kind::ExtApp => Done(x.from(1).same(y.from(1))),
            Kind::FCoe => self.coercions(cx, x, y),
            Kind::HComType | Kind::FHCom => Done(self.composites(cx, x, y)),
            Kind::OutS if self.header(x.get(0)).len() > 1 || self.kind(x.get(0)) == Kind::Var => {
            Kind::PathCon => {
            Kind::Pi => {
            Kind::Proj | Kind::OutS | Kind::Elim => Done(true),
            Kind::ProofSort => Done(self.equivalent(x.get(0), y.get(0))),
            Kind::Rec => self.parts(written).iter().any(|field| {
            Kind::Rec if self.parts(written).iter().all(|v| self.is_introduction(v)) => true,
            Kind::Record => self.constants(cx, a, b, 1),
            Kind::RecTy => {
            Kind::Rigid | Kind::Call | Kind::Op => self.one_instance(a, b),
            Kind::StuckCoe | Kind::Coe => self.coercions(cx, x, y),
            Kind::StuckHCom | Kind::HCom => Done(self.composites(cx, x, y)),
            Kind::StuckTCoe | Kind::TCoe => {
            Kind::Sub => Done(
            Kind::V => Done(self.v_types(cx, x, y)),
            Kind::Var => {
            Kind::VProj => Done(self.v_types(cx, x.from(1), y.from(1))),
            let ((c, x), (d, y)) = (self.as_con(a).expect("data"), self.as_con(b).expect("data"));
            let (ends, faces) = match self.kind_of(v) {
            let (f, g) = (self.below(a), self.below(b));
            let (now, (at, last)) = (self.meter.spent(), self.conv.kept);
            let (ty, other) = (m.type_of(f), m.type_of(g));
            let (x, y) = (a.get(k), b.get(k));
            let (x, y) = (m.force(f), m.force(g));
            let (x, y) = (self.parts(a), self.parts(b));
            let [a, b] = [a, b].map(|v| self.elim_whole(v, 1));
            let again = self.meter.spent().saturating_add(4 * work);
            let alike = a.waits() && b.waits() && self.alike(a, b);
            let due = now - at >= DEAR / 2 || work >= 2 * last;
            let from = self.conv.unseen.filter(|_| dear);
            let from = self.meter.spent();
            let how = How::Entry(ty, which, k as u32, a);
            let it = self.eq(cx, ty, a, b);
            let kept = old
            let kept = old.iter().filter(|&&it| it != 0 && old.len() < Pairs::MOST);
            let known = (elim && walked > 4).then(|| self.conv.piles.get(v, v));
            let known = |v: Val| if v.waits() { self.cell(v) } else { v };
            let lasts = |v: &Val| v.waits() && v.flags() & OPEN != 0;
            let like = self.one_layer(a, b);
            let may = |m: &mut Self| {
            let more = net(self).saturating_sub(from);
            let mut runs = 0;
            let numeral = |v: Val| v.tag() == Tag::Nat || self.kind_of(v) == Some(Kind::Big);
            let old = std::mem::replace(&mut self.rows, wider);
            let old = std::mem::take(&mut self.rows);
            let on = if v.tag() == Tag::Flex {
            let parts = self.parts(v);
            let rested = self.descend(on, floor);
            let said: (Result<(), _>, _) = m.in_some_way(last, |m| {
            let spared = other.tag() != Tag::Flex || self.expands(written, other);
            let step = m.unfold_pair(j, true);
            let text = |m: &mut Self, v| {
            let ty = self.glance(j.ty);
            let ty = self.will_make(how);
            let until = self.meter.spent() + ATTEMPT;
            let values = values.map(|v| self.subst(v, s));
            let wider = Grown(filled(Pairs::MOST.min(2 * self.rows.len()), 0));
            let work = self.meter.spent() - from;
            limit(Limit::Rows)
            m.decide_above(goals, step)
            m.eq(cx, SORT, ty, other) && m.eq_at(cx, ty, x, y)
            match self.kind_of(ty) {
            Node::Pi(a, b) if !matches!(self.terms.node(a), Node::PrfSort(_)) => Some((a, b)),
            None => Some(sides(self)),
            None => {
            None => {}
            None if due => {
            premise(self, values)
            recs[k].as_ref().is_some_and(|r| r.doms == 0)
            resumed: !joined,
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
            return Done(known);
            return Done(self.equivalent(a, b));
            return Done(self.same_literal(a, b));
            return Done(true);
            return Done(true);
            return Done(true);
            return Done(true);
            return Done(true);
            return false;
            return if c == d {
            return known;
            return known;
            return match spared || self.look_back() || !self.try_heads(&mut j) {
            return None;
            return Ordering::Equal;
            return self.after(j, |m| [m.force(a), m.force(b)]);
            return self.after(j, |m| match sides(m) {
            return self.constants(cx, a, b, 2);
            return self.conv.cut.map(|_| Done(false));
            return self.conv.equal.put(key);
            return self.entries_equal(cx, j.ty, (FIELDS, None), x, y, |_| false);
            return self.eta(j);
            return self.give_up(j);
            return self.give_up(j);
            return self.look_again(j);
            return self.spines(j.cx, a, b);
            return self.unfold_pair(j, alike);
            return self.var(level, ty);
            return Some(UNTYPED);
            return step;
            return true;
            return true;
            return ty;
            return v;
            return v;
            rounds: j.rounds + u8::from(joined),
            self.apart.clear(Pairs::FIRST);
            self.audit(start, crate::held::Held::NONE, v);
            self.aux(part),
            self.bound(&mut cx, Val::INTERVAL)
            self.cell(ty) == Val::NONE && self.conv.units.get(ty, ty) == Some(Val::nat(work));
            self.clear(Self::MOST.min(2 * old.len()));
            self.cof_any(x.iter().step_by(2)),
            self.cof_any(y.iter().step_by(2)),
            self.conv.compared += work;
            self.conv.found.put(a, b, Val::nat(work + more));
            self.conv.joined = ([a, b], self.conv.judged);
            self.conv.joined.0 = [Val::NONE; 2];
            self.conv.landed.put(start, key, v);
            self.conv.looked += 1;
            self.conv.met.put(f, g, applied);
            self.conv.needed = ([Val::NONE; 2], None);
            self.conv.piles.put(v, v, head);
            self.conv.rest = until + 32 * ATTEMPT;
            self.conv.types_to_make.truncate(ty.0 as usize);
            self.conv.types_to_make[ty.0 as usize].1 = v;
            self.conv.units.put(ty, ty, Val::nat(work));
            self.conv.unseen = from.or((self.conv.glances < 40).then_some(again));
            self.conv.wasted[0] += self.meter.spent() - from;
            self.conv.wasted[0] = self.conv.wasted[0].max(wasted + work);
            self.conv.wasted[1] = self.conv.wasted[0];
            self.elim_part(self.part(v, 1), Some(self.aux(v))),
            self.equal.rows.fill(0);
            self.equal.rows.shrink_to(FEW);
            self.equal.rows.truncate(Pairs::FIRST);
            self.equal.taken = 0;
            self.kind(v) == Kind::Elim && {
            self.mark(a, 1);
            self.meter.cap(CAP);
            self.no.clear(Pairs::FIRST);
            self.note_yes(f, g, UNTYPED);
            self.note_yes(x, y, UNTYPED);
            self.parts(v),
            self.reads.add(earlier);
            self.sp = mark;
            self.taken = 0;
            self.tick();
            self.tick();
            self.tick();
            self.tick();
            self.tick();
            self.wait(j, Then::Eta);
            self.wait(j, Then::Nothing);
            self.wait(j, Then::Nothing);
            self.wait(j, Then::Nothing);
            Some(_) if !j.cx.flex => moved = Some(sides(self)),
            Some(_) if j.ty != SORT && self.held_at_its_type(j) => Some(true),
            Some(both) => ([j.a, j.b], j.asked) = (both, false),
            Some(both) if both == [a, b] => return self.after(j, |m| [m.step(a), m.step(b)]),
            Some(end) if self.meter.spent() >= end => return self.look_again(j),
            Some(forms) => [j.a, j.b] = forms,
            Some(Kind::Data) => Done(self.is_empty(DataId(self.aux(ty)))),
            Some(Kind::Data) => self.is_empty(DataId(self.aux(ty))),
            Some(Kind::Ext) => {
            Some(Kind::Ext) => {
            Some(Kind::HComType) => {
            Some(Kind::Pi) => {
            Some(Kind::Pi) => {
            Some(Kind::RecTy | Kind::Record) => {
            Some(Kind::RecTy | Kind::Record) => {
            Some(Kind::Sub) => self.part(ty, 1) == Val::TOP,
            Some(Kind::Sub) => {
            Some(Kind::Sub) if p(self, 1) == Val::TOP => Done(true),
            Some(Kind::V) => {
            Some(until) => self.trial(until.saturating_sub(from).min(most), &sides),
            Some(UNTYPED) => Some(true),
            step = match step {
            then,
            Then::Eta => {
            Then::Layer => {
            Then::Nothing
            Then::Unfold
            Then::Unfold
            Then::Unfold if !j.cx.flex || (at_once || j.cx.exact) && j.cx.tries > 0 => {
            tries,
            tries,
            tries: TRIES,
            true => j.cx.calls = j.cx.calls.saturating_sub(1),
            true => judge(cx, ty, x, y),
            true => self.arguments(cx, a, b, front, self.header(a).len() - front),
            true => worth.min(self.conv.attempt.1.saturating_sub(self.meter.spent())),
            ty
            unreachable!()
            until = u64::MAX;
            use Kind::*;
            used,
            v = known.flatten().unwrap_or_else(|| self.below(v));
            v = self.below(v);
            v = self.below(v);
            Val::dim(x)
            Val::imm(Imm::CofVar, x)
            Val::STAR
            walked += 1;
            work,
            {
            || ((a.offset() ^ b.offset()) as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 61 == 0;
            || matches!(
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
            } else {
            } else {
            } else {
            } {
            })
            })
            })
            }),
            });
            });
            },
            },
            };
            };
            };
            };
            };
            };
            };
        !j.a.waits() && !j.b.waits()
        !self.under_frames(v).0.neutral()
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        ((v.tag() == Tag::Call).then(|| DefId(self.aux(v))), elim)
        ([j.a, j.b], j.asked) = (both, false);
        (head, elim)
        (j.a, j.b) = (self.open(j.a), self.open(j.b));
        (marks & 2 == 2).then(|| self.conv.yes.get(a, b))?
        (rank, outer, d)
        (row[0] != Val::NONE).then_some(row[2])
        (self.conv.attempt, self.conv.soft, self.conv.needed) = outer;
        (self.conv.dies, self.conv.for_good) = (false, false);
        (self.conv.glances, self.conv.unseen) = (0, None);
        (self.conv.glances, self.conv.unseen) = (0, None);
        (self.conv.unseen, self.conv.looked, j.looked) = (None, 0, false);
        (self.gave_up, self.resumed, self.dear) = (false, false, [Val::NONE; 2]);
        (self.glances, self.unseen, self.rest) = (0, None, 0);
        (self.grounding, self.trees) = (false, (0, 0));
        (self.looked, self.cut, self.trials) = (0, None, (0, 0));
        (self.marked, self.compared, self.kept) = (false, 0, (0, 0));
        (self.needed, self.joined) = ((self.dear, None), (self.dear, 0));
        (self.stood, self.sought, self.wasted) = (self.dear, 0, [0; 2]);
        )
        )
        );
        );
        *formers = formers.saturating_sub(1);
        // (a pile grows by a few frames at a time)
        // (applied fields go down by layers for a while, so that they are met again; inside an attempt all fields
        // (or the arguments were compared only because two fields are equal as functions)
        // (that a later run is made rests on what the earlier ones have read)
        // (two equal neutrals have one type, along which the arguments of both lie)
        // a long descent takes turns with the head forms
        // and calls of one definition, for longer)
        // of a long chain of last premises some are remembered, the same ones each time
        ] {
        a,
        a: Run<'h>,
        a: Run<'h>,
        answer
        answer
        asked,
        assert!(a.len() == b.len());
        assert!(con(&mut m, 3) == c && m.mk(Kind::Con, 0, [c]) == over && m.part(over, 0) == c);
        assert!(m.was_yes(a, b).is_some() && m.was_yes(a, c).is_none());
        assert!(m.was_yes(c, a).is_some() && m.was_yes(b, a).is_none());
        assert!(x.neutral());
        assert_eq!((a.offset() % 2, c.offset() - b.offset()), (1, 1 << 32));
        at
        at
        b,
        b: Run<'h>,
        b: Run<'h>,
        both.into_iter().all(|v| {
        c: Val,
        Cx {
        Cx {
        cx,
        cx.depth += 1;
        cx.used |= atom_bit(x) as u32;
        cx: Cx,
        data.cons.is_empty() && data.derived.get().is_some_and(|it| it.plain)
        depth: usize,
        Done(false)
        equal
        equal
        equal
        equal == Some(true)
        false
        for (last, wanted) in [(false, 1), (true, 3)] {
        for _ in 0..if walked > 32 { 8 } else { 0 } {
        for for_good in [early, !early] {
        for k in 0..last {
        for table in [
        for v in both {
        form.unwrap_or_else(|| {
        if !(0..last).all(|k| self.eq_by(cx, How::Arg(a, k as u32), xs.get(k), ys.get(k))) {
        if !(a.neutral() && b.neutral() && self.one_layer(a, b)) {
        if !a.waits() || !b.waits() {
        if !cx.flex {
        if !if known {
        if !j.cx.flex && !j.cx.apart && [a, b] == self.conv.stood {
        if !j.looked && j.ty != SORT && a.neutral() && b.neutral() {
        if !self.conv.dies {
        if !self.eq(inner, SORT, p, q) {
        if !ty.waits() {
        if !v.waits() {
        if !x.to(2).same(y.to(2)) {
        if (a.tag(), b.tag()) == (Tag::Rec, Tag::Rec) {
        if 2 * self.taken >= self.rows.len() {
        if 2 * self.taken >= self.rows.len() {
        if a.stuck() && b.stuck() {
        if a.waits() || b.waits() {
        if alike && let Some(step) = self.as_functions(j) {
        if answer {
        if answer.is_some() || self.conv.cut.is_some() {
        if d == e {
        if data(a) && data(b) {
        if equal && self.meter.spent() - work >= WORTH[0] {
        if equal == Some(true) {
        if first == second || j.cx.flex || j.layers >= 16 {
        if gave_up && !joined {
        if gave_up && (!joined || self.conv.dies) {
        if how == UNTYPED && key >> 32 != 0 && key as u32 != 0 && !cfg!(antt_plain_way) {
        if is_frame(kind) && !self.principals(cx, a, b) {
        if j.a.tag() == Tag::Cell && j.b.tag() == Tag::Cell {
        if j.cx.flex && ([a, b], None) == self.conv.needed {
        if j.cx.flex && [a, b] == self.conv.dear {
        if j.cx.flex && moved.is_none() {
        if j.cx.flex && self.meter.spent() > self.conv.attempt.1 {
        if j.ty == SORT {
        if kind == Kind::Elim && (!self.below(a).neutral() || self.take_nothing([a, b])) {
        if known != Val::NONE {
        if known != Val::NONE {
        if let Some(earlier) = &earlier {
        if let Some(known) = self.recall(j) {
        if let Some(work) = self.conv.found.get(a, b).and_then(Val::as_nat) {
        if long || closed {
        if marks & 1 == 1 && self.conv.equal.rows[self.conv.equal.row(key)] != 0 {
        if met.is_none() {
        if same(a, b) {
        if same(self.field_at_hand(a), self.field_at_hand(b)) {
        if same(x, y) || y.neutral() && self.was_yes(x, y) == Some(UNTYPED) {
        if self
        if self.conv.goals.len().max(self.conv.types_to_make.len()) >= MOST {
        if self.conv.unseen.is_some_and(|at| self.meter.spent() > at) {
        if self.dies && std::mem::take(&mut self.dear) != [Val::NONE; 2] {
        if self.equal.taken > 0 {
        if self.is_cof(a) {
        if self.is_introduction(a) || self.is_introduction(b) {
        if self.is_introduction(written) {
        if self.look_back() {
        if self.meter.spent() - work >= WORTH[0] {
        if self.taken == 0 || cfg!(antt_plain_way) {
        if Self::is_literal(a) && Self::is_literal(b) {
        if some {
        if ty != Val::INTERVAL && ty != Val::COF_SORT {
        if ty == Val::INTERVAL {
        if v.tag() != Tag::Flex || self.kind(v) != Kind::Proj || cfg!(antt_plain_way) {
        if x.same(y) && !cfg!(antt_plain_way) {
        j.cx.flex
        j.layers += u32::from(first == second);
        judge(cx, ty, a, b)
        kept(a.flags() | b.flags(), v);
        last: bool,
        layers,
        let ((first, elim), (second, other)) = (self.head_call(a), self.head_call(b));
        let (a, b) = (j.a, j.b);
        let (a, b) = (j.a, j.b);
        let (applied, f, g) = self.applied_fields(j).filter(|_| !j.asked && !vain)?;
        let (at, until) = self.conv.attempt;
        let (began, [a, b]) = (self.conv.judged, self.conv.dear);
        let (early, mut earlier) = (due[1], None);
        let (flex, exact, apart, tries) = (false, false, true, TRIES);
        let (flex, exact, tries) = (true, !gave_up, TRIES);
        let (from, found) = (self.meter.spent(), self.found_dear(j));
        let (from, least) = self.conv.trials;
        let (from, wasted) = (self.meter.spent(), self.conv.wasted[0]);
        let (g, memory) = (Globals::new(1 << 16), Memory::new(1 << 20).expect("room"));
        let (g, memory) = (Globals::new(1 << 16), Memory::new(1 << 33).expect("room"));
        let (goals, types) = (self.conv.goals.len(), self.conv.types_to_make.len());
        let (head, mut v) = (v, start);
        let (how, known) = self.conv.types_to_make[ty.0 as usize];
        let (how, known) = self.conv.types_to_make[ty.0 as usize];
        let (kind, x, y) = (self.kind(a), self.parts(a), self.parts(b));
        let (marks, key) = (self.marks_of(a), places(a, b));
        let (met, known) = (self.conv.met.get(f, g), self.was_yes(f, g).is_some());
        let (mut a, mut b) = (j.a, j.b);
        let (mut j, goals, stood) = (goal.it, self.conv.goals.len(), self.conv.stood);
        let (mut v, mut elim, mut walked) = (start, false, 0);
        let (mut v, work) = (start, self.meter.spent());
        let (p, q) = (self.app(x.get(2), z), self.app(y.get(2), z));
        let (part, parts) = (
        let (rank, outer) = self.g.rank(d);
        let (region, other) = (
        let (rows, [by]) = (Grown(vec![0; Pairs::FIRST]), crate::hash::drawn());
        let (Some(kind), Some(other)) = (self.kind_of(a), self.kind_of(b)) else {
        let (types, mark) = (self.conv.types_to_make.len(), self.sp);
        let (v, elim) = self.under_frames(v);
        let (work, judged) = (self.meter.spent(), self.conv.judged);
        let (written, other) = if a.waits() { (b, a) } else { (a, b) };
        let (x, y) = (a.get(last), b.get(last));
        let (x, y) = (self.below(a), self.below(b));
        let (x, y) = (self.parts(a), self.parts(b));
        let (xs, ys) = (self.parts(a).from(front), self.parts(b).from(front));
        let [_, a, b] = [0, 1, 2].map(|n| con(&mut m, n));
        let [attempts, layers] = SIDE_BY_SIDE[usize::from(open)];
        let [x, y] = [d, e].map(|d| self.first.binary_search(&d).is_ok());
        let again = met.is_some_and(|first| first != Val::BOT && first != applied);
        let again = |goal: &Goal| goal.then == Then::Unfold && !goal.it.resumed;
        let all = self.parts(part).iter().chain(parts.from(2).iter());
        let answer = loop {
        let answer = self.aside(2 * ATTEMPT, |m| {
        let answer = self.trial(work, comparison);
        let applied = Val::nat(applied.payload() as u64);
        let arg = if lines {
        let at = self.row(a, b);
        let at = self.row(key);
        let at_once = self.conv.judged - goal.judged <= AT_ONCE
        let both = [j.a, j.b];
        let by = crate::hash::drawn();
        let c = con(&mut m, 3);
        let came = self.conv.joined.0 == stood && (self.conv.joined.1 > began || !self.conv.dies);
        let closed = first.or(second).is_none() && !alike && !open;
        let con = self.g.con(c);
        let con = |m: &mut Machine, n| m.mk(Kind::Con, 0, [Val::nat(n)]);
        let cx = Cx {
        let cx = self.begin_attempt(j.cx);
        let data = self.data_decl(d);
        let data = |v: Val| matches!(v.tag(), Tag::Con | Tag::Con0) || Self::is_literal(v);
        let dear =
        let dims = self.mk_tuple(dims);
        let dims = Vec::from_iter((0..n).map(|_| self.bound(cx, Val::INTERVAL)));
        let due = j.layers >= j.wait && self.meter.spent() >= from;
        let ended = |answer: &Result<T, Limit>| match answer {
        let equal = same(a, b) || self.eq_at(Self::outermost(depth, [ty, a, b]), ty, a, b);
        let equal = self.aside(ATTEMPT / 4, |m| {
        let equal = self.decide(step);
        let equal = self.eq(Self::outermost(depth, [a, a, b]), SORT, a, b);
        let face = self.cof_eq(x.get(0), Val::ZERO);
        let failed = j.cx.tries + j.cx.calls <= 2 * TRIES - attempts;
        let field = self.replay(v, record);
        let fields = self.kind(a) == Kind::Proj && self.kind(b) == Kind::Proj;
        let first = self.conv.goals.get(self.conv.attempt.0 + 1);
        let form = (!dear).then(|| self.trial(work, |m| m.force(ty))).flatten();
        let from = net(self);
        let Goal {
        let h = (a.0.wrapping_mul(self.by[0])).wrapping_add(b.0.wrapping_mul(self.by[1]));
        let h = crate::hash::spread(key.wrapping_mul(self.by));
        let it = first.map_or(j, |goal| goal.it);
        let it = Judgment {
        let joined = gave_up && came && j.rounds < TRIES;
        let Judgment { mut cx, a, b, .. } = j;
        let Judgment { mut cx, a, b, .. } = j;
        let key = places(a, b);
        let key = Val::nat(floor.0.into());
        let level = cx.depth as usize;
        let long = alike && failed || !alike && j.layers > layers.into();
        let long = long && (elim || other) && !soon;
        let more = j.cx.tries > 0 && j.layers <= TRIES.into();
        let most = if found { ATTEMPT >> 10 } else { u64::MAX };
        let mut at = (crate::hash::spread(h) >> (64 - self.rows.len().ilog2())) as usize;
        let mut at = (h >> (64 - self.rows.len().ilog2())) as usize;
        let mut due = [self.conv.marked || wasted, self.conv.resumed];
        let mut first = true;
        let mut inner = cx;
        let mut m = Machine::new(&g, &memory);
        let mut m = Machine::new(&g, &memory);
        let mut moved = match until.into_iter().flatten().min() {
        let mut said = (task(self), self.cost());
        let mut until = self.meter.spent() + ATTEMPT;
        let named = fields || alike && first.is_some();
        let needed = std::mem::take(&mut self.conv.needed);
        let net = |m: &Self| m.meter.spent().saturating_sub(m.conv.wasted[0]);
        let Node::Ext(n, ..) = self.terms.node(Tm(self.aux(ext))) else {
        let on = self.below(v);
        let open = (a.flags() | b.flags()) & OPEN != 0;
        let opened = (field.tag() == Tag::Cell).then(|| self.cell(field));
        let outer = (self.conv.attempt, self.conv.soft, needed);
        let over = m.mk(Kind::Con, 0, [c]);
        let p = |m: &Self, k| m.part(ty, k);
        let parts = [x.get(1), y.get(1), x.get(3), y.get(3), x.get(2)];
        let recs = &self.data_decl(con.data).info().cons[con.at as usize].recs;
        let row = self.rows[self.row(a, b)];
        let rows = Grown(vec![[Val::NONE; 3]; Self::FIRST]);
        let sides = |m: &mut Self| match (first, second) {
        let some = first
        let Some(both) = moved else {
        let Some(last) = (0..a.len()).rposition(|k| !same(a.get(k), b.get(k))) else {
        let Some(last) = (0..count).rposition(|k| !same(xs.get(k), ys.get(k))) else {
        let Some(record) = self.at_hand(on).filter(|it| it.tag() == Tag::Rec) else {
        let soon = open && alike && j.layers <= layers.into() && self.applied_fields(j).is_some();
        let soon = soon || open && named && j.cx.flex && more;
        let sort = |v| self.parts(v).to(front).from(1);
        let start = self.app(x.get(2), x.get(0));
        let step = self.spines(cx, x, y);
        let then = if answer.is_some() {
        let tries = if cx.flex { cx.tries } else { TRIES };
        let turn = until[0].filter(|&at| until[1].is_none_or(|end| at < end));
        let ty = self.made(j.ty);
        let ty = self.made(j.ty);
        let ty = self.will_make(how);
        let typed = self.mk_tuple([j.b, ty]);
        let until = [self.conv.unseen, j.cx.flex.then_some(self.conv.attempt.1)];
        let used = all.iter().fold(0, |used, v| used | v.flags()) as u32;
        let v = match how {
        let v = self.cheaply(v);
        let v = self.folded(how);
        let v = self.folded(how);
        let v = self.force(v);
        let vain = self.conv.dies && self.conv.compared > ATTEMPT + self.meter.spent() / 8;
        let wasted = self.conv.wasted[0].max(self.conv.compared) > self.meter.spent() / 2;
        let work = GLANCE << self.conv.glances;
        let work = self.meter.spent() - goal.work;
        let work = self.meter.spent();
        let work = |v: Val| v.as_nat().is_some_and(|work| work < ATTEMPT);
        let worth = match j.cx.flex && self.conv.dies {
        let worth = TRIAL
        let x = fresh(cx.used.into(), level, ty);
        let z = self.bound(&mut inner, Val::INTERVAL);
        looked,
        m.begin(u64::MAX, u64::MAX, 0);
        m.note_yes(a, b, UNTYPED);
        m.note_yes(c, a, UNTYPED);
        m.zeros_unwritten((1 << 32) - 3);
        match due
        match kind {
        match kind {
        match own(last) {
        match self.header(a) == self.header(b) && self.one_instance(a, b) && sort(a).same(sort(b)) {
        match self.kind(a) {
        match self.kind(written) {
        match self.kind_of(ty) {
        match self.kind_of(ty) {
        match self.recurs(j.a) {
        match self.terms.node(t) {
        match self.trial((4 * TRIAL) << (2 * j.layers), sides) {
        match self.was_yes(j.a, j.b) {
        match then {
        match turn.filter(|_| moved.is_none()) {
        matches!(v.tag(), Tag::Lam | Tag::Rec)
        mut env: Env,
        mut premise: impl FnMut(&mut Self, [Val; N]) -> bool,
        mut task: impl FnMut(&mut Self) -> Result<T, Limit>,
        Next(j)
        Next(j)
        Next(j)
        None
        opened.filter(|&it| it != Val::NONE).unwrap_or(field)
        own: impl Fn(usize) -> bool,
        Pairs { rows, taken: 0, by }
        Places { rows, taken: 0, by }
        resumed,
        rounds,
        said
        same(a, b) || self.decide(judge(cx, ty, a, b))
        same(a, b) || {
        self.assert_at_rest([a, b]);
        self.assert_at_rest([a, b]);
        self.clauses(c).all(|s| {
        self.conv.apart.clear(Pairs::FIRST);
        self.conv.attempt = (goals, until);
        self.conv.cut = self.conv.cut.filter(|&(at, _)| at < goals);
        self.conv.cut = Some((self.conv.attempt.0, false));
        self.conv.dear = [Val::NONE; 2];
        self.conv.done_with_dear();
        self.conv.done_with_dear();
        self.conv.done_with_dear();
        self.conv.gave_up = false;
        self.conv.glances += 2;
        self.conv.goals.push(Goal {
        self.conv.goals.push(Goal { it, then, ..goal });
        self.conv.goals.truncate(goals);
        self.conv.judged += 1;
        self.conv.looked = self.conv.looked.min(goals);
        self.conv.met.put(f, g, Val::BOT);
        self.conv.needed = (if joined { stood } else { [Val::NONE; 2] }, None);
        self.conv.no.clear(Pairs::FIRST);
        self.conv.resumed |= gave_up;
        self.conv.stood = [it.a, it.b];
        self.conv.trials = (0, 0);
        self.conv.trials = (0, 0);
        self.conv.typed.get(j.a, typed).is_some()
        self.conv.types_to_make.push((how, Val::NONE));
        self.conv.types_to_make.truncate(types);
        self.conv.types_to_make.truncate(types);
        self.conv.types_to_make[ty.0 as usize].1 = v;
        self.conv.yes.put(a, b, how);
        self.decide_above(self.conv.goals.len(), step)
        self.entries_equal(cx, ty, (con.at, Some(con.data)), x, y, |k| {
        self.eq_by(cx, How::Given(ty), a, b)
        self.equivalent(region, other)
        self.goals.clear();
        self.goals.shrink_to(FEW);
        self.heads(j)
        self.hold(size_of_val(&self.conv.goals[..]) + size_of_val(&self.conv.types_to_make[..]));
        self.mark(a, 2);
        self.meter.lift();
        self.meter.lift();
        self.meter.many(self.header(written).len());
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.tick(a.len() as u64);
        self.meter.tick(count as u64);
        self.meter.words(tele.len());
        self.meter.words(x.len());
        self.mk(
        self.next(cx, How::Arg(a, last as u32), xs.get(last), ys.get(last))
        self.next(cx, How::Given(start), x.get(3), y.get(3))
        self.open(self.part(frame, 0))
        self.open(v)
        self.part(a, 0) == self.part(b, 0)
        self.parts(dims)
        self.reads.note(Read::Rank, d.0);
        self.rows.clear();
        self.rows.resize(rows, [Val::NONE; 3]);
        self.rows[at] = [a, b, v];
        self.rows[at] = key;
        self.spines(
        self.taken += usize::from(self.rows[at] == 0);
        self.taken += usize::from(self.rows[at][0] == Val::NONE);
        self.taken = 0;
        self.tick();
        self.types_to_make.clear();
        self.types_to_make.shrink_to(FEW);
        self.wait(Judgment { asked: true, ..j }, Then::Layer);
        self.write(a, b, v);
        self.write(key);
        Some(self.spines(cx, j.a, j.b))
        tele.iter()
        tele: &[Tm],
        true
        Ty(self.conv.types_to_make.len() as u32 - 1)
        ty,
        ty: Ty,
        v
        v
        v
        v.tag() == Tag::Var
        values: [Val; N],
        wait,
        which: Tele,
        while [a.tag(), b.tag()] == [Tag::Flex; 2] && a != b && !cfg!(antt_plain_way) {
        while a != b {
        while let Some(&Goal { it, then, .. }) = self.conv.goals.get(self.conv.looked) {
        while self.rows[at] != 0 && self.rows[at] != key {
        while self.rows[at][0] != Val::NONE && self.rows[at][..2] != [a, b] {
        while v.tag() == Tag::Flex {
        while v.tag() == Tag::Ne && is_frame(self.kind(v)) {
        while v.waits()
        x.cmp(&y).then_with(|| self.rank(d).cmp(&self.rank(e)))
        x.get(0) == y.get(0)
        x.to(2).same(y.to(2))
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
        } = goal;
        } else if !gave_up {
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
        };
        };
        };
        };
        };
    #[cfg(all(target_pointer_width = "64", not(antt_plain_way)))]
    #[inline(always)]
    #[inline(never)]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[test]
    #[test]
    ) -> (Result<T, Limit>, (u64, u64)) {
    ) -> bool {
    ) -> bool {
    ) -> Step {
    /// [i, A, B, e]
    /// [r, s, line, argument]
    /// [r, s, type, cap, tubes…]
    /// `a ≡ b : ty`, where every variable in hand has a level below `depth`.
    /// `as_functions` has not decided these sides
    /// `dear` dies, what goes in vain here stops at an allowance and an eighth of all work.
    /// `env` is on top of the stack; the caller puts `sp` back.
    /// `ground` computes what it meets; the work from which it may again, and how much it may take
    /// `last`: no larger room is to be had. With the answer, its cost.
    /// A comparison as a trial.
    /// A fresh variable of this type, 𝕀 or 𝔽.
    /// a glance may take so many times twice as much; if one was cut short, the work at which it is made again
    /// after a trial that was cut short: the work before which none begins, and the least that the next may take
    /// agree. `lines`: they take a dimension, else the proof. With no type they are types.
    /// an attempt on these sides is not made again
    /// An attempt that has an allowance, and may be made again, stands at a pair on which half of one went in vain;
    /// are equal without the type are in `equal` instead
    /// As types, pretypes or binder sorts.
    /// Before anything is computed for congruence's sake: does a goal hold by its type alone?
    /// Both sides go to their head forms, if that is due and cheap enough: the longer they have been unfolded side by
    /// Congruence, on two neutrals that are `alike`.
    /// Does the introduction look like an η-expansion of the other side, or like a type's one element, so that η may
    /// Does η alone make any two elements of this type equal? No claims nothing.
    /// Domain and codomain of a Π over no proof.
    /// Each frame takes apart an element of an empty type, not always the same one.
    /// entry k of a telescope of the type, at these entries
    /// equal values; 1 if the comparison read the type, and then `typed` has the second with that type; two objects that
    /// fields of calls that were met applied: the application's place, or ⊥ once they have been tried as functions
    /// given up for good; if it found a pair dear, or half of its work went in vain in attempts, with the pair refused no
    /// how often it has been made again for arguments that both roads need
    /// how often the sides have been unfolded side by side, and from when on their head forms are tried again
    /// in this attempt a pair was refused that was not unfolded
    /// inside `functions`, which the comparison can do without
    /// inside an attempt; one in which two calls that are refused are unfolded where they stand, while tries are left
    /// It has no constructor and no index, so that any two elements are equal.
    /// Its frames stand on what an eliminator is about to take apart.
    /// longer than its goal lasts. From that run on a run has an eighth of the steps, and such a limit is not told.
    /// No rule that reads ends or faces alone applies to what is compared as it stands.
    /// no variable in hand has this level or a greater one
    /// Not in line, as `decide_above` recurses.
    /// Of a projection from what has been computed, the field, as far as it has been opened.
    /// Of a value that waits: the definition at its head, if it is one, and whether an eliminator or a projection waits.
    /// of empty types any heads do.
    /// of record types, whether they were seen to have one element; types that were not cheap
    /// Of two sides that are alike: the outermost application of a field on the left, and the two fields, if they differ.
    /// One head under the same kinds of frame. The head may be what an eliminator is about to take apart. Beneath eliminators
    /// One side at least waits, and congruence has not decided.
    /// side, the more it may cost, and the longer the next trial waits.
    /// spare computing the other side?
    /// Steps while the head ranks above `floor`. A frame is made again only when what it eliminates has come to rest.
    /// stuck values that congruence does not make equal; 1 if an attempt found that
    /// the arguments at which it stood, and the same if the unfoldings have come to them too, and when
    /// The arguments of two applications or constants, which stand from part `front` on; the first `count` of them.
    /// the arguments on which the attempt may then work without end, and their goal while it does
    /// the attempt of the goal on top has been given up
    /// the domain at argument k of an application or a constant
    /// The eliminator of an `Elim` frame at its arguments, with the scrutinee (1) or without (0).
    /// the flags of the dimension and cofibration variables in hand
    /// the goal at this place holds, or its attempt is given up, whatever is under way above it
    /// The goal on top waits for an attempt.
    /// The goal that would have come back to that pair is answered. What attempts found may rest on its refusal.
    /// The goal's attempt has spent its allowance, or has failed for a reason that more unfolding might remove.
    /// the goals below this place are not at a type that is seen to have one element
    /// The greater unfolds first.
    /// The head form of a type, if it is cheap beside the work on the sides.
    /// The head form of the type.
    /// The judgment on the sides that a move gives; inside an attempt, if it ends within what the attempt may spend.
    /// The judgment that the goal waited for is decided.
    /// the other roads have not cost a whole one since.
    /// the outermost attempt's goal, and the work at which it is given up
    /// the pair at which the last one was given up, which other attempts refuse
    /// the pairs at which half an allowance went in vain, and the work of the other roads since
    /// The rules that go by the type.
    /// the same after the arguments of two fields that are equal as functions
    /// the same for two recursions on constructors
    /// The same if it is cheap; else a type that waits.
    /// The same of a step that has left goals from `base` on.
    /// the same of fields compared as functions, and of the attempts on their arguments
    /// the sides are stuck, and η may still make them equal
    /// The task; and after a limit of steps, bytes, stack or room again: as soon as a run has taken an attempt up again, with attempts
    /// the type has been looked at, and η does not act yet
    /// the types of neutrals that wait
    /// The types that were dear have their next turn, with four times as much.
    /// The value is stuck on a variable, at a type without η: nothing closed is equal to it, but by an axiom of an empty type.
    /// the work before which that is not looked at again, after it was in vain
    /// the work of looks through a whole type for one element that were in vain
    /// the work of moves that were cut in attempts, and of fields compared in vain; how much of it came before the last attempt
    /// this run has had one
    /// this run has taken one up again; in this run `dear` dies with its goal; in this run none is
    /// Two applications of one declared constant, which has `front` parts before its arguments.
    /// Two fields of calls that are met again under other arguments are compared once, as functions. In a run in which
    /// Two head forms, not both stuck.
    /// Two neutrals have the same outermost frame, or are the same head, but for their parts.
    /// Two references to one item at the same levels, and under the same symbols, as all that is in hand is.
    /// Two systems are equal when their faces cover the same and, under each clause, the components that hold there
    /// Two tuples, entry by entry. `own`: the entry is compared at `ty` itself, of which the parameters alone are read.
    /// Under each clause of `c`, with the values moved there.
    /// values that were found different; 1 if an attempt found that
    /// what `clauses` found, and under `*` how far `holds_under` reads a long face
    /// what `descend` came to
    /// what `greatest_atom` found, and under ⊤ what `least_atom` found
    /// what `ground` found
    /// what `under_frames` found under many
    /// What a frame eliminates.
    /// what is left of the function type after these arguments
    /// What the frames that wait stand on, and whether an eliminator or a projection is among them.
    /// What two frames eliminate.
    /// when the sides of a yes were last kept, and what it had cost
    /// Whether two neutrals are found to have one type and to be equal at it, within an allowance.
    a == b && (!cfg!(antt_plain_way) || a.tag() < Tag::Con)
    a: Val,
    apart: bool,
    apart: Pairs,
    Arg(Val, u32),
    asked: bool,
    attempt: (usize, u64),
    b: Val,
    by: [u64; 2],
    by: u64,
    calls: u8,
    Cod(Ty, Run<'h>),
    compared: u64,
    const FIRST: usize = 1 << 8;
    const MOST: usize = 1 << 22;
    cut: Option<(usize, bool)>,
    cx: Cx,
    dear: [Val; 2],
    depth: u32,
    dies: bool,
    Done(bool),
    Entry(Ty, Tele, u32, Run<'h>),
    equal: Places,
    Eta,
    exact: bool,
    flex: bool,
    fn a_full_room_begins_the_other_runs_if_it_is_the_last() {
    fn after(&mut self, mut j: Judgment, sides: impl Fn(&mut Self) -> [Val; 2]) -> Step {
    fn alike(&mut self, mut a: Val, mut b: Val) -> bool {
    fn applied_fields(&mut self, j: Judgment) -> Option<(Val, Val, Val)> {
    fn arguments(&mut self, cx: Cx, a: Val, b: Val, front: usize, count: usize) -> Step {
    fn as_functions(&mut self, j: Judgment) -> Option<Step> {
    fn aside(&mut self, work: u64, comparison: impl FnOnce(&mut Self) -> bool) -> Option<bool> {
    fn assert_at_rest(&mut self, both: [Val; 2]) {
    fn begin_attempt(&mut self, cx: Cx) -> Cx {
    fn below(&mut self, frame: Val) -> Val {
    fn bound(&mut self, cx: &mut Cx, ty: Val) -> Val {
    fn bound_dims(&mut self, cx: &mut Cx, ext: Val) -> Run<'h> {
    fn cheaply(&mut self, ty: Val) -> Val {
    fn clear(&mut self, rows: usize) {
    fn coercions(&mut self, cx: Cx, x: Run<'h>, y: Run<'h>) -> Step {
    fn composites(&mut self, cx: Cx, x: Run<'h>, y: Run<'h>) -> bool {
    fn constants(&mut self, cx: Cx, a: Val, b: Val, front: usize) -> Step {
    fn cover(&mut self, mut cx: Cx, ty: Val, x: Run<'h>, y: Run<'h>, lines: bool) -> bool {
    fn decide(&mut self, step: Step) -> bool {
    fn decide_above(&mut self, base: usize, mut step: Step) -> bool {
    fn default() -> Pairs {
    fn default() -> Places {
    fn descend(&mut self, start: Val, floor: DefId) -> Val {
    fn done_with_dear(&mut self) {
    fn elim_whole(&mut self, v: Val, scrutinee: usize) -> Val {
    fn entries_equal(
    fn eq(&mut self, cx: Cx, ty: Ty, a: Val, b: Val) -> bool {
    fn eq_at(&mut self, cx: Cx, ty: Val, a: Val, b: Val) -> bool {
    fn eq_by(&mut self, cx: Cx, how: How<'h>, a: Val, b: Val) -> bool {
    fn eta(&mut self, j: Judgment) -> Step {
    fn expands(&mut self, written: Val, other: Val) -> bool {
    fn field_at_hand(&mut self, v: Val) -> Val {
    fn fields(&mut self, cx: Cx, ty: Ty, c: crate::globals::ConId, x: Run<'h>, y: Run<'h>) -> Step {
    fn folded(&mut self, how: How<'h>) -> Val {
    fn found_dear(&self, j: Judgment) -> bool {
    fn functions(&mut self, cx: Cx, f: Val, g: Val) -> bool {
    fn give_up(&mut self, j: Judgment) -> Step {
    fn glance(&mut self, ty: Ty) -> Val {
    fn has_one_element(&mut self, mut cx: Cx, ty: Val, formers: &mut u32) -> bool {
    fn head_call(&mut self, v: Val) -> (Option<DefId>, bool) {
    fn heads(&mut self, j: Judgment) -> Step {
    fn held_at_its_type(&mut self, j: Judgment) -> bool {
    fn is_empty(&mut self, d: DataId) -> bool {
    fn is_introduction(&self, v: Val) -> bool {
    fn look_again(&mut self, mut j: Judgment) -> Step {
    fn look_back(&mut self) -> bool {
    fn made(&mut self, ty: Ty) -> Val {
    fn next(&mut self, cx: Cx, how: How<'h>, a: Val, b: Val) -> Step {
    fn note_yes(&mut self, a: Val, b: Val, how: Val) {
    fn objects_past_32_bits_are_told_from_those_below() {
    fn one_instance(&self, a: Val, b: Val) -> bool {
    fn one_layer(&self, a: Val, b: Val) -> bool {
    fn other_road(&mut self, goal: Goal, gave_up: bool) -> Step {
    fn out_of_reach(&mut self, ty: Ty, mut v: Val) -> bool {
    fn outermost(depth: usize, all: [Val; 3]) -> Cx {
    fn plain_pi(&self, t: Tm) -> Option<(Tm, Tm)> {
    fn precedence(&mut self, d: DefId, e: DefId) -> Ordering {
    fn principals(&mut self, cx: Cx, a: Val, b: Val) -> bool {
    fn put(&mut self, key: u64) {
    fn rank(&mut self, d: DefId) -> ([u64; 2], u32, DefId) {
    fn recall(&mut self, j: Judgment) -> Option<bool> {
    fn recurs(&mut self, v: Val) -> bool {
    fn row(&self, a: Val, b: Val) -> usize {
    fn row(&self, key: u64) -> usize {
    fn settle(&mut self, goal: Goal, answer: bool) -> Step {
    fn spines(&mut self, cx: Cx, a: Val, b: Val) -> Step {
    fn take_nothing(&mut self, both: [Val; 2]) -> bool {
    fn take_up(&mut self, mut j: Judgment, first: bool) -> Step {
    fn try_heads(&mut self, j: &mut Judgment) -> bool {
    fn under_each<const N: usize>(
    fn under_frames(&mut self, start: Val) -> (Val, bool) {
    fn unfold_pair(&mut self, mut j: Judgment, alike: bool) -> Step {
    fn v_types(&mut self, cx: Cx, x: Run<'h>, y: Run<'h>) -> bool {
    fn wait(&mut self, it: Judgment, then: Then) {
    fn was_yes(&self, a: Val, b: Val) -> Option<Val> {
    fn will_make(&mut self, how: How<'h>) -> Ty {
    fn write(&mut self, a: Val, b: Val, v: Val) {
    fn write(&mut self, key: u64) {
    for_good: bool,
    found: Pairs,
    gave_up: bool,
    Given(Val),
    glances: u32,
    goals: Grown<Goal>,
    if (a | b) >> 32 == 0 { a << 32 | b } else { 0 }
    it: Judgment,
    joined: ([Val; 2], u64),
    judged: u64,
    judged: u64,
    kept: (u64, u64),
    kind.tag() == Tag::Flex
    landed: Pairs,
    Layer,
    layers: u32,
    let (looked, layers, wait, asked, resumed, rounds) = (false, 0, 0, false, false, 0);
    let [a, b] = [a, b].map(|it| it.offset() as u64);
    looked: bool,
    looked: usize,
    marked: bool,
    met: Pairs,
    needed: ([Val; 2], Option<usize>),
    Next(Judgment {
    Next(Judgment),
    no: Pairs,
    Nothing,
    piles: Pairs,
    pub atoms: Pairs,
    pub clauses: Pairs,
    pub fn conv(&mut self, depth: usize, ty: Val, a: Val, b: Val) -> bool {
    pub fn conv_tele(
    pub fn conv_ty(&mut self, depth: usize, a: Val, b: Val) -> bool {
    pub fn get(&self, a: Val, b: Val) -> Option<Val> {
    pub fn in_some_way<T>(
    pub fn put(&mut self, a: Val, b: Val, v: Val) {
    pub fn reset(&mut self) {
    pub grounding: bool,
    pub grounds: Pairs,
    pub trees: (u64, u64),
    pub types: Pairs,
    rest: u64,
    resumed: bool,
    resumed: bool,
    rounds: u8,
    rows: Grown<[Val; 3]>,
    rows: Grown<u64>,
    soft: bool,
    sought: u64,
    stood: [Val; 2],
    taken: usize,
    taken: usize,
    then: Then,
    trials: (u64, u64),
    tries: u8,
    ty: Ty,
    typed: Pairs,
    types_to_make: Grown<(How<'h>, Val)>,
    Unfold,
    units: Pairs,
    unseen: Option<u64>,
    use crate::{globals::Globals, machine::Memory};
    use super::*;
    used: u32,
    wait: u32,
    wasted: [u64; 2],
    work: u64,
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
    })
#[cfg(test)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Default)]
#[inline(always)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! after a no waits on a stack of goals.
//! Conversion. It is typed, but a type is made only where η asks for it or a variable is bound.
//! the later definition is unfolded. The last premise of a rule is taken up in a loop, and what may still decide
//! Two calls of one definition are first compared by their arguments (an attempt, whose no is never the answer); else
/// 0, which is no key, unless both offsets have 32 bits.
/// A judgment that holds if the one in hand does, and what to do if that one fails.
/// A place in `State::types_to_make`.
/// A set of pairs of objects, keyed by their two offsets in the heap.
/// A table keyed by two words. It forgets all when it is full.
/// After so many attempts that failed, or layers unfolded side by side, head forms are tried: soon if the sides are
/// attempt is taken up again, under the cap.
/// Attempts on a path beneath one that failed.
/// closed, later if not, since these may meet above what the head forms would open.
/// From so many goals on, not every unfolded pair is remembered.
/// How many binders in a row are gone under at once.
/// How many formers a look for a type's one element goes through.
/// Inside an attempt, two calls whose arguments are refused within so many judgments are unfolded where they stand.
/// The room for goals, and for types to make.
/// The two sides are types.
/// The work after which an attempt is given up. The unfoldings then get twice as much; if they do not answer, the
/// The work from which a yes, and an attempt's no, is remembered.
/// The work from which the sides of a yes are found again until the task ends.
/// The work that a first trial of head forms may take.
/// The work that a look at a type may take where it may turn out not to be needed.
/// Where the type of a judgment is to be had.
/// Which telescope, and of a constructor's fields its declaration.
const AT_ONCE: u64 = 64;
const ATTEMPT: u64 = 1 << 18;
const CAP: u64 = 1 << 30;
const DEAR: u64 = 1 << 11;
const FORMERS: u32 = 256;
const GLANCE: u64 = 1 << 12;
const MANY: usize = 1 << 12;
const MOST: usize = 1 << 26;
const RUN: usize = 32;
const SIDE_BY_SIDE: [[u8; 2]; 2] = [[2, 4], [16, 16]];
const SORT: Ty = Ty(u32::MAX);
const TRIAL: u64 = 1 << 14;
const TRIES: u8 = 64;
const UNTYPED: Val = Val(1);
const WORTH: [u64; 2] = [8, 8];
enum How<'h> {
enum Step {
enum Then {
fn is_frame(kind: Kind) -> bool {
fn judge(cx: Cx, ty: Ty, a: Val, b: Val) -> Step {
fn places(a: Val, b: Val) -> u64 {
fn same(a: Val, b: Val) -> bool {
impl Default for Pairs {
impl Default for Places {
impl Pairs {
impl Places {
impl State<'_> {
impl<'h> Machine<'h> {
mod tests {
pub struct Pairs {
pub struct State<'h> {
struct Cx {
struct Goal {
struct Judgment {
struct Places {
struct Ty(u32);
type Tele = (u32, Option<DataId>);
use crate::cube::{FIELDS, INDICES, SORTS};
use crate::globals::{DataId, DefId};
use crate::limit::Grown;
use crate::limit::{Limit, filled, limit};
use crate::machine::{FEW, Machine};
use crate::reads::{Read, Reads};
use crate::term::{Node, Tm};
use crate::value::*;
use std::cmp::Ordering;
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
