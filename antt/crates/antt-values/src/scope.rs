













































































                    .saturating_sub((self.kind(list) == Kind::Line).into())
                    break;
                    let list = self.without_values(list, front);
                    self.fresh_var(l, self.type_at(cx, l))
                    self.without_values(list, lets - front)
                &mut other
                &mut same
                (self.cut(outer.tys, l + 1), self.cut(outer.env.list, l + 1));
                (self.terms.loose(Tm(self.aux(list))))
                ..=8 => (0..lets).fold(list, |list, _| self.link(list, Val::DEAD, 0)),
                0
                2
                _ => {
                break;
                break;
                if v != self.part(was, 1) && self.is_the_let(v, n) {
                inner_lets = self.cut(list, self.count(self.up_to(last, true)));
                let (v, n) = (self.part(new, 1), self.count(new));
                let atom = self.opened_once(binder, level);
                let binder = self.new_binder();
                let far = self.part(tys, 2);
                let skips = count < MANY && self.of_the_cube(far) == count;
                let v = m.last(list.get(), n - x);
                list = f(self, list);
                list.set(m.cut(list.get(), n - x));
                m.peek_blank(v)
                None => more[more.len() - 1 - x as usize],
                return list;
                self.assert_kind_in_tests(list, Kind::is_closure);
                self.is_let(v, n - 1);
                self.variable(atom, ty)
                Some(x) => self.at_index(at, x),
                tys = if skips { far } else { self.part(tys, 0) };
                v => v,
                Val::DEAD => self.variable(l, self.type_at(cx, l)).1,
                Val::DEAD if self.class_of(self.cut(cx.tys, l + 1)) <= Entry::Let => {
                }
                }
                }
            && header.kind() == Kind::Link
            && let header = self.header(list)
            (_, Val::DEAD) => Dead,
            (a, b) = (self.part(a, k), self.part(b, k));
            (Cof, v) if v != Val::cof_var(level) => Fixed,
            (cx.tys, cx.env.list) = (self.cut(cx.tys, l + 1), self.cut(cx.env.list, l + 1));
            (Dim, v) if v != Val::dim(level) => Fixed,
            (Entry::Var, _) => (Entry::Var, self.read_var(level, ty)),
            (outer.tys, outer.env.list) =
            (self.entry_at(cx, l), self.type_at(cx, l), value)
            (slots.zip(more.iter().rev())).for_each(|(at, v)| self.slot(at).set(v.0));
            (tys, next) = (self.link(tys, it, self.aux(old) >> 24), next + 1);
            (tys, next) = (self.part(tys, 0), next - 1);
            *(if shares(self, half) {
            ..cx
            .for_each(|&l| all[(l - from) as usize] = Val::DEAD);
            .iter()
            .iter()
            .peekable();
            // (of a long list the front is asked for as a whole, so that lists that share it share the work)
            // (runs that begin alike share their fronts)
            0
            2 << 32 | u64::from(t.0),
            [new, was, tys] = [new, was, tys].map(|it| self.part(it, 0));
            _ => (Entry::Var, self.fresh_var(level, ty)),
            _ => (Entry::Var, self.var(level as usize, ty)),
            _ => kind,
            _ => matches!(v.tag(), Tag::Nat | Tag::Con0 | Tag::Lit),
            _ => self.cut_closure(list, n),
            _ => self.fresh_variable(cx.depth, ty),
            _ => self.new_binder(),
            _ => true,
            _ => {
            _ if again => self.variable_again(cx, ty),
            _ if n == 0 => Val::NONE,
            _ if self.is_link(list) => self.aux(list) & LENGTH,
            _ if self.kind_of(ty) == Some(Kind::ProofSort) => (Entry::Proof, Val::STAR),
            _ if self.kind_of(ty) == Some(Kind::ProofSort) => (Entry::Proof, Val::STAR),
            alive: cx.alive,
            alive: u32::MAX,
            all.push(self.count(tys) - 1);
            all.push(self.last(list, n));
            all.push(self.part(list, 1));
            assert!(all == 0 || all == n + k, "a blank out of its depth");
            born: self.cut(cx.born, depth),
            born: self.link(cx.born, Val::nat(binder.into()), 0),
            born: Val::NONE,
            bound = self.count(last);
            bound,
            bound: 0,
            depth,
            depth: 0,
            depth: cx.depth + 1,
            Entry::Var if !again => self.binder_of(v),
            env: Scope { list, ..cx.env },
            env: Scope::empty(lv),
            env: self.push_on(cx.env, v),
            false => clo,
            false => self.held_at(list, self.count(list) - n),
            false => self.map_list(at.list, (s.dom, false), &mut |m, x| m.subst(x, s)),
            false => self.part(tys, 3),
            far = self.part(far, 2);
            if !self.is_link(far) {
            if len <= n {
            if of_lists && !links.is_empty() && self.count(list).is_multiple_of(32) {
            if self.class_of(tys) == Entry::Let {
            if self.count(inner_lets) >= bound {
            inner_lets,
            inner_lets: Val::NONE,
            kind,
            let (kind, parts) = (self.kind(list), self.parts(list));
            let all = self.terms.loose(t) - u32::from(under);
            let all = Vec::from_iter([parts.get(0)].into_iter().chain(held));
            let binder = self.new_binder();
            let count = Some(self.of_the_cube(tys)).filter(|&n| n > 0)?;
            let dead = u32::from(v == Val::DEAD || self.has_dead(list));
            let env = self.lay_rooted(t, under, at.lv, list, k, |_, _, _| Val::NONE);
            let front = 1 << (lets - 1).max(1).ilog2();
            let half = same + (other - same) / 2;
            let held = parts.from(1).iter().map(|x| f(self, x));
            let it = if next == level { ty } else { self.part(old, 1) };
            let k = if self.part(a, 2) == self.part(b, 2) {
            let last = self.up_to(tys, false);
            let len = header.aux() & LENGTH;
            let list = if all == 0 { Val::NONE } else { at.list };
            let own = list.flags() & (META | SYM);
            let slots = (env.top - all.min(k) as usize..env.top).rev();
            let v = dead_there.next_if_eq(&&l).map_or(v, |_| Val::DEAD);
            let v = f(self, self.part(old, 1));
            let v = match v {
            let v = match x.checked_sub(more.len() as u32) {
            let v = self.closed(at.lv, t);
            let v = self.in_frame(at, &[], t, false, Self::later);
            let value = self.at_level(cx.env, l);
            lets: if depth > bound { list } else { inner_lets },
            lets: Val::NONE,
            limit(Limit::Ids)
            links.push(list);
            links.push(tys);
            list = self.cut(list, n);
            list = self.link(list, v, 0);
            list = self.link(list, v, self.aux(old) >> 24);
            list = self.make(kind, kind.tag(), self.aux(list), own, all);
            list = self.part(list, 0);
            list = self.part(list, 0);
            list = self.part(list, if len & (len - 1) >= n { 2 } else { 0 });
            list: Val::NONE,
            longer = match lets {
            lv,
            None => more[(k - 1 - x) as usize],
            None => self.in_frame(at, &[], t, false, |m, env, t| m.close(Kind::Thunk, env, t)),
            other => other,
            return (kind, x);
            return cx;
            return env;
            return list;
            return self.eval_with(at, more, t);
            return self.in_frame(at, more, t, false, Self::later);
            return self.mk(Kind::Link, dead << 31 | n, [list, v, far]);
            return self.peek(v);
            return self.peek(v);
            return self.restate(cx, dead);
            return v;
            self.again.put(key, binder.into());
            self.aux(tys) >> 27
            self.blanks.lacking.put(key, longer.0);
            self.closed_values.put(key, v.0);
            self.cut(became.env.list, same),
            self.entries_from(cx.env.list, same),
            self.entry_at(outer, l)
            self.env.list
            self.inner_lets
            self.link(list, v, 0)
            self.map_list(cx.env.list, (dom, false), f),
            self.map_list(cx.tys, (dom, false), f),
            self.meter.walk(1);
            self.var_of(cx.depth as usize, ty, self.again.get(key) as u32),
            Self::trim(at.lv, self.terms.flags(t)).word().0,
            Some(self.count(tys))
            Some(x) => self.at_index(at, x),
            Some(x) => {
            Tag::Cell => self.kind(v) != Kind::Thunk || self.infers(Tm(self.aux(v))),
            Tag::Con | Tag::Lam | Tag::Rec => false,
            Tag::Obj => matches!(self.kind(v), Kind::Record | Kind::RecTy | Kind::Ext),
            true => self.cut(self.part(clo, 1), n),
            true => self.part(list, 1),
            true => self.subst(at.list, s),
            true => tys,
            tys = self.part(tys, 0);
            tys = self.up_to(self.part(tys, 0), false);
            tys,
            tys: self.link(cx.tys, ty, cube << 3 | (1 + kind as u32)),
            tys: Val::NONE,
            Val::COF_SORT => (Entry::Cof, Val::cof_var(level)),
            Val::INTERVAL => (Entry::Dim, Val::dim(level)),
            Val::INTERVAL | Val::COF_SORT => self.variable(cx.depth, ty),
            Val::INTERVAL | Val::COF_SORT => {
            Val::NONE => 0,
            Val::NONE => list,
            View::Call(.., args) | View::Rigid(.., args) => args.is_empty(),
            View::Data(.., args) | View::Record(.., args) => args.is_empty(),
            while self.class_of(tys) < Entry::Dim {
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
            }) = half;
            };
            };
            };
            };
        &mut self,
        &mut self,
        &mut self,
        (
        (all.into_iter()).fold(self.cut(list, from), |list, v| self.link(list, v, 0))
        (dom, of_lists): (u64, bool),
        (inner, x)
        (inner.bound, inner.inner_lets) = (inner.depth, cx.lets);
        (was, those, became): (Cx, &[u32], Cx),
        )
        );
        );
        // (a closed text is one value, however long ago it was met)
        // (a constructor with no field is one word at all parameters, indices and levels)
        // (numbers from there on are for variables that stand in no context)
        // (these are written with the parts of their types)
        [Dead, Var, Let, Dim, Cof, Proof][(self.aux(tys) >> 24 & 7) as usize]
        ];
        all
        all
        all
        all
        all
        all.push(list);
        all.reverse();
        all.reverse();
        all.reverse();
        all.reverse();
        assert!(n < LENGTH);
        at: Scope,
        cx
        Cx {
        Cx {
        Cx {
        Cx { tys, ..cx }
        cx.inner_lets = self.cut(cx.env.list, self.count(old.inner_lets));
        cx.lets = self.cut(cx.env.list, self.count(old.lets));
        cx: Cx,
        dead: &[u32],
        dead[k..]
        f: &mut dyn FnMut(&mut Self, Val) -> Val,
        f: fn(&mut Self, Env, Tm) -> Val,
        for (l, v) in (cx.alive..).zip(self.entries_from(cx.env.list, cx.alive)) {
        for _ in 0..n.trailing_zeros() {
        for n in (from + 1..=self.count(list)).rev() {
        for old in links.into_iter().rev() {
        for old in links.into_iter().rev() {
        if !self.is_link(list) && list != Val::NONE {
        if a == b { a } else { Val::NONE }
        if cx.alive >= cx.depth {
        if cx.depth >= 1 << 20 {
        if depth < bound {
        if kind != Entry::Var {
        if let Some(x) = self.terms.var(t) {
        if longer == Val::NONE {
        if mark & 7 == 0 {
        if self.again.get(key) <= self.again_since.into() {
        if self.closed_values.get(key) == Val::NONE.0 {
        if self.depth > self.bound {
        if self.tells_its_type(v) && !atom && (v.tag() != Tag::Con0 || plain()) {
        if self.terms.loose(t) == 0 && !self.terms.rooted(t) {
        if self.terms.loose(t) > 0 || self.terms.rooted(t) {
        if self.terms.rooted(t) {
        if self.terms.var(t).is_some() {
        if tys == Val::NONE {
        inner
        inner.lets = inner.env.list;
        let (env, alive) = (Scope { list, ..cx.env }, dead.first().copied());
        let (env, tys) = (self.subst_scope(cx.env, s), self.subst(cx.tys, s));
        let (k, n) = (more.len() as u32, self.count(at.list));
        let (kind, x) = match ty {
        let (kind, x) = self.variable(cx.depth, ty);
        let (list, tys) = (
        let (list, tys) = (self.cut(cx.env.list, depth), self.cut(cx.tys, depth));
        let (mut a, mut b) = (self.cut(a, n), self.cut(b, n));
        let (mut all, from) = (self.entries_from(list, dead[k]), dead[k]);
        let (mut all, mut tys) = (Vec::new(), self.up_to(cx.tys, false));
        let (mut bound, mut inner_lets) = (cx.bound, cx.inner_lets);
        let (mut links, mut tys) = (Vec::new(), cx.tys);
        let (mut list, alive) = (self.cut(cx.env.list, cx.alive), u32::MAX);
        let (mut new, mut was) = (cx.lets, old.lets);
        let (rest, front) = (
        let (t, lv) = (Tm(self.aux(clo)), Lenv::of(self.part(clo, 0)));
        let alive = alive.map_or(cx.alive, |l| l.min(cx.alive));
        let alive = dead.first().map_or(cx.alive, |&l| l.min(cx.alive));
        let all = (from..).zip(self.entries_from(cx.env.list, from));
        let apart = [dead.get(k), those.get(k)].into_iter().flatten();
        let atom = self.names_atoms && ty.tag() != Tag::Pi && self.is_an_atom(v);
        let binder = match kind {
        let cell = self.mk(Kind::Put, TYPED, [v, ty]);
        let cube = (self.of_the_cube(cx.tys) + u32::from(kind >= Entry::Dim)).min(MANY);
        let each = |l: u32| {
        let env = Scope { list, ..cx.env };
        let env = Scope { list, ..cx.env };
        let env = Scope { list, ..cx.env };
        let env = self.laid(at, more, t, false);
        let env = self.laid(at, more, t, under);
        let first = dead.first().filter(|&&l| l < most && shares(self, l + 1));
        let flags = if written { cell.flags() } else { v.flags() };
        let from = cx.alive.min(cx.depth);
        let k = dead.iter().zip(those).take_while(|it| it.0 == it.1).count();
        let key = [
        let key = [cx.env.list.0 | 1, ty.0];
        let key = [u64::from(lets), list.0];
        let kind = self.class_of(self.cut(cx.tys, level + 1));
        let list = (same..).zip(rest).fold(front, |list, (l, v)| {
        let list = if whole { self.part(clo, 1) } else { clo };
        let list = match self.is_link(at.list) || at.list.flags() & s.dom == 0 {
        let list = self.deaden(cx.env.list, dead);
        let list = self.link(at.list, v, 0);
        let list = std::cell::Cell::new(at.list);
        let live = |m: &Self, &l: &u32| m.last(m.cut(list, l + 1), l + 1) != Val::DEAD;
        let lv = self.subst_lv(at.lv, s);
        let mark = self.sp;
        let mark = self.sp;
        let most = apart.fold(cx.depth.min(was.depth), |most, &l| most.min(l));
        let mut all = Vec::from_iter((0..cx.depth).rev().map(|l| {
        let mut all = Vec::from_iter(levels.rev().map(each));
        let mut all = Vec::new();
        let mut all = Vec::new();
        let mut dead_there = dead[dead.partition_point(|&l| l < same)..]
        let mut far = list;
        let mut inner = self.extended(cx, Entry::Let, ty, v);
        let mut inner = self.extended_so(cx, (kind, again), ty, x);
        let mut links = Vec::new();
        let mut longer = Val(self.blanks.lacking.get(key));
        let mut next = cx.depth;
        let mut outer = cx;
        let mut tys = cx.tys;
        let mut tys = self.cut(cx.tys, self.count(new));
        let n = self.count(a).min(self.count(b));
        let n = self.count(list) + 1;
        let other = self.up_to(list, mark & 7 != 1 + Entry::Let as u32);
        let plain = || matches!(self.view(ty), View::Data(d, .., args) if args.is_empty() && self.data(d).levels == 0);
        let shares = |m: &Self, n| m.cut(cx.env.list, n) == m.cut(was.env.list, n);
        let Some((mut same, mut other)) = first.map(|l| (l + 1, most + 1)) else {
        let Some(k) = dead.iter().position(|l| live(self, l)) else {
        let ty = self.kept_for(cx, ty, Val::NONE, None);
        let v = f(self, env, t);
        let v = self.at_level(cx.env, level);
        let v = self.kept_for(cx, v, ty, None);
        let v = self.run(env, t, Mode::Folded);
        let v = self.typed(v, ty);
        let whole = self.terms.rooted(t) && self.count(self.part(clo, 1)) == self.count(clo);
        let written = matches!(self.kind_of(v), Some(Kind::VIn | Kind::Box));
        list
        list.tag() == Tag::Obj && self.kind(list) == Kind::Link
        longer
        match (kind, self.at_level(cx.env, level)) {
        match list {
        match list {
        match self.is_link(list) {
        match self.terms.rooted(self.text_in(clo)) && n <= self.count(self.part(clo, 1)) {
        match self.terms.var(t) {
        match self.variable(level, ty) {
        match self.view(v) {
        match ty {
        match ty {
        match tys == Val::NONE || (self.class_of(tys) == Entry::Let) == is_let {
        match v.tag() {
        more: &[Val],
        mut list: Val,
        Scope {
        Scope { list, ..at }
        Scope { list, lv }
        Scope { list, lv }
        self.again_since = self.new_binder();
        self.assert_kind_in_tests(clo, Kind::is_closure);
        self.assume_so(cx, ty, self.by_identity)
        self.at_level(at, self.count(at.list) - 1 - ix)
        self.cut(cx.tys, n)
        self.env.list.flags() | self.tys.flags()
        self.env.lv.held()
        self.eval_with(at, &[], t)
        self.extended_so(cx, (kind, self.by_identity), ty, v)
        self.in_frame(at, &[], t, false, Self::atomic)
        self.in_frame(at, &[], t, false, Self::delay)
        self.in_frame(at, &[], t, true, Self::short_line)
        self.in_frame(at, more, t, false, |m, env, t| m.close(Kind::Thunk, env, t))
        self.is_let(v, cx.depth);
        self.is_link(list) && self.aux(list) >> 31 == 1
        self.last(self.cut(at.list, level + 1), level + 1)
        self.later_with(at, &[], t)
        self.lay(t, under, at.lv, |m, _, x| match x.checked_sub(k) {
        self.meter.charge(1);
        self.meter.probe();
        self.meter.probe();
        self.meter.walk(all.len() as u64);
        self.meter.walk(rest.len() as u64);
        self.mk(Kind::Link, mark << 24 | n, [list, v, far, other])
        self.part(self.cut(cx.tys, level + 1), 1)
        self.peek(v)
        self.relet(Cx { env, alive, ..cx }, cx)
        self.relet(Cx { env, alive, ..cx }, cx)
        self.relet(Cx { env, alive, ..cx }, cx)
        self.relet(Cx { env, tys, ..cx }, cx)
        self.relet(Cx { env, tys, ..cx }, cx)
        self.set_cell(cell, v);
        self.sp = mark;
        self.sp = mark;
        self.substitution(&mut [], held)
        self.with_its_type(v, ty)
        Self::trim(lv, term::LEVEL | term::SYM)
        std::iter::from_fn(move || {
        t: Tm,
        under: bool,
        use Entry::*;
        use Entry::*;
        v
        v
        v.tag() == Tag::Cell && self.aux(v) == TYPED && self.kind(v) == Kind::Put
        Val(self.closed_values.get(key))
        Val::object(cell.payload(), Tag::Cell, flags)
        Vec::from_iter(all.filter(|it| it.1 == Val::DEAD).map(|it| it.0))
        vs.into_iter().fold(at, |at, v| self.push_on(at, v))
        while a != b && self.is_link(a) && self.is_link(b) {
        while list.tag() == Tag::Obj
        while new != was {
        while next > level {
        while same + 1 < other {
        while self.count(tys) > from {
        while self.is_link(list) && (all.is_empty() || !self.count(list).is_multiple_of(32)) {
        while self.is_link(list) && list.flags() & dom != 0 {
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
        } else {
        } else {
        })
        })
        }));
        });
        };
        };
        };
        };
        };
        };
    #[cold]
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
    ) -> Cx {
    ) -> Val {
    ) -> Val {
    /// `again`: the one that this context has got for this type.
    /// `entry_at` of levels that ascend.
    /// `NONE`, a link, or a closure, which stands for what it holds
    /// A cell for a value that does not tell its type, so that it is taken for no let of another type.
    /// A cell for the value, but for a variable.
    /// A cell for the value, whatever it would cost.
    /// A dimension or a cofibration.
    /// a dimension or cofibration to which a face has given a value
    /// A frame in which `t` finds its variables: `more`, the innermost last, under `at`. Whoever asks puts `sp` back.
    /// a link of its own for each variable that was bound or defined, whatever has become of it
    /// A partial element: `t` is evaluated when it is applied to the proof.
    /// A place goes on with nothing for so many lets.
    /// Entry `n − 1` of a list that has been cut to `n`.
    /// From here on no context gets a variable again that it has had.
    /// How many entries a list has.
    /// How many entries of a list of types are of the cube, or `MANY`.
    /// It is one word wherever it is written.
    /// Kind, type and value of each entry, in one walk.
    /// no level below this is dead
    /// Of a list of values: some entry is dead.
    /// Of all its values and types.
    /// One more entry.
    /// One more variable, of any class. Of a proof nothing is assumed: see `under`.
    /// One more variable, with its value; read-back writes the variable for it.
    /// One word for the types of the first `n` variables.
    /// The context in which the variable of this level has another type, which converts.
    /// The context with `f` of each value and type that has one of these flags.
    /// The context with a variable in the place of what is dead, for a text that may hand it on.
    /// The context with these levels, which ascend, dead.
    /// The entries from level `from` on, the oldest first.
    /// The first `depth` variables.
    /// The first `n` entries; a closure as it is, if it holds no list of them.
    /// The function of a dimension whose body is `t`.
    /// The last entries of a list, and its front of a round length.
    /// The lets of a context whose values have changed from those of `old`.
    /// the level after the last variable that is no let, and the lets up to there
    /// The levels from `from` on that are no lets, ascending.
    /// The levels of the dimensions, cofibrations and proofs, the innermost first.
    /// The levels that are dead, ascending.
    /// The list with `DEAD` at these levels, which ascend.
    /// The list with `f` of each entry, from the first on whose flags meet `dom`.
    /// The longest front that two lists have in common.
    /// The same at an index.
    /// The same for a binder that a reading goes under.
    /// The same under further variables, the innermost last.
    /// The same variable each time that this context gets one of this type, and no other's.
    /// The same, and like no other.
    /// The same, over the front that it has in common with an earlier one: `was` with those levels dead is `became`.
    /// The substitution that makes these symbols hold.
    /// The types up to the last entry that is a let, or is none.
    /// The value at a de Bruijn level; `NONE` where a closure holds none.
    /// The value of a term, with calls folded.
    /// The value, or a cell for it where that costs less.
    /// the values up to the innermost let
    /// The variable of this level whose type is `ty`, 𝕀, 𝔽 or a sort of proofs.
    /// Under the solution of a face, or with more symbols held.
    /// What `lets` is, unless someone has cut it.
    /// What a blank or a closure over blanks keeps of the levels and symbols.
    /// What a closure (Π, λ, record or extension type, cases, thunk, line) holds, for the parts of its text.
    alive: u32,
    Cof,
    Dead,
    Dim,
    Fixed,
    fn cut_closure(&self, clo: Val, n: u32) -> Val {
    fn extended(&mut self, cx: Cx, kind: Entry, ty: Val, v: Val) -> Cx {
    fn extended_so(&mut self, cx: Cx, (kind, again): (Entry, bool), ty: Val, v: Val) -> Cx {
    fn in_frame(
    fn is_link(&self, list: Val) -> bool {
    fn laid(&mut self, at: Scope, more: &[Val], t: Tm, under: bool) -> Env {
    fn of_the_cube(&self, tys: Val) -> u32 {
    fn relet(&mut self, mut cx: Cx, old: Cx) -> Cx {
    fn up_to(&self, tys: Val, is_let: bool) -> Val {
    fn variable_again(&mut self, cx: Cx, ty: Val) -> (Entry, Val) {
    inner_lets: Val,
    Let,
    Proof,
    pub bound: u32,
    pub const fn empty(lv: Lenv) -> Cx {
    pub const fn empty(lv: Lenv) -> Scope {
    pub depth: u32,
    pub env: Scope,
    pub fn all_entries(&self, mut cx: Cx) -> Vec<(Entry, Val, Val)> {
    pub fn all_lets(self) -> Val {
    pub fn assume(&mut self, cx: Cx, ty: Val) -> (Cx, Val) {
    pub fn assume_so(&mut self, cx: Cx, ty: Val, again: bool) -> (Cx, Val) {
    pub fn at_index(&self, at: Scope, ix: u32) -> Val {
    pub fn at_level(&self, at: Scope, level: u32) -> Val {
    pub fn atomic_in(&mut self, at: Scope, t: Tm) -> Val {
    pub fn binds_anew(&mut self) {
    pub fn bound_from(&self, cx: Cx, from: u32) -> Vec<u32> {
    pub fn common(&self, a: Val, b: Val) -> Val {
    pub fn count(&self, list: Val) -> u32 {
    pub fn cube_levels(&self, cx: Cx) -> impl Iterator<Item = u32> {
    pub fn cut(&self, mut list: Val, n: u32) -> Val {
    pub fn define(&mut self, cx: Cx, ty: Val, v: Val) -> Cx {
    pub fn delay_in(&mut self, at: Scope, t: Tm) -> Val {
    pub fn entries_at(&self, cx: Cx, levels: impl DoubleEndedIterator<Item = u32>) -> Vec<Entry> {
    pub fn entries_from(&self, mut list: Val, from: u32) -> Vec<Val> {
    pub fn entry_at(&self, cx: Cx, level: u32) -> Entry {
    pub fn eval_in(&mut self, at: Scope, t: Tm) -> Val {
    pub fn eval_with(&mut self, at: Scope, more: &[Val], t: Tm) -> Val {
    pub fn flags(self) -> u64 {
    pub fn fresh_variable(&mut self, level: u32, ty: Val) -> (Entry, Val) {
    pub fn held(self) -> Held {
    pub fn holding(&mut self, held: Held) -> Subst {
    pub fn later_in(&mut self, at: Scope, t: Tm) -> Val {
    pub fn later_with(&mut self, at: Scope, more: &[Val], t: Tm) -> Val {
    pub fn line_in(&mut self, at: Scope, t: Tm) -> Val {
    pub fn map_cx(&mut self, cx: Cx, dom: u64, f: &mut dyn FnMut(&mut Self, Val) -> Val) -> Cx {
    pub fn map_list(
    pub fn outer(&self, cx: Cx, depth: u32) -> Cx {
    pub fn push_all(&mut self, at: Scope, vs: impl IntoIterator<Item = Val>) -> Scope {
    pub fn push_on(&mut self, at: Scope, v: Val) -> Scope {
    pub fn put_off_with(&mut self, at: Scope, more: &[Val], t: Tm) -> Val {
    pub fn read_variable(&mut self, level: u32, ty: Val) -> (Entry, Val) {
    pub fn restate(&mut self, cx: Cx, dead: &[u32]) -> Cx {
    pub fn restate_beside(
    pub fn retyped(&mut self, cx: Cx, level: u32, ty: Val) -> Cx {
    pub fn scope_of(&self, clo: Val) -> Scope {
    pub fn subst_scope(&mut self, at: Scope, s: Subst) -> Scope {
    pub fn type_at(&self, cx: Cx, level: u32) -> Val {
    pub fn typed(&mut self, v: Val, ty: Val) -> Val {
    pub fn types_of_the_first(&self, cx: Cx, n: u32) -> Val {
    pub fn under(&mut self, cx: Cx, s: Subst) -> Cx {
    pub fn value_at(&mut self, cx: Cx, level: u32) -> Val {
    pub fn variable(&mut self, level: u32, ty: Val) -> (Entry, Val) {
    pub lets: Val,
    pub list: Val,
    pub lv: Lenv,
    pub(crate) born: Val,
    pub(crate) fn class_of(&self, tys: Val) -> Entry {
    pub(crate) fn dead_in(&self, cx: Cx) -> Vec<u32> {
    pub(crate) fn deaden(&mut self, list: Val, dead: &[u32]) -> Val {
    pub(crate) fn for_blank(lv: Lenv) -> Lenv {
    pub(crate) fn has_dead(&self, list: Val) -> bool {
    pub(crate) fn is_an_atom(&self, v: Val) -> bool {
    pub(crate) fn keeps_its_type(&self, v: Val) -> bool {
    pub(crate) fn last(&self, list: Val, n: u32) -> Val {
    pub(crate) fn last_of(&self, mut list: Val) -> Vec<Val> {
    pub(crate) fn link(&mut self, list: Val, v: Val, mark: u32) -> Val {
    pub(crate) fn put_off_in(&mut self, at: Scope, t: Tm) -> Val {
    pub(crate) fn revived(&mut self, cx: Cx) -> Cx {
    pub(crate) fn tells_its_type(&self, v: Val) -> bool {
    pub(crate) fn with_its_type(&mut self, v: Val, ty: Val) -> Val {
    pub(crate) fn without_values(&mut self, list: Val, lets: u32) -> Val {
    pub(crate) tys: Val,
    Var,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Environments in the heap, and contexts. An environment is a list with one word for equal entries; a link also points to
//! the link whose length is its own less the lowest bit, so that the way to any entry is short.
/// A context: values and types by level. The variable of level k is the term variable, dimension or cofibration numbered k.
/// The aux of a `Put` that is [value, type].
/// The values of the variables in scope, with the levels and symbols that texts are read under.
/// What a variable of a context is.
const LENGTH: u32 = (1 << 24) - 1;
const MANY: u32 = 31;
impl Cx {
impl Scope {
impl<'h> Machine<'h> {
pub enum Entry {
pub struct Cx {
pub struct Scope {
pub(crate) const TYPED: u32 = u32::MAX;
use crate::cof::Subst;
use crate::eval::Mode;
use crate::held::Held;
use crate::limit::{Limit, limit};
use crate::machine::Machine;
use crate::term::{self, Tm};
use crate::value::*;
use crate::view::View;
}
}
}
}
}
}
