
















































































                        .derived
                        .expect("installed")
                        .former_ty
                        .get()
                        tele.map_or(vec![true; fields], |it| self.tc.m.named_later(it)),
                        terms.levels(ls).iter().any(open)
                        terms.levels(ls).iter().any(open)
                    (met.insert(x) || *place == parts[k]).then_some(())?;
                    )
                    *place = parts[k];
                    _ => false,
                    _ if l < self.call.cx.depth => Names(0),
                    _ if l >= RIGID => self.just(l),
                    antt_values::data::any_node(terms, t, &mut Default::default(), holds)
                    at.is_none_or(|at| self.tc.m.terms.mentions(tele[at], 0, at as u32))
                    let (ty, fields) = (self.type_head(n), self.fields(n).len());
                    let at = (self.tc.m.terms.labels(labels).iter()).position(|&it| it == label);
                    let place = &mut all[1 + free.binary_search(&x).ok()?];
                    let tele = self.tc.m.record_fields(ty).map(|it| it.1);
                    m.record(RecId(m.aux(ty)))
                    moved.extend((parts[k] != self.shown(kids[k])).then_some(x));
                    None => self.just(STRAY + binder % STRAY),
                    Rc::<[bool]>::from(
                    self.toil(fields as u64);
                    Some(&x) => self.just(x.0),
                    Tn::Data(_, _, ls) | Tn::Elim(_, _, ls, ..) => {
                    Tn::Def(_, ls) | Tn::Record(_, ls) | Tn::PathCon(_, ls) => {
                    Tn::Type(l) => open(&l),
                    todo.extend(enters(self, n, k).then(|| self.kid(n, k)));
                    unreachable!("the type of compare-lt")
                    }
                    }
                (self.tc.m).data_value(d, sort, Lenv::new(Levels::NONE, self.cx.held()), &[])
                (self.tc.m).eval_with(Scope::empty(self.cx.env.lv), parts, path)
                (self.tc.m.record_fields(ty)).is_none_or(|(_, tele, labels)| {
                (self.terms.codes.first.get(&t)).is_none_or(|it| it.parts[k].plain)
                (ty, rest) = (a, b);
                _ => {
                all.push(m.terms.mentions(rest, 0, 1));
                all.push(n);
                all[k]
                break;
                built <= tall
                continue;
                continue;
                false => self.tc.own_type(head),
                for k in (0..self.kids(n).len()).rev() {
                Head::Data(d, sort, _) => m.data(d).info().sorts[sort as usize].former_ty,
                height == 0
                it.level < self.cx.depth && self.tc.m.at_level(self.cx.env, it.level) == it.val
                kept!(self.terms.patterned, t, {
                let (d, sort) = (self.tc.m.con_ref(c).data, self.tc.m.con_of(c).2.sort);
                let [a, b, family] = [1, 0, 3].map(|x| m.out().var(x));
                let all = kept!(self.terms.leaned_on, (head, ty.0 as usize), {
                let binder = self.tc.m.binder_of(v);
                let first = self.terms.codes.first.get(&t);
                let holds = |it: Tn| match it {
                let indices = m.run_of(&parts[2..]);
                let it = self.over(head, val, kids, &parts);
                let kind = self.tc.m.kind_of(self.node(n).val);
                let parts = self.tc.m.parts(v).iter().filter(|&p| open(p));
                let parts = Vec::from_iter(kids.iter().map(|&k| self.shown(k)));
                let path = self.tc.path_type(family, a, b);
                let same = self.with_its_own_text(code, val, kids, parts);
                let Tn::Pi(a, b) = m.node(rest) else {
                let ty = self.kids(n)[self.kids(n).len() - 1];
                let ty = self.kids(n)[self.kids(n).len() - 1];
                let ty = self.type_head(self.kid(n, 0));
                m.apps(parts[1], parts[2..].iter().chain(&parts[..1]).copied())
                m.elim(sort, parts[1], indices, parts[0])
                match self.proofs.var_at.get(&(l, binder)) {
                matches!(kind, Some(Kind::RecordPart | Kind::DataPart))
                None => (parts[k] == self.shown(kids[k])).then_some(())?,
                parts.fold(Names(0), |all, p| self.union(all, self.terms.names_in[&p]))
                return n;
                return true;
                same.unwrap_or_else(|| self.filled(t, parts))
                self.force(it)
                self.has_numbers(n)
                self.has_numbers(n)
                self.how.means.careful || first.is_none_or(|it| it.parts[k].leaned_on)
                self.shown(ty)
                self.terms.nodes[n.0 as usize].of_the_text |= text;
                self.toil(3 + self.tc.m.parts(v).len() as u64 / 2);
                Some(x) => {
                terms.levels(ls).iter().any(open)
                text = rest;
                todo.extend(self.tc.m.parts(v).iter().map(|p| (p, false)));
                todo.push((v, true));
                true => self.universe_of(head).some(),
                || !moved.iter().any(|&x| terms.mentions(it.text, x, x + 1))
                }
                }
                }
                }
                })
                })
                });
                };
                };
            && lv.held() != self.cx.held()
            (View::Data(d, ..), Ok(c)) if m.con_ref(c).data == d => m.con_ref(c).at,
            (View::Record(..) | View::RecTy(..), Err(labels)) if m.labels(ty) == labels => FIELDS,
            .then(|| m.part(v, 1))
            // (which nodes share a hash depends on how a run numbers its items, so only the node that is found is paid for)
            // The name is taken from the type of a member: (a b : ℕ) → Path Ordering (compare a b) lt → a < b
            _ => below.unwrap_or(0),
            _ => below.unwrap_or(0),
            _ => false,
            _ => false,
            _ => false,
            _ => Names(0),
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => return Val::NONE,
            _ => return Val::NONE,
            _ => return Val::NONE,
            _ => self.universe_of(val),
            _ => true,
            _ => true,
            _ => val,
            _ => Val::NONE,
            _ if k >= self.fields(n).len() => false,
            _ if k >= self.fields(n).len() => true,
            _ if self.fields(n).len() < self.kids(n).len() => {
            _ if val.neutral() => self.tc.m.type_of(val),
            _ if val.tag() == Tag::Lam => self.type_of_function(val),
            antt_values::Sort::Kan(l) => self.tc.m.universe_at(l),
            args.push(self.kid(n, 1));
            at = it.next;
            built,
            chain: chain.saturating_sub(u8::from(if tall > 0 {
            depends: None,
            env[at] = v;
            false => val,
            false => {
            for _ in 0..3 {
            head,
            Head::App => (self.node(kids[0]).built).max(self.node(kids[1]).built + 1),
            Head::App => (self.node(kids[0]).height).max(self.node(kids[1]).height + 1),
            Head::App => k == 1 && self.depends(self.kid(n, 0)),
            Head::App => m.app(parts[0], parts[1]),
            Head::Code(..) => false,
            Head::Code(_, t) => {
            Head::Code(_, t) | Head::Unknown(t) if terms.flags(t) & antt_values::LEVEL != 0 => {
            Head::Code(code, t) => {
            Head::Code(Code::Cases, _) => self.type_of_function(val),
            Head::Code(Code::Lam | Code::Cases, t) => {
            Head::Con(c) => m.con_value(c, &parts[..m.con_ref(c).fields as usize]),
            Head::Con(c) => self.tc.m.con_of(c).3.named[k],
            Head::Con(c) => self.typed(c),
            Head::Con(c) if !self.typed(c) => {
            Head::Const(_, ls) | Head::Data(_, _, ls) | Head::Record(_, ls) => {
            Head::Data(..) => m.like(val, [&front(m, 2), parts].concat()),
            Head::Data(..) | Head::Record(..) => self.former_leans(head, val)[k],
            Head::Elim(_) => k != 1 || !self.matched_type(n).is_some_and(|d| self.data_is_flat(d)),
            Head::Elim(_) if parts[1].tag() != Tag::Lam => {
            Head::Elim(sort) => k > 1 || k == 0 && self.motive_moves(self.kid(n, 1), sort),
            Head::Elim(sort) => {
            Head::Lit(t) => self.tc.infer(self.call.cx, t).unwrap_or(Val::NONE),
            Head::Num(_) | Head::Suc => self.kit.numbers,
            Head::Num(_) | Head::Suc => true,
            Head::Num(k) => Some(&self.terms.numerals[k as usize]),
            Head::Op(_) | Head::Suc => false,
            Head::Op(d) => m.call_value(d, Lenv::of(m.part(val, 0)), parts),
            Head::Op(d) => self.kit.operation(d),
            Head::Op(d) if self.kit.operation(d).is_some() => true,
            Head::Path => k == 0,
            Head::Path => {
            Head::Proj(_) if below == Some(1) => 0,
            Head::Proj(_) | Head::Elim(_) | Head::Unknown(_) | Head::Unread(_) => {
            Head::Proj(label) => m.proj(parts[0], label),
            Head::Proj(label) => {
            Head::Rec(_) => {
            Head::Rec(_) | Head::Code(Code::Lam, _) | Head::Unread(_) => true,
            Head::Rec(labels) => m.record_value(labels, &parts[..parts.len() - 1]),
            Head::Record(..) => m.like(val, [&front(m, 1), parts].concat()),
            Head::Suc => m.con_value(self.kit.suc, parts),
            Head::Type(l) => open(&l),
            Head::Unknown(_) => {
            Head::Unknown(t) => self.filled(t, parts),
            Head::Unknown(t) => self.kids(n).len() > self.tc.m.terms.loose(t) as usize,
            Head::Untold => Val::NONE,
            Head::Var(..) => Val::NONE,
            Head::Var(..) | Head::Hole(_) | Head::Const(..) | Head::App | Head::Op(_) => {
            Head::Var(..) | Head::Hole(_) | Head::Unread(_) => self.names_of(val),
            height,
            holes,
            if !open(v) || !ready && self.terms.names_in.contains_key(&v) {
            if it.head == head && self.kids(n) == kids {
            if seen.insert(n) {
            if std::mem::replace(&mut head, self.force(again)) == head {
            kids.iter().map(|&k| self.node(k).height + 1).max(),
            kids: (from, kids.len() as u32),
            let (m, mut ty) = (&mut *self.tc.m, Tm(0));
            let (x, rest) = terms.sets.cell(set as u32 + 1).expect("a cell");
            let [below, own] = [below, own].map(Option::unwrap_or_default);
            let again = self.tc.m.call_value(d, here, &args.to_vec());
            let at = env.len() - 1 - x as usize;
            let below = rest.checked_sub(1).map(|k| terms.needed[k as usize]);
            let call = m.terms.applied(ty).1[1];
            let head = self.force(v);
            let here = Lenv::new(lv.levels(), self.cx.held());
            let it = &self.terms.nodes[n.0 as usize];
            let it = if let View::Var(l) = self.view(v) {
            let m = &mut *self.tc.m;
            let more = self.names_of(v);
            let mut all = Vec::new();
            let mut rest = m.type_text(self.kit.def(K::CompareLt));
            let mut text = match head {
            let own = (data.first_con.0..).zip(&data.cons);
            let own = (x < STRAY).then(|| self.proofs.var(V(x)).needs);
            let Tn::Lam(_, body) = m.node(motive) else {
            let ty = self.type_anew(n);
            let var = (x < STRAY).then(|| self.proofs.var(V(x)));
            let written = matches!(self.tc.m.kind_of(head), Some(Kind::RecTy | Kind::Ext));
            m.terms.def(m.terms.head_of(call)).expect("compare").0
            match self.tc.m.terms.var(part.text) {
            match written || matches!(head.tag(), Tag::Pi | Tag::Data) {
            motive = body;
            n
            n = self.kid(n, 0);
            names,
            needs,
            next: first,
            of_the_text: text,
            own.filter(move |it| it.1.sort == *sort && it.1.fields.is_empty())
            Rc::<[bool]>::from(all)
            return known;
            return None;
            return self.tc.held(self.cx, v, ty);
            return self.tc.type_in(cx, v);
            return true;
            return true;
            return true;
            self.kid(n, 1)
            self.owes(1);
            self.terms.names_in.insert(v, it);
            self.terms.nodes[n.0 as usize].ty = ty.some().unwrap_or(Val::DEAD);
            self.terms.numerals.push(n.clone());
            self.union(all, more)
            shown,
            terms.needed.push(self.proofs.both(below, own));
            terms.var(it.text).is_some()
            Tn::Con(c, _) => Ok(c),
            Tn::Elim(d, ..) => Some(d),
            Tn::Rec(labels, _) => Err(labels),
            true => shown,
            true => val,
            ty,
            ty.unwrap_or(Val::NONE),
            val,
            var.is_some_and(|it| {
            View::Con(c, _) => Ok(c),
            View::Data(d, sort, ..) => Some((self.tc.m.data(d), sort)),
            View::Rec(labels, _) => Err(labels),
            while let Tn::Pi(_, rest) = m.node(text) {
            |l: &Level| (terms.level_pairs(*l)).any(|it| (first..FIRST_BLANK).contains(&it.0));
            || kids.iter().any(|&k| self.node(k).holes)
            || self.has_a_pattern_level(head);
            || self.tc.mentions_its_variable(ty) && !self.tc.nothing_depends_on_it(self.cx, ty);
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if ready {
            } else {
            } else {
            })
            })),
            };
            };
            };
        !(data.info().closed && data.info().plain && data.levels == 0)
        &mut self,
        &mut self,
        &self.kids(n)[..self.kids(n).len() - usize::from(typed)]
        &self.terms.kids[from as usize..][..len as usize]
        &self.terms.nodes[n.0 as usize]
        (all.map(|it| self.tc.m.con_value(ConId(it.0), &[]))).collect()
        (from..to).all(|l| self.is_in_scope(self.tc.m.type_at(cx, l)))
        (head, kids).hash(&mut h);
        (n, args)
        (self.bound_in(v).into_iter()).all(|x| self.is_bound_here(x))
        (self.tc.m).eval_with(Scope::empty(self.cx.env.lv), &env, t)
        (self.tc.own_type(v)).is_some_and(|it| self.one_type(it, ty))
        (Some(self.node(n).ty).filter(|&it| it != Val::DEAD)).unwrap_or(Val::NONE)
        (v.tag() == Tag::Cell && m.kind(v) == Kind::Put && m.aux(v) == u32::MAX)
        );
        *self.terms.compare.get_or_insert_with(|| {
        // A declared field's type may name a definition that is sealed where it is declared and unfolds here.
        all
        all
        all
        all.retain(|&l| self.is_in_scope(self.tc.m.type_at(cx, l)));
        all.reverse();
        args.reverse();
        code: Code,
        field: impl Fn(usize) -> Val,
        for (k, part) in plan.parts.iter().enumerate() {
        for (x, &v) in self.tc.m.free(t, false).zip(parts) {
        for _ in 0..binds {
        for set in terms.needed.len()..terms.sets.len() {
        former: Result<ConId, Labels>,
        head
        if k == next {
        if let Some(known) = self.node(f).depends {
        if self.is_in_scope(v) && self.is_of_this_place(ty) {
        if self.is_of_this_place(v) && !self.tc.names_a_rigid(v) {
        if self.node(n).ty == Val::NONE {
        info.plain && (info.cons.iter()).all(|c| c.recs.iter().all(Option::is_none))
        it
        it.unwrap_or_default()
        k: usize,
        kept!(self.terms.leaned_on, (head, 0), {
        kids: &[N],
        let (cx, from) = (self.cx, self.call.cx.depth);
        let (from, len) = self.node(n).kids;
        let (hash, text) = (h.finish(), self.terms.brought.by_the_text);
        let (head, val) = (self.head(n), self.node(n).val);
        let (head, val, kids) = (self.head(n), self.node(n).val, self.kids(n).to_vec());
        let (Head::Code(Code::Cases, t), m) = (self.head(cases), &*self.tc.m) else {
        let (mut all, mut seen) = (Vec::new(), Set::default());
        let (mut moved, mut met) = (Vec::new(), Set::default());
        let (plan, text) = (self.code_plan(code, val), self.tc.m.text_in(val));
        let (terms, first) = (self.tc.m.terms, self.tc.first_pattern);
        let (ty, below) = (
        let all = plain.iter().flat_map(|(data, sort)| {
        let args = Vec::from_iter(args.iter().map(|&x| self.shown(x)));
        let below = kids.iter().map(|&k| self.node(k).built + 1).max();
        let binds = 1 + m.data(d).sorts[sort as usize].indices.len() as u32;
        let Brought { chain, tall, .. } = self.terms.brought;
        let built = match head {
        let by_value = self.read.len() + self.read_typed.len() + self.names_in.len();
        let cases = if let Head::Elim(_) = self.head(n) {
        let counts = !(holes || matches!(head, Head::Code(Code::Cases, _)));
        let cx = self.cx;
        let d = self.comparison();
        let data = self.tc.m.data(self.tc.m.con_ref(c).data);
        let fields = self.tc.m.parts(value);
        let first = self.terms.by_hash.get(&hash).map_or(0, |n| n.0 + 1);
        let former = match self.tc.m.node(t) {
        let former = match self.view(value) {
        let free = Vec::from_iter(self.tc.m.free(text, false));
        let from = self.terms.kids.len() as u32;
        let front = |m: &antt_values::Machine, n| m.parts(val).to(n).to_vec();
        let Head::Code(Code::Cases, t) = self.head(cases) else {
        let height = match head {
        let here = |x: u32| {
        let holes = (self.terms.sets.cell(names.0)).is_some_and(|it| it.0 >= RIGID)
        let info = self.tc.m.data(d).info();
        let it = it.0.checked_sub(1).map(|k| terms.needed[k as usize]);
        let it = self.names_of(v);
        let it = self.names_of(v);
        let it = self.names_of(v);
        let it = self.tc.m.with_parts(val, &all);
        let it = ty.tag() != Tag::Pi
        let its = self.names_of(v);
        let k = *self.terms.numeral_at.entry(n.clone()).or_insert(next);
        let lv = Lenv::new(Levels::NONE, self.cx.held());
        let m = &*self.tc.m;
        let m = &mut *self.tc.m;
        let m = &mut *self.tc.m;
        let many = self.terms.counted > MANY[usize::from(self.ground)];
        let mut all = self.tc.m.bound_from(cx, self.call.cx.depth);
        let mut all = self.tc.m.parts(val).to_vec();
        let mut all = Vec::from_iter(ours.map(V));
        let mut args = Vec::new();
        let mut at = first;
        let mut env = vec![Val::STAR; self.tc.m.terms.loose(t) as usize];
        let mut h = antt_values::hash::Words::default();
        let mut head = self.force(ty);
        let mut motive = args[m.data(d).params.len() + sort as usize];
        let mut todo = vec![(root, false)];
        let mut todo = Vec::from_iter(tops.iter().rev().copied());
        let n = N(self.terms.nodes.len() as u32);
        let names = (kids.iter()).fold(own, |all, &k| self.union(all, self.node(k).names));
        let names = (parts.iter()).fold(Names(0), |all, &v| {
        let names = self.names_of(other);
        let names = self.union(self.node(a).names, self.node(b).names);
        let needs = self.needed_for(names);
        let next = self.terms.numerals.len() as u32;
        let open =
        let open = |v: Val| v.flags() & antt_values::value::OPEN != 0;
        let ours = self.terms.sets.members(it.0).filter(|&x| x < STRAY);
        let own = match head {
        let plain = self.data_of(ty).filter(|it| it.0.info().plain);
        let shown = match shown == val || self.names_no_more(shown, names) {
        let stays = |it: &super::code::Part| {
        let terms = &mut self.terms;
        let terms = self.tc.m.terms;
        let Tn::App(e, args) = m.node(t) else {
        let Tn::Elim(d, ..) = m.node(e) else {
        let ty = self.type_head(f);
        let ty = self.type_head(n);
        let ty = self.type_of(n);
        let ty = ty.some().filter(|&it| self.names_no_more(it, names));
        let typed = match self.head(n) {
        let v = self.tc.m.call_value(d, lv, &args);
        let v = self.tc.m.con_value(self.kit.suc, &[self.shown(n)]);
        let v = self.tc.m.open(v);
        let v = self.tc.m.open(v);
        let v = self.tc.numeral_value(n);
        let val = match self.names_no_more(val, names) {
        let val = self.node(n).val;
        let which = match (m.view(ty), former) {
        m.entry_type(ty, which, k, |_, j| field(j))
        m.terms.mentions(motive, 0, binds)
        match head {
        match head {
        match head {
        match self.head(n) {
        match self.head(n) {
        match self.head(n) {
        match self.head(n) {
        match self.head(n) {
        match self.tc.m.node(self.tc.m.terms.app(t)?.0) {
        match self.tc.m.sort_of(self.cx.depth, ty) {
        match self.view(ty) {
        matches!(self.head(n), Head::Op(d) if self.kit.operation(d).is_none() && d == self.comparison())
        matches!(self.view(ty), View::Data(d, ..) if d == self.kit.nat.0)
        matches!(self.view(ty), View::Record(..) | View::RecTy(..))
        n
        Names(self.terms.sets.both(a.0, b.0))
        Names(self.terms.sets.over(x, 0))
        parts: &[Val],
        plan.parts.iter().all(stays).then_some(())?;
        self.binders_are_whole(self.cx.depth).then_some(())?;
        self.called(d, &[a, b])
        self.called(self.kit.def(op), args)
        self.kids(n)[k]
        self.looks();
        self.names_no_more(it, names).then_some(it)
        self.names_no_more(v, names)
        self.names_no_more(v, names)
        self.needed_for(it)
        self.node(n).head
        self.node(n).needs
        self.node(n).shown
        self.node_of(Head::Num(k), &[], [v, v], self.kit.numbers)
        self.nodes.len()
        self.nodes.len() * 160 + self.kids.len() * 4 + by_value * 32 + self.sets.bytes()
        self.over(head, val, &kids, parts)
        self.owes(1);
        self.pay_for(head, holes);
        self.read(v, Val::NONE)
        self.read(v, Val::NONE)
        self.tc.look_up(self.cx, ty)
        self.tc.m.force(v)
        self.tc.m.is_closure(val).then_some(())?;
        self.tc.m.view(v)
        self.tc.own_type(v).or_else(|| {
        self.terms.by_hash.insert(hash, n);
        self.terms.counted += u64::from(counts);
        self.terms.kids.extend(kids);
        self.terms.names_in.get(&root).copied().unwrap_or_default()
        self.terms.nodes.push(Node {
        self.terms.nodes[f.0 as usize].depends = Some(it);
        self.terms.sets.members(it.0).all(here)
        self.terms.twins.get(&n).copied()
        self.toil(all.len() as u64);
        self.toil(all.len() as u64);
        self.toil(if many { 96 } else { 8 });
        self.type_under(ty, former, k, |j| earlier[j])
        self.type_under(ty, former, k, |j| fields.get(j))
        self.union(than, its) == than
        self.walk(tops, |_, _, _| true)
        self.walk(tops, |s, n, _| s.node(n).holes)
        ty: Val,
        val: Val,
        Vec::from_iter((self.kids(a).iter().copied()).zip(self.kids(b).iter().copied()))
        while let Some((v, ready)) = todo.pop() {
        while let Some(n) = at.checked_sub(1).map(N) {
        while let Some(n) = todo.pop() {
        while let View::Rigid(d, lv, args) = self.view(head)
        while self.head(n) == Head::App {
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
        } else {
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
    #[inline]
    ) -> Option<Val> {
    ) -> Val {
    /// [`crate::Tc::held`], which may write the value in the context in hand; else by the type that the value carries.
    /// [`crate::Tc::type_in`] likewise, in `cx`, which extends the context in hand.
    /// [fields…, type]
    /// [fields…], and last the type if the constructor does not tell it ([`Search::typed`])
    /// [function, argument]
    /// [number]
    /// [parameters…, indices…]
    /// [parameters…]
    /// [record]
    /// `compare a b`.
    /// `NONE` until it is asked for; `DEAD` if it cannot be told
    /// `ty` is in head form.
    /// a character or a text
    /// a definition that does not unfold, or an axiom, with no argument
    /// a function or record type, and calls that stand under a binder.
    /// a lemma's variable or level stands in it
    /// a lemma's variable, by its level from `RIGID` on
    /// a native operation at all its arguments, stuck: [arguments…]
    /// a stuck match of this sort: [subject, cases, indices…]
    /// a term that is no taller adds no link to the chain
    /// A text whose free variables, in their order, have these values.
    /// A text with a free variable for each part that names none of its binders (code.rs): [parts…], and last the type of a λ.
    /// a value that has not been read, since it stands far down or is slow: [type]
    /// All terms that these name, each once, in the order of the text; `enters` says into which parts the walk goes.
    /// An estimate of what its tables hold.
    /// an unread value and what it was read as, both ways
    /// Any other value, as a text over its variables, so that it meets only what is written alike: [variables…], and last its type
    /// by its place among the numerals
    /// by level and binder
    /// for a function: whether its result type names its argument, once that is asked
    /// for a stuck value that is applied, projected or matched: how it stood before it was computed
    /// for a type all of whose elements convert, the term that stands for them; for that term, itself
    /// for a λ with calls among its parts: the call that computed to it, while it is read; then its closures, with those calls
    /// For an unread value, the term that it has been read as, and the other way round.
    /// For each argument of a type former, whether the type of a later one names it.
    /// how many instances of lemmas and cases led to it
    /// in place of a type that nothing tells
    /// It names no variable but those of these terms.
    /// It names no variable that the search has bound at another place. What a case leaves may name one that stood for a proof there.
    /// its first part is the domain
    /// Its parts but for a type in last place.
    /// Its type; `NONE` if that cannot be worked out.
    /// No index, no path and no recursion.
    /// over a constant line: [type, start, end]
    /// terms that take long to compute
    /// That operation at these numbers, computed as far as it goes.
    /// the calls of definitions that have computed to a term
    /// The closure with other values for its variables, if only such parts change: then it can still be shown as a call.
    /// The constructor does not tell its type, so the last part of its terms is their type.
    /// The constructors with no field, if the type is data with no index and no path.
    /// The data type that a match, or its cases, takes apart.
    /// The declaration and the sort of a data type in head form.
    /// The function under all applications, and the arguments.
    /// the goal, an entry or a hypothesis names it
    /// The head form of its type.
    /// The levels of the variables that the search has bound here, but for those whose types have no term here.
    /// The look-up in the context in hand, which writes the type, and the types of the variables that it names.
    /// The member of `arith` that a native operation is.
    /// the node made before it with the same hash, plus one; 0 if there is none
    /// The node of this head over these parts. `val` is a head form of it, and `shown` that with calls folded.
    /// the parameters, motives and methods of an eliminator
    /// The parts of two terms, place by place.
    /// The places at which the search has bound these variables.
    /// the places that each of these sets needs
    /// The same for a text, whose earlier fields have these values.
    /// the same, where a field of a variable counts as a variable
    /// The term's head over these values in place of its parts; not computed.
    /// The terms in which a hole stands, and their parts.
    /// the terms of values that tell their type, and of unread values
    /// the terms that count toward the limit
    /// the type at which a value that does not tell its type was first read
    /// The type of field `k` of a value of the type `ty`, which is in head form; `NONE` if the value is none of that type.
    /// The type that a value carries with it (`Machine::typed`).
    /// The types of the variables that the search has bound here, below this level, have terms.
    /// the unread terms in the order in which they were met; the terms of values with the type at which they were read
    /// the value as it was first met, with calls folded
    /// The value in head form. It and `shown` name no variable that the parts do not name.
    /// The variables that the search has bound and the value names.
    /// The variables that the value names as it is spelled, with nothing computed.
    /// unless it tells that. A type former that lacks arguments is a text over those that it has.
    /// whether a lemma's level stands in the text
    /// whether a λ was read as the function that it applies, and whether a lemma holds a λ
    /// Whether all variables that it names are those of the context in hand.
    /// Whether part `k` comes into sight with the term. Types in last place do not, nor the cases of a match on flat data, the parts of
    /// Whether the function's result type names its argument.
    /// Whether the motive of this sort names the subject or an index, as it is written.
    /// Whether the type of another part, or of the whole, may depend on part `k`.
    App,
    by_hash: Map<u64, N>,
    Cases,
    Code(Code, Tm),
    compare: Option<DefId>,
    Con(ConId),
    ConId, Cx, DataId, DefId, FIELDS, FIRST_BLANK, Kind, Labels, Lenv, Level, Levels, Map, Name,
    Const(DefId, Levels),
    Data(DataId, u32, Levels),
    depends: Option<bool>,
    Elim(u32),
    fn called(&mut self, d: DefId, args: &[N]) -> N {
    fn depends(&mut self, f: N) -> bool {
    fn former_leans(&mut self, head: Head, ty: Val) -> Rc<[bool]> {
    fn has_a_pattern_level(&mut self, head: Head) -> bool {
    fn has_numbers(&mut self, n: N) -> bool {
    fn just(&mut self, x: u32) -> Names {
    fn motive_moves(&self, cases: N, sort: u32) -> bool {
    fn names_no_more(&mut self, v: Val, than: Names) -> bool {
    fn names_of(&mut self, root: Val) -> Names {
    fn needed_for(&mut self, it: Names) -> Needs {
    fn over(&mut self, head: Head, val: Val, kids: &[N], parts: &[Val]) -> Val {
    fn pay_for(&mut self, head: Head, holes: bool) {
    fn type_anew(&mut self, n: N) -> Val {
    fn type_under(
    fn union(&mut self, a: Names, b: Names) -> Names {
    fn with_its_own_text(
    Hole(u32),
    kids: (u32, u32),
    kids: Vec<N>,
    Lam,
    leaned_on: Map<(Head, usize), Rc<[bool]>>,
    Lit(Tm),
    names: Names,
    names_in: Map<Val, Names>,
    needed: Vec<Needs>,
    next: u32,
    Node as Tn, RecId, Scope, Set, Tag, Tm, Val, View,
    nodes: Vec<Node>,
    Num(u32),
    numeral_at: Map<Int, u32>,
    numerals: Vec<Int>,
    Op(DefId),
    Path,
    patterned: Map<Tm, bool>,
    Pi,
    Proj(Name),
    pub brought: Brought,
    pub built: u32,
    pub by_the_text: bool,
    pub chain: u8,
    pub chain: u8,
    pub counted: u64,
    pub fn all_within(&mut self, tops: &[N]) -> Vec<N> {
    pub fn binders_are_whole(&mut self, to: u32) -> bool {
    pub fn bound_here(&mut self) -> Vec<u32> {
    pub fn bound_in(&mut self, v: Val) -> Vec<V> {
    pub fn bytes(&self) -> usize {
    pub fn compare(&mut self, a: N, b: N) -> N {
    pub fn comparison(&mut self) -> DefId {
    pub fn constants_of(&mut self, ty: Val) -> Vec<Val> {
    pub fn counts(&mut self, n: N, k: usize) -> bool {
    pub fn data_is_flat(&self, d: DataId) -> bool {
    pub fn data_of(&self, ty: Val) -> Option<(&'h Data, u32)> {
    pub fn fields(&self, n: N) -> &[N] {
    pub fn force(&mut self, v: Val) -> Val {
    pub fn head(&self, n: N) -> Head {
    pub fn is_a_number(&mut self, n: N) -> bool {
    pub fn is_a_record(&self, ty: Val) -> bool {
    pub fn is_compare(&mut self, n: N) -> bool {
    pub fn is_in_scope(&mut self, v: Val) -> bool {
    pub fn is_leaned_on(&mut self, n: N, k: usize) -> bool {
    pub fn is_of_this_place(&mut self, v: Val) -> bool {
    pub fn kid(&self, n: N, k: usize) -> N {
    pub fn kids(&self, n: N) -> &[N] {
    pub fn len(&self) -> usize {
    pub fn lies_in(&mut self, v: Val, ty: Val) -> bool {
    pub fn look_up_here(&mut self, ty: Val) -> Option<Val> {
    pub fn matched_type(&self, n: N) -> Option<DataId> {
    pub fn needs(&self, n: N) -> Needs {
    pub fn needs_of(&mut self, v: Val) -> Needs {
    pub fn node(&self, n: N) -> &Node {
    pub fn numeral(&self, n: N) -> Option<&Int> {
    pub fn numeral_term(&mut self, n: &Int) -> N {
    pub fn operate(&mut self, op: K, args: &[N]) -> N {
    pub fn operation(&self, n: N) -> Option<K> {
    pub fn over_holes(&mut self, tops: &[N]) -> Vec<N> {
    pub fn rebuilt(&mut self, n: N, parts: &[Val]) -> Val {
    pub fn shown(&self, n: N) -> Val {
    pub fn side_by_side(&self, a: N, b: N) -> Vec<(N, N)> {
    pub fn spine(&self, mut n: N) -> (N, Vec<N>) {
    pub fn suc(&mut self, n: N) -> N {
    pub fn twin(&self, n: N) -> Option<N> {
    pub fn type_head(&mut self, n: N) -> Val {
    pub fn type_in(&mut self, cx: Cx, v: Val) -> Option<Val> {
    pub fn type_of(&mut self, n: N) -> Val {
    pub fn typed(&self, c: ConId) -> bool {
    pub fn view(&self, v: Val) -> View<'h> {
    pub fn walk(&mut self, tops: &[N], enters: impl Fn(&mut Self, N, usize) -> bool) -> Vec<N> {
    pub head: Head,
    pub height: u32,
    pub holes: bool,
    pub needs: Needs,
    pub of_the_text: bool,
    pub sets: Sets,
    pub shown: Val,
    pub slow: Set<N>,
    pub tall: u32,
    pub val: Val,
    pub(super) calls: Map<N, Vec<Val>>,
    pub(super) cases: Map<(Val, u32), N>,
    pub(super) closures: Map<N, Vec<(Val, Val)>>,
    pub(super) codes: Codes,
    pub(super) fn filled(&mut self, t: Tm, parts: &[Val]) -> Val {
    pub(super) fn keeps_its_type(&self, v: Val) -> Option<Val> {
    pub(super) fn names_no_more_than(&mut self, v: Val, other: Val) -> bool {
    pub(super) fn names_what_they_name(&mut self, v: Val, [a, b]: [N; 2]) -> bool {
    pub(super) fn node_of(&mut self, head: Head, kids: &[N], [val, shown]: [Val; 2], ty: Val) -> N {
    pub(super) fn type_of_entry(&mut self, ty: Val, t: Tm, k: usize, earlier: &[Val]) -> Val {
    pub(super) fn type_of_field(&mut self, ty: Val, value: Val, k: usize) -> Val {
    pub(super) fn universe_of(&mut self, ty: Val) -> Val {
    pub(super) folded: Map<Val, Val>,
    pub(super) functions: [bool; 2],
    pub(super) left: Vec<N>,
    pub(super) left_by: Map<Val, Val>,
    pub(super) proofs: Map<N, N>,
    pub(super) read: Map<Val, N>,
    pub(super) read_typed: Map<(Val, Val), N>,
    pub(super) twins: Map<N, N>,
    pub(super) type_met: Map<Val, Val>,
    pub(super) unread: Map<Val, N>,
    Rec(Labels),
    Record(RecId, Levels),
    RecTy,
    Suc,
    ty: Val,
    Type(Level),
    Unknown(Tm),
    Unread(Val),
    Untold,
    Var(u32, u32),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! table lasts for the search. A lemma's keys are terms too, with *holes* for its variables.
//! Values as terms: a graph with one node for each head over given parts. How a value is read does not depend on the case, so the
/// A term costs more steps once there are so many: in `grind`, and in `grind_qf`.
/// In a set of names, a variable of the search is its number, a hole is its level, and any other is this plus its binder.
/// The variables beyond the call's context that something names: the number of a set (sets.rs). 0 is the empty one.
/// What a term is at its top, with its parts.
/// What new terms are marked with.
const MANY: [u64; 2] = [60_000, 30_000];
const STRAY: u32 = 1 << 29;
impl Terms {
impl<'h> Search<'_, '_, 'h> {
pub enum Code {
pub enum Head {
pub struct Brought {
pub struct N(pub u32);
pub struct Node {
pub struct Terms {
pub(super) struct Names(u32);
use antt_values::globals::Data;
use antt_values::{
use crate::int::Int;
use crate::omega::kit::{K, Numerals};
use crate::tc::RIGID;
use std::hash::{Hash, Hasher};
use std::rc::Rc;
use super::code::Codes;
use super::proof::{Needs, V};
use super::Search;
use super::sets::Sets;
use super::trail::kept;
}
}
}
}
}
}
}
};
