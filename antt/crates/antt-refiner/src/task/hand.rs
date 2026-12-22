








































































                            let tm = self.m.zonk(cx, tm);
                            more.push((x, tm, ty));
                            self.m.terms.var(tm).map(|ix| cx.depth() - 1 - ix)
                            self.m.weaken(At { tm, cx }, k)
                            self.mk(Node::Eq(x, to))
                            Some(cx.depth() + more.len() as u32 - 1)
                            x
                        .for_each(|l| typed[l as usize] = true),
                        .for_each(|t| self.name_levels(t, l, &mut named)),
                        .into_iter()
                        _ => {
                        call::Is::Where(read(self, f), it.as_ref().map(|it| read(self, it)))
                        For::Argument
                        if c.args.is_empty() && shown.contains(&On::Blank(c.id)) =>
                        if v == Val::TOP {
                        let t = self.m.weaken(it, cx.k);
                        names.retain(|&on| own.has(on));
                        Node::Interval | Node::CofSort => {
                        None => self.read_before(before, k, v),
                        own.blanks.push(c);
                        self.all_open(c.ty, &mut names);
                        self.m.zonk(cx.k, t)
                        self.own_in(met, it, named, t, own, seen);
                        Some(&At { tm, cx }) => {
                        under,
                        }
                        }
                        }
                        } else {
                        },
                    && kind == Entry::Var
                    && self.m.only_element(n, ty).is_some()
                    && self.m.open_in(ty) == Open::Nothing
                    && self.waits_for(c.id).is_none_or(|all| !all.is_empty()) =>
                    (declared + all.len() as u32 - 1, k)
                    (For::Check, Role::Instance)
                    (stands, _) => stands,
                    ));
                    .inspect(|&l| task.barred.push(l)),
                    .rfind(|late| (late.0, late.1) == (it.entry, it.text))
                    // (a match finds it as any argument)
                    0
                    [zero.expect("a type"), one]
                    _ => None,
                    _ => self.needs(t, n, &mut typed),
                    _ if lean => (self.each_level(t, n, &|b| it.own.has(On::Blank(b))))
                    _ if t == it.tm && place(t).is_some() => {}
                    all.extend((0..place.shared.min(depth)).filter(|_| !but(id)));
                    all.push((l, it));
                    all.push(p);
                    binders.push((Name(0), tm, None));
                    body: body.map(|t| w.term(self.m, t)),
                    faces.push((
                    false => (it.1, it.2) = (one, zero),
                    for t in self.call_behind(b).into_iter().chain([c.ty]) {
                    h.around.pop();
                    h.around.push(on);
                    h.open.push(c);
                    id,
                    if !(self.hangs_on_a_hole(on) && names.is_empty()) {
                    if self.hangs_on_a_hole(on) {
                    Is::Name(all) => call::Is::Name(heads.by_ref().take(all.len()).collect()),
                    Is::Term(it) => call::Is::Term(read(self, it)),
                    Is::Where(f, it) => {
                    l as usize
                    LamBinder::Typed(_, ty) | LamBinder::Pattern(_, Some(ty)) => Some(ty),
                    let (ty, value) = self.nothing();
                    let (x, to) = (self.mk(Node::Var(n - 1 - l)), self.quote(cx, v));
                    let [tm, ty] = written.map(|it| {
                    let all = (0..self.m.row(id).cx.depth).map(|l| entry(self, l));
                    let all = Vec::from_iter(all);
                    let arg = |&l| entry(self, l).unwrap_or(star);
                    let arg = |&l| entry(self, l).unwrap_or(star);
                    let args = Vec::from_iter(h.open[k].args.iter().map(arg));
                    let args = Vec::from_iter(own.blanks[k].args.iter().map(arg));
                    let c = self.closed(b, None, &h.around);
                    let c = self.closed(b, Some(met.cx), &own.around);
                    let earlier = (l as usize).saturating_sub(first_call);
                    let head = self.m.numbered(k as u32);
                    let head = self.m.out().var(x);
                    let here = self.m.binders_of(k, l + 1);
                    let it = self.showing_all(&all, self.m.outer(k, l), k, value);
                    let k = among(&h.open).expect("it is handed");
                    let kids = kids.map(|(c, more)| self.written_by(p, c, under + more));
                    let kids = self.m.terms.kids(t);
                    let kids = Vec::from_iter(kids);
                    let l = level(m, l);
                    let ls = m.levels(&ls);
                    let ls = m.terms.levels(m.terms.levels_at(t)?);
                    let ls = Vec::from_iter(ls.iter().map(|&l| level(m, l)));
                    let mut names = Vec::new();
                    let place = self.m.place(t);
                    let t = match self.tasks.lets.get(&here) {
                    let under = self.m.terms.var(to).map_or(l, |ix| l.max(n - 1 - ix)) + 1;
                    let v = self.m.value_at(c.at, l);
                    let written = named.written(self.m, cx.k).expect("a term");
                    let x = (under + p.bound).saturating_sub(1 + k as u32);
                    let x = el.m.entry_of(t, l)?;
                    match self.m.node(ty) {
                    name: self.looks.name_of(Ref(Table::Def, id)).into(),
                    None
                    None => it.in_brackets.clone(),
                    None => root(el, own, [own.blanks.len(), calls.len()], *tm),
                    of: of.map(|it| it.decl),
                    own.around.pop();
                    own.around.push(on);
                    p.lost = p.lost.or((k as u32 >= p.bound).then_some(On::Blank(id)));
                    return (Name(0), ty, value);
                    root(self, &none, [0, earlier], t)
                    self.m.blank_at(id, &all)
                    self.m.out().app(head, &args)
                    self.m.out().app(head, &args)
                    self.m.out().remake(t, &kids)
                    self.m.out().var(depth - 1 - l)
                    self.open_from(h, &Own::default(), c.ty, seen);
                    Some(el.written_by(p, x, under))
                    Some(k) => variables[k],
                    Some(late) => el.in_brackets(late.2),
                    Some(m.at_levels(t, ls))
                    Some(m.out().mk(Node::Type(l)))
                    Some(self.by_their_lets(earlier, k, t))
                    Some(x) if lean && t == it.tm => needed[(n - 1 - x) as usize] = true,
                    there(self, &with, l, v)
                    true => ([it.1].into_iter().chain(it.2))
                    ty: w.term(self.m, ty),
                    unread.push(l);
                    work.extend(place.terms().map(|x| (x.1, under)));
                    {
                    }
                    }
                    }
                    }
                    }
                    }
                    });
                    };
                !(dropped && self.tasks.in_vain.contains_key(&b))
                "a term that is handed to a task",
                && (0..).zip(with).all(itself)
                && (met.cx.depth()..k.depth).any(|l| self.m.entry_at(k, l) == Entry::Var)
                && it.may_be_open()
                && l < k.depth
                && let Some((open, own)) = self.hinders_binding(met, it, false)
                && let Some(it @ (_, false)) = names.get_mut(l as usize)
                && let Some(place @ None) = by_slot.get_mut(self.tree[x].slot as usize)
                && let Some(v) = self.m.solution(b)
                && origin.text.is_some_and(|t| in_types.contains(&t))
                && self.m.binders_of(k, l + 1) == self.m.binders_of(c.at, l + 1)
                && self.made_in(it.entry, b)
                &[back, t],
                &mut Set::default(),
                ([tm].into_iter().chain(ty)).for_each(|t| self.all_open(t, found));
                (ty, value) = self.nothing();
                *it = (name, var.is_some());
                *place = Some((x, named));
                .chain(all.flat_map(|it| &it.levels))
                .chain(named.iter().rev())
                .chain(named.iter().rev())
                .chain(own)
                .collect(),
                .collect::<Vec<_>>()
                .copied(),
                .copied(),
                .expect("a variable of the term was given no value")
                .expect("a variable of the term was given no value"),
                .filter(|_| !named.is_empty())
                .into_iter()
                .into_iter())
                .iter()
                .iter()
                .map(|(l, t)| (l, root(self, &none, [0; 2], t))),
                .map(|(x, l)| (x, l.filter(|&l| l < total)))
                .map(|all| Vec::from_iter(all.iter().map(|&t| root(self, &none, [0; 2], t))));
                _ => (self.m.quote(outer, ty), Some(self.m.quote(outer, value))),
                _ => None,
                _ => work.extend(self.m.terms.kids(t).map(|(c, more)| (c, under + more))),
                _ => {
                _ if !ASKED.contains(&p) => (p, k),
                _ if !has_a_term => {
                _ if m.terms.flags(t) & values::LEVEL == 0 => Some(t),
                _ if own.has(on) || !seen.insert(on) => {}
                all.for_each(|t| self.open_from(&mut h, &it.own, t, met));
                all.push(call::Local {
                at: el.origin(c.id).at,
                back: it.back,
                bare.extend((kind != Entry::Dead).then_some(l));
                barred
                blanks: own.blanks.iter().enumerate().map(blank).collect(),
                both,
                by: it.by,
                continue;
                continue;
                continue;
                continue;
                continue;
                declared && (self.tree[all].iter()).any(|it| matches!(it, LamBinder::Typed(..)))
                depth,
                entries.iter().flat_map(|it| [it.0, it.1]),
                entries.push((None, None));
                Entry::Fixed => {
                Entry::Let if !(idle || withholds) => {
                Entry::Var | Entry::Dim | Entry::Cof => (self.m.quote(outer, ty), None),
                false => self.mk(Node::Star),
                false if known => {
                false if self.stands_as_it_was(c, call, &with, depth) => {
                false;
                For::Argument if made(self, c.id) => For::OwnArgument,
                For::Beneath
                For::Check
                For::Hole if made(self, c.id) => For::OwnHole,
                For::Instance if made(self, c.id) => For::OwnInstance,
                gone.push(l);
                Holes::Hidden => unknown || part,
                Holes::Shown => unknown && !named,
                Holes::Whole => unknown,
                if !self.is_unknown(value) && open.into_iter().any(|on| !self.hangs_on_a_hole(on)) {
                if call.is_some_and(|cx| sees(cx) != sees(self.origin(c.id).cx))
                if gone.len() + unread.len() > 0 {
                if let Some(k) = among(&own.blanks) {
                in_brackets: match (el.tasks.kept_late.iter())
                instance: candidate.get(l as usize) == Some(&true),
                is: match &it.is {
                it => return matches!(it, Some(Node::Ext(..))),
                let (id, ty) = (self.m.outer_id(d.0).1, self.m.type_text(d));
                let (ty, value) = self.nothing();
                let all = types(it).into_iter().chain([it.tm, it.ty]);
                let among = |all: &'_ [Closed]| all.iter().position(|c| c.id == id);
                let args = args.into_iter();
                let args = args.map(|a| self.numbers_put(h, levels, a, under, done));
                let args = Vec::from_iter(args);
                let binder = self.binder_for(a);
                let body = self.m.body_text(d, values::Held::NONE);
                let kids = kids.map(|(c, k)| self.numbers_put(h, levels, c, under + k, done));
                let kids = self.m.terms.kids(t);
                let kids = Vec::from_iter(kids);
                let later = handed.map_or(0, |h| h.more.len() - h.calls - k - 1);
                let marks = [it.from, it.to, self.mark()];
                let marks = [it.from, it.to, self.mark()];
                let mut entry = |el: &mut Self, l: u32| {
                let mut helpers = self.helpers().iter().map(|it| it.1);
                let mut open = Vec::new();
                let of = helpers.find(|it| self.m.terms.head_of(it.tm) == head);
                let recursion = own.then(|| self.left_to_the_tactic(met)).flatten();
                let star = self.mk(Node::Star);
                let t = self.m.instantiate(inner, at);
                levels: own.levels.len() as u32,
                match bare {
                match named[l as usize] {
                name,
                Named::Level(l) => live(l),
                Named::Subject(hidden) => (self.matches.outside(hidden).entry(self.m.terms))
                Named::Term { .. } => {
                Named::Told(_) => None,
                Node::Blank(id) => {
                Node::Type(l) => {
                Node::Var(x) => all.push(depth + under - 1 - x),
                None => {
                None => {
                None => {
                On::Blank(b) => h.open.iter().any(|c| c.id == b),
                On::Blank(b) => {
                On::Blank(b) => {
                On::Blank(b) if !self.made_in(it.entry, b) => {}
                On::Level(p) => h.levels.contains(&p) || own.levels.contains(&p),
                On::Level(p) => h.levels.push(p),
                On::Level(p) => own.levels.push(p),
                return (!m.terms.hole(t)).then_some(t);
                return (Name(0), ty, value);
                return Err(recursion.unwrap_or_else(|| self.is_not_determined(it.text, open)));
                return Err(self.is_not_determined(it.text, first));
                return Err(self.is_not_determined(it.text, On::Blank(c.id)));
                return false;
                seen.own.has(on) || function && self.made_in(it.entry, b)
                self.at_a_place(h.numbered(id.0), args, (h.at, h.depth + under))
                self.horizon_between(marks, Ends::AnEntry(Ending::Text))?;
                self.horizon_between(marks, Ends::AnEntry(why))?;
                self.m.out().lam(x, binder, t)
                self.m.out().remake(t, &kids)
                self.m.out().var(under + p.bound + later as u32)
                self.needs(t, n, &mut in_a_type);
                self.open_in_value(v, &mut open);
                self.open_in_value(value, &mut open);
                self.written_by(p, t, under)
                Some(at) => (declared + at as u32, k),
                Some(new) => new,
                Some(Node::Def(next, _)) => d = next,
                Some(ty) => [tm, ty],
                stands => stands,
                stands: match (el.stands_for(c, Some(cx)), el.role(c.id)) {
                term: match place(*tm).filter(|_| own.blanks.is_empty()) {
                text: it.text,
                true => given.next().expect("an argument for each place"),
                ty: root(el, own, [j, 0], c.ty),
                ty: root(el, own, [own.blanks.len(), 0], *ty),
                ty: ty.map(|t| root(self, &none, [0; 2], t)),
                types.extend(tree[all].iter().filter_map(|it| match *it {
                unread.push(l);
                Val::NONE,
                value: value.map(|t| {
                whole: it.whole,
                {
                || gone.iter().chain(&unread).any(|&at| named[at as usize])
                || self.a_blank_under_a_binder_names(met, it, &seen.own))
                || self.find_text(it.text, apart).is_some()
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } else if let Some(h) = handed {
                } else {
                } else {
                }));
                }),
                });
                },
                },
                },
                },
                };
            !self.m.terms.hole(t) && self.m.terms.mentions(t, depth - 1 - l, depth - l)
            && !(it.by_hypotheses || it.sees_all || it.reads == Reads::OnDemand)
            && !self.tasks.take_long.contains(&v)
            && !terms.hole(written)
            && (it.met_open.get()
            && cfg!(antt_audit_read_back)
            && p.lost.is_none()
            && seen.iter().all(plain);
            && values::data::any_node(terms, written, &mut Default::default(), computes))
            ([tm].into_iter().chain(ty)).for_each(|t| self.name_levels(t, cx.depth(), &mut named));
            ([ty].into_iter().chain(value)).for_each(|t| self.needs(t, n, &mut typed));
            (_, Some(new)) => new,
            (both
            (candidate[l as usize], needed[l as usize]) = (true, true);
            (el.m.moved_by(t, [l, depth, c.from], &put))
            (el.written(None, own, [count, 0], t)).map_err(|on| el.is_not_determined(it.text, on))
            (hides_a_hole, shows_a_hole) = (hides_a_hole || named, shows_a_hole || part);
            (more, reach) = Default::default();
            (names[l as usize], ty, value)
            (Node::Blank(id), _) => {
            (None, None) => Some(q),
            (None, Some(h)) => Some(place(&h.levels, q).map_or(q, |k| h.params + k)),
            (self.m).audit(
            (self.m).audit("a blank as a function", depth, Val::NONE, both, &[f]);
            (self.m.entry_at(k, l) == Entry::Let && self.role_of(v)? == Role::Hole).then_some(())?;
            (self.tasks.lets).insert(self.m.binders_of(cx.k, cx.depth()), value);
            (Some(k), None) => Some(ASKED.start + (asked + k) % ASKED.len() as u32),
            (Some(k), Some(h)) => Some(h.params + h.levels.len() as u32 + k),
            (true, false) => Ending::Joining,
            (true, true) => Ending::Matching,
            );
            );
            *is && carries && !self.m.terms.hole(it.tm) && self.m.terms.var(it.tm).is_none()
            *t = self.m.rewrite(*t, &mut |m, t, _| match m.node(t) {
            *t = self.numbers_put(h, &levels, *t, under as u32, &mut done);
            ..Handed::default()
            .chain(calls.iter().copied());
            .chain(h.own.iter().map(|it| &it.1).filter(|_| of.is_none()));
            .entry_names(cx, n)
            .for_each(|a| *a = self.m.shift(*a, lacks.len() as u32));
            .for_each(|t| self.name_levels(t, l, &mut named));
            .into_iter()
            .into_iter()
            .iter()
            .iter()
            .map(|it| (it.1, it.2))
            .map(|it| self.tree.name(self.tree[it.0].name).into());
            .map(|x| self.m.text_of(x));
            // (a second `let` of a hole is the first)
            // (a solution that holds a hole may read more than its context has)
            // (a value in which nothing is open assumes nothing)
            // (a variable that is the one element of its type serves as well as any that is still open)
            // (of a proof of an equation that nothing names the type is all that counts)
            // (the task does not see the hole, so it cannot be given the term)
            // (the task looks up where the call stands)
            // (under an instance of the entry's own it is looked up where it stands)
            // (what stands for a term that has been read is no variable)
            [it.tm, it.ty] = [it.tm, it.ty].map(|t| self.by_their_lets(&of_holes, k, t));
            [m.apps(applied, args), m.blank(c.id, c.at.env)]
            ];
            _ => Ending::Bound,
            _ => For::Argument,
            _ => it.met_open.get(),
            _ => match self.with_levels(t, level) {
            _ => matches!(n, Node::PathCon(..) | Node::OutS(_) | Node::Sys(_)),
            _ => None,
            _ => None,
            _ => {
            _ if let Some(k) = self.which_call(&p.calls, t, under) => {
            _ if own && !(c.args.is_empty() && self.origin(c.id).an_argument) => For::Inner,
            _ if own && !c.args.is_empty() && !self.standing(self.origin(c.id).cx).open => {
            _ if p == GONE || ASKED.contains(&p) => Some(p),
            _ if self.hangs_on_a_hole(On::Blank(c.id)) => For::Hole,
            all.for_each(|t| self.open_from(&mut h, &none, t, met));
            all.retain(|&on| !(self.is_older(met.begun, on) && self.is_left_to_a_hole(on)));
            Arg::List(all) => call::Arg::List(Vec::from_iter(all.iter().map(|it| call::Listed {
            Arg::Rest => call::Arg::Rest,
            Arg::Subject(it) => call::Arg::Subject(read(self, it)),
            args,
            args: args.map(|it| it.0).collect(),
            arity: c.args.len() as u32,
            at,
            at: self.origin(c.id).at,
            at: Some(k),
            bare,
            bare.lets = Val::NONE;
            barred,
            barred: names_here.barred,
            before = self.m.outer(upto, l);
            before.lets = Val::NONE;
            binders,
            both.clone().for_each(|t| self.all_open(t, &mut open));
            bound,
            c.from == 0
            call::Head { item, levels, args }
            call::Read {
            calls,
            calls: more.len(),
            depth: n,
            done,
            el.all_open(*ty, &mut shown);
            entries,
            entries.push((Some(ty), value));
            Err(_) => Some(m.out().var(n - 1 - l)),
            f = self.m.subst(f, faces);
            faces
            faces,
            false => (self.m.free(t, false)).for_each(|x| needed[(depth - 1 - x) as usize] = true),
            false => Rc::default(),
            false => self.m.put_for(t, h.depth, &put),
            for (l, it) in (from..cx.depth()).zip(&mut binders).rev() {
            for it in &seen {
            for t in [vec![it.tm, it.ty], types(it)].concat() {
            from,
            goal,
            h.levels
            h.levels
            h.ring = h.ring.or(h.around.contains(&on).then_some(on));
            handed,
            here.in_a_form || here.in_where && self.group_holds(crate::text::UNFOLD);
            hides_a_hole,
            home,
            id,
            if !(matches || self.is_gone_past(met) || self.goes_into_no_term(met))
            if !seen.insert(on) || self.comes_from_outside(it, named, on).is_some() {
            if !self.read_in(it.entry, cx) {
            if it.may_be_open() && !it.subject {
            if kind == Entry::Let && self.m.open_in(value) != Open::Nothing {
            if let (Node::Def(d, _), true) = (self.m.node(head), w.has(head)) {
            if let (Some(t), true) = (value, in_a_type[l as usize]) {
            if let Arg::Subject(it) = arg
            if let Entry::Proof | Entry::Fixed | Entry::Dead = kind {
            if let Entry::Proof | Entry::Fixed | Entry::Dead = self.m.entry_at(c.at, l) {
            if let Named::Level(l) = named
            if let Some(c) = own.blanks.iter().find(|c| self.behind(c.id).is_some()) {
            if let Some(x) = var
            if let Text::Lam(all, _) = tree[t] {
            if open.iter().any(|on| but.contains(on))
            if origin.what == BlankOrigin::Written
            if self.ambient(met.cx).assumed != self.ambient(cx).assumed {
            if self.m.terms.loose(t) <= under || !seen.insert((t, under)) {
            if self.read_in(it.entry, cx) {
            if spare && (!in_reach[l as usize] || lean && !the_one()) || kind == Entry::Dead {
            it => matches!(it, Text::Unfold(..)),
            it => return matches!(it, View::Ext(..)),
            it.readings().map(move |_| is)
            lean,
            let (all, met) = (
            let (cx, tm, ty, _) = self.owed()[k].parts();
            let (cx, tm, ty, _) = self.owed()[k].parts();
            let (from, mut named) = (met.cx.depth(), vec![false; cx.depth() as usize]);
            let (mut before, v) = (self.m.outer(k, l), self.m.value_at(k, l));
            let (mut open, both) = (Vec::new(), [ty].into_iter().chain(value));
            let (mut own, whole) = (Own::default(), self.mk(Node::The(both[1], both[0])));
            let (mut ty, mut value) = match kind {
            let (origin, mut open) = (self.origin(b), Vec::new());
            let (outer, kind) = (self.m.outer(k, l), self.m.entry_at(k, l));
            let (Seen { own, tm, ty }, mut shown) = (next.next().expect("it was seen"), Vec::new());
            let (tm, (one, zero)) = (self.m.zonk(cx.k, tm), self.nothing());
            let (ty, value) = (self.m.type_at(k, l), self.m.value_at(k, l));
            let (x, a, _) = c.binders[(l - c.from) as usize];
            let [levels, args] = [&levels, args]
            let [tm, ty] = match ty {
            let [tm, ty] = self.bound_over(it, &own, both)?;
            let a = under(self, j, c.ty)?;
            let again = (of_holes.get(earlier.len())).is_some_and(|it| it.0 == l && again(it.1));
            let again = |b| earlier.iter().any(|it| it.1 == b);
            let all = all.chain([goal]).flatten().chain(marked);
            let applied = m.eval_in(c.home.env, f);
            let args = Vec::from_iter(c.args.iter().map(|&l| m.value_at(c.at, l)));
            let back = self.in_context(h, &put, back);
            let back = self.numbers_put(h, &levels, new, under, &mut Map::default());
            let bare = self.m.terms.var(it.tm).filter(|_| read.subject && carries);
            let binder = self.binder_for(a);
            let blank = |(j, c): (usize, &Closed)| call::Blank {
            let blanks = own.blanks.iter().map(|c| On::Blank(c.id));
            let body = self.m.body_text(d, k.held());
            let both = [(tm, true), (ty, false)].map(|it| self.over_binders(&binders, it.0, it.1));
            let both = |m: &mut Machine| [back, t].map(|t| m.later_in(env, t));
            let carried = lean && !candidate[l as usize];
            let cx = self.with_values(cx, self.m.outer(cx.k, c.from));
            let depth = c.at.depth.max(c.home.depth);
            let earlier = &of_holes[..of_holes.partition_point(|it| it.0 < l)];
            let entry = match named {
            let faces = self.faces_since(cx, there);
            let has_a_term = !self.sketch || reads(ty) && (kind != Entry::Let || reads(value));
            let head = body.map(|t| self.m.terms.head_of(self.m.terms.lams(t).1));
            let head = self.lifts.heads[k];
            let idle = kind == Entry::Let && !is_named && (carried || self.is_a_path_type(k, ty));
            let is = matches!(it, Arg::Subject(_));
            let is_named = typed[l as usize];
            let is_needed = needed[l as usize] && !(plain_let && sees_all);
            let it = match c.args.contains(&l) {
            let it = self.showing_all(&lets, self.m.outer(k, l), k, value);
            let item = *item;
            let its = lets.iter().rfind(|it| it.1 == b)?.0;
            let k = origin.cx.k;
            let kind = self.m.entry_at(upto, l);
            let known = !c.unread.contains(&l) || self.m.entry_at(c.at, l) == Entry::Fixed;
            let l = self.level_by(l, f);
            let levels = [&h.levels[..], &own.levels].concat();
            let levels = own.levels.iter().map(|&p| On::Level(p));
            let levels = Vec::from_iter(levels.iter().map(|&l| self.mk(Node::Type(l))));
            let mut bare = at;
            let mut binders = self.telescope(cx, cx.k, from, &[]).0;
            let mut named = vec![
            let mut open = Vec::new();
            let mut reads = |v| self.m.read(&values::Ren::own(outer), v).is_ok();
            let mut the_one = || {
            let named = unknown && in_a_type[l as usize];
            let node = self.m.blank_node_under(c.id, c.at, 0);
            let open = !self.nothing_open() && self.m.value_at(upto, l).meta();
            let open = self.first_open(ty)?;
            let outer = self.with_values(cx, self.m.outer(cx.k, from));
            let pairs = Vec::from_iter(m.terms.level_pairs(l).map(place));
            let part = kind == Entry::Let && !(unknown || idle || is_named) && self.holds_a_hole(v);
            let place = |(p, k): (u32, u64)| match all.iter().position(|&it| it == p) {
            let plain = el.m.without_lets(cx, written);
            let plain_let = kind == Entry::Let && !(it.sees_all || candidate[l as usize] || open);
            let put = own.blanks[..bound as usize].iter();
            let put = Vec::from_iter(put.map(|c| self.as_a_function(c)));
            let put = |_: &mut Machine, l: u32| Some(with[(l - c.from) as usize]);
            let put = |_: &mut Machine, l: u32| Some(with[(l - c.from) as usize]);
            let seen = |on: &On| match *on {
            let Some(b) = where_it_stands(m, t, k.depth + under) else {
            let Some(first) = blanks.chain(levels).next() else {
            let spare = matches!(kind, Entry::Var | Entry::Let) && !(is_named || is_needed);
            let t = el.m.quote(el.m.outer(c.at, l), v);
            let t = el.written(Some(&h), own, bound, t);
            let t = self.m.quote(c.at, it);
            let t = self.m.read(&values::Ren::own(before), v).ok()?;
            let t = self.m.zonk(c.at, node);
            let t = self.m.zonk(c.at, t);
            let t = self.written(Some(h), own, [0; 2], (*t)?).ok()?;
            let t = Some(t).filter(|&t| !self.m.terms.hole(t))?;
            let there = self.with_values(cx, c.at);
            let ty = self.by_their_lets(earlier, k, ty);
            let ty = self.m.quote(bare, ty);
            let ty = self.m.type_at(upto, l);
            let ty = self.read_anew(met.cx, it.ty);
            let ty = self.showing_all(&lets, before, k, ty);
            let ty = ty.map(|ty| self.m.zonk(cx.k, ty));
            let under = h.more.len() + if k == 0 { rests } else { 0 };
            let under = h.more.len() as u32 + bound;
            let unknown = kind == Entry::Let && !again && self.is_unknown(v);
            let upto = before;
            let v = self.m.value_at(upto, l);
            let value = match kind {
            let value = self.m.value_at(k, l);
            let withholds = match holes {
            let x = self.mk(Node::Var(k as u32));
            lets.push((l, it));
            lets: lets.iter().map(|it| it.0).collect(),
            levels: (params, h.levels.len() as u32),
            locals,
            lost = lost.or(t.err());
            lost,
            m.level(m.terms.level_constant(l), pairs)
            match head.map(|t| self.m.node(t)) {
            match on {
            match on {
            match self.m.node(t) {
            more: further.map(|it| it.0).collect(),
            Node::Blank(id) => {
            Node::Elim(..) | Node::The(..) | Node::Coe(_) | Node::HCom(..) => true,
            Node::ExtApp(_, at) => at.iter().any(an_end),
            Node::FCoe(_) | Node::TCoe(..) | Node::Cap(..) | Node::VProj(_) => true,
            Node::Moved(inner, []) => self.written_by(p, inner, under),
            Node::Moved(inner, at) => {
            Node::Var(_) => t,
            nodes,
            None => self.bound_over(it, &own, [tm, ty]).map(Ok),
            None => self.m.out().pi(x, a, t),
            None => Some(p.checked_sub(h.params).map_or(p, |k| levels[k as usize])),
            None => t,
            None if lam => {
            number: c.id.0,
            Ok(k) => Some(lets[k].1),
            On::Blank(b) => (seen.own.blanks.iter()).all(|c| c.id != b || !c.plain),
            On::Blank(b) => self.blanks.iter().any(|c| c.id == b),
            On::Blank(b) if last != open => Some(blank(b)),
            On::Blank(b) if self.hangs_on_a_hole(on) => {
            On::Blank(b) if self.role(b) == Role::Instance && apart(self, b) => true,
            On::Blank(b) if self.role(b) == Role::StandIn => self.waits_for(b)?.first().copied(),
            On::Blank(b) if self.role(b) == Role::StandIn => {
            On::Level(_) if tied.contains(&on) => true,
            On::Level(p) => !(seen.own.has(on) && typed.contains(&on)) || self.is_written_above(p),
            On::Level(p) => self.levels.contains(&p),
            open,
            open,
            open.into_iter().any(|on| own.has(on))
            open.iter().all(seen).then_some(())?;
            open_type: !open.is_empty(),
            own,
            own.ring = own.ring.or(own.around.contains(&on).then_some(on));
            params,
            placed: self.placed(cx),
            plain: lets && as_there,
            return cx;
            return Err(self.holds_what_is_gone(gone, self.tree.at(met.e)));
            return Err(self.is_not_determined(it.text, open));
            return Err(self.is_not_determined(met.e, open));
            return Err(self.is_not_determined(met.e, open));
            return known;
            return known;
            return None;
            return Rc::default();
            return self.tasks.open_lets.1.clone();
            return Some((On::Blank(c.id), true));
            return Some((open, !self.is_older(it.from, open)));
            return Some(self.mk(Node::Type(l)));
            return t;
            return t;
            return t;
            return Vec::from_iter((0..n).filter(|_| !only));
            Role::Instance
            Role::Instance => For::Instance,
            Role::StandIn => For::Check,
            Role::StandIn => self.behind(c.id).is_some(),
            Role::StandIn if own && self.sketch && holds_a_hole => For::Hole,
            Role::StandIn if self.behind(c.id).is_some() => For::Guard,
            Role::StandIn if self.call_behind(c.id).is_some() => For::Recursion,
            Role::StandIn if self.waits_for_a_hole_too(c.id) => For::BesideAHole,
            room: (self.mode.steps, self.mode.bytes, self.mode.floor),
            seen.insert(t)
            self.all_open((*t)?, &mut open);
            self.all_open(t, &mut open);
            self.all_open(ty, &mut open);
            self.last_words_inside(met)?;
            self.m.entries_at(k, 0..k.depth),
            self.m.entries_from(k.env.list, 0),
            self.m.meter.walk(1);
            self.m.moved_by(t, [c.at.depth, depth, c.from], &put)
            self.m.out().lam(x, binder, t)
            self.m.outer(at, from),
            self.open_in_value(v, &mut open);
            self.over_bare.borrow_mut().push(found);
            self.over_binders(&binders, ty, false),
            self.owe_anew(k, outer, tm, ty);
            self.own_in(met, it, named, both, &mut own, &mut Set::default());
            self.own_in(met, it, outside, whole, &mut own, &mut Set::default());
            self.tasks.take_long.insert(v);
            shows_a_hole,
            Some((el.m.as_computed(plain), el.computed(cx, v, Val::NONE)?))
            Some((l, where_it_stands(self.m, t, l)?))
            Some(c) => Ok(Err(On::Blank(c.id))),
            Some(first) => (self.m.moved_by(t, [n, n, first.0], &put))
            Some(k) => Some(levels[levels.len() - 1 - k as usize]),
            Some(m.out().var(k.depth + under - 1 - its))
            Some(value) => self.m.out().let_in(x, a, value, t),
            Some(w.term(self.m, t))
            stands: match self.stands_for(c, None) {
            stands: met.stands,
            symbols: symbols.collect(),
            t.map_or(0, |t| w.term(el.m, t))
            task.written.push((x, entry));
            Text::Lam(all, _) => {
            through,
            tm = self.m.out().lam(Name(0), values::Binder::Term, tm);
            to_come,
            to_come.extend(withholds.then_some(l));
            true => self.name_levels(t, depth, needed),
            true => self.open_lets(met.cx),
            true => t,
            ty = self.m.out().pi(Name(0), a, ty);
            ty,
            ty: root(self, &none, [0; 2], c.ty),
            unread,
            values::limit::limit(values::Limit::Ids)
            View::Call(d, ..) => d,
            w.term(self.m, x)
            what,
            with.push(it);
            withheld,
            withheld.extend((withholds && self.role_of(v) == Some(Role::StandIn)).then_some(l));
            written: (names_here.written.into_iter())
            {
            {
            {
            {
            {
            {
            {
            |(l, (name, (ty, value))): (u32, (String, (Option<Tm>, Option<Tm>)))| call::Entry {
            |el: &mut Self| (el.each_level(t, n, &|_| true).into_iter()).any(|l| at(l).is_ok());
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }))),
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
            };
            };
            };
            };
            };
            };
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
        &self,
        (0..=most).rev().find(shares).filter(|&n| n < most)
        (0..depth).filter_map(its).collect()
        (all, [gone, unread].concat())
        (all.chain(goal)).for_each(|t| self.needs(t, n, &mut typed));
        (all.iter().rev()).fold(t, |t, &(x, a, value)| match value {
        (call, depth): (Option<values::Cx>, u32),
        (given().flat_map(|it| &it.2)).for_each(|&t| self.all_open(t, &mut given_open));
        (holes, found): (Holes, &[Tm]),
        (more.iter().flat_map(|it| [it.1, it.2])).for_each(|t| self.name_levels(t, n, &mut named));
        (nodes, roots): (&[u8], &[Root]),
        (of, named): (Option<&Own>, &[u32]),
        (open.into_iter()).any(|on| matches!(on, On::Blank(b) if self.role(b) == Role::Hole))
        (reach.into_iter().filter(|&l| l < n)).for_each(|l| in_reach[l as usize] = true);
        (seen.iter().map(|it| it.ty).chain(goal)).for_each(|t| self.needs(t, n, &mut in_a_type));
        (seen.own.blanks.iter()).for_each(|c| self.all_open(c.ty, &mut all));
        (self.free_in(plain).iter().any(|x| !kept.contains(x))).then_some(computed)
        (self.functions_around(cx).iter()).for_each(|it| needed[it.1 as usize] = false);
        (self.mk(Node::Type(one)), Some(self.mk(Node::Type(zero))))
        (self.tasks.for_a_form
        (task, more)
        (types.into_iter()).for_each(|ty| tree.walk(ty, |t| in_types.insert(t)));
        );
        );
        );
        );
        );
        .then_some(())?;
        .then_some(b)
        // (a blank is handed without the `let`s around it)
        // (a hole in what goes into no term holds nothing up, nor does what is left to it)
        // (a level of which an equation waits cannot be any level)
        // (a look-up may find an instance that holds a hole)
        // (a subject is handed as a variable, but where it may be searched for calls of what is listed)
        // (a tactic that rewrites takes a `where` function by its name)
        // (a text that waited is handed as it is written)
        // (an entry is no function of its blanks if it holds a form or a binder's type that goes, or has met something open outside)
        // (open levels go as parameters, and an entry's own as the first patterns)
        // (that the functions in hand have their types is to be shown)
        // (values at which a goal is said to fail are checked against all that is assumed)
        [at_first, barred]: [bool; 2],
        [bound, calls]: [usize; 2],
        all
        all
        all
        all.extend((0..n).filter(|&l| named[l as usize]));
        all.extend(levels.into_iter().zip(sorted));
        all.extend(owed);
        all.extend(self.candidate_levels(met.cx));
        all.len() as u32
        all.map(BlankId).any(|b| {
        all.nth(k as usize).expect("a blank of the task")
        all.retain(|&l| l < n);
        all.retain(|it| !levels.contains(&it.0));
        all.reverse();
        args.extend((0..lacks.len() as u32).rev().map(|x| self.m.out().var(x)));
        args.iter_mut()
        at.map_or(Vec::new(), |k| self.tasks.placed[k as usize].clone())
        but: &[On],
        c.unread.iter().any(|&l| {
        c: &Closed,
        c: &Closed,
        call.is_some_and(|k| {
        call: Option<values::Cx>,
        call::Terms { nodes, roots }
        Closed {
        const MANY: usize = 64;
        const UNITS: u64 = 1 << 16;
        cx: Cx,
        depth: u32,
        done.insert((t, under), new);
        done: &mut Map<(Tm, u32), Tm>,
        dropped: bool,
        el.needs(found, self.depth, &mut named);
        entries.extend(carried.iter().map(|it| (Some(it.1), None)));
        entries.extend(further.clone().map(|it| (Some(it.1), Some(it.0))));
        entries.reverse();
        f
        faces.sort_by_key(|it| it.0);
        for &l in &h.lets {
        for (it, read) in seen.iter().zip(met.args.iter().flat_map(Arg::readings)) {
        for (j, c) in own.blanks.iter().enumerate().rev() {
        for (k, t) in terms.iter_mut().enumerate() {
        for (l, (kind, value)) in (0..).zip(kinds.into_iter().zip(values)) {
        for (var, named, _) in self.names_of(cx) {
        for (var, named, name) in self.names_of(cx) {
        for (x, named) in by_slot.into_iter().flatten() {
        for arg in &met.args {
        for it in &mut seen {
        for it in met.listed().flat_map(|it| it.is.readings()) {
        for k in (0..self.lifts.heads.len()).rev() {
        for k in met.owed..self.owed().len() {
        for k in met.owed..self.owed().len() {
        for l in (0..n).rev() {
        for l in c.from..c.at.depth {
        for l in self.candidate_levels(cx).filter(|&l| l < n) {
        for on in found {
        for on in found.into_iter().rev() {
        for t in terms.iter_mut().filter(|_| self.tree.calls() > 0) {
        from: u32,
        given_open.retain(|&on| !self.is_older(met.begun, on));
        h.own = texts.zip(seen.into_iter().map(|it| it.own)).collect();
        h: &Handed,
        h: &Handed,
        handed: Option<&Handed>,
        if !(level || self.m.terms.hole(t)) {
        if !c.plain && c.home.depth > 0 {
        if !it.subject {
        if !lets.is_empty() {
        if !lets.iter().any(|it| open.contains(&On::Blank(it.1))) {
        if !self.m.terms.hole(t) && (p.calls.is_empty() || self.m.terms.loose(t) <= under) {
        if !self.nothing_open() {
        if all >= ASKED.start as usize || own.chain([h.levels.len()]).any(|it| it >= most) {
        if both.is_none() {
        if c.unread.is_empty() {
        if it.subject {
        if let (true, Text::Where(_)) = (rewrites, self.tree[it.text]) {
        if let Node::Type(l) = self.m.node(t) {
        if let Some(&known) = done.get(&(t, under)) {
        if let Some(&known) = p.done.get(&(t, under)) {
        if let Some((h, values::Cx { env, depth, .. })) = handed.and_then(|h| Some((h, h.at?)))
        if let Some(c) = seen.own.blanks.first()
        if let Some(gone) = gone {
        if let Some(open) = h.ring.or(seen.iter().find_map(|it| it.own.ring)) {
        if let Some(open) = lost {
        if let Some(open) = own.ring {
        if levels.is_sorted() || self.tree.calls() == 0 {
        if met.shape(self).only && !unread && met.tactic(self).reads != Reads::OnDemand {
        if only || met.tactic(self).sees_all {
        if self.bare.iter().any(|&l| named[l as usize]) {
        if self.holes_met() > 0 {
        if self.nothing_open() {
        if self.nothing_open() {
        if self.role(id) == Role::Instance {
        if self.tasks.open_lets.0 == key && !self.sketch {
        if self.tree.calls() > 0 {
        if when == When::Last {
        it: &Reading,
        it: &Reading,
        it: &Reading,
        k: values::Cx,
        lacks.iter().rev().fold(t, |t, &l| {
        let (binders, unread) = self.telescope(cx, k, from, around);
        let (bound, done, lost) = (bound as u32, Map::default(), None);
        let (cx, k, n) = (met.cx, met.cx.k, met.cx.depth());
        let (cx, slots) = (met.cx, self.tree[met.call].slots);
        let (cx, ty) = (self.origin(id).cx, self.m.row(id).ty);
        let (head, args) = values::data::spine(self.m.terms, t);
        let (it, depth) = (self.m.blank(c.id, c.at.env), c.at.depth);
        let (k, mut all) = (cx.k, Vec::new());
        let (k, mut lets) = (cx.k, Vec::new());
        let (k, tm) = (met.cx.k, self.computed_ahead(met.cx, it.tm));
        let (kinds, values) = (
        let (mut all, mut typed) = (Vec::new(), Vec::new());
        let (mut entries, mut faces) = (Vec::with_capacity(n as usize), Vec::new());
        let (mut given, mut with) = (args.into_iter(), Vec::new());
        let (mut in_a_type, mut hides_a_hole) = (vec![false; n as usize], false);
        let (mut own, both) = (Own::default(), self.mk(Node::The(tm, ty)));
        let (mut sorted, mut all) = (levels.clone(), self.placed(cx));
        let (mut task, mut more) = (Task::default(), Vec::new());
        let (mut terms, mut done) = (self.m.terms_from(nodes, roots).ok()?, Map::default());
        let (mut tm, mut ty) = (tm?, ty?);
        let (mut w, mut lost) = (std::mem::take(&mut self.tasks.writer), None);
        let (mut withheld, mut to_come, mut bare) = (Vec::new(), Vec::new(), Vec::new());
        let (mut work, mut seen, mut all) = (vec![(t, 0)], Set::default(), Vec::new());
        let (n, only) = (met.cx.depth(), met.shape(self).only);
        let (names, mut unread) = (self.entry_names(cx, k.depth), Vec::new());
        let (names_here, mut more) = self.written_variables(met);
        let (own, handed, asked) = (p.own, p.handed, self.tasks.asked);
        let (own, sees) = (call.is_some(), |cx| self.ambient(cx).instances);
        let (plain, computed) = both??;
        let (roots, mut nodes) = (Vec::from_iter(terms.iter().map(root)), Vec::new());
        let (tm, cx) = (
        let (tree, mut types, mut seen) = (self.tree, Vec::new(), Set::default());
        let (written, more) = self.written_variables(met);
        let [tm, ty] = both.map(|t| under(self, own.blanks.len(), t));
        let [zero, one] = [0, 1].map(|n| self.m.level_nat(n));
        let again = !(self.wording || self.sketch || met.stands.tried || met.stands.in_a_try);
        let all = (from..k.depth).map(entry).collect();
        let all = (it.from.blanks..self.mark().blanks).filter(|_| !in_types.is_empty());
        let all = all.chain(calls.iter().flat_map(|it| [it.0, it.1]));
        let all = all.chain(marked.iter().chain(found).copied());
        let all = all.chain(more.iter().flat_map(|it| [it.1, it.2]));
        let all = given().flat_map(|it| it.2.iter().copied());
        let all = of
        let all = params as usize + h.levels.len() + own.clone().sum::<usize>();
        let an_end = |&r: &Tm| matches!(terms.node(r), Node::Zero | Node::One);
        let apart = |el: &Self, b| sees(el, el.origin(b).cx) != sees(el, met.cx);
        let apart = |t| match self.tree[t] {
        let arg = |arg: &Arg| match arg {
        let args = (from..).zip(&binders).filter(|it| it.1.2.is_none());
        let args = Vec::from_iter(c.args.iter().map(|&l| self.m.value_at(c.at, l)));
        let args = Vec::from_iter(met.args.iter().map(arg));
        let as_there = call.map(assumed) == Some(assumed(self.origin(id).cx));
        let assumed = |cx| (self.ambient(cx).assumed, self.ambient(cx).unfolded);
        let at = call.filter(|_| k.depth < from).map_or(k, |it| it.k);
        let at = self.standing(cx).placed.checked_sub(1);
        let at = |l: u32| lets.binary_search_by_key(&l, |it| it.0);
        let both = values::view::within(self, |el| el.m, UNITS, both);
        let both = |el: &mut Self| {
        let both = |m: &mut Machine| {
        let bound = |l| matches!(self.m.entry_at(k, l), Entry::Var | Entry::Dim | Entry::Cof);
        let by = bound + handed.map_or(0, |h| h.more.len() as u32);
        let calls = handed.map_or(&[][..], |h| &h.more[h.calls..][..calls]);
        let calls = self.served_at(cx, met.served.clone()).into_iter();
        let calls = Vec::from_iter(calls.iter().map(|&it| self.m.shift(it, by)));
        let calls = Vec::from_iter(calls.map(|(call, ty)| (call, self.quote(cx, ty))));
        let carried = seen.iter().zip(subjects).filter(carried);
        let carried = Vec::from_iter(carried.map(|it| (it.0.tm, it.0.ty)));
        let carried = |(it, is): &(&Seen, bool)| {
        let carries = !it.sees_all && (it.matches || !names);
        let chain = std::iter::successors(Some(open), waits).take_while(|&on| seen.insert(on));
        let computes = |n: Node<'_>| match n {
        let declared = self.ambient(met.cx).declared_type;
        let depth = depth + lacks.len() as u32;
        let depth = if self.sketch { k.depth } else { 0 };
        let each =
        let entries = Vec::from_iter((0..).zip(names.into_iter().zip(entries)).map(each));
        let entry = |l: u32| {
        let f = self.at_a_place(c, Vec::new(), (None, c.home.depth));
        let faces = Vec::from_iter(
        let first_call = n as usize + more.len();
        let from = self.parts_from(k, home).unwrap_or(home.depth);
        let function = met.tactic(self).reads == Reads::OfTheRest;
        let further = further.chain(carried.iter().copied());
        let further = more
        let further = more
        let given = || met.listed().flat_map(|it| it.is.given());
        let goal = goal.map(|t| root(self, &none, [0; 2], t));
        let goal = goal.map(|t| self.by_their_lets(&of_holes, k, t));
        let goal = met.goal.map(|goal| self.showing_all(&lets, k, k, goal.ty));
        let gone = (h.open.iter().map(|c| c.id)).find(|&b| self.m.is_given_up(b));
        let gone = gone.map(Ok).or(w.open.take().filter(|&it| it == Err(GONE)));
        let head = |(item, levels, args): &(Item, Vec<Level>, Vec<Tm>)| {
        let here = self.ambient(cx);
        let holds_a_hole = (self.origin(c.id).text).is_some_and(|t| self.has_a_hole(t));
        let home = call.map_or_else(|| self.m.outer(k, 0), |it| it.k);
        let in_a_case = (from..cx.depth()).any(|l| self.m.entry_at(cx.k, l) == Entry::Dead);
        let it = met.tactic(self);
        let it = self.m.blank(c.id, c.at.env);
        let its = |l| {
        let itself = |(at, &it): (u32, &Tm)| self.m.terms.var(it) == Some(depth - 1 - at);
        let k = self.m.row(id).cx;
        let kept = Set::from_iter(self.free_in(computed));
        let key = Some((k, self.m.moves()));
        let kinds = self.m.entries_at(cx.k, 0..cx.depth());
        let l = self.with_bounds(l);
        let l = with.len() as u32;
        let lacks = c.args.get(args.len()..).unwrap_or_default();
        let last = chain.last().expect("the first");
        let lean = (barred || at_first && reach.len() >= MANY && again)
        let lets = !(from..k.depth).any(bound);
        let lets = lets && !(in_a_case && self.m.is_pretype(k.depth, ty));
        let lets = match it.subject || met.tactic(self).matches {
        let lets = self.open_lets(cx);
        let level = !levels.is_empty() && self.m.terms.flags(t) & values::LEVEL != 0;
        let level = |p: u32| match p.checked_sub(call::NAMED_LEVELS) {
        let level = |q: u32| match (place(&own.levels, q), handed) {
        let levels = Vec::from_iter(
        let levels = Vec::from_iter(
        let live = |l: u32| Some(l).filter(|&l| kinds[l as usize] != Entry::Dead);
        let locals = self.locals(&mut w);
        let ls = self.m.levels(&ls);
        let ls = self.m.terms.levels(self.m.terms.levels_at(t)?);
        let ls = Vec::from_iter(ls.iter().map(|&l| self.level_by(l, &f)));
        let made = |el: &Self, b| el.made_by(met, b) || given_open.contains(&On::Blank(b));
        let marked = self.marked_with_holes(cx);
        let matches = met.tactic(self).matches;
        let more = |&on: &On| match on {
        let most = k.depth.min(call.depth);
        let most = values::level::MOST_PARAMETERS as usize / 2;
        let mut all = (self.open.iter()).chain(self.own.iter().flat_map(|it| &it.1.blanks));
        let mut all = Vec::new();
        let mut all = Vec::new();
        let mut all = written.in_reach(self.tree);
        let mut before = k;
        let mut by_slot = vec![None; slots as usize];
        let mut candidate = vec![false; n as usize];
        let mut d = match self.m.view(ty) {
        let mut f = self.m.eval_in(self.m.outer(cx.k, c.home.depth).env, f);
        let mut found = Vec::new();
        let mut found = Vec::new();
        let mut given_open = Vec::new();
        let mut gone = Vec::new();
        let mut h = Handed {
        let mut heads = Vec::from_iter(given().map(head)).into_iter();
        let mut in_reach = vec![false; n as usize];
        let mut in_types = Set::default();
        let mut level = |m: &mut Machine, l: Level| {
        let mut named = vec![false; n as usize];
        let mut named = vec![false; self.depth as usize];
        let mut names = vec![(Name(0), false); depth as usize];
        let mut needed = vec![sees_all; n as usize];
        let mut next = seen.iter();
        let mut nodes = Vec::new();
        let mut open = Vec::new();
        let mut open = Vec::new();
        let mut open = Vec::new();
        let mut owed = Vec::new();
        let mut p = Plan {
        let mut reach = names_here.in_reach(self.tree);
        let mut read = |el: &mut Self, it: &Reading| {
        let mut root = |el: &mut Self, own: &Own, bound: [usize; 2], t: Tm| -> Root {
        let mut seen = Set::default();
        let mut seen = Vec::from_iter(seen.map(|it| self.seen(met, it, &named)));
        let mut shows_a_hole = false;
        let mut typed = vec![false; n as usize];
        let mut w = Writer::default();
        let n = k.depth;
        let named = self.named_outside(met);
        let named = self.named_outside(met);
        let named = self.named_outside(met);
        let names =
        let names = met.listed().any(|it| matches!(it.is, Is::Name(_)));
        let names = self
        let names = Vec::from_iter(names.chain(further).chain(results));
        let new = match (self.m.node(head), self.with_levels(t, level)) {
        let new = match self.m.node(t) {
        let new = self.written_by(&mut p, weakened, 0);
        let no = CannotInfer::TermForTheKernelMentionsSomethingOpen {
        let none = Own::default();
        let of_holes = self.lets_of_holes(k);
        let open = all.into_iter().find(more)?;
        let open = h.open.iter().map(|c| call::Open {
        let open = meta(last);
        let open = Vec::from_iter(open);
        let own = h.own.iter().flat_map(|it| &it.1.levels);
        let own = seen.iter().map(|it| it.own.levels.len());
        let pairs = self.m.terms.level_pairs(l);
        let pairs = Vec::from_iter(pairs.filter_map(|(p, k)| Some((f(p)?, k))));
        let params = self.tree[self.has_the_levels(cx)].levels.len() as u32;
        let place = |all: &[u32], q| all.iter().position(|&it| it == q).map(|k| k as u32);
        let place = |t: Tm| carried.iter().rev().position(|it| it.0 == t);
        let placed = self.tasks.placed.len() as u32;
        let plain = |it: &Seen| (it.own.blanks.iter()).all(|c| self.role(c.id) == Role::Free);
        let put = [&h.more[..], rests].concat();
        let put = |m: &mut Machine, l: u32| match at(l) {
        let results = calls.iter().chain(&carried).map(|_| "result".into());
        let rewrites = self.sketch && met.tactic(self).asks_for_its_goal;
        let root = |t: &Option<Tm>| {
        let seen = met.args.iter().flat_map(Arg::readings);
        let seen = self.seen(met, it, &named);
        let Seen { own, tm, ty } = self.seen(met, it, &named);
        let sees = |el: &Self, cx| el.ambient(cx).instances;
        let sees_all = (it.by_hypotheses || it.sees_all) && !met.shape(self).only;
        let shares = |&n: &u32| self.m.binders_of(k, n) == self.m.binders_of(call, n);
        let stays = |c: &&Closed| match self.role(c.id) {
        let subjects = met.args.iter().flat_map(|it| {
        let symbols = self.symbols(cx).into_iter().map(|p| self.m.outer_id(p.0).1);
        let t = (written.flatten()).unwrap_or_else(|| there(self, &with, c.at.depth, it));
        let t = self.m.out().app(t, given.as_slice());
        let t = self.m.reduced(t);
        let t = self.numbers_put(h, &levels, t, under, &mut Map::default());
        let t = self.read_before(cx, to, v);
        let task = Task {
        let terms = self.m.terms;
        let texts = met.args.iter().flat_map(Arg::readings).map(|it| it.text);
        let there = |el: &mut Self, with: &[Tm], l: u32, v: Val| {
        let through = match open {
        let tied = Vec::from_iter(waiting.filter(|it| it.0.is_err()).flat_map(|it| it.3));
        let tm = self.m.quote(cx, v);
        let tm = self.m.zonk(k, tm);
        let tm = self.naming_less(cx, v, tm).unwrap_or(tm);
        let total = first_call as u32;
        let ty = self.m.open(ty);
        let ty = self.m.quote(at, ty);
        let ty = self.m.weaken(At { tm, cx }, home);
        let ty = self.showing_all(&lets, k, k, it.ty);
        let types = |it: &'_ Seen| Vec::from_iter(it.own.blanks.iter().map(|c| c.ty));
        let under = (h.more.len() + rests.len()) as u32;
        let under = |el: &mut Self, count, t| {
        let unread = met.args.iter().any(|it| matches!(it, Arg::Rest));
        let variable = |k| {
        let variables = Vec::from_iter((0..carried.len()).map(variable));
        let waited = call.is_none() && self.role(c.id) == Role::StandIn && !self.is_open(c.id);
        let waiting = self.still_waiting(it.from).into_iter();
        let waits = |&on: &On| match on {
        let weakened = self.m.shift(t, by);
        let why = match (matches, met.tactic(self).asks_for_its_goal) {
        let written = (waited && c.unread.is_empty()).then(|| {
        levels: &[u32],
        loop {
        match lets.first().filter(|_| names(self)) {
        match on {
        match own.blanks.iter().find(stays) {
        match put.is_empty() {
        match self.m.terms.hole(t) {
        match self.role(c.id) {
        met: &Met,
        met: &Met,
        met: &Met,
        met: &Met,
        mut args: Vec<Tm>,
        named: &NamedOutside,
        names.into_iter().map(|it| it.0).collect()
        new
        new
        no.at(self.tree.at(text)).about(open)
        Ok(())
        Ok(())
        Ok((task, h))
        Ok([tm, ty])
        open: On,
        outside: &NamedOutside,
        owed.retain(|&on| !(self.sketch && self.is_left_to_a_hole(on)));
        own: &mut Own,
        own: &Own,
        p.done.insert((t, under), new);
        p.lost.map_or(Ok(new), Err)
        rests: usize,
        return None;
        Seen { own, tm, ty }
        seen: &mut Set<On>,
        self.all_open(seen.tm, &mut all);
        self.all_open(seen.ty, &mut typed);
        self.all_open(t, &mut found);
        self.all_open(t, &mut found);
        self.id
        self.in_context(h, rests, t)
        self.m.apps(f, args)
        self.m.deeper();
        self.m.deeper();
        self.m.level(self.m.terms.level_constant(l), pairs)
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.rewrite(t, &mut |m, t, under| {
        self.m.weaken(At { tm, cx }, to)
        self.mentions_what_is_open(ForTheKernel::Entry, text, open)
        self.more.len()
        self.open_in_what_is_owed(met, it, &mut owed);
        self.open_type && el.m.terms.hole(self.ty)
        self.tasks.asked += own.levels.len() as u32;
        self.tasks.for_a_form =
        self.tasks.open_lets = (key, all.into());
        self.tasks.open_lets.1.clone()
        self.tasks.placed.push(all);
        self.tasks.writer = w;
        self.with_standing(cx, |it| it.placed = placed)
        self.with_these_lets(&lets, k, t)
        self.with_these_lets(lets, to, t)
        Some((open, seen.own.has(open)))
        Some(self.m.at_levels(t, ls))
        Some(terms)
        sorted.sort_unstable();
        t: Tm,
        t: Tm,
        t: Tm,
        text: TmId,
        tree.walk(it.text, |t| {
        typed.extend(&all);
        under: u32,
        v.meta() && matches!(self.role_of(v), Some(Role::Hole | Role::StandIn))
        w.finish(&mut nodes);
        w.finish(&mut nodes);
        what: ForTheKernel,
        while let Some((t, under)) = work.pop() {
        with: &[Tm],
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
        };
    ) -> (Vec<Bound>, Vec<u32>) {
    ) -> bool {
    ) -> Finding {
    ) -> Option<(On, bool)> {
    ) -> Option<Vec<Tm>> {
    ) -> Res {
    ) -> Res<(Task, Handed)> {
    ) -> Result<Tm, On> {
    ) -> Tm {
    ) -> Tm {
    ) {
    /// `at_first`: of many hypotheses none, if the tactic wants them for side conditions alone and nothing would keep it from beginning
    /// `barred`: none at all, as far as that can be. What `found` names has its type.
    /// `call`: where the call stands, if the blank is an entry's own.
    /// `dropped`: it goes into no term, so a call in it need give none.
    /// `levels`: of a match's variables, in the order that they would have without recursion.
    /// `named`: what stands for [`call::NAMED_LEVELS`].
    /// `withheld`, and the `let`s whose values are or hold holes
    /// A `_` in the type of a binder, under another of the entry, has been solved by way of these blanks.
    /// a blank that is named before it is bound
    /// A form's constant takes what the call's term names: the value is handed computed, if a variable goes from it so and computing
    /// a hole is a part of the value of a `let` that no type names
    /// a term of `home`
    /// A term of the call's context with the values, as they are now, of the `let`s that the task knows as open.
    /// A term of the context under so many of the own blanks, with so many calls as their entries. `Err`: it names a later blank.
    /// A term of the entry's text and its type, over the own blanks that they name and over the own levels.
    /// a type names a `let` of a hole
    /// A universe or a reference with `f` of each level parameter; where it gives none, 0.
    /// A value of a shorter context, as a term of the longer.
    /// A value of the context `cx` as a term of `to`, which extends it, with the values of these `let`s for their variables.
    /// after a no the task is made again without that value, or is to wait for the hole that a type names
    /// An entry that goes into no term, with its type. `Err` inside: it is no function of this blank.
    /// An entry that names one of `but`, or an entry that cannot be read, cannot be read.
    /// an instance whose own type was open, be it through a `let`
    /// anew.
    /// as `Whole`, and each whose value holds a hole, if no type names it
    /// As the texts of the definitions show, with nothing computed.
    /// each whose value is a hole
    /// each whose value is a hole, if no type names it
    /// entry's own.
    /// how many entries it shares with `home`, the context of which its function is a term
    /// How many entries the task has past the context's own.
    /// How many entries the two share, if neither extends the other: a part of a solution has its binders in the place of the call's
    /// how many level parameters the declaration has
    /// how many of the own blanks are bound
    /// it does not take long.
    /// it stands under no variable, and under no further face or symbol
    /// its context when it was handed, or the call's if that is longer
    /// Its solution is whole, and names a variable for which it was handed no argument.
    /// last entries, where the whole did not see those.
    /// levels they count; none: those of all in turn. `named`: what stands for [`call::NAMED_LEVELS`].
    /// Marks the levels that a term of this depth names.
    /// None: as a term of the context still, with further parameters for the own levels
    /// Notes the term if it names a level that has no type.
    /// Nothing is known of the value but its type: its `let` is handed as a variable.
    /// of the call's context
    /// One term that names no own blank, under a variable for each of `rests`, as a term of the context.
    /// Over all its context, or over what that has beyond `call`. `around`: it, and the blanks whose types lead to it.
    /// Returns the levels of all that cannot.
    /// Such a hole is written by its `let`, also where a solution has brought it.
    /// Such a term, under the task's entries and a variable for each of `rests`, as a term of the context.
    /// Terms of the context, as the task has them. A term that names an own blank, or what the task does not see, has no root.
    /// That function at these arguments, in a context of this depth, which may extend the call's.
    /// the `let`s that are handed as variables because their terms wait
    /// The `let`s that would hide what is open, each with its value as a term of the context.
    /// The `let`s whose values are holes where they stand, by level.
    /// the `let`s whose values were open
    /// The blank of this number: those that are open, then the own ones.
    /// The blank, or its solution, as the function of the arguments with which it was handed.
    /// the calls that are written as their entries
    /// The entries of `k` from a level on, with the names of `cx`.
    /// The entries of the context by whose types and values the tactic may go: any may prove a side condition.
    /// The last entry is a `let` of this term, which is handed as it is: to read its value may be to compute it.
    /// the last of those holds a hole, so the task has ended there
    /// the levels at which it takes an argument
    /// the levels of those that cannot be read
    /// The levels over which these terms are bound follow the `declared` ones. Returns how many they are.
    /// The levels that a term of this depth names; of the blanks for which `but` holds, not those that they share with the context.
    /// the levels that have no type, and what was found since that names one
    /// The names of the entries, by level.
    /// The next entry is one of the call's context, and all before it are given as themselves.
    /// the tactic has asked what follows a no
    /// the task has ended at a text in which a call was refused that a row goes past
    /// the task may not go through them; it has asked to
    /// The task of a call: the entries in reach, and all that they name (s4 §4.13).
    /// the task's steps where it last asked whether to begin anew
    /// The term, which stands under the further variables already, with those and with numbers for the blanks, levels and calls.
    /// The terms of an answer, with blanks and levels for their numbers; the first stands under so many `rests`. `of`: the entry whose own
    /// the text.
    /// the texts that were checked while the task ran
    /// The value of a blank that is the function `f`, a term under the first entries of `cx`.
    /// the values of the call's context, and how many
    /// The values of the entries past the context's own: variables that a match has solved, then, from `calls` on, the recursive calls in
    /// The written variables in scope by slot, each with its entry; those that have none here, with their terms and types.
    /// those whose types are being read; one whose type leads to itself
    /// What is asked of the call's text before its task is made.
    /// What is open in the entry's term beside arguments of its own, and levels of its own that a type shows; and whether it is the
    /// What is open in the term and is not among `own` is handed as open.
    /// What the entry's text owes to the kernel is closed over the blanks that go with the entry; under a face of that text it cannot be.
    /// What the group has lifted and the terms written so far name, each after those that it names.
    /// without the hypotheses that nothing names
    all.all(|l| m.entry_of(t, l).is_none_or(|it| own(it, l)))
    args: Vec<u32>,
    around: Vec<On>,
    around: Vec<On>,
    at: Option<values::Cx>,
    at: values::Cx,
    bare: Vec<u32>,
    binders: Vec<Bound>,
    bound: u32,
    calls: usize,
    calls: Vec<Tm>,
    depth: u32,
    done: Map<(Tm, u32), Tm>,
    fn a_blank_under_a_binder_names(&mut self, met: &Met, it: &Reading, own: &Own) -> bool {
    fn at_a_place(
    fn bound_over(&mut self, it: &Reading, own: &Own, both: [Tm; 2]) -> Res<[Tm; 2]> {
    fn by_their_lets(&mut self, lets: &[(u32, BlankId)], k: values::Cx, t: Tm) -> Tm {
    fn closed(&mut self, id: BlankId, call: Option<Cx>, around: &[On]) -> Closed {
    fn each_level(&mut self, t: Tm, depth: u32, but: &dyn Fn(BlankId) -> bool) -> Vec<u32> {
    fn entry_names(&self, cx: Cx, depth: u32) -> Vec<Name> {
    fn holds_a_hole(&mut self, v: Val) -> bool {
    fn is_a_path_type(&mut self, k: values::Cx, ty: Val) -> bool {
    fn is_unknown(&mut self, v: Val) -> bool {
    fn lets_of_holes(&mut self, k: values::Cx) -> Vec<(u32, BlankId)> {
    fn locals(&mut self, w: &mut Writer) -> Vec<call::Local> {
    fn naming_less(&mut self, cx: values::Cx, v: Val, written: Tm) -> Option<Tm> {
    fn needs(&mut self, t: Tm, depth: u32, needed: &mut [bool]) {
    fn numbers_put(
    fn open_from(&mut self, h: &mut Handed, own: &Own, t: Tm, seen: &mut Set<On>) {
    fn open_lets(&mut self, cx: Cx) -> Rc<[(u32, Tm)]> {
    fn over_binders(&mut self, all: &[Bound], t: Tm, lam: bool) -> Tm {
    fn own_in(
    fn placed(&self, cx: Cx) -> Vec<(u32, u32)> {
    fn read_before(&mut self, cx: values::Cx, to: values::Cx, v: Val) -> Tm {
    fn showing_all(&mut self, lets: &[(u32, Tm)], cx: values::Cx, to: values::Cx, v: Val) -> Tm {
    fn stands_as_it_was(
    fn stands_for(&self, c: &Closed, call: Option<Cx>) -> For {
    fn telescope(
    fn with_levels(&mut self, t: Tm, f: impl Fn(u32) -> Option<u32>) -> Option<Tm> {
    fn with_these_lets(&mut self, lets: &[(u32, Tm)], k: values::Cx, t: Tm) -> Tm {
    fn written(
    fn written_by(&mut self, p: &mut Plan, t: Tm, under: u32) -> Tm {
    fn written_variables(&mut self, met: &Met) -> (Task, Vec<(Var, Tm, Tm)>) {
    from: u32,
    handed: Option<&'p Handed>,
    Hidden,
    home: values::Cx,
    let (terms, mut all) = (m.terms, 0..m.row(b).cx.depth);
    let Node::Blank(b) = m.node(t) else {
    let own = |it, l| terms.var(it).is_some_and(|x| x + l + 1 == depth);
    lets: Vec<u32>,
    lost: Option<On>,
    more: Vec<Tm>,
    open_type: bool,
    own: &'p Own,
    params: u32,
    plain: bool,
    pub asks_again: bool,
    pub barred: bool,
    pub blanks: Vec<Closed>,
    pub checked: Vec<TmId>,
    pub fn blank(&self) -> BlankId {
    pub fn entries_past(&self) -> usize {
    pub fn has(&self, on: On) -> bool {
    pub fn has_an_open_type(&self, el: &El) -> bool {
    pub fn hears_of(&self, el: &mut El, found: Tm) {
    pub fn in_plain_order(&mut self, cx: Cx, levels: Vec<u32>) -> Cx {
    pub fn note_written_let(&mut self, cx: Cx, value: At) {
    pub fn numbered(&self, k: u32) -> &Closed {
    pub fn over_their_levels(&mut self, terms: &mut [Tm], declared: u32) -> u32 {
    pub hides_a_hole: bool,
    pub id: BlankId,
    pub lean: bool,
    pub levels: Vec<u32>,
    pub levels: Vec<u32>,
    pub met_a_hole: Cell<bool>,
    pub open: Vec<Closed>,
    pub over_bare: RefCell<Vec<Tm>>,
    pub own: Own,
    pub own: Vec<(TmId, Own)>,
    pub shows_a_hole: bool,
    pub spent: Cell<u64>,
    pub to_come: Vec<u32>,
    pub undone: Cell<bool>,
    pub wanted: Cell<bool>,
    pub was_told: Cell<bool>,
    pub withheld: Vec<u32>,
    pub(crate) fn mentions_what_is_open(
    pub(super) fn as_a_function(&mut self, c: &Closed) -> Tm {
    pub(super) fn as_now_known(&mut self, h: &Handed, cx: Cx, t: Tm) -> Tm {
    pub(super) fn at_its_arguments(&mut self, cx: Cx, c: &Closed, f: Tm) -> Val {
    pub(super) fn back_in_context(&mut self, h: &Handed, named: &[u32], rests: &[Tm], t: Tm) -> Tm {
    pub(super) fn entries_end(&mut self, met: &Met, when: When) -> Res {
    pub(super) fn goes_by(&mut self, met: &Met) -> Vec<u32> {
    pub(super) fn hand(
    pub(super) fn hand_more(&mut self, h: &Handed, own: &Own, terms: &[Option<Tm>]) -> call::Terms {
    pub(super) fn hinders_binding(
    pub(super) fn in_context(&mut self, h: &Handed, rests: &[Tm], t: Tm) -> Tm {
    pub(super) fn is_not_determined(&self, text: TmId, open: On) -> Finding {
    pub(super) fn level_by(&mut self, l: Level, f: impl Fn(u32) -> Option<u32>) -> Level {
    pub(super) fn names_what_it_lacks(&mut self, c: &Closed) -> bool {
    pub(super) fn nothing(&mut self) -> (Tm, Option<Tm>) {
    pub(super) fn open_in_what_is_owed(&mut self, met: &Met, it: &Reading, found: &mut Vec<On>) {
    pub(super) fn over_its_own(&mut self, met: &Met, it: &Reading) -> Res<Result<[Tm; 2], On>> {
    pub(super) fn owed_over_its_own(
    pub(super) fn parts_from(&self, k: values::Cx, call: values::Cx) -> Option<u32> {
    pub(super) fn seen(&mut self, met: &Met, it: &Reading, named: &NamedOutside) -> Seen {
    pub(super) fn taken(
    ring: Option<On>,
    ring: Option<On>,
    self as values, At, BlankId, Entry, GONE, Level, Machine, Map, Name, Node, Open, Set, Tm, Val,
    Shown,
    tm: Tm,
    ty: Tm,
    ty: Tm,
    unread: Vec<u32>,
    View, Writer,
    Whole,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The task as terms, and its answer as terms of the context.
/// A blank with the entries of its context from some level on, over which it is closed.
/// A reading as terms of the context.
/// How a term of the context is written.
/// Name, type and the value of a `let`. What cannot be read, and what a face has fixed, is a `let` that nothing names.
/// The blank, if the term of this depth is one at the variables of its own context.
/// The parameters that stand for an entry's own levels where the kernel is asked about it: above a declaration's, below `NAMED_LEVELS`.
/// What an entry is handed over.
/// What it takes to read a tactic's answer.
/// Which `let`s a task gets as variables, with no value.
const ASKED: std::ops::Range<u32> = 40_000..56_384;
fn where_it_stands(m: &mut Machine, t: Tm, depth: u32) -> Option<BlankId> {
impl Closed {
impl El<'_, '_> {
impl Handed {
impl Own {
pub enum Holes {
pub struct Closed {
pub struct Handed {
pub struct Own {
pub(super) struct Seen {
struct Plan<'p> {
type Bound = (Name, Tm, Option<Tm>);
use antt_tree::call::{self, For, Reads, Root, Task};
use antt_tree::finding::parts::ForTheKernel;
use antt_tree::finding::{BlankOrigin, CannotInfer};
use antt_tree::Finding;
use antt_tree::ids::{Ref, Table};
use antt_tree::syntax::{Item, LamBinder, Tm as Text, TmId, Var};
use antt_values::{
use crate::told::{blank, meta};
use crate::wait::{Ending, Ends, On, Role, When};
use crate::{Cx, El, Named, Res};
use std::cell::{Cell, RefCell};
use std::rc::Rc;
use super::sight::Named as NamedOutside;
use super::{Arg, Is, Met, Reading};
}
}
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
