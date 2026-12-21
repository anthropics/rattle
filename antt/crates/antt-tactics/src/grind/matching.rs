

















































                            continue;
                            return Ok(());
                            || it.lets.follows && self.are_one_number(u, t)?
                            || it.lets.told && self.is_a_number(u) && self.is_a_number(t)
                            || it.lets.twice && self.of_one_value(u, t)
                            || self.are_one_type(u, t)
                        [s.tc.m.pi_cod(pi, x), dom].map(|it| s.read(it, Val::NONE))
                        _ => Task::Below(a, b),
                        _ if k >= fields || found => Task::Type(a, b),
                        continue;
                        continue;
                        false => Task::Below(x, y),
                        Head::Elim(_) if k == 1 => Task::At(a, b),
                        if !(wide && self.is_a_function(t)) {
                        if passes
                        let code = |n| matches!(self.head(n), Head::Code(Code::Lam, _));
                        let passes = self.alike(u, t) || matches!(task, Task::Type(..));
                        let x = s.tc.m.var(level as usize, dom);
                        return false;
                        return Ok(());
                        self.met.wants.wide |= code(u) || code(t);
                        todo.push(Task::Below(u, t));
                        true => Task::Type(x, y),
                        {
                        || self.any_proof_serves())
                        }
                        }
                    && !(self.call.for_search && self.call.takes_any_term(self.tc)
                    && !head.neutral()
                    && (last || self.is_alone(t))
                    && let head = self.force(on)
                    && self.kids(p).iter().any(open)
                    && self.would_take_a_written_numeral(p, t)
                    (call.tag(), self.view(call))
                    (p, t, last) = (self.kid(p, 0), self.kid(t, 0), false);
                    *(applied.entry(f)).or_insert_with(|| self.applies_an_equal(p, u))
                    // (it binds nothing, so whether it fits does not turn on the rest)
                    [f, g].map(|(dom, pi)| {
                    _ => usize::MAX,
                    all.push(n);
                    break self.noted(at, it);
                    break;
                    break;
                    call = self.tc.fold(next);
                    continue;
                    continue;
                    false => Task::Below(p, t),
                    Head::Con(_) | Head::Rec(_) | Head::Code(..) => self.fields(p).len(),
                    if !it.done.0.insert(tried) {
                    if !self.how.means.wide {
                    if (self.fit_apart(it, |s, part| s.fit_each(part, &[], &all))?).is_none() {
                    if self.fit_the_top(p, t, &mut todo) {
                    it.done.1.push(tried);
                    it.way = way.unwrap_or(std::mem::take(&mut it.way));
                    its == top || self.numeral(u).is_some_and(Int::is_pos)
                    let (x, y) = (self.kid(p, 1), self.kid(t, 1));
                    let built = self.node(a).holes && !matches!(self.head(a), Head::Hole(_));
                    let declared = matches!(head, Head::Record(..)) && k < 64;
                    let f = self.root_alike(self.kid(u, 0));
                    let found = built && declared && self.tc.in_brackets(self.node(p).val, k);
                    let it = Top(self.symbol(at), 0);
                    let next = self.tc.m.replay(call, head);
                    let tried = (p, N(1 << 31 | self.root_alike(t).0));
                    let way = self.fit_apart(it, |s, part| s.fit(part, vec![Task::Below(p, t)]))?;
                    matches!(self.head(it), Head::Code(Code::Lam, _)) && self.node(it).holes
                    None => return Ok(()),
                    None => return Ok(()),
                    None if p == t => {}
                    return false;
                    return false;
                    return false;
                    return false;
                    return Ok(());
                    self.class_alike(t)
                    self.cut(Count::Ways);
                    self.met.wants.wide = true;
                    self.of_matching.loose |= way.is_none();
                    Some(&mut Some(u)) => {
                    Some(more) => todo.extend(more),
                    Some(None) if self.is_another_class(it.lemma, p, t) => {}
                    Some(None) if self.node(t).holes => return Ok(()),
                    Some(open @ None) => *open = Some(t),
                    todo.push(match head {
                    todo.push(match self.is_told_otherwise(p, last) {
                    todo.push(Task::Below(self.kid(p, 0), f));
                    true => Task::At(p, t),
                    Vec::new()
                    }
                    }
                    }
                    }
                    }
                    })
                    });
                    });
                (!self.has_a_private_field(ty)).then_some(())?;
                (it.found.iter()).filter_map(|way| *way.get(own.wrapping_sub(first) as usize)?)
                ..Default::default()
                .filter(|it| it.2 == labels)?;
                .insert(call, it.or_broken(&self.broken));
                .m
                .record_fields(ty.some()?)
                .then_some(())?;
                .unwrap_or_else(|| within(self, |s| s.tc, A_READING, |s| s.call_as_written(call)));
                .written
                // (a function fits each that is alike)
                // (a hole that is not the lemma's, at which two functions are compared, fits itself alone and is captured by nothing)
                // (and on through a field that is taken of an instance)
                // (one variable, which each side has at its own type; its node has the term's)
                // (where the choice of a value may depend on it, a λ in a type fits late; `search` has no later fit)
                [(q, u)] => todo.push(Task::At(q, u)),
                [] => match self.a_late_way(p, t) {
                [] if holes && self.may_evaluate(p, t) => it.later.push((p, t)),
                [] if let Some(f) = self.as_a_function(it, p, t) => {
                _ => n,
                _ => return self.fit_each(it, &todo, &all),
                _ => return Symbol::Itself(self.kid(n, 1)),
                _ => {
                _ if its == top || self.head(u) != Head::App => its == top,
                _ if self.is_filled(it, p) => {
                all.extend(self.ways_for(q, t).into_iter().map(|u| (q, u)));
                all.push(call);
                all.push(u);
                break;
                call = self.tc.fold(next);
                continue;
                continue;
                continue;
                continue;
                continue;
                false => self.forms_of_a_part(p),
                first,
                for (k, (a, b)) in self.side_by_side(p, t).into_iter().enumerate().rev() {
                had.push(parts);
                Head::Code(_, text) => return Symbol::Match(self.levelless(text)),
                Head::Proj(_) => self.kid(n, 0),
                if !it.done.0.insert(both) {
                if a_type
                if all.len() < most && !all.iter().any(|&had| self.alike(had, n)) {
                if all.len() == WAYS {
                if call.tag() != Tag::Call || self.tc.m.is_operation(call) {
                if less.is_neg() {
                if matches!(head, Head::Code(Code::Lam, _))
                if self.is_alone(t) {
                if self.levelless(a) != self.levelless(b) =>
                it.done.0.remove(&both);
                it.done.1.push(both);
                it.spelled.0.insert(p);
                it.spelled.0.remove(&part);
                it.spelled.1.push(p);
                let (level, x) = self.tc.rigid(g.0);
                let (mut p, mut t, mut last) = (p, t, true);
                let [Some(f), Some(g)] = [p, t].map(|n| self.tc.term_pi(self.node(n).val)) else {
                let a_type = matches!(head, Head::Data(..) | Head::Record(..));
                let both = (p, self.root_alike(t));
                let fields = match head {
                let it = self.read(it, Val::NONE);
                let it = self.tc.m.proj(whole, label);
                let less = self.numeral(t).expect("a numeral") - &Int::ONE;
                let less = self.numeral_term(&less);
                let next = self.tc.m.step(call);
                let open = |&it: &N| {
                let parts = |s: &mut Self| {
                let Some([a, b]) = self.at_a_look(A_READING, parts) else {
                let ty = self.type_head(record);
                match it.way.get_mut(level.wrapping_sub(it.first) as usize) {
                most,
                None => {
                None if self.head(at) == Head::App => way.push(at),
                part.done.0.remove(&both);
                return false;
                return None;
                return None;
                return Ok(());
                return Symbol::Itself(n);
                return true;
                return true;
                self.add(it);
                self.cut(Count::Ways);
                self.read(x, g.0);
                self.show_fields(t);
                self.top(p),
                Some(it) => break it,
                Task::At(p, t) => {
                Task::Below(p, t) | Task::Type(p, t) => (p, t),
                Task::Below(q, it)
                Task::Type(p, t) if !matches!(self.head(p), Head::Hole(_)) => {
                Task::Type(p, t) if !self.node(p).holes || self.head(t) == Head::Untold => continue,
                todo.extend(a.into_iter().zip(b).map(|(a, b)| Task::Below(a, b)));
                todo.push(match self.is_alone(t) {
                todo.push(Task::Below(self.kid(p, 0), less));
                Top(Symbol::Head(Head::Hole(_)), n) => its.1 >= n,
                Top(Symbol::Head(Head::Suc), _) => {
                true => vec![p],
                way,
                while (self.head(p), self.head(t)) == (Head::App, Head::App)
                while let (Tag::Flex, View::App(on, _) | View::Proj(on, _)) =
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
                } else {
                });
                },
                },
                };
                };
                };
                };
                };
            && !self.call.takes_any_term(self.tc)
            && (self.form(t).is_some_and(value) || self.takes_a_field(p))
            && self.tc.read_by_others()
            (c @ (Head::Data(..) | Head::Record(..)), d) => c == d,
            (declared.is_none_or(|r| crate::fields::private_field(self.tc, r).is_none()))
            (head, _) => {
            (Head::App, Head::App) => {
            (Head::Code(c, _), Head::Code(d, _)) => c == d && c != Code::Cases,
            (Head::Code(Code::Pi, a), Head::Code(Code::Pi, b))
            (Head::Hole(_), _) => todo.push(Task::Below(p, t)),
            (Head::Op(_), Head::Num(_)) => todo.push(Task::Below(p, t)),
            (Head::Suc, Head::Num(_)) => {
            (levels.iter().min(), levels.iter().max(), self.head(hole))
            (p, t) = (self.kid(p, 0), self.kid(t, 0));
            );
            ..*it
            ..Brought::default()
            ..Default::default()
            ..Default::default()
            // (a call may have dropped a variable of another case)
            // (a part of the text's code has been added up)
            // (a variable that a case has bound is met by its fields at once; another term is opened, and met again)
            // (function types that are written otherwise fit by their domains, and at a variable)
            // (the term itself goes first, and in place of one with the same parts)
            _ => false,
            _ => None,
            _ if p == t => {}
            _ if self.top(p) != self.top(t) || self.kids(p).len() != self.kids(t).len() => {
            all
            all.extend(it.filter(|it| !all.contains(it)));
            all.insert(0, t);
            all.resize(n.0 as usize + 1, None);
            all.retain(|&it| self.kids(it).is_empty() || !parts(it).eq(parts(t)));
            at = self.kid(at, 0);
            by.push((self.node(n).val, value));
            chain: self.node(n).chain,
            class.extend(all.iter().filter(|&&it| self.is_in_scope(self.shown(it))));
            class.retain(|&it| self.node(it).chain < 2 || self.fields(it).is_empty());
            deep: it.deep + 1,
            done: std::mem::take(&mut it.done),
            f = self.kid(f, 0);
            false => Ok(()),
            false => Vec::new(),
            first,
            for _ in 0..UNFOLDINGS {
            for both in it.done.1.drain(done..) {
            for both in part.done.1.drain(done..) {
            for n in
            for part in it.spelled.1.drain(spelled..) {
            for q in forms {
            found: Vec::new(),
            head => head,
            Head::App | Head::Op(_) | Head::Proj(_) | Head::Elim(_)
            Head::Code(Code::Pi, _) => Head::Code(Code::Pi, Tm(0)),
            Head::Code(kind, text) => Head::Code(kind, self.levelless(text)),
            Head::Const(d, _) | Head::Op(d) => Head::Op(d),
            Head::Data(d, sort, _) => Head::Data(d, sort, Levels::NONE),
            Head::Elim(_) => match self.head(self.kid(n, 1)) {
            Head::Hole(_) => Head::Hole(0),
            Head::Hole(level) => Some((level, n)),
            Head::Num(_) | Head::Lit(_) | Head::Unread(_) | Head::Untold => {
            Head::Record(r, _) => Head::Record(r, Levels::NONE),
            Head::Type(_) => Head::Type(Level(0)),
            Head::Unknown(text) => Head::Unknown(self.levelless(text)),
            if !bound {
            if !came_to.map_or(Ok(false), |n| self.is_like(n, t))? {
            if !fits {
            if !holes && (self.alike(p, t) || it.lets.closed && self.of_one_value(p, t)) {
            if all.into_iter().any(|it| self.top(it) == top) {
            if forms.len() > 1 {
            if idle && it.found.len() > found || it.found.len() >= it.most || it.branches > BRANCHES
            if it.branches > BRANCHES {
            if let Head::Hole(level) = self.head(p) {
            if names.is_some_and(|it| !it.contains(&self.tc.m.aux(call))) {
            if parts.is_empty() || !had.contains(&parts) {
            if self.how.means.wide {
            if self.node(n).holes && matches!(self.head(n), Head::Proj(_) | Head::Rec(_)) {
            if self.node(p).height >= TALL {
            if self.tc.names_a_rigid(ty) || !self.lies_in(value, ty) {
            if self.terms.proofs.get(&t) == Some(&t) {
            it.branches += 1;
            it.deep += 1;
            it.deep -= 1;
            it.found.push(it.way.clone());
            it.later.truncate(later);
            it.way.clone_from(&way);
            kept.1.clear();
            later: Vec::new(),
            lemma,
            let (p, t) = it.later[k];
            let (p, t) = match task {
            let (q, u) = (self.read_on(p), self.read_on(far.unwrap_or(t)));
            let (top, all) = (
            let (ty, f) = (s.type_head(f), s.shown(f));
            let (ty, v) = (s.tc.m.pi_cod(ty, x), s.tc.m.app(f, x));
            let (whole, all) = (self.shown(t), self.tc.m.terms.labels(labels));
            let all = self.ways_anew(p, t, key.1);
            let all = self.writings(ty);
            let at = level.wrapping_sub(lemma.first) as usize;
            let bare = |&it: &N| matches!(self.head(it), Head::Hole(_));
            let base = self.numeral(self.kid(p, 0))?.clone();
            let bound = matches!(self.head(t), Head::Var(..)) && !self.node(t).of_the_text;
            let came_to = (it.lemma).and_then(|lemma| self.evaluated(lemma, &it.way, p, t));
            let declared = crate::fields::declared_record(self.tc.m, ty);
            let field = |(q, &label)| {
            let fits = match top {
            let forms = match it.spelled.1.len() == SPELLED || it.spelled.0.contains(&p) {
            let further = (q, u) != (p, far.unwrap_or(t)) && (far.is_none() || !self.alike(u, t));
            let holes = self.node(p).holes;
            let it = known
            let its = self.top(u);
            let k = self.numeral_term(&exponent(&base, &power)?);
            let known = self.of_matching.tops.get(at.0 as usize).copied().flatten();
            let known = self.of_matching.written.get(&call).copied();
            let less = (!less.is_neg()).then(|| self.numeral_term(&less))?;
            let less = self.numeral(self.form(t)?)? - self.numeral(self.kid(p, 1))?;
            let mut all = Vec::new();
            let mut it = Fitting {
            let new = ty.tag() == Tag::Obj && self.of_matching.asked.insert(ty);
            let opens = bound || means.widest || self.fields(p).iter().all(bare);
            let own = s.tc.m.pi_dom(ty);
            let parts = self.fields(p).to_vec();
            let parts = Vec::from_iter(self.kids(u).iter().map(|&it| self.root_alike(it)));
            let parts = |n| self.kids(n).iter().map(|&it| self.root_alike(it));
            let power = self.numeral(self.form(t)?)?.clone();
            let record = match self.head(n) {
            let todo = Vec::from_iter(todo.iter().copied().chain([Task::At(p, u)]));
            let ty = (opens && self.is_added(t)).then(|| self.type_head(t))?;
            let ty = self.tc.m.replaced(lemma.args[at].ty, &by);
            let ty = self.type_head(t);
            let ty = self.type_of(t);
            let ty = self.type_of(t);
            let value = self.node(self.form((*way.get(at)?)?)?).val;
            let way = vec![None; (last - first) as usize + 1];
            let wide = self.how.means.wide;
            let x = s.tc.m.var(level as usize, own);
            lets,
            match all[..] {
            match known {
            means.wide.then_some(())?;
            most,
            most: 1,
            most: 1,
            return false;
            return false;
            return further.then(|| vec![Task::Below(q, u)]);
            return None;
            return Ok(());
            return Ok(false);
            return Ok(None);
            return Ok(Vec::new());
            return self.part_at(lemma, (p, ty), way);
            return self.ways_anew(p, t, t);
            return Some(parts.into_iter().zip(all).rev().map(field).collect());
            return Some(vec![Task::Below(self.kid(p, 0), less)]);
            return Some(vec![Task::Below(self.kid(p, 1), k)]);
            return Vec::new();
            s.read(v, ty)
            self.a_comparison(it)?;
            self.cut(Count::Ways);
            self.cx,
            self.fit(&mut it, vec![Task::At(call, term)])?;
            self.fit(it, todo)?;
            self.form(t).filter(|&it| self.is_a_written_type(it)),
            self.head(p),
            self.head(p),
            self.met.wants.one_proof = new && self.has_one_proof(ty);
            self.met.wants.wide = true;
            self.met.wants.wide = true;
            self.met.wants.widest |= !opens;
            self.of_matching
            self.of_matching.short |= came_to.is_none();
            self.of_matching.ways.1.insert(key, all.clone());
            self.tc
            self.tc.term_pi(ty)?
            self.toil(1 + (todo.len() + way.len()) as u64 / 4);
            self.toil(all.len() as u64 / 4);
            self.toil(u64::from(power.bits().min(1_024) / 4));
            self.type_of(self.kid(p, 1)),
            self.type_of(t).some()?,
            spelled: std::mem::take(&mut it.spelled),
            std::mem::replace(&mut self.terms.brought, brought),
            top = self.noted(at, Top(top.0, top.1 + 1));
            true => Err(Stop::Count(Count::Matches)),
            true => self.writings(p),
            Vec::new(),
            way,
            way: it.way.clone(),
            {
            {
            {
            |(&x, &k): (&N, &N)| matches!(self.head(x), Head::Hole(_)) && self.numeral(k).is_some();
            |s: &Self, way: &Way| Vec::from_iter(way.iter().map(|n| n.map(|n| s.root_alike(n))));
            || self.how.means.parts && self.operation(p) == Some(K::Add);
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            };
            };
            };
            };
        &mut self,
        &mut self,
        (call, term): (N, N),
        (code(self, p) || code(self, t)).then_some(())?;
        (it.spelled, it.branches, it.done) = (part.spelled, part.branches, part.done);
        (k, at) = (k + 1, &at * base);
        (lets, most): (Lets, usize),
        (means.wide && self.is_a_function(p) && self.is_a_function(t)).then_some(())?;
        (self.head(p) == Head::App && self.node(t).holes).then_some(())?;
        (self.holes_in(p).iter()).all(|hole| filled(hole.0).is_none_or(Option::is_some))
        (under.dst, under.stamp) = (cx.depth + 1, m.stamp());
        (x.wrapping_sub(it.first) as usize >= it.way.len()).then_some(())?;
        ) && !power
        ) {
        );
        );
        *all[n.0 as usize].insert(top)
        // (a function that is made here takes apart or builds no record with a private field)
        // (a part whose variables are all told tells nothing, so one way is enough)
        // (one variable, which each side has at its own type; its node has the term's)
        // (the term itself and the earliest, so that what a class gains does not feed the key forever)
        alike && self.is_added(a) && self.is_added(b) && self.join_if_they_convert(a, b)
        all
        all
        all
        all
        all.filter_map(hole).collect()
        class.sort_unstable_by_key(|&it| (it != first, it));
        else {
        else {
        false
        for &(mut call) in from {
        for &(p, u) in all {
        for (level, n) in holes {
        for at in way.into_iter().rev() {
        for call in self.on_the_way(&calls) {
        for k in 0..it.later.len() {
        for n in self.over_holes(&[t]) {
        for term in terms {
        for u in class {
        from: Way,
        holes.sort_unstable();
        if !(added && self.of_one_value(a, b) && new(self)) {
        if !all.contains(&t) && self.top(p) == self.top(t) {
        if !self.met.wants.one_proof && self.is_added(t) {
        if !self.node(x).holes || matches!(self.head(x), Head::Hole(_)) {
        if all.len() <= n.0 as usize {
        if it.deep == DEEP {
        if it.deep == DEEP {
        if it.found.iter().all(|had| roots(self, had) != new) {
        if let (Head::App, Some(ty)) = (
        if let Head::Rec(labels) = self.head(p) {
        if means.parts && self.operation(p) == Some(K::Add) {
        if part.found.is_empty() {
        if self.instances.stage.0 >= 5 && self.operation(p) == Some(K::Pow) {
        if self.is_alone(t) || self.form(t).is_some_and(|it| self.is_a_written_type(it)) {
        if self.is_empty(t) {
        if self.takes_a_field(p) {
        if std::mem::replace(&mut kept.0, self.changes) != self.changes {
        if unread(self, p) || far.is_some() {
        it: &mut Fitting,
        k < 64 && matches!(self.head(f), Head::Const(..)) && self.tc.in_brackets(self.shown(f), k)
        last.is_some_and(|n| matches!(self.head(n), Head::Hole(_)))
        lemma: &Lemma,
        let (cx, dom, ty) = (
        let (dom, _) = {
        let (first, lemma, way) = (lemma.first, Some(lemma), from);
        let (found, spelled) = (it.found.len(), it.spelled.1.len());
        let (Head::Hole(_), Head::Hole(x)) = (self.head(self.kid(p, 0)), self.head(self.kid(p, 1)))
        let (key, kept) = ((p, self.root_alike(t)), &mut self.of_matching.ways);
        let (level, x) = self.tc.rigid(dom);
        let (mut all, mut had) = (Vec::new(), Vec::<Vec<N>>::new());
        let (mut all, outer) = (
        let (mut by, mut holes) = (Vec::<(Val, Val)>::new(), self.holes_in(p));
        let (mut way, mut at) = (Vec::new(), n);
        let (Some(&first), Some(&last), Head::Hole(own)) =
        let (top, mut applied) = (self.top(p), Map::default());
        let (v, dom) = (self.shown(t), quoted(self.tc.m, cx, dom, Val::NONE)?);
        let (v, ty) = (self.tc.m.replaced(self.shown(p), &by), self.type_of(t));
        let (way, later, done) = (it.way.clone(), it.later.len(), it.done.1.len());
        let (x, mut f) = (self.kid(p, 1), p);
        let [f, ty] = [f, ty].map(|it| m.eval_in(cx.env, it));
        let [own, met] = both.map(|it| crate::fields::declared_record(self.tc.m, it));
        let added = self.is_added(a) && self.is_added(b);
        let alike = match (self.head(a), self.head(b)) {
        let all = &mut self.of_matching.tops;
        let all = self.over_holes(&[p]).into_iter();
        let arg = lemma.and_then(|it| Some(&it.args[self.place(it, hole)?]));
        let at_x = |s: &mut Self, f: N| {
        let before = self.used.matches / 4;
        let body = m.read_at(&under, v, ty, cx.depth).ok()?;
        let both = [self.force(arg.ty), self.type_head(t)];
        let both = |s: &mut Self| Task::Below(at_x(s, p), at_x(s, t));
        let brought = Brought {
        let cod = m.read_at(&under, ty, Val::NONE, cx.depth).ok()?;
        let code = |s: &Self, n| matches!(s.head(n), Head::Code(Code::Lam, _));
        let done = part.done.1.len();
        let f = m.out().lams(1, body);
        let far = (self.class_alike(t).into_iter()).find(|&u| unread(self, u));
        let field = |&n: &N| matches!(self.head(n), Head::Proj(_)).then(|| self.kid(n, 0));
        let filled = |level: u32| it.way.get(level.wrapping_sub(it.first) as usize);
        let hole = |n| match self.head(n) {
        let idle = self.holes_in(all[0].0).into_iter().all(told);
        let k = self.top(p).1 as usize - 1;
        let last = std::iter::successors(field(&self.spine(p).0), field).last();
        let levels = Vec::from_iter(self.holes_in(call).into_iter().map(|it| it.0));
        let m = &mut *self.tc.m;
        let means = self.how.means;
        let more = 1 + it.way.len() as u64 / 64;
        let more = match self.how.means.wide || self.is_a_written_type(p) {
        let mut all = kept.1.get(&key).cloned().unwrap_or_else(|| {
        let mut all = Vec::<N>::new();
        let mut all = Vec::new();
        let mut class = self.class_alike(t);
        let mut it = Fitting {
        let mut it = Fitting {
        let mut part = Fitting {
        let mut top = loop {
        let mut under = Ren::own(cx);
        let new = roots(self, &it.way);
        let new = |s: &mut Self| s.instances.asked.insert((a, b, s.facts.all.len()));
        let power = self.instances.stage.0 >= 5 && self.operation(p) == Some(K::Pow)
        let roots =
        let Some(arg) = arg.filter(|it| it.in_brackets) else {
        let Some(calls) = self.terms.calls.get(&n).cloned() else {
        let t = self.form(t).unwrap_or(t);
        let terms = self.in_sight_at(top).to_vec();
        let told = |(x, _): (u32, N)| way.get(x.wrapping_sub(it.first) as usize) != Some(&None);
        let top = self.top(call);
        let ty = m.out().pi(Name(0), dom, cod);
        let unread = |s: &Self, n| matches!(s.head(n), Head::Unread(_));
        let value = |it| !matches!(self.head(it), Head::Code(..));
        let written =
        match (self.head(p), self.head(t)) {
        match self.used.matches > self.most(MATCHES) {
        matches!(
        matches!(self.head(n), Head::Code(Code::Pi | Code::RecTy, _))
        Ok(!it.found.is_empty())
        Ok(())
        Ok(())
        Ok(all)
        Ok(it.found)
        Ok(part.found.pop())
        Ok(self.follows_eq(a, b)?.map(|p| self.join(p)).is_some())
        own.is_some() && met.is_some() && own != met
        self.a_way_is_found(it)
        self.fit(&mut it, vec![Task::At(call, term)])?;
        self.fit(&mut it, vec![Task::Below(n, t)])?;
        self.has_steps()?;
        self.how.means.wide || self.instances.stage.0 >= 2
        self.is_a_number(a) && self.is_a_number(b) && self.value(a) == self.value(b)
        self.kids(p).iter().zip(self.kids(t)).any(written)
        self.met.wants.wide = true;
        self.probe();
        self.read(x, dom);
        self.terms.brought = outer;
        self.terms_among(terms, call, hole, most)
        self.toil((it.found.len() * (1 + it.way.len() / 8)) as u64);
        self.toil(1 + it.way.len() as u64 / 4);
        self.toil(1);
        self.toil(class.len() as u64 / 2);
        self.toil(self.used.matches / 4 - before);
        self.type_head(n).tag() == Tag::Pi
        self.used.matches += more;
        self.writings_by(n, None)
        Some(self.read(f, ty))
        Some(self.read(v, ty))
        Some(vec![self.at_a_look(A_READING, both)?])
        Symbol::Head(match self.head(n) {
        top
        true
        under.extra.level(x, cx.depth);
        Vec::from_iter([p].into_iter().chain(more))
        while (self.head(p), self.head(t)) == (Head::App, Head::App) {
        while let Some(task) = todo.pop() {
        while self.head(f) == Head::App {
        work(self, &mut part)?;
        work: impl FnOnce(&mut Self, &mut Fitting) -> Try,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if !last && self.is_leaned_on(p, 1) {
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
    (at == *power).then(|| Int::from(k))
    (base.bits() > 1 && power.bits() <= 1_024).then_some(())?;
    ) -> Try<Option<Way>> {
    ) -> Try<Vec<Way>> {
    /// A field of a variable of the lemma, perhaps applied, which computes once a record stands for the variable.
    /// a number with no variable, at one that is equal to it at the values
    /// a part could not be evaluated
    /// A part of a key and its writings: those of a written type at once, since its name may show what the type has dropped, and
    /// a part that need not fit did not
    /// a type, or an argument that a type or a look-up tells, which need not fit
    /// A variable in `⦃ ⦄` has met an instance of another record type, and is left to the look-up.
    /// a variable that an earlier call of the key has told, at any number
    /// a variable that occurs twice, at two numbers that are equal at the values
    /// a variable that occurs twice, at two numbers whose equation follows, if the key is tried ahead of its stage
    /// against any term that is alike
    /// against the term as it is written
    /// For a variable of the lemma that is applied to the variable at which two functions are compared: the term as a function
    /// Goes through the tasks, the last first. Where a part has several ways, each is followed to its end.
    /// how many parts with several ways stand around
    /// it fits itself alone
    /// Its *writings*: the calls that have computed to the term, as they are written.
    /// Joins two numbers whose equation follows.
    /// Joins two writings of one type or function.
    /// later one.
    /// of that.
    /// Other text reads the value that the call gives, and a variable in the key's λ meets a numeral that is written in the term's λ.
    /// parts that are compared once the holes are filled, by evaluating them
    /// parts whose writings have been gone into, lest one hold the part again
    /// the answers of `ways_for`, by part and class, with the count of changes at which they hold
    /// The calls, and those to which they unfold.
    /// The first way in which a part fits by itself.
    /// The holes in the term, each once, with its level.
    /// the level of the first hole, and the lemma whose arguments the holes are
    /// the others under `Means::wide`.
    /// The same, where it fits one of these.
    /// The terms alike to `t` that have the top of `p`, one for each choice of parts.
    /// The terms, the earliest first and no two alike, that stand for the hole where the call fits a term in sight.
    /// the types that were asked whether they have one proof
    /// The ways, no more than `most`, in which the call fits the term as it is written, each an extension of `from`.
    /// The writings whose definitions are among `names`.
    /// Under no more applications than `p` has, the function of `t` is alike to one with the top that `p` has there.
    /// under which all numerals are filed
    /// What is left where no term of the class has the part's head.
    /// What the part comes to at the known forms of its variables' terms, at the type of `t`.
    /// Whether a term with no hole, which need not be in the graph, fits `t`.
    /// Whether keys fit more terms than at first.
    /// Whether the argument of the application is built over variables, and stands in `⦃ ⦄` or, under `Means::wide`, in the type of a
    /// Whether the heads agree. The parts are put on the list so that the first is taken first.
    asked: Set<Val>,
    At(N, N),
    Below(N, N),
    branches: u32,
    deep: u32,
    done: (Set<(N, N)>, Vec<(N, N)>),
    first: u32,
    fn a_comparison(&mut self, it: &Fitting) -> Try {
    fn a_late_way(&mut self, p: N, t: N) -> Option<Vec<Task>> {
    fn a_way_is_found(&mut self, it: &mut Fitting) -> Try {
    fn applies_an_equal(&mut self, mut p: N, mut t: N) -> bool {
    fn are_one_number(&mut self, a: N, b: N) -> Try<bool> {
    fn are_one_type(&mut self, a: N, b: N) -> bool {
    fn as_a_function(&mut self, it: &Fitting, p: N, t: N) -> Option<N> {
    fn evaluated(&mut self, lemma: &Lemma, way: &Way, p: N, t: N) -> Option<N> {
    fn fit(&mut self, it: &mut Fitting, mut todo: Vec<Task>) -> Try {
    fn fit_apart(
    fn fit_each(&mut self, it: &mut Fitting, todo: &[Task], all: &[(N, N)]) -> Try {
    fn fit_the_top(&mut self, p: N, t: N, todo: &mut Vec<Task>) -> bool {
    fn is_a_function(&mut self, n: N) -> bool {
    fn is_a_written_type(&self, n: N) -> bool {
    fn is_another_class(&mut self, lemma: Option<&Lemma>, hole: N, t: N) -> bool {
    fn is_filled(&mut self, it: &Fitting, p: N) -> bool {
    fn is_like(&mut self, n: N, t: N) -> Try<bool> {
    fn is_told_otherwise(&mut self, p: N, last: bool) -> bool {
    fn may_evaluate(&self, p: N, t: N) -> bool {
    fn noted(&mut self, n: N, top: Top) -> Top {
    fn symbol(&mut self, n: N) -> Symbol {
    fn takes_a_field(&self, p: N) -> bool {
    fn ways_anew(&mut self, p: N, t: N, first: N) -> Vec<N> {
    fn ways_for(&mut self, p: N, t: N) -> Vec<N> {
    fn would_take_a_written_numeral(&mut self, p: N, t: N) -> bool {
    found: Vec<Way>,
    Head(Head),
    Itself(N),
    later: Vec<(N, N)>,
    lemma: Option<&'l Lemma>,
    let (mut k, mut at) = (0, Int::ONE);
    lets: Lets,
    Match(Tm),
    most: usize,
    Numeral,
    pub closed: bool,
    pub fn fits(
    pub fn forms_of_a_part(&mut self, p: N) -> Vec<N> {
    pub fn holes_in(&mut self, p: N) -> Vec<(u32, N)> {
    pub fn of_one_value(&mut self, a: N, b: N) -> bool {
    pub fn on_the_way(&mut self, from: &[Val]) -> Vec<Val> {
    pub fn terms_among(&mut self, terms: Vec<N>, call: N, hole: N, most: usize) -> Try<Vec<N>> {
    pub fn terms_for(&mut self, call: N, hole: N, most: usize) -> Try<Vec<N>> {
    pub fn top(&mut self, n: N) -> Top {
    pub fn writings(&mut self, n: N) -> Vec<N> {
    pub fn writings_by(&mut self, n: N, names: Option<&Set<u32>>) -> Vec<N> {
    pub follows: bool,
    pub loose: bool,
    pub short: bool,
    pub told: bool,
    pub twice: bool,
    pub(super) fn fits_late(&self) -> bool {
    spelled: (Set<N>, Vec<N>),
    tops: Vec<Option<Top>>,
    Type(N, N),
    way: Way,
    ways: (u64, Map<(N, N), Vec<N>>),
    while at < *power {
    written: Map<Val, Option<N>>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! How a call of a key fits a term: at its top as the term is written, and below that up to terms that are alike.
/// A head, whatever its levels.
/// A part of a key from this height on may be shared, so it is compared with a class once.
/// For each argument of the lemma, the term that stands for it.
/// For one call at one term: how many choices among alike terms are gone into.
/// How far a call that has computed to a term is unfolded.
/// How many parts with several ways are gone into, one under the other.
/// The `k` at which `base ^ k` is `power`, if that has 1,024 bits at most.
/// The count of comparisons in a search.
/// The head under all applications, and how many these are.
/// The most parts that are fitted by their writings along one way.
/// The most ways that are sought for one part of a key at one term.
/// The steps in which a call's arguments, or a function at a new variable, are read.
/// What a late key lets pass.
const A_READING: u64 = 30_000;
const BRANCHES: u32 = 128;
const DEEP: u32 = 400;
const MATCHES: u64 = 12_000_000;
const SPELLED: usize = 64;
const TALL: u32 = 6;
const UNFOLDINGS: usize = 8;
enum Task {
impl Search<'_, '_, '_> {
pub const WAYS: usize = 16;
pub enum Symbol {
pub fn exponent(base: &Int, power: &Int) -> Option<Int> {
pub struct Kept {
pub struct Lets {
pub struct Top(pub Symbol, pub u32);
pub type Way = Vec<Option<N>>;
struct Fitting<'l> {
use antt_values::{Level, Levels, Map, Name, Ren, Set, Tag, Tm, Val, View};
use crate::int::Int;
use crate::omega::kit::K;
use crate::tc::within;
use super::keys::Lemma;
use super::read::quoted;
use super::terms::{Brought, Code, Head, N};
use super::told::Count;
use super::told::OrBroken;
use super::{Search, Stop, Try};
}
}
}
}
}
}
}
