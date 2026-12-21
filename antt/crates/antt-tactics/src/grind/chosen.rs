






































                            && self.head(a) == self.head(b) =>
                            (self.fields(a), self.fields(b), self.head(a))
                        && !args.iter().any(|&x| self.node(x).holes);
                        && found.is_none_or(|(_, _, was, _)| was && !order)
                        ([(a, b), (b, a)], false)
                        ([(x, y), (y, x)], false)
                        found = Some((x, by, order, below));
                        if let (&[x], &[y], Head::Con(_)) =
                        into.extend(self.kids(self.kid(head, 1)));
                    ..it
                    ..it.clone()
                    ..key(1, &calls)
                    ..key(6, &[first])
                    ..keys[0].clone()
                    .0
                    .find(|&n| within(&wanted, &self.shows(c, n).0))
                    .into_iter()
                    .map(|it| Key { stage: 5, ..it }),
                    .map(|n| key(3, &[n])),
                    .or(&BitSet::from_iter(settled.iter().map(|it| it.0 as usize)));
                    .shows(c, first)
                    // (a type that is a match is known by what it waits on and by the parts of its cases, unless it is applied to a variable)
                    // (values of a constructor with one field tell by that)
                    _ => continue,
                    all.1 = Bar::ALambda
                    at_the_greatest: true,
                    by_values: true,
                    continue;
                    if let Some(x) = x.filter(|_| within(&self.shows(c, by).0, &known))
                    if on.is_some() {
                    if self.fields(n).iter().any(|&it| self.node(it).holes) =>
                    into.push(on.unwrap_or(ty));
                    keys.extend(self.as_a_known_value(c).filter(|it| it.is[0].0 == side));
                    keys.push(key(1, &[value]));
                    known_equal: fixed,
                    late.is.push((side, value));
                    left = left.less(&shown);
                    let (head, args) = self.spine(ty);
                    let bare = |it| matches!(self.head(it), Head::Hole(_) | Head::Var(..));
                    let field = self.stated(field);
                    let on = on.filter(|&it| !bare(it));
                    let on = waits.then(|| self.kid(head, 0));
                    let ty = self.type_term(it);
                    let waits = matches!(self.head(head), Head::Elim(_))
                    let x = self.place(c.it, x).filter(|&x| !known.has(x));
                    Says::Eq(a, b)
                    Says::Eq(a, b) if first.is_some() || !(large(self, a) || large(self, b)) => {
                    Says::Le(a, b) if first.is_some() => ([(b, a), (a, b)], true),
                    self.terms_stated(field, 1, &mut all);
                    settled,
                    settled,
                    sides.extend(self.as_a_call(side).0.then_some(side));
                    stage: 2,
                    stage: 5,
                    stage: it.stage.max(2),
                    todo.extend(parts.into_iter().rev().map(|it| (it, None)));
                    todo.extend(taken.then_some((n, Some(met))));
                    Vec::from_iter(later.filter(|it| keys.iter().all(|had| had.calls != it.calls)));
                    {
                    {
                    }
                    }
                    }
                    }
                && keys.iter().all(|it| it.calls != [ty])
                && self.node(self.kid(head, 1)).holes
                && within(&c.wanted.clone(), &self.shows(&mut c, ty).0)
                (fixed, args)
                (taken, _) => {
                (true, false) => found.push(n),
                ..key(3, &[main])
                ..key(3, &it.calls)
                ..key(4, &calls)
                ..key(5, &calls)
                ..key(6, &[])
                ..key(stage, &it)
                .any(|&x| matches!(terms.node(x), Node::Lam(_, t) if terms.mentions(t, 0, 1))),
                .calls_in(&end, false, &mut |s, n| s.shows(c, n).1 < Bar::Far)
                .checked_sub(it.first)
                .copied();
                .filter(|&&n| matches!(self.head(n), Head::Con(_)) && self.node(n).holes);
                .filter(|&k| k < it.args.len()),
                .first()
                .iter()
                .map(|k| k as usize)
                .premises
                0,
                [&[self.kid(n, 0)], self.kids(self.kid(n, 1))].concat(),
                _ => false,
                _ => None,
                _ => {
                _ => {}
                _ => {}
                _ if apart => todo.extend(self.inner(it).iter().rev().map(|&p| (p, deep + 1))),
                _ if new && self.node(n).holes => todo.extend(self.as_a_call(n).1),
                all = (all.0.or(&its.0), if its.1 > all.1 { its.1 } else { all.1 });
                all.push(Key {
                args.splice(..0, self.as_a_call(f).1);
                by_values,
                by_values: true,
                by_values: true,
                by_values: true,
                by_values: true,
                calls.push(n);
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                false => Bar::Far,
                false => self.covering(c, &values, &left),
                false => self.early_keys(&mut c),
                for (below, (x, by)) in [true, false].into_iter().zip(sides) {
                for field in self.each_entry(head, FIELDS) {
                found.extend((met == before).then_some(n));
                Head::Code(Code::Lam, _)
                Head::Hole(_) if !new && self.is_a_number(n) => return true,
                Head::Hole(l) if l >= first => all.0.add((l - first) as usize),
                Head::Op(_) if n != call => {}
                Head::Unread(_) => all.1 = Bar::Unread,
                Head::Unread(_) if further.is_some() => all.1 = Bar::Far,
                heads.add(k);
                if !built(value) || built(side) || shown.is_empty() {
                if a == call && self.place(it, x).is_some() && self.spine(a).1.contains(&x) =>
                is,
                is: late.is.clone(),
                is: vec![(side, value)],
                its.1 < bar && !its.0.is_empty()
                Key {
                keys.extend(new.into_iter().map(|it| Key {
                keys.extend(self.as_a_known_value(c));
                keys.extend(self.looked_up(c, first.first()));
                keys.extend(within(&c.wanted, &told).then(|| Key {
                keys.push(at_the_greatest);
                keys.push(key(2, &[ty]));
                late.filter(|it| !it.is.is_empty())
                left = left.less(&self.shows(c, n).0);
                left = left.less(&shown);
                let (f, mut args) = self.spine(n);
                let (sides, order) = match self.says(p) {
                let at_the_greatest = Key {
                let built = |n| matches!(self.head(n), Head::Con(_));
                let first = self.calls_in(&c.end.clone(), false, &mut |_, _| true);
                let fixed = !matches!(self.head(f), Head::Hole(_));
                let head = self.former(it);
                let its = s.shows(c, n);
                let later = self.by_the_rules(c, &stated, Bar::Far).into_iter();
                let new =
                let settled = self.settled(c, Some(first)).0;
                let shown = self.shows(c, value).0;
                let told = self
                met += 1;
                met += usize::from(found.contains(&n));
                met.extend([(a, b), (b, a)]);
                n = self.kid(n, 0);
                premises.extend(self.parts(p).iter());
                return (all, from_below);
                return false;
                return None;
                Says::Each => self.predicate(it) != Some(Predicate::OfFunctions),
                Says::Empty | Says::Cube | Says::ForAll => {}
                Says::Implies(..) | Says::Sum => true,
                Says::Le(a, b) if within(&self.shows(c, b).0, &shown) => self.at_the_edge(a, x, b),
                Says::Le(a, b) | Says::Eq(a, b) => into.extend([a, b]),
                settled,
                settled: vec![(default as u32, c.it.args[value].hole)],
                shown = shown.or(&its);
                Some(x)
                stated.iter().any(|&n| s.shows(c, n).1 == Bar::ALambda)
                then.push(n);
                true => Bar::ALambda,
                true => Some(Vec::new()),
                true => Vec::new(),
                true,
                wanted.remove(k);
                whole
                {
                || !(0..parts).all(|k| plain(self, k))
                || parts != self.kids(b).len()
                }
                }
                }
                }
                }
                }
                } else if all.is_empty() && within(&c.wanted, &shown) {
                } else if shown.meets(&left) {
                }));
                }));
                });
                },
                };
                };
            && any_node(terms, self.tc.m.text_in(ty), &mut Set::default(), hands);
            && late.is.iter().any(|it| self.shows(c, it.1).0.has(value))
            && let Some(calls) = self.covering(c, &sides, &left.less(&BitSet::from_iter([default])))
            (among.iter().copied()).find(|&n| within(wanted, &s.shows(c, n).0))
            (c.end, c.wanted) = (written.collect(), wanted);
            (fits && within(&c.wanted.clone(), &self.shows(c, value).0)).then(|| Key {
            ),
            );
            );
            );
            ..it
            ..it.clone()
            ..key(2, &calls)
            ..key(5, &calls)
            .covering(c, all, &left)
            .filter(|it| keys.iter().all(|had| had.calls != *it));
            .filter(|it| Some(it) != own.as_ref());
            .flatten();
            .or_else(unsettled)
            .then(|| self.covering(c, &end, &wanted))
            .then_some(())?;
            // (a call over enumerations alone does not count)
            _ => (false, Vec::new()),
            _ => false,
            _ => None,
            _ => None,
            _ => self.terms_stated(it, 1, &mut all),
            all.push((x as u32, by));
            bar < Bar::Far && !shown.is_empty() && within(&c.wanted, &shown)
            by_values: true,
            c.end = self.inside_the_end(it.end);
            c.wanted = wanted.less(&marked(it));
            c.wanted = whole.less(&marked(it));
            c.wanted = whole;
            calls,
            deeper.retain(|&n| self.top(n) == top && self.node(n).height > tall);
            end,
            end.push(self.type_term(it.end));
            false => (BitSet::default(), Bar::None),
            false => self.covering(c, &[&sides[..], all].concat(), &left),
            false => self.covering(c, &all, &left),
            for &p in &premises {
            for (side, value) in [(a, b), (b, a)] {
            for its in parts.iter().filter_map(|it| known.get(it)) {
            from_below |= order && below;
            Head::App => {
            Head::Con(_) | Head::Rec(_) => (false, self.fields(n).to_vec()),
            Head::Data(d, ..) => (d != self.kit.le.0, self.kids(n).to_vec()),
            Head::Elim(_) => (
            Head::Hole(l) => l
            Head::Op(_) => (self.summands(n).is_none(), self.kids(n).to_vec()),
            Head::Path => (false, self.kids(n)[1..].to_vec()),
            Head::Record(..) | Head::Const(..) => (true, self.kids(n).to_vec()),
            Head::Suc | Head::Proj(_) => (false, self.kids(n).to_vec()),
            if !its.iter().all(|k| self.is_an_enumeration(it.args[k].ty)) {
            if !keys.is_empty() {
            if (args.into_iter()).any(|x| !self.node(x).holes && self.is_a_number(x)) {
            if (it.variables()).any(|j| !it.args[j].a_type && it.args[j].names.has(k)) {
            if a == b || !met.insert((a, b)) {
            if bar == Bar::ALambda {
            if deep > CONNECTIVES || !seen.insert(it) {
            if from_below {
            if let Says::Eq(a, b) = self.says(p) {
            if let Some(before) = left {
            if let Some(first) = first.filter(|&n| had.iter().all(|it| it.calls != [n])) {
            if let Some(k) = head.filter(|&k| c.it.args[k].a_type && self.head(n) == Head::App) {
            if matches!(self.head(head), Head::Elim(_))
            if self.head(a) != self.head(b)
            if self.says(p) == Says::Each {
            if shown.meets(&left) && (leads || !plain) {
            if todo.len() > before {
            it,
            keys = self.by_the_rules(c, &stated, bar);
            keys = self.by_the_rules(c, &stated, Bar::Far);
            keys = self.innermost(c, &stated, 1);
            keys.extend(
            keys.extend(
            keys.extend(calls.map(|calls| Key {
            keys.extend(calls.map(|it| Key {
            keys.extend(far);
            keys.extend(fixed.map(|_| key(2, &calls)));
            keys.extend(more);
            keys.extend(more.into_iter().map(|it| Key { with, ..it }));
            keys.extend(self.covering(c, &stuck, &wanted).map(|it| key(5, &it)));
            keys.extend(self.innermost(c, &end, 6));
            keys.extend(self.read_after_a_write(c, main));
            keys.extend(self.repeats_a_number(main).then(|| Key {
            keys.extend(shorter.into_iter().chain(near));
            keys.insert(
            keys.insert(0, key(1, &[main]));
            keys.push(Key {
            keys.retain(|it| it.calls.len() < 2);
            known.add(x);
            known.insert(n, all);
            left -= u32::from(far);
            let (call, parts) = self.as_a_call(n);
            let (is, by_values) = (late.is.clone(), true);
            let (shorter, near) = (self.cut_short(&keys), self.near_numbers(&keys));
            let (shown, bar) = s.shows(c, n);
            let (top, tall) = (self.top(first), self.node(first).height);
            let alike = (shown.iter()).find(|&j| closed && ty(j) == ty(k));
            let all = self.calls_in(&stated, false, &mut |s, n| s.shows(c, n).1 < Bar::Far);
            let apart = match self.says(it) {
            let args = Vec::from_iter(it.calls.iter().flat_map(|&n| self.as_a_call(n).1));
            let bar = match it.listed && barred(self, c) {
            let barred = |s: &mut Self, c: &mut Choice| {
            let before = todo.len();
            let calls = calls.filter(|_| !is.is_empty());
            let calls = match left.is_empty() {
            let closed = it.args[k].names.is_empty() && !self.is_a_number(x);
            let edge = it.premises().find_map(|p| match self.says(p) {
            let end = c.end.clone();
            let far = far.filter(|it| keys.iter().all(|had| had.calls != it.calls));
            let far = matches!(self.head(n), Head::Unread(_)) && left > 0;
            let far = self.by_the_rules(c, &stated, Bar::Unread).into_iter();
            let far = Vec::from_iter(far.map(|it| Key { with, ..it }));
            let first = self
            let fits = matches!(self.head(value), Head::Con(_)) && !self.node(side).holes;
            let fixed = one.and_then(|one| self.fixed_by(it, one));
            let further = far.then(|| self.read_on(n)).filter(|&it| it != n);
            let head = self.place(c.it, self.spine(n).0);
            let head = self.spine(ty).0;
            let its = self.shows(c, n).0;
            let late = self.by_values(c, &all).into_iter();
            let leads = calls.is_empty() && !matches!(self.head(n), Head::Op(_));
            let more = match c.end.is_empty() {
            let more = Vec::from_iter(repeats.map(|it| Key {
            let mut all = (BitSet::default(), Bar::None);
            let mut deeper = all[end.len()..].to_vec();
            let mut found = None;
            let mut stuck = Vec::from_iter(stuck.into_iter().map(|p| self.type_term(p)));
            let mut ty = |j: usize| self.read(it.args[j].ty, Val::NONE);
            let new = met.insert(n);
            let open = |it: &&N| self.node(**it).holes && !known.contains_key(it);
            let parts = self.kids(a).len();
            let parts = Vec::from_iter(self.kids(n).iter().copied().chain(further));
            let plain = (shown.iter()).all(|k| self.is_an_enumeration(c.it.args[k].ty));
            let plain = |s: &mut Self, k| s.kid(a, k) == s.kid(b, k) || !s.is_leaned_on(a, k);
            let repeats = keys.iter().filter(|it| self.repeats_a_number(it.calls[0]));
            let Says::Eq(a, b) = self.says(p) else {
            let Says::Eq(side, value) = self.says(p) else {
            let settled = settled.clone();
            let shown = self.shows(c, n).0;
            let Some((x, by, order, below)) = found else {
            let stuck = Vec::from_iter(unmarked.filter_map(|it| it.premise).filter(whole));
            let ty = self.type_term(it.end);
            let unmarked = it.args.iter().filter(|it| !it.in_brackets);
            let values = c
            let values = Vec::from_iter(values.copied());
            let whole = c.wanted.clone();
            let whole = Vec::from_iter(it.premises().filter(|&p| self.says(p) == Says::ForAll));
            let whole = Vec::from_iter(whole.into_iter().map(|p| self.type_term(p)));
            let whole = |&p: &St| matches!(self.says(p), Says::Opaque | Says::Record);
            let with = With::WiderFits;
            let with = With::WiderFits;
            let written = (end.iter()).filter_map(|&n| self.writings(n).first().copied());
            let x = it.args[k].hole;
            match (call && takes(self, n), inner) {
            match self.head(n) {
            match self.head(n) {
            match self.says(it) {
            n
            Node::App(f, args) if !matches!(terms.node(f), Node::Elim(..)) => (args.iter())
            None => Default::default(),
            premises,
            return BitSet::default();
            return false;
            return keys;
            return keys;
            return None;
            return None;
            return None;
            return self.early_keys(&mut c);
            return self.keys_for_levels(&mut c);
            return Vec::new();
            s.calls_in(among, false, &mut |s, n| {
            Says::Eq(a, x) | Says::Eq(x, a)
            Says::Record => {
            self.owes(1);
            self.terms_stated(p, 0, &mut premises);
            self.toil(1);
            self.toil(1);
            self.toil(1);
            settled,
            settled.push((k as u32, edge.or(alike.map(|j| it.args[j].hole))?));
            showing(self, c, &deeper, &left)
            shown: Map::default(),
            Some(&first) => self.settled(c, Some(first)),
            stage: 4,
            stage: if none { it.stage } else { 5 },
            stuck.retain(|&n| self.as_a_call(n).0);
            then,
            todo.extend(parts.iter().filter(open));
            todo.extend(self.side_by_side(a, b));
            todo.pop();
            true => None,
            true => self.shown_in(n, c.it.first, &mut c.shown),
            true => Some(Vec::new()),
            wanted: wanted.clone(),
            while self.head(n) == Head::App && !self.node(self.kid(n, 1)).holes {
            writes_a_lambda,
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
            } else if !seen.insert(n) {
            } else if !self.node(n).holes {
            })
            })
            }));
            }));
            }));
            }));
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
        !met.is_empty()
        &mut self,
        (!self.is_a_number(it.args[a].hole)).then_some([a, b])
        (!then.is_empty()).then(|| Key {
        (a == main && matches!(self.head(f), Head::Elim(_)) && self.top(f) == self.top(g))
        (calls.len() > 1).then(|| Key {
        (d != x && of_d == of_x && idle && !self.is_a_number(it.args[d].hole)).then_some((d, x))
        (left.is_empty() && !calls.is_empty()).then_some(calls)
        (self.as_a_call(inner).0 && within(&c.wanted, &both)).then(|| key(2, &[inner, b]))
        (self.data_of(head)).is_some_and(|it| it.0.cons.iter().all(bare))
        (self.head(call) == Head::App).then_some(())?;
        (shown, if foreign { Bar::Unread } else { bar })
        ..Key::default()
        // (a match whose cases name a variable is known by these too)
        // (a predicate whose fields state no term is known by its name)
        // (a type variable is told by the type of a variable that has it)
        // (calls that have computed away are keys as they are written)
        // (else a key need not show the variables in `⦃ ⦄`)
        // (the calls that are to have the values go first; later they are made from what the others show)
        // (where both sides are in sight, congruence joins them)
        // (where the end holds at any default, the value itself serves as one; that brings the call into sight)
        all
        all
        all: &[N],
        c.it.premises().find_map(|p| {
        c.wanted = whole.less(&marked);
        c.wanted = whole;
        calls,
        false
        for &n in all {
        for &n in all {
        for (stage, calls) in [(3, own), (5, others)] {
        for it in keys.iter().filter(|it| it.stage == 1) {
        for k in c.wanted.less(&shown).iter() {
        for k in it.variables().filter(|&k| it.args[k].a_type) {
        for n in c.premises.clone() {
        for p in c.it.premises() {
        for p in c.it.premises().filter(|_| first.is_none()) {
        for p in it.premises() {
        for p in it.premises() {
        found
        if !it.listed {
        if !it.listed {
        if !self.tc.names_a_rigid(ty) {
        if end.is_empty() && self.predicate(it.end).is_some() {
        if had.is_empty() || left.is_empty() {
        if it.inside {
        if it.listed {
        if it.listed || it.args.iter().any(|it| it.in_brackets) {
        if it.variables().next().is_none() {
        if keys.is_empty() && c.wanted.meets(&marked(it)) {
        if keys.is_empty() && it.listed {
        if keys.is_empty() {
        if keys.iter().all(|it| it.is.is_empty()) {
        if keys.iter().any(|it| it.calls.len() > 1) && self.is_a_congruence(it) {
        if let Some((default, value)) = self.any_default(c.it)
        if let Some(calls) = one.map(|it| vec![it]).or(several) {
        if let Some(main) = showing(self, c, &end, &wanted) {
        if self.says(it.end) == Says::Opaque {
        if stated.iter().any(|&n| self.shows(c, n).1 == Bar::Far) {
        inner: bool,
        it.premises().find_map(|p| match self.says(p) {
        keys
        keys
        keys
        keys
        keys
        keys
        keys.extend(by_values.into_iter().map(|it| Key {
        keys.extend(last);
        keys.extend(late.map(|it| key(2, &it)));
        keys.extend(none.then(|| self.at_an_edge(c, &all)).flatten());
        keys.extend(none.then(|| self.by_applied_variables(c, &all)).flatten());
        keys.retain(|it| had.iter().all(|had| had.calls != it.calls));
        keys.retain(|it| it.calls[0] != first || !within(&whole, &c.shown[&first].0));
        known[&n].clone()
        let (a, b) = (self.place(it, a)?, self.place(it, b)?);
        let (d, x) = (self.place(it, self.kid(call, 1))?, self.place(it, x)?);
        let (end, all) = (calls(self, c, &of_the_end), calls(self, c, stated));
        let (end, last) = (c.end.clone(), self.last_keys(&mut c, &keys));
        let (f, g) = (self.spine(a).0, self.spine(b).0);
        let (it, mut all) = (held.unwrap_or(end), Vec::new());
        let (it, mut settled, mut shown) = (c.it, Vec::new(), BitSet::default());
        let (it, of_the_end) = (c.it, c.end.clone());
        let (it, stated) = (c.it, [&c.end[..], &c.premises].concat());
        let (mut end, mut premises) = (Vec::new(), Vec::new());
        let (mut found, mut met) = (Vec::new(), 0);
        let (mut keys, it, wanted) = (Vec::new(), c.it, c.wanted.clone());
        let (mut keys, mut late, mut left) = (Vec::new(), key(3, &[]), c.wanted.clone());
        let (mut known, mut all, mut from_below) = (shown.or(&types), Vec::new(), false);
        let (mut left, mut calls) = (wanted.clone(), Vec::new());
        let (mut then, mut left, mut heads) = (Vec::new(), c.wanted.clone(), BitSet::default());
        let (mut todo, mut left) = (vec![n], STRETCHES);
        let (mut todo, mut met) = (vec![(a, b)], Set::default());
        let (mut todo, mut met) = (vec![call], Set::default());
        let (mut todo, mut seen) = (vec![(it, deep)], Set::default());
        let (none, by_values) = (keys.is_empty(), self.by_values(c, &all));
        let (settled, from_below) = match end.first() {
        let (shown, bar) = match self.node(n).holes {
        let (Some(&first), true) = (first, some) else {
        let (ty, terms) = (self.force(it.ty), self.tc.m.terms);
        let [of_d, of_x] = [d, x].map(|k| self.read(it.args[k].ty, Val::NONE));
        let all = &mut |s: &mut Self, n| {
        let all = early.map(|it| (it, Vec::from_iter(it.calls.iter().map(|&n| short(n)))));
        let all = self.over_holes(&[&c.end[..], &c.premises].concat());
        let bar = if unfolded { Bar::None } else { bar };
        let bare = |it: &antt_values::globals::Con| it.fields.is_empty() && it.dims == 0;
        let both = self.shows(c, inner).0.or(&self.shows(c, b).0);
        let calls = self.calls_in(among, true, all);
        let calls = self.covering(c, all, &c.wanted.and(&shown))?;
        let calls = self.covering(c, all, &left.or(&heads))?;
        let calls = |s: &mut Self, c: &mut Choice, among: &[N]| {
        let deeper = end.first().and_then(|&first| {
        let early = keys.iter().filter(|it| it.stage == 1);
        let first = end.first().or_else(|| all.iter().find(shows));
        let first = showing(self, c, &end[..end.len().min(1)], &left);
        let foreign = shown.last().is_some_and(|k| k >= c.it.args.len());
        let hands = |it: Node| match it {
        let head = self.force(ty);
        let held = self.truncates(end).map(|it| self.stated(it.0));
        let idle = !it.premises().any(|p| named(self, p));
        let inner = self.kid(f, 0);
        let large = |s: &Self, n| s.numeral(n).is_some_and(|it| *it > Int::from(16));
        let late = two
        let left = wanted.less(&BitSet::from_iter(settled.iter().map(|it| it.0 as usize)));
        let left = wanted.less(&BitSet::from_iter(settled.iter().map(|it| it.0 as usize)));
        let marked = marked(c.it);
        let mut all = Vec::new();
        let mut c = Choice {
        let mut keys = self.early_keys(&mut c);
        let mut keys = self.innermost(c, &[first], 1);
        let mut keys = self.looked_up(c, first);
        let mut keys = Vec::new();
        let mut premises = Vec::from_iter(c.it.premises());
        let mut seen = Set::default();
        let mut sides = Vec::new();
        let mut todo = Vec::from_iter(all.iter().rev().map(|&n| (n, None)));
        let mut wanted = BitSet::from_iter(it.variables());
        let named = |&n: &N| matches!(self.head(n), Head::Const(..)) && self.node(n).holes;
        let named = |s: &mut Self, p| s.holes_of(s.ty(p), it.first).has(d);
        let one = deeper.or(first).or_else(|| showing(self, c, &all, &left));
        let others = self
        let own = match left.is_empty() {
        let Says::Eq(a, b) = self.says(c.it.end) else {
        let Says::Eq(a, b) = self.says(it.end) else {
        let Says::Eq(a, b) = self.says(it.end) else {
        let Says::Eq(call, x) = self.says(it.end) else {
        let settled = self.settled(c, None).0;
        let several = match one.is_some() {
        let short = |mut n: N| {
        let shorter = all.filter(|it| it.0.calls != it.1);
        let showing = |s: &mut Self, c: &mut Choice, among: &[N], wanted: &BitSet| {
        let shown = first.map(|it| self.shows(c, it).0).unwrap_or_default();
        let shows = |n: &&N| within(&unmarked, &self.shows(c, **n).0);
        let some = (c.it.args.iter()).any(|it| it.in_brackets && it.premise.is_none());
        let two = (end.len() == 2)
        let ty = self.read(ty, Val::NONE);
        let types = BitSet::from_iter(c.it.variables().filter(|&k| c.it.args[k].a_type));
        let unfolded = bar == Bar::ALambda && !c.writes_a_lambda;
        let unmarked = c.wanted.less(&marked(it));
        let unsettled = || (!settled.is_empty()).then(|| self.covering(c, &all, &wanted))?;
        let wanted = c.wanted.clone();
        let whole = std::mem::take(&mut c.wanted);
        let writes_a_lambda = ty.tag() == Tag::Pi
        loop {
        match self.head(n) {
        match self.head(n) {
        match self.says(it) {
        self.probe();
        self.shown_in(ty, first, &mut Map::default()).0
        self.terms_stated(it.end, 0, &mut end);
        stage,
        takes: &mut dyn FnMut(&mut Self, N) -> bool,
        Vec::from_iter(all.into_iter().filter(named).map(|it| key(1, &[it])))
        Vec::from_iter(calls.iter().rev().map(|&it| key(stage, &[it])))
        Vec::from_iter(shorter.map(|(it, calls)| Key {
        while let Some(&n) = todo.last() {
        while let Some((a, b)) = todo.pop().filter(|_| !met.is_empty()) {
        while let Some((it, deep)) = todo.pop() {
        while let Some((n, left)) = todo.pop() {
        while let Some(n) = todo.pop() {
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
        } else if (self.equated(it)).is_some_and(|two| within(&wanted, &BitSet::from_iter(two))) {
        })
        })
        })
        })
        }))
        }));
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
    ) -> Vec<N> {
    /// `h x x` or `h (g x) x`, with `x` a number.
    /// A late key: premises that apply a variable show the rest, once calls have told that variable.
    /// a value that stands far down
    /// Each innermost call that shows all that is wanted, the last first.
    /// For `get (set l i v) j ≡ get l j`: the inner call together with the right side.
    /// For a lemma with levels and no variable: each constant that stands at levels of the lemma's own.
    /// For a premise `norm x ≡ x` whose call is the key: the variable.
    /// For an end `f … d ≡ x` in which `d` and `x` are variables of one type, no numbers, and nothing else names `d`: their places.
    /// For an end `x ≡ y` between variables that are no numbers: their places.
    /// for each term, the arguments that stand in it, and what bars it
    /// For keys whose last arguments name no variable: the calls short of them.
    /// For keys with an argument that is a number and names no variable: the same keys, fitting where the values agree.
    /// From a premise `o ≡ some v` in which `o` names no variable: late, `o` comes into sight for its value.
    /// From premises `o ≡ some v`: the value, if no call names a variable; else calls that show the rest, where `o` is known to be
    /// Its end is an equation whose sides differ only where premises equate them.
    /// its text hands a function a λ that names its variable
    /// Leaves arguments in `⦃ ⦄` to the look-up: the innermost calls in `first` that show all others.
    /// such a value.
    /// The arguments that the type names, of a lemma whose holes begin at `first`.
    /// The calls in these terms that `takes` accepts, in the order of the text: the outermost, or with `inner` the innermost.
    /// The calls that are the first to show some wanted variable, if together they show all.
    /// The keys of a listed lemma, or of one with no other key, passing over calls that are barred by `bar` or more.
    /// The keys of stages 3, 5 and 6, for late means.
    /// The place of a bare variable among the lemma's arguments.
    /// The terms in the fields of a dependent record, or in what a truncation holds.
    /// the terms that the end states, and those that the premises state
    /// The terms that the statement compares or applies, as written.
    /// the variables that a key has to show
    /// The variables that the term shows, and its bar. A term that names a field of the lemma's end is barred.
    /// What premises tell of the variables that the first call does not show, and whether one is told by a bound from below.
    /// Where several calls leave a variable unshown: it is put at the edge of a bound from above, or at another variable of its type.
    /// Whether it is a call; and the parts in which further calls are sought.
    /// With no call: what equations tell, in fields of premises too, but for large numerals.
    a.less(b).is_empty()
    ALambda,
    BitSet::from_iter(it.variables().filter(|&k| it.args[k].in_brackets))
    end: Vec<N>,
    Far,
    fn any_default(&mut self, it: &Lemma) -> Option<(usize, usize)> {
    fn as_a_known_value(&mut self, c: &mut Choice) -> Option<Key> {
    fn at_an_edge(&mut self, c: &mut Choice, all: &[N]) -> Option<Key> {
    fn by_applied_variables(&mut self, c: &mut Choice, all: &[N]) -> Option<Key> {
    fn by_the_rules(&mut self, c: &mut Choice, stated: &[N], bar: Bar) -> Vec<Key> {
    fn by_values(&mut self, c: &mut Choice, all: &[N]) -> Vec<Key> {
    fn calls_in(
    fn covering(&mut self, c: &mut Choice, all: &[N], wanted: &BitSet) -> Option<Vec<N>> {
    fn cut_short(&self, keys: &[Key]) -> Vec<Key> {
    fn early_keys(&mut self, c: &mut Choice) -> Vec<Key> {
    fn fixed_by(&mut self, it: &Lemma, call: N) -> Option<N> {
    fn innermost(&mut self, c: &mut Choice, among: &[N], stage: u8) -> Vec<Key> {
    fn inside_the_end(&mut self, end: St) -> Vec<N> {
    fn is_a_congruence(&mut self, it: &Lemma) -> bool {
    fn is_an_enumeration(&mut self, ty: Val) -> bool {
    fn keys_for_levels(&mut self, c: &mut Choice) -> Vec<Key> {
    fn last_keys(&mut self, c: &mut Choice, had: &[Key]) -> Vec<Key> {
    fn looked_up(&mut self, c: &mut Choice, first: Option<&N>) -> Vec<Key> {
    fn near_numbers(&mut self, keys: &[Key]) -> Vec<Key> {
    fn read_after_a_write(&mut self, c: &mut Choice, main: N) -> Option<Key> {
    fn repeats_a_number(&mut self, call: N) -> bool {
    fn settled(&mut self, c: &mut Choice, first: Option<N>) -> (Vec<(u32, N)>, bool) {
    fn shown_in(&mut self, n: N, first: u32, known: &mut Map<N, (BitSet, Bar)>) -> (BitSet, Bar) {
    fn shows(&mut self, c: &mut Choice, n: N) -> (BitSet, Bar) {
    fn terms_stated(&mut self, it: St, deep: u32, into: &mut Vec<N>) {
    it: &'l Lemma,
    Key {
    let calls = calls.to_vec();
    None,
    premises: Vec<N>,
    pub(super) fn as_a_call(&self, n: N) -> (bool, Vec<N>) {
    pub(super) fn equated(&mut self, it: &Lemma) -> Option<[usize; 2]> {
    pub(super) fn holes_of(&mut self, ty: Val, first: u32) -> BitSet {
    pub(super) fn keys_of(&mut self, it: &Lemma) -> Vec<Key> {
    pub(super) fn place(&self, it: &Lemma, n: N) -> Option<usize> {
    shown: Map<N, (BitSet, Bar)>,
    Unread,
    wanted: BitSet,
    writes_a_lambda: bool,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq, PartialOrd)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The choice of a lemma's keys: the calls at which it is taken. A call *shows* the variables that stand in it.
/// A call under more connectives than this is not found.
/// A lemma while its keys are chosen.
/// How often an unread value in a lemma is read further.
/// The variables in `⦃ ⦄`.
/// What keeps a call from being a key, the weakest first.
const CONNECTIVES: u32 = 16;
const STRETCHES: u32 = 25;
enum Bar {
fn marked(it: &Lemma) -> BitSet {
fn within(a: &BitSet, b: &BitSet) -> bool {
impl Search<'_, '_, '_> {
pub fn key(stage: u8, calls: &[N]) -> Key {
struct Choice<'l> {
use antt_values::cube::FIELDS;
use antt_values::data::any_node;
use antt_values::{BitSet, Map, Node, Set, Tag, Val};
use crate::int::Int;
use super::keys::{Key, Lemma, With};
use super::says::{Predicate, Says, St};
use super::Search;
use super::terms::{Code, Head, N};
}
}
}
}
}
}
