











































                        .filter(|&j| j < k || !is[j])
                        .map(|j| (group[j], group[k])),
                        self.sought.with_code.push((it.0, Some(root)), n);
                        || few && self.built_otherwise(it, n)
                    && [x, y].iter().all(|&it| self.is_a_number(it))
                    && matches!(self.shut(it), Some(Gap::Record(_) | Gap::Flat(_))) =>
                    && self.value(x) == self.value(y)
                    .filter(|&j| !self.same(group[j], group[k]))
                    .take(most);
                    false => self.cut(Count::Pairs),
                    groups.resize_with(groups.len().max(at + 1), Vec::new);
                    groups[at].push(n);
                    if !self.sought.with_code.get(&(it.0, Some(root))).contains(&n) {
                    its.push(n);
                    let at = *place.entry(f).or_insert(groups.len());
                    others
                    return Ok(true);
                    return Ok(true);
                    return self.close_the_gap(Gap::Numbers(x, y));
                    return true;
                    self.alike(last(it), last(n)) && !self.same(last(it), last(n))
                    self.join(path);
                    self.join(path);
                    self.of_sought.equal.insert((a, b), path);
                    self.sought.beside_code.push(self.root(part), it);
                    self.toil(1 + self.sought.with_code.get(&(it.0, Some(root))).len() as u64 / 16);
                    todo.extend(self.fields(form))
                    true => _ = self.show(gap),
                    }
                && let Some(found) = self.gaps_between_calls(pair, calls - 1)
                && self.close_the_gap(gap)?
                && self.close_the_gaps(found)?
                && self.close_the_gaps(found)?
                && self.compared_whole(n, &parts).contains(&true);
                && self.gaps(pair, calls, &mut Left { met, most }, &mut found)
                (head, N(0), args)
                (head, self.root(f), args),
                (Head::App, Some(self.root(f)), args)
                (self.gaps_between_calls(it, calls - 1)).is_some_and(|it| !it.is_empty())
                );
                .class(n)
                .filter(|_| wanted.as_ref().is_none_or(|it| it.contains(&f)))
                .filter_map(|it| Some((self.function_of(it)?, it)));
                .into_iter()
                .iter()
                .max(OTHERS as u64)
                .min(others.len() as u64) as usize;
                .most(OTHERS as u64)
                // (a call stands for another of its class, unless their last parts have two types, or, among the first few, other
                // (a far pair may close all cases at once)
                // constructors build their parts)
                [Some(Head::Con(c)), Some(Head::Con(d))] if c != d => return true,
                _ => todo.extend(self.like_fields(x, y).into_iter().flatten()),
                _ => {}
                _ if self.same(x, y) => {}
                all.extend(
                break;
                break;
                continue;
                continue;
                f
                for n in self.sought.with_code.get(&(it.0, Some(gone))).to_vec() {
                for part in parts.into_iter().chain(f) {
                found.push(Gap::OverProofs(x, self.form(b).expect("a value")));
                had.entry(self.function_of(ty)).or_default().push(ty);
                Head::App | Head::Elim(_) | Head::Data(..) | Head::Record(..)
                if !far || self.a_join_asks().is_some() {
                if !self.same(x, y)
                if its.iter().all(across) {
                if let Some(path) = found {
                let (f, args) = self.spine(n);
                let across = |&it: &N| {
                let few = head == Head::App && its.len() < BUILT_OTHERWISE;
                let it = (head, f.or(on));
                let its: &mut Vec<N> = met.entry((f, self.root(n))).or_default();
                let k = place.next().expect("a place");
                let last = |it: N| self.kids(it).last().copied().unwrap_or(it);
                let on = matches!(head, Head::Elim(_)).then(|| self.root(parts[0]));
                let others = (0..group.len())
                let path = self.converts(n, read);
                let read = self.read_on(n);
                let ty = self.type_term(fact);
                looked += 1;
                match self.sought.opened.0 < self.most(PAIRS) {
                met: Map::default(),
                more = true;
                more = true;
                most,
                moved.extend(self.sought.beside_code.get(&root));
                moved.push(it);
                moved.push(it);
                None => Split::Equal(a, b),
                None if !self.is_a_number(it)
                Ok(false)
                Ok(found.is_some())
                return Ok(self.join_over_proofs(a, b).is_some());
                return Ok(true);
                return Ok(true);
                return Ok(true);
                return true;
                self.alike(u, v) || self.have_one_type(x, k, u, v) || !self.may_be_a_proof(u)
                self.cut(Count::Comparisons);
                self.cut(Count::Comparisons);
                self.head(n),
                self.join(path);
                self.join(path);
                self.met.proofs_apart = true;
                self.see(read);
                self.sought.beside_code.push(root, it);
                self.sought.called.insert(f);
                self.sought.calls.get(&(head, f, args)),
                self.sought.calls.push(f, n);
                self.sought.functions.insert(it);
                self.sought.unread.push(n);
                self.sought.with_code.push(it, n);
                self.toil(0);
                self.toil(2);
                Some((head, N(0), 0))
                Some(form) if matches!(self.head(form), Head::Con(_) | Head::Rec(_)) => {
                Some(path) => {
                true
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
                };
            && self.serves_here(path)
            (h.finish(), each.iter().any(|it| it.1))
            (n, args) = (self.kid(n, 0), args + 1);
            (Vec::<Vec<N>>::new(), Map::default(), Map::default());
            );
            );
            _ => false,
            _ => None,
            _ => return false,
            _ => return self.is_flat(n).then_some(Gap::Flat(n)),
            _ => true,
            each.hash(&mut h);
            Err(_) => Ok(false),
            Err(Stop::Count(_)) => {
            Err(Stop::Count(Count::Steps)) if ground => Err(Stop::Count(Count::Steps)),
            false => AT_VARIABLES.min(ALL_AT_VARIABLES.saturating_sub(kept.spent)),
            false => self.shut(a).or_else(|| self.shut(b)),
            for &n in calls
            for (x, y) in (self.taken_apart(a).2.into_iter()).zip(self.taken_apart(b).2) {
            for it in self.sought.beside_code.get(&gone).to_vec() {
            for k in (0..group.len()).filter(|&k| is[k]) {
            found.push(Gap::Functions(a, b));
            found.push(Gap::Numbers(a, b));
            found.push(Gap::Proofs(path));
            found.truncate(had);
            Gap::Flat(n) => Split::Term(n),
            Gap::Flat(n) if self.waits_as_idle(n) => return Ok(false),
            Gap::Functions(a, b) => return self.at_new_variables(a, b),
            Gap::Numbers(a, b) => match self.follows_eq(a, b)? {
            Gap::OverProofs(a, b) => {
            Gap::Proofs(path) => {
            Gap::Record(n) => self.sought.shown.insert(n) && self.show_fields(n),
            Gap::Unread(_) | Gap::Record(_) => return Ok(self.show(it)),
            Gap::Unread(n) if self.sought.shown.insert(n) => {
            head => (head, None, self.kids(n).to_vec()),
            Head::App
            Head::App => Some((head, self.root(n), args)),
            Head::App => {
            Head::Code(Code::Cases | Code::Pi | Code::RecTy, _) => Some((head, N(0), 0)),
            Head::Elim(_) => Some((self.head(self.kid(n, 1)), N(0), 0)),
            Head::Op(_) | Head::Proj(_) | Head::Data(..) | Head::Record(..) | Head::Path => {
            if !matches!(self.says(fact), Says::Le(..) | Says::Eq(..) | Says::Data) {
            if !self.close_the_gap(gap)? {
            if (likely.into_iter()).any(|it| !self.same(it, n) && self.join_codes(it, n)) {
            if (parts.into_iter()).all(|it| self.gaps(it, calls - 1, left, found)) {
            if closed && moved && found.len() == had {
            if holds && !goes_on {
            if let Head::Unread(_) = self.head(n) {
            if let Some(&gap) = found.iter().find(shut)
            if let Some(f) = written(self, n).filter(|_| whole) {
            if let Some(gap @ (Gap::Unread(_) | Gap::Record(_))) = self.shut(n) {
            if others.iter().any(twin) {
            if self.a_join_asks().is_some() {
            if self.head(group[0]) == Head::App && self.type_head(group[0]).tag() == Tag::Pi {
            if serves(self, pair)
            if serves(self, pair)
            if stayed.insert(root) {
            left -= 1;
            left -= 1;
            Left {
            left.min(IN_VAIN.saturating_sub(self.of_sought.in_vain)),
            let (all, had, x) = (pairs.len(), found.len(), self.form(a).expect("a value"));
            let (calls, f) = (
            let (head, f, parts) = self.taken_apart(n);
            let (head, f, parts) = self.taken_apart(n);
            let (likely, cut) = (others[..most].to_vec(), most < others.len());
            let (mut found, met, most) = (Vec::new(), Map::default(), usize::MAX);
            let applied = |it| self.head(it) == Head::App && self.kid(it, 0) == n;
            let calls = self
            let closed = (pairs.into_iter()).all(|it| self.gaps(it, calls, left, found));
            let each = Vec::from_iter(self.kids(n).to_vec().into_iter().map(|it| self.outline(it)));
            let f = if head == Head::App {
            let fact = self.facts.all[k].says;
            let found = self.gaps_between_calls(pair, 0).unwrap_or_default();
            let goes_on = self.head(n) == Head::App && self.users_of(n).any(applied);
            let holds = !matches!(self.head(n), Head::Code(Code::Lam | Code::Cases, _))
            let is = Vec::from_iter(group.iter().map(|&n| chosen(self, n)));
            let like = like.map_or(&[][..], |it| it);
            let like = self.function_of(ty).and_then(|it| had.get(&Some(it)));
            let most = self
            let moved = pairs.len() < all;
            let mut all = self.pairs_of_calls(None, |s, n| !is_near(s, n)).into_iter();
            let mut h = antt_values::hash::Words::default();
            let mut place = 0..;
            let others = shapes.entry((head, f, Vec::from_iter(rest))).or_default();
            let pairs = self.side_by_side(a, b);
            let parts = (self.taken_apart(x).2.into_iter()).zip(self.taken_apart(y).2);
            let passed = all.any(|it| {
            let path = self.converts(a, b);
            let rest = (parts.iter().zip(whole)).map(|it| (!it.1).then(|| self.root_alike(*it.0)));
            let shut = |it: &&Gap| matches!(it, Gap::Record(_) | Gap::Flat(_));
            let twin = |&it: &N| self.same(it, n) && self.congruent(it, n);
            let whole = matches!(
            let whole = self.compared_whole(n, &parts);
            match [x, y].map(|n| self.form(n).map(|it| self.head(it))) {
            match self.form(it) {
            more = true;
            more |= self.join_a_like_outline(n);
            moved = self.sought.functions.all().to_vec();
            n = self.kid(n, 0);
            Ok(found) => {
            others.iter().any(|&it| self.same(it, n)),
            others.push(n);
            others[..others.len().min(OTHERS)].to_vec(),
            pairs.extend(like.iter().map(|&it| (it, ty)));
            pairs.retain(|&(u, v)| {
            return (0, true);
            return (pairs.into_iter()).all(|it| self.gaps(it, calls, left, found));
            return closed;
            return false;
            return false;
            return false;
            return known.or_broken(&self.broken) == Some(true);
            return known;
            return Ok(false);
            return Ok(false);
            return Ok(false);
            return Ok(false);
            return Ok(true);
            return Ok(true);
            return Ok(true);
            return self.join_if_so(a, b, true);
            return self.join_matches(a, b);
            return Some(Gap::Unread(it));
            return true;
            return true;
            return true;
            return true;
            s.at_a_new_variable(a, b, pi)
            s.sought.comparing.0 += 1;
            self.cut(Count::Comparisons);
            self.cut(Count::Comparisons);
            self.has_steps()?;
            self.has_steps()?;
            self.has_steps()?;
            self.head(n).hash(&mut h);
            self.is_code(it) || k < 64 && record(self, it) && self.tc.in_brackets(head, k)
            self.join(path);
            self.join(path);
            self.met.wants.more = passed;
            self.of_sought.in_vain += self.steps() - began;
            self.of_sought.spent += self.steps() - began;
            self.sought.joins.0 += 1;
            self.sought.outlined.push(whole.0, n);
            self.sought.seen.0 += 1;
            self.sought.seen_calls.0 += 1;
            self.sought.seen_unread.0 += 1;
            self.steps(),
            self.toil(1);
            self.toil(like.len() as u64 / 4);
            self.toil(parts.len() as u64);
            Split::Equal(a, b) => !self.same(a, b) && self.value(a) == self.value(b),
            Split::Term(n) => self.form(n).is_none(),
            true => None,
            true => u64::MAX,
            typed.is_some_and(|_| tc.m.conv_ty(depth, s, t) && tc.m.conv(depth, s, x, y))
            Vec::from_iter(calls.take(OTHERS))
            Vec::new(),
            View::Record(r, ..) => crate::fields::private_field(self.tc, r).is_none(),
            View::RecTy(..) => true,
            {
            {
            {
            {
            | Head::Con(_)
            | Head::Data(..)
            | Head::Proj(_) => self.outline(n),
            | Head::Rec(_)
            | Head::Record(..)
            |it: &Function| it.0 == Head::App || it.1.is_none_or(|on| self.form(on).is_none());
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if cut {
            } else {
            });
            });
            },
            },
            };
        !all.is_empty()
        &mut self,
        &mut self,
        (*self.sought.asked.get()).filter(|&it| match it {
        (a, b): (N, N),
        (parts.all(|it| self.gaps(it, calls, &mut left, &mut found))).then_some(found)
        (public && plain).then_some(Gap::Record(n))
        (self.of_sought.convert).insert((a, b, at_length), found);
        (self.says(goal.part) != Says::Empty).then_some(())?;
        );
        );
        );
        // (a comparison inside another concerns what the outer one has exposed)
        // (a try looks at the functions of what it has brought)
        // (where other arguments keep two calls apart, a key of both may still want their numbers known equal)
        /// how many comparisons at new variables are under way
        /// how many terms were in sight when functions at two arguments were last looked for
        /// pairs that the goal or a premise wants equal
        /// the `epoch` at which codes were last compared; how far the case had grown when two other means last looked (`has_grown`)
        /// the calls in sight by their functions as written, and how far the terms in sight have been gone through
        /// the terms in sight that hold code at any depth, by their outlines
        /// the terms in sight with a part that is `compared_whole`, by their functions
        /// these functions by the classes of their parts, and how far the joins and the terms in sight have been gone through
        all
        all && pairs.into_iter().all(|(x, y)| self.join_if_so(x, y, true))
        all.iter().for_each(|&n| _ = self.show(Gap::Unread(n)));
        all.take(OTHERS).collect()
        asked: Now<Option<Split>>,
        at_variables: Once<(N, N, u64)>,
        beside_code: Lists<N, Function>,
        called: Once<(Head, N, usize)>,
        calls: Lists<(Head, N, usize), N>,
        calls: u32,
        closed
        code(n) || self.form(n).is_some_and(code)
        comparing: Number,
        elements: Once<N>,
        false
        false
        for &(head, f, args) in self.sought.called.all() {
        for &pair in &pairs {
        for (a, b) in pairs.into_iter().filter(|_| due) {
        for (x, y) in self.like_calls(a, b).into_iter().filter(|_| calls > 0) {
        for gap in all {
        for group in groups.into_iter().filter(|it| it.len() > 1) {
        for k in (0..self.facts.all.len()).filter(|_| !none) {
        for n in [a, b] {
        for n in calls {
        for pair in self.pairs_of_calls(new, Self::holds_what_is_shut) {
        for pair in Vec::from_iter(wanted.chain(denied).chain(types)) {
        for ty in self.sought.elements.all().to_vec() {
        found
        found == Some(true)
        found.extend(shut);
        found: &mut Vec<Gap>,
        functions: Once<Function>,
        if !(known || joined) {
        if !ground && (self.sought.comparing.0 >= NESTED || steps == 0) {
        if !self.has_grown(2) {
        if !self.sought.at_variables.insert(key) || !self.one_type(s, t) {
        if !whole.1 || self.type_head(n).tag() == Tag::Pi {
        if applied { n } else { N(0) }
        if deep == 0 {
        if found != Some(true) {
        if found {
        if found.is_none() {
        if let Head::Code(..) | Head::Unknown(_) | Head::Unread(_) = self.head(n) {
        if let Head::Elim(_) = self.head(a) {
        if let Some(&known) = left.met.get(&classes) {
        if let Some(&known) = self.of_sought.convert.get(&(a, b, at_length)) {
        if let Some(it) = self.class(n).into_iter().find(unread) {
        if number && self.is_a_number(b) && self.value(a) == self.value(b) {
        if self.alike(a, b) {
        if self.ground && !(far || inner || self.met.wants.more) {
        if self.read_what_is_equated() {
        if std::mem::replace(&mut self.sought.looked_at[0].0, epoch) != epoch {
        if x == y {
        joined
        joins: Number,
        kept!(self.of_sought.outlines, n, {
        left.met.insert(classes, closed);
        left.met.insert(classes, false);
        left: &mut Left,
        let (began, deep, pi) = (self.steps(), self.sought.comparing.0, self.force(s));
        let (began, left) = (
        let (far, mut more) = (self.how.means.more, false);
        let (ground, kept) = (self.ground, &self.of_sought);
        let (head, mut args) = (self.head(n), 0);
        let (inner, near) = (self.sought.comparing.0 > 0, self.near(goal));
        let (known, others) = (
        let (mut all, most) = (Vec::new(), if self.ground { usize::MAX } else { OTHERS });
        let (mut found, mut left) = (
        let (mut groups, mut place, mut met) =
        let (mut moved, mut more) = (Vec::new(), false);
        let (mut todo, mut left) = (self.taken_apart(n).2, PARTS);
        let (mut todo, mut left) = (Vec::from_iter(xs.into_iter().zip(ys)), PARTS);
        let (s, t) = (self.type_of(a), self.type_of(b));
        let (s, t, depth) = (self.type_of(a), self.type_of(b), self.cx.depth as usize);
        let (v, ty) = (self.with_parts(a, &[(0, y)]), self.type_of(a));
        let (x, y) = (self.kid(a, 0), self.kid(b, 0));
        let (x, y) = (self.root(a), self.root(b));
        let (x, y) = (self.shown(a), self.shown(b));
        let (xs, ys) = (self.taken_apart(a).2, self.taken_apart(b).2);
        let [xs, ys] = [a, b].map(|n| {
        let all = !pairs.is_empty() && pairs.iter().all(|&(x, y)| self.convert(x, y, true));
        let all = (xs.iter()).flat_map(|x| ys.iter().filter(|y| x.0 == y.0).map(|y| (x.1, y.1)));
        let all = self.all_within(&tops);
        let all = Vec::from_iter(self.sought.unread.iter().copied().filter(equated));
        let applied = self.head(n) == Head::App;
        let at_length = at_length && self.of_sought.in_vain < IN_VAIN;
        let calls = if self.ground { u32::MAX } else { CALLS };
        let calls = moved.map(|it| self.sought.with_code.get(&it));
        let calls = Vec::from_iter(calls.filter(|it| it.len() > 1).flatten().copied());
        let classes = (self.root(a), self.root(b));
        let classes = near.as_ref().filter(|_| !far).map(|it| it.sorted());
        let closed = self.gaps_anew((a, b), calls, left, found);
        let code = |n| matches!(self.head(n), Head::Code(..) | Head::Unknown(_));
        let code = |s: &Self, n| s.form(n).unwrap_or(n);
        let denied = self.denied().iter().map(|it| (it.0, it.1));
        let done = self.a_try(steps, |s| {
        let due = !(more || inner || self.ground);
        let epoch = self.epoch();
        let equated = |&n: &N| !self.sought.shown.contains(&n) && self.class(n).len() > 1;
        let fields = self.tc.m.tele(ty, FIELDS);
        let found = (self.tc).a_look(if at_length { left.max(A_LOOK) } else { A_LOOK }, look);
        let found = self.convert(a, b, at_length);
        let had = found.len();
        let head = self.node(self.spine(n).0).val;
        let is_near = |s: &Self, n| near.as_ref().is_none_or(|it| it.contains(&s.root(n)));
        let joined = !known && others.into_iter().any(|it| self.join_if_so(it, n, true));
        let key = (x.min(y), x.max(y), self.epoch());
        let left = self.until.saturating_sub(self.steps()) / 2;
        let look = |tc: &mut crate::Tc| {
        let most = if self.ground { usize::MAX } else { PARTS };
        let moved = moved.filter(|&it| once.insert(it)).filter(waits);
        let moved = moved.iter().map(|it| (it.0, it.1.map(|n| self.root(n))));
        let moved = self.read_from(&[a, y], v, ty);
        let mut had = Map::<_, Vec<N>>::default();
        let mut looked = self.sought.called.all().len();
        let mut more = false;
        let mut once = Set::default();
        let mut pairs = Vec::new();
        let mut parts = (self.taken_apart(a).2.into_iter()).zip(self.taken_apart(b).2);
        let mut plain = || !self.tc.m.named_later(fields).contains(&true);
        let mut shapes = Map::<_, Vec<N>>::default();
        let mut stayed = Set::default();
        let new = (self.tries > 0).then(|| self.equal.seen[self.sought.two_at.at()..].to_vec());
        let none = self.sought.elements.all().is_empty();
        let now = (self.equal.seen.len() + self.equal.joined.len() + self.facts.all.len()) as u64;
        let now = now + self.epoch() + u64::from(self.premises.idle.0);
        let number = self.is_a_number(a);
        let of = classes.map(|all| Vec::from_iter(all.into_iter().flat_map(|n| self.class(n))));
        let others = self.sought.outlined.get(&whole.0);
        let pairs = (parts.into_iter().zip(self.taken_apart(b).2)).zip(whole);
        let pairs = pairs.filter(|&((x, y), whole)| whole && !self.same(x, y));
        let pairs = self.pairs_of_calls(of, |s, n| far || is_near(s, n));
        let pairs = Vec::from_iter(pairs.map(|((x, y), _)| (code(self, x), code(self, y))));
        let parts = self.taken_apart(a).2;
        let plain = self.ground || self.how.means.proofs || plain();
        let public = match self.view(ty) {
        let record = |s: &Self, it| matches!(s.form(it).map(|it| s.head(it)), Some(Head::Rec(_)));
        let serves = |s: &Self, (a, b)| !inner || is_near(s, a) && is_near(s, b);
        let shut = match number {
        let split = match it {
        let steps = match ground {
        let tops = self.terms_of(goal.part);
        let ty = self.type_head(n);
        let ty = self.type_term(it);
        let typed = s.some().zip(t.some());
        let types = self.types_to_join();
        let unread = |&it: &N| matches!(self.head(it), Head::Unread(_));
        let waits =
        let wanted = of.map(|all| Set::from_iter(all.iter().filter_map(|&n| self.function_of(n))));
        let wanted = self.sought.wanted.all().iter().copied();
        let whole = match self.head(n) {
        let whole = self.compared_whole(a, &parts);
        let whole = |(k, &it)| {
        let written = |s: &Self, n| s.function_of(n).map(|it| (it.0, s.spine_head(n), it.2));
        looked_at: [Number; 3],
        match done {
        match head {
        match it {
        match self.head(n) {
        mut chosen: impl FnMut(&mut Self, N) -> bool,
        of: Option<Vec<N>>,
        Ok(false)
        Ok(more)
        Ok(more)
        Ok(more)
        Ok(true)
        opened: Number,
        outlined: Lists<u64, N>,
        pairs
        parts.iter().enumerate().map(whole).collect()
        pub wanted: Once<(N, N)>,
        seen: Number,
        seen_calls: Number,
        seen_unread: Number,
        self.add(moved);
        self.face_to_face(a, b)
        self.follow()
        self.form(n).is_none().then_some(())?;
        self.join_if_so(a, b, false)
        self.join_if_so(moved, b, true)
        self.met.wants.proofs |= public && !plain && !self.call.for_search;
        self.premises_want_elements()?;
        self.probe();
        self.probe();
        self.show(Gap::Unread(n))
        self.sought.asked.set(Some(split));
        self.sought.elements.insert(ty);
        self.sought.opened.0 += 1;
        self.sought.two_at.0 = self.equal.seen.len() as u64;
        self.sought.wanted.insert((a, b));
        self.toil((PARTS - left) as u64);
        self.toil((xs.len() * ys.len()) as u64);
        self.toil(1);
        self.toil(all.len() as u64);
        self.toil(looked as u64);
        self.toil(moved.len() as u64);
        self.toil(others.len() as u64);
        self.toil(self.facts.all.len() as u64);
        self.toil(self.sought.unread.len() as u64);
        shown: Once<N>,
        shut.is_some()
        Some(all.into_iter().map(|n| self.root(n)).collect())
        std::mem::replace(&mut self.sought.looked_at[k].0, now) != now
        two_at: Number,
        unread: Stack<N>,
        while let Some(&(gone, root)) = self.equal.joined.get(self.sought.joins.at()) {
        while let Some(&n) = self.equal.seen.get(self.sought.seen.at()) {
        while let Some(&n) = self.equal.seen.get(self.sought.seen_calls.at()) {
        while let Some(&n) = self.equal.seen.get(self.sought.seen_unread.at()) {
        while let Some((x, y)) = todo.pop().filter(|_| left > 0) {
        while let Some(it) = todo.pop().filter(|_| left > 0) {
        while self.head(n) == Head::App {
        while self.head(n) == Head::App {
        with_code: Lists<Function, N>,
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
        } else if !number && let Some(path) = self.equal_proofs(a, b) {
        } else if !number && self.type_head(a).tag() == Tag::Pi {
        } else if !self.has_grown(1) {
        } else if !self.same(x, y) || self.is_leaned_on(a, 0) {
        } else if left.met.len() >= left.most {
        } else if let Some(&path) = self.of_sought.equal.get(&(a, b))
        } else if let Some(mut pairs) = self.like_fields(a, b) {
        } else if matches!(self.head(a), Head::Code(Code::Cases, _)) && self.head(a) == self.head(b)
        } else if self.join_if_they_convert(a, b) {
        })
        })
        });
        });
        };
        };
        };
        };
        };
        };
        };
    ) -> bool {
    ) -> Vec<(N, N)> {
    /// A call, a type or a value that differs from one in sight only in code, however deep that lies, is the same if the two convert.
    /// An element of this type is wanted, and none is at hand.
    /// At some place among the parts of the two calls stand values of two constructors.
    /// Calls of one function, one from each class: the first few.
    /// Cases have no type of their own, so the matches are compared, at one subject.
    /// Closes them up to the first that stays. Whether anything was added or asked.
    /// Compares by conversion the calls, types and values that differ only in code, in unfolded instances or in `Head::Unknown`.
    /// For each part: whether it is code, or an instance that has unfolded.
    /// for each term, its *outline*: a hash of its tree with all code left blank; and whether it holds code
    /// functions are looked at, if not all.
    /// functions that were proved equal at new variables
    /// Joins the parts of two terms of one shape that are `compared_whole`, if all convert.
    /// Joins two functions if they convert, or are proved equal at new arguments.
    /// One of its parts, through constructors and records, might be split on or opened.
    /// Opens both: a record shows its fields, and an unread value is read.
    /// or compared at new variables.
    /// Pairs each such type with the types of the same head that have an element.
    /// Pairs of calls in sight of one function that are not the same: each chosen call with the first few others. `of`: the terms whose
    /// Reads the unread values in sight that are known equal to another term.
    /// The classes of the terms in the goal; none if the goal is empty, to which all is near.
    /// The function under all applications; `N(0)` for a term that is no application.
    /// The head of a call, a type or a value, and its parts; an application's are all its arguments.
    /// The key by which calls of one function meet.
    /// The split that would let two terms be joined.
    /// two proofs of one proposition, with their path; two values whose proofs have types that move
    /// What would show the form of a term that has none.
    /// Where one function stands at two arguments, one of unknown form is split on or opened.
    /// Where two terms that are wanted equal, or two calls near the goal, differ only in some parts, these are joined, opened, split on
    /// Whether anything new was shown.
    /// Whether only gaps keep two terms apart; `found` gets them.
    /// Whether the case has grown, or idle splits have become due, since this was last asked by the means `k`.
    /// Whether two terms have one type and convert: within `A_LOOK`, or `at_length` on half the steps that are left, up to `IN_VAIN`.
    convert: Map<(N, N, bool), Option<bool>>,
    equal: Map<(N, N), P>,
    Flat(N),
    fn built_otherwise(&self, a: N, b: N) -> bool {
    fn close_the_gap(&mut self, it: Gap) -> Try<bool> {
    fn close_the_gaps(&mut self, all: Vec<Gap>) -> Try<bool> {
    fn compared_whole(&mut self, n: N, parts: &[N]) -> Vec<bool> {
    fn function_of(&self, mut n: N) -> Option<(Head, N, usize)> {
    fn gaps(&mut self, (a, b): (N, N), calls: u32, left: &mut Left, found: &mut Vec<Gap>) -> bool {
    fn gaps_anew(
    fn gaps_between_calls(&mut self, (a, b): (N, N), calls: u32) -> Option<Vec<Gap>> {
    fn has_grown(&mut self, k: usize) -> bool {
    fn holds_what_is_shut(&mut self, n: N) -> bool {
    fn join_a_like_outline(&mut self, n: N) -> bool {
    fn join_codes(&mut self, a: N, b: N) -> bool {
    fn join_if_so(&mut self, a: N, b: N, at_length: bool) -> bool {
    fn join_matches(&mut self, a: N, b: N) -> bool {
    fn like_calls(&mut self, a: N, b: N) -> Vec<(N, N)> {
    fn near(&mut self, goal: Goal) -> Option<Set<N>> {
    fn outline(&mut self, n: N) -> (u64, bool) {
    fn pairs_of_calls(
    fn show(&mut self, it: Gap) -> bool {
    fn shut(&mut self, n: N) -> Option<Gap> {
    fn spine_head(&self, mut n: N) -> N {
    fn taken_apart(&self, n: N) -> (Head, Option<N>, Vec<N>) {
    fn types_to_join(&mut self) -> Vec<(N, N)> {
    Functions(N, N),
    in_vain: u64,
    met: Map<(N, N), bool>,
    most: usize,
    Numbers(N, N),
    outlines: Map<N, (u64, bool)>,
    OverProofs(N, N),
    Proofs(P),
    pub fn a_join_asks(&mut self) -> Option<Split> {
    pub fn at_new_variables(&mut self, a: N, b: N) -> Try<bool> {
    pub fn compare_codes(&mut self) -> Try<bool> {
    pub fn convert(&mut self, a: N, b: N, at_length: bool) -> bool {
    pub fn face_to_face(&mut self, a: N, b: N) -> Try {
    pub fn is_code(&self, n: N) -> bool {
    pub fn join_across(&mut self, goal: Goal) -> Try<bool> {
    pub fn join_if_they_convert(&mut self, a: N, b: N) -> bool {
    pub fn read_what_is_equated(&mut self) -> bool {
    pub fn show_unread(&mut self, n: N) -> bool {
    pub fn two_arguments(&mut self) -> Try<bool> {
    pub fn wants_an_element(&mut self, it: St) {
    pub fn wants_equal(&mut self, a: N, b: N) -> Try {
    pub struct Sought {
    Record(N),
    spent: u64,
    Unread(N),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Equalities that are looked for: by conversion, and across the parts that keep two terms apart.
/// A head, and the class of the function that is applied or of the term that is matched on.
/// How many parts of two terms are gone through.
/// How many records and unread values are opened for equations that are wanted.
/// So many calls of one class are kept apart by the constructors in their arguments.
/// The pairs of classes that have been gone through, each with whether only gaps keep it apart, and the most there may be.
/// The steps of a comparison at new variables and of all these, and how deep they nest.
/// The steps of a conversion, and those that failed conversions may take before none is made at length.
/// Through how many nested calls two terms are compared.
/// What keeps two terms apart, and may be closed.
/// What lasts for the search.
/// With how many terms of its shape or head a term is compared.
const A_LOOK: u64 = 2_000;
const ALL_AT_VARIABLES: u64 = 100_000;
const AT_VARIABLES: u64 = 30_000;
const BUILT_OTHERWISE: usize = 16;
const CALLS: u32 = 4;
const IN_VAIN: u64 = 1_000_000;
const NESTED: u64 = 4;
const OTHERS: usize = 8;
const PAIRS: u64 = 200;
const PARTS: usize = 64;
enum Gap {
impl Search<'_, '_, '_> {
pub struct Kept {
struct Left {
type Function = (Head, Option<N>);
undone! {
use antt_values::cube::FIELDS;
use antt_values::{Map, Set, Tag, View};
use std::hash::{Hash, Hasher};
use super::proof::P;
use super::says::{Says, St};
use super::search::Goal;
use super::splits::Split;
use super::terms::{Code, Head, N};
use super::told::Count;
use super::told::OrBroken;
use super::trail::{Lists, Now, Number, Once, Stack, kept, undone};
use super::{Search, Stop, Try};
}
}
}
}
}
