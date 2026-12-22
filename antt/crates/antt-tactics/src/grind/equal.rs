










































































                        false => self.join_alike(self.kid(x, k), self.kid(y, k)),
                        true => self.by_a_field(x, y, k),
                    .map(|(k, (&u, &v))| (k, u, v)),
                    break;
                    match plain.binary_search(&k).is_ok() {
                    paths.retain(|it| !self.is_a_conversion(it.1));
                    return self.are_apart(x, y);
                    return self.are_apart(x, y);
                    return;
                    return;
                    self.add(it);
                    self.along(x, &paths, y)
                    self.does_it_clash(k);
                    self.file(user);
                    self.look_again(user);
                    self.toil(2);
                    todo.push(it);
                    todo.push(self.kid(n, k));
                    }
                (k, self.along(x, &paths, y))
                .into_iter()
                .map(|(k, u, v)| (k, u, v, self.lead((x, k, deep + 1), u, v, edge)));
                // The other stands for it only if their parts are the same too.
                _ => {
                all.followed.0 += 1;
                all.used.set(kid.0, all.uses.len() as u32);
                all.uses.push((n, all.used.get(kid.0)));
                both.filter(|it| it.1.0 != it.1.1)
                break;
                break;
                by.into_iter().flatten().map(part).collect()
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                differ.map(|(k, (&x, &y))| (k, x, y)).collect()
                ends: (x, y), why, ..
                for it in self.named_in_calls(n) {
                for k in 0..self.fields(x).len() {
                for k in self.equal.denials.get(&it).to_vec() {
                for user in Vec::from_iter(self.users_of(it)) {
                found = true;
                found = true;
                found = true;
                if !self.is(self.kid(n, k), SEEN) && self.counts(n, k) {
                if (self.kids(n).iter().zip(self.kids(other))).all(|(&x, &y)| self.same(x, y)) {
                if all.computed.0 > all.pause_at.0.max(PAUSE) {
                if c != d {
                if n.is_zero() {
                if other == n {
                if self.is(user, SEEN) {
                Led::Parts(all) => todo.extend(all.iter().map(|it| &it.3)),
                Led::Way(way) => into.extend(way.iter().map(|it| it.0)),
                let (kid, all) = (self.kid(n, k), &mut self.equal);
                let (x, y) = (self.kid(a, k), self.kid(b, k));
                let [a, b] = [x, y].map(|it| self.kids(it).first().copied().unwrap_or(less));
                let both = (0..).zip(self.kids(a).iter().zip(self.kids(b)));
                let differ = both.filter(|(_, (x, y))| x != y);
                let edge = all.followed.0 as u32 - 1;
                let forward = self.equal.edges[edge as usize].ends.0 == from;
                let it = self.trans(&steps);
                let less = self.numeral_term(&(&n - &Int::ONE));
                let moves = &self.tc.m.con_of(c).3.dependent;
                let mut paths = self.led(parts);
                let n = (self.numeral(x).or(self.numeral(y)).expect("a numeral")).clone();
                let new = self.kids(n).iter().filter(|&&it| !self.is(it, ADDED));
                let part = |(k, to): (u32, N)| (k, self.kid(a, k as usize), to);
                let path = self.converts(n, twin);
                let plain = (0..moves.len()).filter(|&k| !moves[k]);
                let plain = self.plain_fields(x);
                paths.push((k as u32, path));
                paths.retain(|it| !self.is_a_conversion(it.1));
                plain.for_each(|k| self.by_a_field(x, y, k));
                return Err(Stop::Count(Count::Terms));
                return it;
                return self.queue_join(other, n, Why::Parts);
                self.add(less);
                self.as_path(it, a, b)
                self.broken.at(Count::Terms);
                self.compute(n)?;
                self.convert(u, v, false).then_some(())?;
                self.equal.form.set(n.0, n.0 + 1);
                self.equal.looked_at.0 += 1;
                self.equal.moved.push(it);
                self.go_along(edge);
                self.has_steps()?;
                self.join(path);
                self.join(path);
                self.join_alike(other, n);
                self.queue_join(a, b, Why::Field(x, y, 0));
                self.queue_join(a, b, Why::Parts);
                self.queue_join(n, twin, Why::Given(path));
                steps.push(if forward { p } else { self.sym(p) });
                todo.extend(new.rev().map(|&it| (it, false)));
                todo.extend(open);
                todo.pop();
                todo.push((n, true));
                Vec::from_iter(pairs.map(|(k, u, v)| (k, u, v, self.lead((of, k, 0), u, v, edge))));
                Why::Field(..) => self.pf(Pf::Field(paths[0].1, paths[0].0), Of::Path(x, y)),
                Why::Given(p) => p,
                x == y || self.same(x, y) && !self.is_leaned_on(a, k)
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
            && (0..self.kids(a).len()).all(|k| {
            && x.iter().zip(y).all(|(&x, &y)| self.alike(x, y))
            && x.len() == y.len()
            (at, to) = (N(next), (at.0 + 1, was.1));
            (forms.iter().flatten()).all(|&it| matches!(self.head(it), Head::Code(Code::Lam, _)));
            (Head::Con(c), Head::Con(d)) if self.has_no_paths(c) => {
            (Head::Num(_), Head::Num(_)) => self.are_apart(x, y),
            (Head::Num(_), Head::Suc) | (Head::Suc, Head::Num(_)) => {
            (Head::Rec(_), Head::Rec(_)) => {
            (Head::Suc, Head::Suc) => self.by_a_field(x, y, 0),
            (other, at) = self.equal.files[k as usize];
            );
            [] => self.converts(a, b),
            [] if a == b => self.refl(a),
            _ => false,
            _ => return,
            _ => u8::from(self.node(n).val.tag() == antt_values::Tag::Lam),
            _ => {
            _ => {}
            _ if apart => self.unite(ends, edge),
            all.pause_at.0 = 2 * all.computed.0;
            at = N(next - 1);
            at = N(next - 1);
            ends: (a, b), why, ..
            false => Vec::new(),
            for it in self.equal.alike.unite(gone, stays) {
            for k in (0..self.kids(n).len()).rev() {
            for k in 0..self.kids(n).len() {
            for user in self.paid(self.users_of(it)) {
            from_a.push((edge, at));
            from_b.push((edge, at));
            Head::Code(..) => 1,
            Head::Data(..) | Head::Record(..) | Head::Path | Head::Type(_) => 1,
            Head::Num(_) => 2,
            Head::Suc | Head::Lit(_) | Head::Con(_) | Head::Rec(_) => 1,
            if !open.is_empty() {
            if !self.is_a_conversion(p) {
            if all.followed.at() < all.edges.len() {
            if edges.iter().all(|&it| it < edge) {
            if let Head::Code(Code::Lam, _) = self.head(n) {
            if let Some(twin) = self.twin(n).filter(|&it| self.is(it, ADDED)) {
            if other == n || !self.congruent(n, other) {
            if read.max(self.equal.seen.len() as u64 / 2) > self.most(TERMS) {
            if self.is(it, DENIED) {
            if self.is(n, ADDED) {
            if self.is(n, SEEN) {
            if self.proof_of(edge).is_some() {
            if self.rank(n) > 0 {
            if self.same(a, b) {
            if stays && !self.is_a_conversion(path) {
            it.edges(&mut edges);
            Led::Parts(parts) => {
            Led::Way(way) => (k, self.laid(x, y, &way)),
            let (a, b) = self.equal.alike.smaller_first(ends.0, ends.1);
            let (a, b) = self.equal.unsure[k];
            let (gone, stays) = (self.root_alike(a), self.root_alike(b));
            let (it, mut edges) = (Led::Parts(each.collect()), Vec::new());
            let (next, edge) = up(at).expect("terms that are the same");
            let all = &mut self.equal;
            let both = (0..).zip(self.kids(x).iter().zip(self.kids(y)));
            let code = |n| matches!(self.head(n), Head::Code(..) | Head::Unread(_));
            let differ = Vec::from_iter(
            let each = differ
            let Edge {
            let it = match why {
            let it = self.app(no, &[path], Of::Type(empty));
            let may = self.head(u) == self.head(v) || code(u) || code(v);
            let mut open = Vec::new();
            let mut paths = self.led(parts);
            let of = if let Why::Field(of, ..) = why { of } else { x };
            let other;
            let p = self.proof_of(edge).expect("proved");
            let pairs = self.rests_on(edge).into_iter();
            let parts =
            let path = (may || !stays).then(|| self.explain(u, v))?;
            let path = self.explain(a, b);
            let read = self.terms.counted / READ;
            let Some(next) = was.0.checked_sub(1) else {
            let stays = careful || self.is_leaned_on(a, k);
            let was = self.equal.up.get(at.0);
            marks[at.0 as usize] = *now;
            match it {
            open.retain(|&it| self.proof_of(it).is_none());
            parts.iter().for_each(|it| it.3.edges(&mut open));
            Pf::Along(_, paths, _) => paths.is_empty(),
            Pf::Refl(_) => true,
            rank[k] < rank[1 - k] || lams && rank[k] > 0 && it.clash().is_none()
            return Ok(false);
            return Vec::new();
            return Vec::new();
            return;
            return;
            self.add(n);
            self.becomes(n, ADDED);
            self.becomes(n, DENIED);
            self.becomes(n, SEEN);
            self.changes += 1;
            self.clashes(it, empty);
            self.equal.clash.set(Some((p, empty)));
            self.equal.denials.push(n, k);
            self.equal.edges[edge as usize].proof.set(Some(it));
            self.equal.followed.0 += 1;
            self.equal.form.set(stays.0, form.0 + 1);
            self.equal.joined_alike.push((gone, stays));
            self.equal.seen.push(n);
            self.equal.up.set(at.0, to);
            self.face(x, y);
            self.file(n);
            self.go_along(self.equal.followed.0 as u32 - 1);
            self.look_again(n);
            self.queue_join(a, b, Why::Field(x, y, k as u32));
            self.toil(1);
            self.toil(1);
            self.toil(1);
            self.toil(2 + self.kids(n).len() as u64);
            self.toil(2);
            true => self.class(stays),
            Why::Alike if apart => self.equal.unsure.push(ends),
            Why::Computes(by) => {
            Why::Field(x, y, k) => vec![(k, x, y)],
            Why::Given(_) | Why::Alike => Vec::new(),
            Why::Parts => {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } = self.equal.edges[edge as usize];
            } else if !ready {
            } else if !self.is_a_conversion(path) {
            } else if !self.recheck()? {
            } else if let Some(&n) = all.may_compute.get(all.looked_at.at()) {
            } else if let Some(path) = self.a_line(a, b)? {
            } else if let Some(path) = self.over_parts_that_convert(a, b) {
            } else if self.congruent(a, b) && self.plainly(a, b) {
            } else if self.plainly(other, n) {
            } else if self.same(n, other) {
            } else {
            })
            };
            };
        !(code && self.how.means.careful)
        &self.equal.denied
        (0..fields.len()).filter(plain).collect()
        (self.equal.filed).insert(print, self.equal.files.len() as u32);
        (self.kids(n).iter()).for_each(|&it| h.write_u32(self.root_alike(it).0));
        *now += 1;
        *self.equal.clash.get()
        // (the tree that goes is turned, so that it hangs by `a`)
        /// a proof of an empty type, and that type
        /// a ring through the class
        /// for a root: how many other terms its class has
        /// for a root: the term that shows the form of the class, plus one
        /// for a term: the next toward the root of its tree, plus one, and the edge to it
        /// for each join of two classes: the root that went, and the root that stayed
        /// how many joins and unsure pairs there were when these were last looked at
        /// how many terms computing has brought, and at how many it pauses, so that the goal is tested
        /// likewise, the terms filed under a fingerprint
        /// pairs that are alike, and were not the same when that was found
        /// terms that may compute by now, and how far these have been looked at
        /// the same for the classes of terms that are alike
        /// the terms in sight, in the order in which they came
        /// the terms of those classes that went
        /// the users of a term as a linked list: `used` has its last cell, counted from 1; a cell has a user and the cell before
        /// what is to be joined, and how far that has been done
        alike: Classes,
        all
        all
        all.iter().for_each(|it| self.root.set(it.0, stays.0 + 1));
        at = b;
        both.iter().all(|&(u, v)| self.same(u, v)).then_some(())?;
        data.cons.iter().all(|it| it.dims == 0)
        denials: Lists<N, u32>,
        denied: Stack<(N, N, P, Val)>,
        each.collect()
        edges: Stack<Edge>,
        filed: Table<u64, u32>,
        files: Stack<(N, u32)>,
        followed: Number,
        for &(edge, from) in way {
        for &it in woken.iter().chain(others) {
        for (k, (u, v)) in both.into_iter().enumerate().filter(|it| it.1.0 != it.1.1) {
        for it in all {
        for k in 0..self.equal.unsure.len() {
        for n in [a, b] {
        form: Row<u32>,
        from_a
        from_a.extend(from_b.into_iter().rev());
        from_a.truncate(meets.unwrap_or(from_a.len()));
        h.finish()
        if !self.alike(ends.0, ends.1) {
        if a != b {
        if a == b {
        if inner && deep < 64 && way.len() > 1 && self.congruent(x, y) && self.plainly(x, y) {
        if let [Some(x), Some(y)] = forms {
        if let Some(form) = forms[0].filter(|_| rank[0] > rank[1]) {
        if paused {
        if self.equal.clash.get().is_none() {
        if self.equal.unsure.is_empty() || self.equal.rechecked.0 == now {
        if self.is(n, ADDED) {
        if self.kids(n).is_empty() {
        if self.same(a, b) && self.clash().is_none() {
        if size(a) > size(b) { (b, a) } else { (a, b) }
        it.or_else(|| (self.rank(n) > 0).then_some(n))
        Led::Way(way)
        let (a, b) = (self.kid(x, k), self.kid(y, k));
        let (a, b) = self.ends_of(path);
        let (a, b) = self.equal.same.smaller_first(ends.0, ends.1);
        let (a, b, no, empty) = self.equal.denied[k as usize];
        let (all, terms) = (&mut self.equal, self.terms.len());
        let (careful, mut paths) = (matches!(self.head(a), Head::Code(..)), Vec::new());
        let (ends, proof) = ((a, b), Cell::new(None));
        let (gone, stays) = (self.root(a), self.root(b));
        let (mut at, mut to) = (a, (b.0 + 1, edge));
        let (mut from_a, mut from_b, mut at) = (Vec::new(), Vec::new(), a);
        let (path, empty) = (self.explain(x, y), self.kit.absurd);
        let (x, y) = (self.kids(a), self.kids(b));
        let [x, y] = [gone, stays].map(|it| or_itself(self.next.get(it.0), it).0 + 1);
        let all = &mut self.equal;
        let all = self.class(n).into_iter();
        let all = self.equal.same.unite(gone, stays);
        let all = Vec::from_iter(all);
        let all = Vec::from_iter(self.all(gone));
        let apart = !self.same(ends.0, ends.1);
        let both = self.congruent(a, b).then(|| self.side_by_side(a, b))?;
        let cell = |k: u32| Some(self.equal.uses[k.checked_sub(1)? as usize]);
        let code = matches!(self.head(a), Head::Code(..));
        let data = self.tc.m.data(self.tc.m.con_ref(c).data);
        let each = all.into_iter().map(|(k, x, y, led)| match led {
        let Edge {
        let Edge { ends, why, .. } = self.equal.edges[edge as usize];
        let forms = [self.form(gone), self.form(stays)];
        let inner = matches!((self.head(of), k), (Head::App, 0) | (Head::Elim(_), 1));
        let it = self.equal.form.get(self.root(n).0).checked_sub(1).map(N);
        let it = self.pf(Pf::Apart(path), Of::Type(empty));
        let k = self.equal.denied.len() as u32;
        let lams =
        let last = self.equal.filed.get(&print).copied().unwrap_or(0);
        let meets = from_a.iter().position(|it| it.1 == at);
        let mut at = last;
        let mut found = false;
        let mut h = antt_values::hash::Words::default();
        let mut steps = Vec::new();
        let mut todo = vec![(n, false)];
        let mut todo = vec![n];
        let mut todo = vec![self];
        let mut todo = Vec::from_iter(way.iter().map(|it| it.0));
        let next = move |&it: &N| Some(or_itself(self.next.get(it.0), it)).filter(|&it| it != n);
        let now = (self.equal.joined.len() + self.equal.unsure.len()) as u64;
        let others = if wakes(self, 0) { &all[..] } else { &[] };
        let others = self.others.get(stays.0) + all.len() as u32;
        let paused = self.is_yet_to_compute();
        let plain = |&k: &usize| !terms.mentions(fields[k], 0, k as u32);
        let print = self.fingerprint(n);
        let rank = forms.map(|it| it.map_or(0, |it| self.rank(it)));
        let size = |n| self.others.get(self.root(n).0);
        let Some((_, fields, _)) = ty.some().and_then(|ty| self.tc.m.record_fields(ty)) else {
        let state = self.equal.state.get(n.0);
        let terms = self.tc.m.terms;
        let ty = self.type_head(x);
        let up = |n: N| Some(all.up.get(n.0)).filter(|it| it.0 > 0);
        let wakes = |it: &Self, k: usize| {
        let walked = from_a.len() + from_b.len();
        let Walked(marks, now) = &mut all.walked;
        let way = self.way_between(a, b);
        let way = self.way_between(x, y);
        let woken = match wakes(self, 1) {
        loop {
        marks.resize(terms, 0);
        marks[a.0 as usize] = *now;
        match &self.proofs.row(p).is {
        match (self.head(x), self.head(y)) {
        match self.head(n) {
        match steps[..] {
        match why {
        match why {
        next: Row<u32>,
        Ok(())
        Ok(found)
        or_itself(self.root.get(n.0), n)
        others: Row<u32>,
        pause_at: Number,
        paused
        pub clash: Now<Option<(P, Val)>>,
        pub joined: Stack<(N, N)>,
        pub joined_alike: Stack<(N, N)>,
        pub moved: Stack<N>,
        pub seen: Stack<N>,
        pub unsure: Stack<(N, N)>,
        pub(super) computed: Number,
        pub(super) looked_at: Number,
        pub(super) may_compute: Stack<N>,
        rechecked: Number,
        root: Row<u32>,
        same: Classes,
        self.add(a);
        self.add(b);
        self.add(n);
        self.clash().is_some()
        self.clashes(it, empty);
        self.computed.began = self.equal.computed;
        self.does_it_clash(k);
        self.edges.len() * 64 + (self.uses.len() + self.files.len() + self.unsure.len()) * 32
        self.equal.alike.all(n).nth(1).is_none()
        self.equal.alike.root(n)
        self.equal.denied.push((a, b, no, empty));
        self.equal.edges.push(Edge { ends, why, proof });
        self.equal.edges[edge as usize].proof.get()
        self.equal.files.push((n, last));
        self.equal.followed.at() < self.equal.edges.len()
        self.equal.joined.push((gone, stays));
        self.equal.looked_at.at() < self.equal.may_compute.len()
        self.equal.rechecked.0 = now;
        self.equal.same.others.get(self.root(n).0) == 0
        self.equal.same.root(n)
        self.equal.state.get(n.0) & flag != 0
        self.equal.state.set(n.0, state | flag);
        self.follow_until(None)
        self.head(a) == self.head(b)
        self.head(n).hash(&mut h);
        self.is(n, ADDED)
        self.is(n, SEEN)
        self.is_yet_to_compute() && self.equal.computed.0 > self.equal.pause_at.0.max(PAUSE)
        self.laid(a, b, &way)
        self.looks();
        self.looks();
        self.looks();
        self.next.set(gone.0, y);
        self.next.set(stays.0, x);
        self.others.set(stays.0, others);
        self.owes(1 + all.len() as u64 / 2);
        self.paid(all.flat_map(|it| self.users_of(it)))
        self.paid(self.equal.alike.all(n))
        self.paid(self.equal.same.all(n))
        self.probe();
        self.probe();
        self.queue_join(a, b, Why::Alike);
        self.queue_join(a, b, Why::Given(path));
        self.queue_join(n, to, Why::Computes(by));
        self.root(a) == self.root(b)
        self.root_alike(a) == self.root_alike(b)
        self.toil(1 + walked as u64 / 2);
        self.toil(4 + (all.len() + woken.len()) as u64);
        Some(self.along(a, &paths, b))
        state: Row<u8>,
        std::iter::successors(cell(self.equal.used.get(n.0)), move |it| cell(it.1)).map(|it| it.0)
        std::iter::successors(Some(n), next)
        up: Row<(u32, u32)>,
        used: Row<u32>,
        uses: Stack<(N, u32)>,
        walked: Walked,
        while let Some(&edge) = todo.last() {
        while let Some((n, ready)) = todo.pop() {
        while let Some((next, edge)) = up(at) {
        while let Some(it) = todo.pop() {
        while let Some(k) = at.checked_sub(1) {
        while let Some(n) = todo.pop() {
        while marks[at.0 as usize] != *now {
        while self.clash().is_none() && !wanted.is_some_and(|(a, b)| self.same(a, b)) {
        while self.clash().is_none() && self.equal.followed.at() < self.equal.edges.len() {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = self.equal.edges[edge as usize];
        });
        };
        };
        };
    /// `n` computes to `to` once these terms, each the same as the part at that position, stand in place of the parts.
    /// `no` is a function from `a ≡ b` to the empty type `empty`, so the case is closed once the two are the same.
    /// A hash that terms share if they have one head over parts that are alike.
    /// An equation waits to be followed.
    /// Brings the term into sight, with the parts that [`Search::counts`].
    /// by these pairs of parts, each with its position
    /// Files the term under its fingerprint, and compares it with those that are there.
    /// Follows equations, constructors and computation, to their end, a clash or a pause (`has_paused`).
    /// For congruent terms whose parts are the same: the path, if the parts on which a type depends, and all parts of code, convert.
    /// For congruent terms: the parts are the same, and no type moves with those that differ.
    /// Has [`Search::follow`] join the ends of the path.
    /// How `x`, part `k` of `of`, is led to `y`. The type of an applied function, or of the cases of a match, is costly to write, so
    /// How well it shows the form of its class; 0 if not at all.
    /// Its type has no constructor with a dimension.
    /// Joins them as alike only: no path is known between them, and their types may differ.
    /// Looks again at the pairs that were only alike, once more has been joined. Whether one is to be joined.
    /// No other term is alike.
    /// No other term is the same as it.
    /// One head over parts that are alike.
    /// one head over parts that are the same
    /// Puts the term and its parts into the graph, where congruence reaches them.
    /// Terms in classes. A row holds a term as its number plus one, and 0 stands for the row's own term.
    /// The class of the root `gone` enters that of the root `stays`. Gives the terms that have moved.
    /// The denied equations of the case.
    /// The edges from `a` to `b`, each with the term at which it begins.
    /// the edges, each with the term at which it begins
    /// The fields of a record whose types name no earlier field.
    /// The first computes to the second once these terms stand in place of its parts at these positions.
    /// The pairs on whose paths the edge rests, each with the position of the part.
    /// The path along a way whose edges have their proofs.
    /// The path between two terms that are the same.
    /// The paths of parts whose edges have their proofs.
    /// The root among the terms that are alike.
    /// The same, but no further than until these two are the same.
    /// The term of the class that shows its form: a numeral if any; else `suc`, a constructor, literal, record, code or type former.
    /// The terms in the graph of which a term of this class is a part.
    /// The terms in the graph of which this term is a part, once for each place; the last added first.
    /// The terms that are the same as it, itself first.
    /// The two terms, that of the smaller class first.
    /// these go by their parts in one step if edges older than `edge` join the parts.
    /// They are only alike.
    /// They are the fields at this position of these two values.
    /// Two terms that show a form have become the same.
    /// Whether computing has paused; it then goes on until it has brought twice as many terms.
    /// Whether the equations clash with nothing computed.
    Alike,
    Computes([Option<(u32, N)>; 2]),
    ends: (N, N),
    Field(N, N, u32),
    fn all(&self, n: N) -> impl Iterator<Item = N> {
    fn are_apart(&mut self, x: N, y: N) {
    fn back(&mut self, _: &mut &[u64]) {}
    fn by_a_field(&mut self, x: N, y: N, k: usize) {
    fn does_it_clash(&mut self, k: u32) {
    fn edges(&self, into: &mut Vec<u32>) {
    fn face(&mut self, x: N, y: N) {
    fn file(&mut self, n: N) {
    fn fingerprint(&self, n: N) -> u64 {
    fn go_along(&mut self, edge: u32) {
    fn is_yet_to_compute(&self) -> bool {
    fn laid(&mut self, a: N, b: N, way: &[(u32, N)]) -> P {
    fn lead(&mut self, (of, k, deep): (N, u32, u32), x: N, y: N, edge: u32) -> Led {
    fn led(&mut self, all: Vec<(u32, N, N, Led)>) -> Vec<(u32, P)> {
    fn mark(&self, _: &mut Marks) {}
    fn over_parts_that_convert(&mut self, a: N, b: N) -> Option<P> {
    fn paid(&self, all: impl Iterator<Item = N>) -> Vec<N> {
    fn plain_fields(&mut self, x: N) -> Vec<usize> {
    fn plainly(&mut self, a: N, b: N) -> bool {
    fn proof_of(&self, edge: u32) -> Option<P> {
    fn queue_join(&mut self, a: N, b: N, why: Why) {
    fn rank(&self, n: N) -> u8 {
    fn recheck(&mut self) -> Try<bool> {
    fn rests_on(&self, edge: u32) -> Vec<(u32, N, N)> {
    fn root(&self, n: N) -> N {
    fn smaller_first(&self, a: N, b: N) -> (N, N) {
    fn unite(&mut self, ends: (N, N), edge: u32) {
    fn unite(&mut self, gone: N, stays: N) -> Vec<N> {
    fn way_between(&mut self, a: N, b: N) -> Vec<(u32, N)> {
    Given(P),
    it.checked_sub(1).map_or(n, N)
    Parts(Vec<(u32, N, N, Led)>),
    Parts,
    proof: Cell<Option<P>>,
    pub fn add(&mut self, n: N) {
    pub fn alike(&self, a: N, b: N) -> bool {
    pub fn apart(&mut self, a: N, b: N, no: P, empty: Val) {
    pub fn bytes(&self) -> usize {
    pub fn clash(&self) -> Option<(P, Val)> {
    pub fn clashes(&mut self, p: P, empty: Val) {
    pub fn clashes_at_sight(&mut self) -> bool {
    pub fn class(&self, n: N) -> Vec<N> {
    pub fn class_alike(&self, n: N) -> Vec<N> {
    pub fn congruent(&self, a: N, b: N) -> bool {
    pub fn denied(&self) -> &[(N, N, P, Val)] {
    pub fn explain(&mut self, a: N, b: N) -> P {
    pub fn follow(&mut self) -> Try {
    pub fn follow_until(&mut self, wanted: Option<(N, N)>) -> Try {
    pub fn form(&self, n: N) -> Option<N> {
    pub fn has_no_equal(&self, n: N) -> bool {
    pub fn has_no_paths(&self, c: ConId) -> bool {
    pub fn has_paused(&mut self) -> bool {
    pub fn has_to_follow(&self) -> bool {
    pub fn is_a_conversion(&self, p: P) -> bool {
    pub fn is_added(&self, n: N) -> bool {
    pub fn is_alone(&self, n: N) -> bool {
    pub fn is_in_a_pause(&self) -> bool {
    pub fn is_seen(&self, n: N) -> bool {
    pub fn join(&mut self, path: P) {
    pub fn root(&self, n: N) -> N {
    pub fn root_alike(&self, n: N) -> N {
    pub fn same(&self, a: N, b: N) -> bool {
    pub fn see(&mut self, n: N) {
    pub fn users(&self, n: N) -> Vec<N> {
    pub fn users_of(&self, n: N) -> impl Iterator<Item = N> {
    pub struct Classes {
    pub struct Equal {
    pub(super) fn becomes(&mut self, n: N, flag: u8) {
    pub(super) fn computes(&mut self, n: N, by: [Option<(u32, N)>; 2], to: N) {
    pub(super) fn is(&self, n: N, flag: u8) -> bool {
    pub(super) fn join_alike(&mut self, a: N, b: N) {
    Way(Vec<(u32, N)>),
    why: Why,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
//!
//!
//! Each join of two classes adds one edge to a forest. The way between two terms never changes once they are joined, and an edge's
//! parts that are alike, whatever their types: keys fit by that, and lines.rs looks for a path where it holds.
//! reason names only terms that were joined before it, so no proof is circular.
//! Two terms are the *same* if a path joins them at their one type. They are *alike* if they are the same, or have one head over
//! Which terms are equal in the case at hand, and why.
/// A search may read so many times that count, with what is not in sight and what closed cases and failed tries have left.
/// How many terms computing brings before its first pause.
/// How one term is led to another that is the same.
/// Marks for a walk up the forest, and the number of the walk.
/// The count of terms. A case may have twice as many in sight.
/// The flags of a term in `Equal::state`.
/// Why two terms are to be joined.
const ADDED: u8 = 1;
const DENIED: u8 = 4;
const PAUSE: u64 = 400;
const SEEN: u8 = 2;
enum Led {
enum Why {
fn or_itself(it: u32, n: N) -> N {
impl Classes {
impl Equal {
impl Led {
impl Search<'_, '_, '_> {
impl Undo for Walked {
pub const READ: u64 = 8;
pub const TERMS: u64 = 30_000;
pub struct Edge {
pub struct Walked(Vec<u32>, u32);
pub(super) const COMPUTED: u8 = 8;
undone! {
undone! {
use antt_values::{ConId, Val};
use crate::int::Int;
use std::cell::Cell;
use std::hash::{Hash, Hasher};
use super::proof::{Of, P, Pf};
use super::terms::{Code, Head, N};
use super::told::Count;
use super::trail::{Lists, Marks, Now, Number, Row, Stack, Table, Undo, undone};
use super::{Search, Stop, Try};
}
}
}
}
}
}
}
}
}
}
}
