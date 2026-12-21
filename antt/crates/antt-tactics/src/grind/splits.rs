







































                            _ => None,
                            if self.distance(goal, &[a, b]) != FAR =>
                            Next::Split(it, true)
                            return true;
                            Some(Node::Lam(_, body)) => Some(body),
                        .into_iter()
                        .take(1 + usize::from(rec.is_some()))
                        _ => term(self.further_in(n)),
                        false => self.arguments_to_equate()?,
                        if hypothesis && rest.is_none_or(|t| m.terms.mentions(t, 0, 1)) {
                        let v = m.open(v);
                        matches!(m.view(v), View::Lam(..)).then(|| m.text_in(v))
                        rest = match rest.map(|t| m.node(t)) {
                        return on;
                        Some(Err(it @ Split::Equal(a, b)))
                        Some(Ok(())) => Next::More,
                        true => None,
                        unreachable!("an eliminator")
                        unreachable!("cases")
                        {
                        }
                        }
                        };
                    !indexed && data.cons.iter().all(|c| c.dims == 0),
                    && (self.kids(cases).iter().zip(self.kids(self.kid(u, 1)))).all(stays)
                    && self.head(self.kid(u, 1)) == self.head(cases)
                    (antt_values::DataId(m.aux(cases)), all)
                    (d, Vec::from_iter(all.iter().map(|&t| Some(t))))
                    (data.cons.iter().zip(&data.info().cons)).filter(|it| it.0.sort == sort);
                    // (an enumeration's cases bring no new term)
                    // (equal arguments near the goal go ahead in every other round)
                    _ => (it.of, it.k) == (Split::Sum(says, by), j),
                    _ => {}
                    data.cons.iter().all(|c| c.fields.is_empty()),
                    data.cons.len(),
                    for hypothesis in [false, true]
                    Gives::Says(all) => Some(all) == side.as_ref(),
                    Head::App | Head::Proj(_) => todo.push(self.kid(m, 0)),
                    Head::Elim(_) if let Some(on) = self.waits_for(m) => {
                    inner.0 > outer.0 && (outer.1 || !inner.1)
                    last,
                    let (inner, outer) = (cases(self, on), cases(self, n));
                    let all = Vec::from_iter(parts.iter().map(text));
                    let first = match waits || asked == Some(Split::Term(n)) {
                    let Node::App(e, all) = m.node(m.text_in(cases)) else {
                    let Node::Elim(d, ..) = m.node(e) else {
                    let parts = m.parts(cases).from(2);
                    let text = |v| {
                    let waits = self.of_splits.round.is_multiple_of(2) || self.witnesses.by_name.0;
                    matches!(it.of, Split::Sum(..)) && self.proofs.names(by, it.place)
                    None
                    own.any(|it| it.1.recs.iter().any(Option::is_some)),
                    return found;
                    return Ok(match first {
                    self.distance(goal, &[n]),
                    self.node(n).height,
                    self.served(Split::Term(n)),
                    Some(n)
                    {
                    }
                    }
                    });
                    };
                    };
                    };
                    };
                && !m.indices(head).is_empty()
                && !self.splits.settled.contains(&n)
                && (self.unrolls(n) || !self.would_unroll(n))
                && indices.all(|(&t, k)| !m.terms.mentions(t, 0, k))
                && m.data(d).cons.iter().all(|c| c.dims == 0)
                && self.may_be_split(on)
                && self.splits.bounded.insert(Split::Family(it.says, it.by))
                (
                )
                );
                // (a sum in a side of the sum that was split last is the rest of that split)
                0 => {
                [
                ]
                _ => false,
                _ => {
                _ => {}
                all.push(k);
                all.push(on);
                break;
                break;
                continue;
                continue;
                false
                for rec in &con.recs {
                head = self.kid(head, 0);
                holds |= known == Some(Known::Yes);
                if !(self.same(n, a) || self.same(n, b)));
                if let found @ Ok(_) = s.in_each_case(it, (goal.is, true), close) {
                if let Split::Term(n) = it {
                Kind::Cases => {
                left += usize::from(known != Some(Known::No) && !is_shut);
                let (says, by) = self.facts.sums[k];
                let (served, terms) = (self.served(Split::Sum(says, by)), self.sides_named(says));
                let far = if rest { 0 } else { self.distance(goal, &terms) };
                let idle = far == FAR && !terms.is_empty();
                let indexed = !data.sorts[sort as usize].indices.is_empty();
                let is_shut = shut.iter().any(|it| match &it.gives {
                let k = open.find(|&k| self.facts.sums[k] == (says, by))?;
                let known = side.clone().map(|it| self.is_known(&Gives::Says(it)));
                let last = 2 + u32::from(self.is_compare(n));
                let mut open = self.open_sums().into_iter();
                let mut own =
                let mut rest = method;
                let rank = (
                let rest = (self.way.path.last()).is_some_and(|it| {
                match self.head(m) {
                matches!(self.head(u), Head::Elim(_))
                offer((if idle { served } else { 0 }, far, 0, served), Err(k));
                offer((u32::MAX, self.distance(goal, &[a, b]), 1, 0), Ok(it));
                offer(rank, Ok(Split::Term(n)));
                return Err(k);
                return Some(Split::Family(it.says, it.by));
                return Some(Split::Term(side));
                return true;
                return true;
                self.splits.sums_done.insert(k)
                self.splits.sums_done.insert(k);
                self.way.inverted.0 += 1;
                Some((_, Err(k))) => return Ok(self.a_sum(k, true)),
                Some((_, Ok(it))) => return Ok(Next::Split(it, true)),
                Some((_, Ok(Split::Term(n)))) => {
                Split::Order(a, b) | Split::Equal(a, b) => self.distance(goal, &[a, b]) != FAR,
                way => way == 1,
                || self.is_small(goal.is)
                || self.way.path.iter().all(|step| step.of != it)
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
                });
            !matches!(it, Split::Order(..) | Split::Equal(..))
            && !(self.how.means.holds_back || self.witnesses.by_name.0)
            && !self.ground
            && !self.is_a_number(on)
            && (self.node(on).of_the_text || self.form(n).is_some_and(counted))
            && (self.recurs(n) || waits && (left || self.comes_round(n)))
            && learns
            && let Some(it) = self.stands_before_the_goal(goal)?
            && let Some(it) = self.would_tell(n)
            && self.has_two_constants(n)
            && self.has_two_constants(n)
            && self.says(goal.is) == Says::Sum
            && self.way.path.iter().all(|step| step.of != it)
            && self.way.path.iter().all(|step| step.of != it)
            && sums.is_empty()
            (data.info().cons.iter().zip(methods)).any(|(con, &method)| {
            (Head::Con(c), Head::Con(d)) => c != d && self.has_no_paths(c),
            (Head::Num(_), Head::Suc) => self.numeral(x).is_some_and(|it| it.is_zero()),
            (Head::Num(j), Head::Num(k)) => j != k,
            (Head::Suc, Head::Num(_)) => self.numeral(y).is_some_and(|it| it.is_zero()),
            (None, None) => (self.a_join_asks()).map_or(Next::Nothing, |it| Next::Split(it, true)),
            (None, Some(n)) => term(n),
            (Some(Err(_)), Some(n)) if learns && self.has_two_constants(n) => term(n),
            (Some(Err(it)), _) => Next::Split(it, true),
            (Some(Ok(())), _) => Next::More,
            // (a field deep in a side of the goal waits for the matches that may tell it)
            _ => false,
            _ => false,
            _ => self.form(n),
            Err(next) => return Ok(next),
            Err(Stop::Open(None))
            false => stage == 0,
            for &k in &sums {
            for (j, side) in self.sides(says).iter().enumerate() {
            for m in self.class(it) {
            for n in on.into_iter().chain(awaited.iter().copied()) {
            Head::Con(_) | Head::Num(_) | Head::Suc => Some(n),
            if !free && !all.is_empty() {
            if d != self.kit.le.0
            if holds && !self.is_a_term_in_sight(says, by) {
            if let Some(it @ (Split::Order(a, b) | Split::Equal(a, b))) = premise {
            if let Some(side) = self.side_to_split(a, b) {
            if on == n || self.is_compare(on) || stays {
            if self.forms_differ(a, b) || self.is_a_number(a) {
            if self.users(above).into_iter().any(alike) {
            if whole == n
            left -= 1;
            let (a, b, ..) = self.denied()[k];
            let (d, methods) = match m.kind(cases) {
            let (mut left, mut holds) = (0, false);
            let (says, by) = self.facts.sums[k];
            let (ty, zero) = (self.ty(it), self.tc.m.level_nat(0));
            let alike = |u| {
            let cases = m.open(cases);
            let data = m.data(d);
            let head = self.former(it.says);
            let inside = matches!((asked, self.says(goal.is)), (Some(Split::Term(n)), Says::Eq(a, b))
            let it = (on_data.or(premise.filter(near))).or(lowest.map(Split::Term));
            let it = self.facts.all[k];
            let lower = lower.filter(|&n| !self.is_compare(n));
            let lower = lowest.filter(|&n| self.node(n).height < self.height_of(it));
            let m = &*self.tc.m;
            let m = &mut *self.tc.m;
            let methods = &methods[data.params.len() + data.sorts.len()..];
            let mut best = asked.map(|it| ((u32::MAX, own, 0, 0), Ok(it)));
            let mut head = n;
            let mut indices = m.tele(head, INDICES).iter().zip(0..);
            let mut offer = |rank, it| best = best.filter(|had| had.0 <= rank).or(Some((rank, it)));
            let near = |it: &Split| match *it {
            let new = |it: &terms::Node| !it.of_the_text && it.val.flags() & OPEN != 0;
            let on = premise.and_then(|it| {
            let on = self.awaited_by(n);
            let on = self.kid(n, 0);
            let on_data = asked.filter(|it| matches!(it, Split::Term(_)));
            let own = if inside { FAR - 1 } else { 0 };
            let stays = match self.of_splits.round % 3 {
            let stays = |(&a, &b): (&N, &N)| a == b || new(self.node(a));
            let ty = s.type_head(n);
            let ty = self.type_head(n);
            let View::Data(d, ..) = m.view(head) else {
            let View::Elim(_, _, cases, _) = self.view(self.node(n).val) else {
            match best.filter(|it| it.0.1 != FAR || it.0.0 != u32::MAX) {
            matches!(self.head(head), Head::Elim(_)).then_some((n, head))
            n = on;
            Ok(left) => left,
            on = above;
            plain && !self.ground && self.way.unrolled.0 >= UNROLLED && self.is_recursive(n);
            return Err(Next::Split(it, false));
            return false;
            return false;
            return false;
            return Ok(it.map_or(Next::Nothing, |it| Next::Split(it, true)));
            return Ok(lower.map_or(Next::Split(it, true), term));
            return Ok(Next::More);
            return Ok(Next::Split(it, true));
            return Ok(Next::Split(it, true));
            return Ok(Next::Split(it, true));
            return Ok(self.a_sum(k, true));
            return Ok(term(n));
            return Ok(term(n));
            return Some(lowest);
            return Some(lowest);
            s.data_of(ty).map_or((usize::MAX, false), |(data, _)| {
            self.cut(Count::Unrolled);
            self.data_of(ty).map_or([false; 2], |(data, sort)| {
            self.form(n).is_none() && (self.is_flat(n) || asks(self, other) && self.may_be_split(n))
            self.ground && self.computed.turns.get(n.0) > 1,
            self.splits.matches.set(all.clone());
            self.splits.sums.0 += 1;
            self.tc.m.sort_of(self.cx.depth, ty) == Sort::Kan(zero)
            self.toil(1);
            self.toil(1);
            self.toil(shut.len() as u64 / 8);
            self.way.passed.0 += 1;
            self.way.stage.0,
            Split::Order(a, b) | Split::Equal(a, b) => self.node(a).height.max(self.node(b).height),
            Split::Sum(..) | Split::Family(..) => 0,
            Split::Sum(says, by) => {
            Split::Term(n) => self.is_seen(n) && self.form(n).is_none() && self.may_be_split(n),
            Split::Term(n) => self.node(n).height,
            Taught::Proof(p) => return Err(Next::Proved(p)),
            Taught::Shut(all) => all,
            true => stage != UNROLLS || self.way.unrolled.0 >= UNROLLED,
            while let Some(it) = s.a_proof_to_invert() {
            while self.head(head) == Head::App {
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
            } else if left <= 1 && (free || all.is_empty()) {
            } else {
            })
            })
            })
            });
            };
            };
            };
            };
            };
            };
        !self.awaited().is_empty() || asks(self) || self.a_denial_asks().is_some()
        &mut self,
        (may && !self.is_too_deep()).then_some(it)
        (self.of_splits.glanced <= GLANCES && self.learns(goal)).then_some(())?;
        (self.of_splits.served).insert(it, self.used.splits as u32 + 1);
        );
        // (the sides of a sum turn on it, and its cases bring no term)
        /// for a field that a split has bound: the term that was split
        /// how many of the terms in sight have been gone through
        /// matches that have told all that they can, and those that `invert_matches` has gone through
        /// splits whose cases have been gone through for common bounds, and proofs in families that have been split
        /// terms of which one constructor is left
        /// the matches among them that wait (`waiting`)
        /// the sums at hand below this place need no split, nor do those in `sums_done`
        /// the terms that have been split on
        all
        all
        all.filter(|k| !self.splits.sums_done.contains(k)).collect()
        all.into_iter().min_by_key(|&n| rank(self, n))
        all.retain(|&n| old(self, n));
        false
        for &(whole, n) in self.waiting().iter() {
        for _ in 0..self.node(n).height.max(64) {
        for k in 0..self.denied().len() {
        for k in 0..self.facts.all.len() * usize::from(self.way.inverted.0 < 2 && !self.ground) {
        for k in self.open_sums() {
        found.ok()
        goal: Goal,
        if !asked && !all.iter().any(|&n| old(self, n)) || self.node(lowest).chain == 0 {
        if all != had {
        if learns && sums.len() + awaited.len() + usize::from(asked.is_some()) > 1 {
        if let Some(&k) = sums.first() {
        if let Some(it) = asked {
        if let Some(it) = flat.or_else(|| self.all_but_settled(&shut, goal).filter(|_| learns)) {
        if let Some(it) = self.a_denial_asks() {
        if let Some(Split::Term(n)) = asked
        if let Some(Split::Term(n)) = asked
        if let Some(Split::Term(n)) = premise
        if self.bound_all_cases(goal, &sums, &awaited)? {
        if self.splits.split.contains(&n) {
        if self.witnesses.by_name.0 {
        if unrolled {
        it.filter(|&it| {
        kept!(self.of_splits.kinds, n, {
        kept!(self.of_splits.recurs, key, {
        kept!(self.of_splits.small, it, {
        learns: bool,
        let (cases, mut on) = (self.kid(n, 1), self.kid(n, 0));
        let (had, from) = (self.splits.matches.get().clone(), self.splits.seen.at());
        let (it, _) = (self.of_splits.last.take()).filter(|it| it.1 == self.way.path.len())?;
        let (mut todo, mut left) = (vec![n], 64);
        let (on, counted) = (self.kid(n, 0), |it| self.numeral(it).is_some());
        let (premise, awaited) = (self.a_premise_asks(), self.awaited());
        let (says, by) = self.facts.sums[k];
        let (Some(x), Some(y)) = (shown(a), shown(b)) else {
        let (stage, left) = (
        let (sums, forced) = match self.with_no_branch(goal, learns) {
        let [asked, premise] = [asked, premise].map(|it| self.unless_made(it, goal));
        let all = had.iter().copied().chain(new);
        let all = Rc::from_iter(all.filter(|it| self.form(self.kid(it.1, 0)).is_none()));
        let all = self.splits.sums.at()..self.facts.sums.len();
        let asked = asked.or(premise);
        let asks = |s: &mut Self| matches!(s.says(goal.is), Says::Eq(a, b) if s.side_to_split(a, b).is_some());
        let asks = |s: &Self, n| unrolls && s.form(n).is_some_and(|it| s.node(it).of_the_text);
        let began = self.steps();
        let cases = |s: &mut Self, n| {
        let close = &mut |s: &mut Self| s.short_of_a_split(goal)?.map_err(|_| Stop::Open(None));
        let flat = (forced.iter()).find(|&&n| self.is_flat(n) && self.further_in(n) == n);
        let flat = flat.map(|&n| Split::Term(n));
        let forced = self.splits.forced.iter().copied();
        let forced = Vec::from_iter(forced.filter(|&n| self.form(n).is_none()));
        let found = self.a_try(A_GLANCE, |s| {
        let key = self.kid(n, 1);
        let learns = self.learns(goal);
        let lowest = all.iter().copied().min_by_key(|&n| rank(self, n))?;
        let lowest = self.lowest(awaited, asked.is_some());
        let may = match it {
        let mut all = Vec::new();
        let mut all = Vec::new();
        let n = self.read(v, self.ty(says));
        let new = self.equal.seen[from..].iter().filter_map(|&n| {
        let old = |s: &Self, n| s.node(n).chain < s.node(lowest).chain;
        let plain = self.kind_of_data(n)[0];
        let rank = |s: &mut Self, n| (s.is_compare(n), s.node(n).height);
        let shown = |n| match self.head(n) {
        let shut = match self.taught(goal) {
        let side = [(a, b), (b, a)].into_iter().find(|&(n, other)| {
        let sums = self.sums_to_split(&shut, learns);
        let super::proof::Pf::Val(v, _) = self.proofs.row(by).is else {
        let term = |n| Next::Split(Split::Term(n), !forced.contains(&n));
        let unrolled =
        let unrolls = self.ground || self.way.stage.0 == UNROLLS;
        let waits = match self.ground {
        match (self.head(x), self.head(y)) {
        match it {
        matches: Now<Rc<[(N, N)]>>,
        n
        n
        Next::Split(Split::Sum(says, by), branches)
        None
        None
        Ok((sums.map_err(|k| self.a_sum(k, false))?, forced))
        Ok(all)
        Ok(match (self.arguments_to_equate()?, lowest) {
        plain && !unrolled
        pub asked: Once<N>,
        pub bounded: Once<Split>,
        pub field_of: Table<N, N>,
        pub forced: Stack<N>,
        pub settled: Once<N>,
        pub sums_done: Once<usize>,
        seen: Number,
        self.forms_differ(a, b) || self.is_denied(a, b)
        self.is_recursive(self.kid(n, 0))
        self.is_seen(n) && self.form(n).is_none()
        self.kind_of_data(n)[0]
        self.kind_of_data(n)[1]
        self.of_splits.glanced += u64::from(found.is_err()) * (self.steps() - began);
        self.of_splits.last = Some((it, self.way.path.len()));
        self.splits.seen.0 = self.equal.seen.len() as u64;
        self.splits.split.insert(n);
        self.splits.sums_done.insert(k);
        self.toil(all.len() as u64);
        self.way.passed.0 = 0;
        self.way.stage.0 == UNROLLS
        self.way.unrolled.0 += u64::from(self.is_recursive(n));
        side.map(|it| it.0)
        split: Once<N>,
        sums: Number,
        u32::MAX - self.of_splits.served.get(&it).copied().unwrap_or(0)
        while let Some(&above) = self.splits.field_of.get(&on) {
        while let Some(it) = todo.pop().filter(|_| left > 0) {
        while self.splits.sums_done.contains(&self.splits.sums.at()) {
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
        } else if !self.witnesses.by_name.0
        } else if self.way.passed.0 < 2 {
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
        };
        };
    ) -> Result<(Vec<usize>, Vec<N>), Next> {
    /// `a ≡ b`, or `a ≢ b`, of numbers
    /// `a ≤ b`, or `b < a`
    /// `asked`: the split for which the goal asks.
    /// `Err`: what needs no branch. Else the sums that need a split, and the terms of which one constructor is left.
    /// `grind_qf`, has left it at its second turn.
    /// A match with the same cases has waited on a term of which its subject is a field, or a field of a field, and these cases have
    /// A proof at hand in a family with no path constructor, whose indices' types name no other index; at most two on the way to a case.
    /// a proof in a family, each case of which knows how the indices match the constructor's
    /// A rank that is the lower the later the split has served.
    /// A side of an equation with no known form: flat data or, where a constructor of the text's stands on the other side, any plain data.
    /// A split for this match would follow a recursion: its own or, until a late stage, one that comes round to it or, in
    /// a sum at hand
    /// a term of a data type, by its constructors
    /// all the way. A test is split ahead of its `compare`.
    /// An inversion whose cases are all closed short of a split need not wait for its stage.
    /// An older term, or a split that is `asked`, waits behind at most two terms that instances and splits have brought.
    /// for each split whose cases were all closed with what they gave: when that was last; and the last such split, with the number
    /// how often the splits have been begun anew, which tells their order
    /// In the stage `UNROLLS` a recursion is unrolled once at the text's terms, and further if it is known to come to a numeral.
    /// Its type is data with no index and no path.
    /// Its type, which is data, has a constructor with a field of the same declaration.
    /// not gone on to another term of the text, or to a closed one.
    /// of cases around it
    /// something was added with no split
    /// splits in whose cases no order was found, and the steps that the look for bounds has taken in vain
    /// such a split is made once on the way to a case.
    /// The cases of `compare`, by which numbers are split above `Type 0`, state neither the order nor the denial that was asked for, so
    /// The least tall, the first among equals; `compare a b` after all others.
    /// The matches in sight that wait: the term with all its arguments, and the bare match.
    /// the most records that a part of a goal has opened, for the parts after it
    /// The split on a side of a denied equation that is not of numbers.
    /// The split that has last served right here, if it can be made again.
    /// the split, and whether it branches
    /// The statement lies in `Type 0`, which is as far as the theorems on cases reach.
    /// The sums at hand that may need a split, by their places.
    /// The term on which `n` waits, and so on down: by the round, while that has no more cases or is the first enumeration, not at all, or
    /// The term on which a term of this class waits; else `n` itself.
    /// The terms on which a match waits and that may be split for it.
    /// They are known as values of two constructors, or as two numerals.
    /// Those of which no side is known. `Err`: one with a single side left, which goes ahead of others if the order is `free`.
    /// what early inversions have taken in vain
    /// Whether a case of the match names the induction hypothesis of a recursive field.
    /// Whether its type is data with no index and no path; and whether that is recursive.
    /// Whether the term is of a type that may be split here.
    Equal(N, N),
    Family(St, P),
    fn a_denial_asks(&mut self) -> Option<Split> {
    fn a_sum(&mut self, k: usize, branches: bool) -> Next {
    fn comes_round(&mut self, n: N) -> bool {
    fn height_of(&self, it: Split) -> u32 {
    fn is_a_term_in_sight(&mut self, says: St, by: P) -> bool {
    fn kind_of_data(&mut self, n: N) -> [bool; 2] {
    fn lowest(&mut self, mut all: Vec<N>, asked: bool) -> Option<N> {
    fn served(&self, it: Split) -> u32 {
    fn sums_to_split(&mut self, shut: &[Step], free: bool) -> Result<Vec<usize>, usize> {
    fn unrolls(&mut self, n: N) -> bool {
    glanced: u64,
    kinds: Map<N, [bool; 2]>,
    last: Option<(Split, usize)>,
    More,
    Nothing,
    Order(N, N),
    Proved(P),
    pub branches: Map<N, Rc<[super::forced::Branch]>>,
    pub denials: [Option<(Tm, usize)>; 3],
    pub fn a_proof_to_invert(&mut self) -> Option<Split> {
    pub fn awaited(&mut self) -> Vec<N> {
    pub fn awaited_by(&mut self, n: N) -> N {
    pub fn choose_a_split(&mut self, goal: Goal, asked: Option<Split>) -> Try<Next> {
    pub fn forms_differ(&self, a: N, b: N) -> bool {
    pub fn further_in(&mut self, mut n: N) -> N {
    pub fn has_plain_cases(&mut self, n: N) -> bool {
    pub fn inverted_at_once(&mut self, goal: Goal) -> Option<P> {
    pub fn is_recursive(&mut self, n: N) -> bool {
    pub fn is_small(&mut self, it: St) -> bool {
    pub fn known_apart(&mut self, a: N, b: N) -> bool {
    pub fn may_be_split(&mut self, n: N) -> bool {
    pub fn may_unroll(&mut self, goal: Goal) -> bool {
    pub fn note_served(&mut self, it: Split) {
    pub fn note_split(&mut self, n: N) {
    pub fn open_sums(&mut self) -> Vec<usize> {
    pub fn recurs(&mut self, n: N) -> bool {
    pub fn side_to_split(&mut self, a: N, b: N) -> Option<N> {
    pub fn the_last_that_served(&mut self) -> Option<Split> {
    pub fn unless_made(&mut self, it: Option<Split>, goal: Goal) -> Option<Split> {
    pub fn waiting(&mut self) -> Rc<[(N, N)]> {
    pub fn with_no_branch(
    pub fn would_unroll(&mut self, n: N) -> bool {
    pub in_vain: u64,
    pub opened: usize,
    pub round: u32,
    pub struct Splits {
    pub unbounded: Set<Split>,
    recurs: Map<N, bool>,
    served: Map<Split, u32>,
    small: Map<St, bool>,
    Split(Split, bool),
    Sum(St, P),
    Term(N),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The splits that a case may make, and which comes first.
/// The most terms of recursive types that are split on the way to a case.
/// The steps of an early inversion, and of all that fail.
/// What lasts for the search.
const A_GLANCE: u64 = 3_000;
const GLANCES: u64 = 20_000;
const UNROLLED: u64 = 24;
impl Search<'_, '_, '_> {
pub enum Next {
pub enum Split {
pub struct Kept {
undone! {
use antt_values::cube::INDICES;
use antt_values::value::OPEN;
use antt_values::{Kind, Map, Node, Set, Sort, Tm, View};
use std::rc::Rc;
use super::cases::{Gives, Step};
use super::learn::{Known, Taught};
use super::near::FAR;
use super::proof::P;
use super::says::{Says, St};
use super::search::{Goal, UNROLLS};
use super::terms::{self, Head, N};
use super::told::Count;
use super::trail::{Now, Number, Once, Stack, Table, kept, undone};
use super::{Search, Stop, Try};
}
}
}
}
}
