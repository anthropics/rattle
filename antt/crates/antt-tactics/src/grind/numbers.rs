



































































                            [by_zero, vec![(false, n[1], b), (false, t, a)]],
                            K::ModCases,
                        (
                        (self.ex(Node::Add(sum.0, all[j].0)), Rc::new(lin))
                        )
                        [vec![down, (true, n[0], a)], vec![up, (true, t, zero)]],
                        [vec![up, (true, t, a)], vec![down, (true, t, b)]],
                        [vec![up, (true, t, b)], vec![down, (true, t, a)]],
                        facts.push((Says { eq: true, a, b }, By::Same(*x, to)));
                        K::MaxCases,
                        K::MinCases,
                        K::SubCases,
                        let by_zero = vec![(true, b, zero), (true, t, zero), (true, n[0], a)];
                        let lin = sum.1.plus(&Int::ONE, &all[j].1);
                        self.changed();
                        self.numbers.values.insert(x, Int::ZERO);
                        self.numbers.values.insert(x, k);
                    !matches!(self.operation(n), Some(K::Div | K::Mod));
                    (side[1..].iter()).fold(all[side[0]].clone(), |sum, &j| {
                    ),
                    ),
                    ),
                    .is_some_and(|it| it != K::Pow && it != K::Mul)
                    _ => {
                    _ if hard => true,
                    a: a.0,
                    all.insert(x, Lin::of(Int::ZERO).plus(&-k, &it));
                    b: b.0,
                    Count::Arithmetic
                    Count::Steps
                    eq: false,
                    false => r < b && q <= a,
                    if at == facts.len() {
                    if self.numbers.values.get(&x) != Some(&k) {
                    if self.standing(x) == 2 && self.operation(x).is_none() {
                    K::Max => (
                    K::Min => (
                    K::Sub => (
                    let (x, k) = it.terms.remove(k);
                    let [a, b] = [*x, to].map(|n| self.summed(n).0);
                    let all = self.numbers.known.rows_of.get(&y).iter();
                    let at = *put.entry(*x).or_insert(facts.len());
                    let part = self.lin(self.kid(n, k));
                    let x = self.put_for(*x);
                    return Err(Ok(above));
                    row.push((at, j.clone()));
                    self.give_values(&part);
                    self.meets(stayed, k);
                    self.refuted_under(&[above], (true, None)).map_err(Err)?
                    todo.extend(all.filter(|&&it| met.insert(it)));
                    todo.extend(self.lin(self.kid(x, k)).terms.iter().map(|it| it.0));
                    true => q.is_zero() && r == a,
                    }
                    }
                    }
                    }
                    })
                && let Some(no) = self.run_from(at)?
                && let Some(x) = self.an_atom(n)
                && self.kids(it).contains(&b)
                (0..times.min(BITS.into())).fold(Int::ONE, |all, _| &all * &a)
                (all[k].c, from[k]) = (it.c, at);
                (by, a, b, None, cases)
                (K::NeCases, a, b, Some(no), cases)
                (known.rows_of.get(&x).to_vec().into_iter()).for_each(|it| known.doubtful.push(it));
                (s.lin(n).terms.iter()).all(|it| !s.of_numbers.too_hard.contains(&s.put_for(it.0)))
                .entry((a.clone(), eq.then(|| it.c.clone())))
                .filter(|k| self.numbers.values.get(&it) != Some(k))
                .is_none();
                .map_err(Err)?
                .operated(n)
                .or_insert(all.len());
                .refuted_under(&[it], (true, None))
                .then_some(Broken::Unequal(a, b, no))
                [r, self.suc(r)]
                _ => {}
                all.push(Constraint { c: it.c, a, eq });
                By::Bound(t, k) => self.by_a_law(t, k, None, Of::Untold),
                By::Proof(p) => p,
                By::Same(a, b) => self.explain(a, b),
                continue;
                continue;
                continue;
                else {
                Err(Ok(it))
                for (x, _) in &self.lin(self.kid(n, k)).terms {
                for (x, k) in vars.into_iter().zip(all) {
                for k in 0..2 {
                for k in 0..2 {
                for y in self.class(x) {
                from.push(at);
                had.1 = &had.1 + &it.1;
                if let Some(k) = it.terms.iter().rposition(|it| it.1.abs().is_one()) {
                if let Some(k) = self.form(stayed).filter(|&it| self.numeral(it).is_some()) {
                if to != *x {
                let (a, b) = (self.kid(n, 0), self.kid(n, 1));
                let (a, b) = (self.kid(t, 0), self.kid(t, 1));
                let (by, cases) = match op {
                let (up, down) = ((false, a, b), (false, b, a));
                let [a, b, q, r] = [a, b, n, r].map(|it| self.valued(it));
                let [a, b] = [low, high].map(|side| {
                let above = (false, self.suc(y), x);
                let bits = |it: i128| it.saturating_mul(a.bits().into());
                let cases = [vec![(false, n[0], b)], vec![(false, n[1], a)]];
                let hard = self.of_numbers.too_hard.contains(&self.put_for(r));
                let it = self.over_classes(&sum);
                let k = self.operated(n).expect("an operation");
                let known = &mut self.numbers.known;
                let mut it = self.put_in(it, &all);
                let of = |y| self.numbers.known.rows_of.get(&y).iter().copied();
                let r = self.operate(K::Mod, &[a, b]);
                let r = self.operate(K::Mod, &[self.kid(q, 0), self.kid(q, 1)]);
                let says = Says {
                let Some((at, vars, no)) =
                let times = (b.to_i128()).filter(|&it| bits(it) <= BITS.into())?;
                let to = self.put_for(*x);
                match b.is_zero() {
                next => it.b == a && matches!((next, exs.node(b)), (Node::Num(_), Node::Num(_))),
                Node::Suc(less) => (*less, it.b) == (b, a),
                None => low = at + 1,
                None => return Ok(None),
                None => terms.push((it, k.clone())),
                Ok(())
                Ok(())
                Ok(None)
                Ok(None)
                orders.push(self.by_contra([x, y], (at, vars[0]), no));
                return Ok(Some(no));
                return Ok(true);
                return p;
                return Some(Broken::Operation(op, n));
                return;
                rows.extend(self.class(it).into_iter().flat_map(of));
                self.broken.at(Count::Arithmetic);
                self.changed();
                self.changed();
                self.changed();
                self.changed();
                self.changed();
                self.clashes(no, self.kit.absurd);
                self.cut(if self.ground {
                self.meets(self.root(n), n);
                self.meets(stayed, N(n));
                self.numbers.back.joined.push(n);
                self.numbers.back.joined.push(stayed);
                self.numbers.known.cased.contains(&n) || self.numbers.back.settled.contains(&n);
                self.numbers.known.given_up.0 = self.numbers.known.rows.len() as u64;
                self.numbers.unequal.push((a, b, no));
                self.numbers.values.insert(it, k);
                self.numbers.values.insert(x, k);
                self.of_numbers.needed_a_case = true;
                self.of_numbers.needed_a_case |=
                self.of_numbers.too_hard.extend(vars);
                self.operation(n)
                self.row(says, Rc::new(b.1.plus(&-Int::ONE, &a.1)), By::Bound(t, k));
                self.take_in(vec![n]);
                self.take_in(vec![x]);
                self.take_in_both(a, b);
                Some((place, _, no)) if !self.proofs.names(no, place) => return Ok(Some(no)),
                Some((place, vars, no)) => both[k] = Some(self.lam(place, &vars, no, Of::Untold)),
                Some(_) => high = at,
                Some(K::Div) => self.divides(x),
                Some(K::Mod) => todo.push(self.operate(K::Div, &[self.kid(x, 0), self.kid(x, 1)])),
                Some(K::Sub | K::Min | K::Max) => self.numbers.known.by_cases.push(x),
                Some(n) => c = c + self.times(k, &n),
                Some(self.valued(n)) == self.operated(n)
                true
                vars.push(x);
                || self.stands(n).is_some_and(|it| self.standing(it) == 3)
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
                });
                };
                };
                };
            && let Some(&t) = (self.numbers.known.by_cases).get(self.numbers.known.bounded.at())
            && self.call.is_as_any_other(self.tc)
            && self.summands(a).is_none()
            && values.get(&other) != self.numeral(first).or(values.get(&first))
            &Vec::from_iter(args),
            (self.numbers.known.doubtful).get(self.numbers.known.gone_through.at())
            (self.valued(a) == self.valued(b) && open(self, a) && open(self, b))
            *kept = (version, Map::default());
            .for_each(|it| _ = self.numbers.known.cased.insert(it));
            .for_each(|it| self.numbers.back.ordered.push(it));
            .or_insert_with(|| a_law(self.tc, &mut self.kit, op, k));
            // (the denial has to be read as the goal is)
            // (the goal may not need these rows, so the search goes on without values for them)
            [(b, a), (a, b)].into_iter().try_for_each(|(x, y)| {
            _ => {
            all + self.times(k, &its)
            Answer::Refuted(it) => Ok(Some(self.refuted(it, &from, &vars))),
            Answer::Stopped => {
            Answer::Stopped if !hard && share < A_RUN => Err(Stop::Count(Count::Steps)),
            Answer::Values(all) => {
            at = (low + high) / 2;
            Broken::Operation(_, t) => [t; 2],
            Broken::Operation(K::Div, q) => {
            Broken::Operation(K::Sub, t) => [self.operate(K::Add, &[t, self.kid(t, 1)]); 2],
            Broken::Operation(op, t) => {
            Broken::Unequal(a, b, _) => [self.suc(a), self.suc(b)],
            Broken::Unequal(a, b, no) => {
            by,
            by[k] = By::Proof(p);
            crate::omega::write::refutation(self.tc, &mut self.kit, &asked, &it.it).term
            exs,
            facts,
            facts,
            facts.push((says, by));
            false => (had, n),
            false => self.order(a, b),
            false => self.tc.more(A_RUN + A_ROW * all.len() as u64),
            false if self.ground => left - left / 8,
            for &(x, _) in it.terms.iter().filter(|it| places.insert(it.0)) {
            for (k, [low, high]) in op.into_iter().flat_map(bounds).enumerate() {
            for (x, j) in &sum.terms {
            for k in 0..2 {
            for x in self.class(root) {
            goal,
            if !(self.is_satisfied(at) || self.is_given_up(at) || self.filled_in(at))
            if !holds {
            if !self.numbers.known.atoms.insert(x) {
            if a != 0 || b != 0 {
            if bottom && self.is_a_number(a) {
            if hard {
            if k == all.len() {
            if let Some(k) = self
            if let Some(K::Sub | K::Min | K::Max | K::Div | K::Mod) = op {
            if let Some(n) = a.checked_sub(1) {
            if let Some(n) = self.class(x).into_iter().filter(known).find(computes) {
            if let Some(no) = self.solve(true)? {
            if let Some(p) = direct.filter(|&p| !self.proofs.names(p, place)) {
            if moved && self.valued(a) != self.valued(b) {
            if same {
            if says.eq {
            if seen { self.see(n) } else { self.add(n) }
            if self.numbers.known.orders.get(&(a, b)).is_some() {
            if self.numbers.values.get(&it).is_none() {
            if self.standing(x) != 2 {
            if self.stands(n).is_some_and(|it| self.standing(it) == 3)
            if self.summands(n).is_some() {
            it = it.plus(&k, &all[&x]);
            it,
            K::Div => a.div_floor(&b),
            K::Div if b.is_zero() => b,
            K::Max => a.max(b),
            K::Min => a.min(b),
            K::Mod => a.rem_euclid(&b),
            K::Mod if b.is_zero() => a,
            K::Mul => self.by_its_monomials(n).unwrap_or(a * b),
            K::Sub => (a - b).max(Int::ZERO),
            kept.push(it?);
            let (a, b, no) = self.numbers.unequal[k];
            let (exs, says) = (&self.of_numbers.exs, Says { eq: false, a, b });
            let (it, by, [a, b]) = (it.clone(), by.clone(), [a, b].map(|n| self.summed(n).0));
            let (it, by, _) = &self.of_numbers.refuted[k as usize];
            let (it, of) = (self.term(a), Of::Type(self.ty(of)));
            let (least, of) = (self.tc.m.data(self.kit.le.0).first_con, self.order(b, a));
            let (x, k) = it.terms.remove(k);
            let [a, b] = [went, stayed].map(|it| self.numbers.known.stands.get(it.0));
            let a = Vec::from_iter(it.terms.into_iter().map(|(x, k)| (place(x), k)));
            let all = [self.kid(t, 0), self.kid(t, 1), t].map(|n| self.summed(n));
            let asked = it.asked(&self.of_numbers.exs, rows, goal);
            let at = (by.iter()).position(|it| matches!(it, By::Proof(p) if *p == denial));
            let bottom = matches!(self.view(empty), View::Data(d, ..) if d == self.kit.bottom.0);
            let by = self.by(K::DivAny, &[x, y], Of::Path(whole, a));
            let computes = |&n: &N| {
            let denies = |it: Says| match exs.node(it.a) {
            let direct = goal.and_then(|_| self.planned(it, by, goal));
            let down = self.pf(Pf::Con(least, [it].into()), of);
            let eq = self.numbers.known.rows[at as usize].says.eq;
            let free = op != K::Div && !tied && unvalued(self, n);
            let goal = (at.filter(|&at| denies(it.facts[at]))).map(|at| (says, at, ty));
            let hard = self.of_numbers.too_hard.contains(&self.put_for(n));
            let holds = if free || hard || known {
            let it = self.over_classes(&sum);
            let it = self.put_for(*x);
            let it = self.put_for(n);
            let its = self.numbers.values.get(x)?.clone();
            let its = self.of_an_atom(*x);
            let k = *had
            let k = self.numeral_term(&all[at]);
            let known =
            let known = |&n: &N| self.numbers.known.atoms.contains(&n);
            let moved = self
            let mut row = vec![(facts.len(), Int::ONE)];
            let n = self.numbers.known.by_cases[k];
            let op = self.operation(n).expect("an operation");
            let op = self.operation(t).filter(|&it| it != K::Div);
            let op = self.operation(x);
            let open = |s: &mut Self, n| {
            let p = match by[k] {
            let path = self.both_ways(a, b, [by, down]);
            let place = |x| vars.binary_search(&x).expect("a variable");
            let Row { says, sum, .. } = self.numbers.known.rows[at].clone();
            let Row { says, sum, by } = self.numbers.known.rows[from[k] as usize].clone();
            let rows = &|k| it.rows[&k].clone();
            let same = it.0 == had.0;
            let sum = self.numbers.known.rows[at as usize].sum.clone();
            let x = self.put_for(*x);
            let y = self.term(b);
            list.push(p);
            Marks::new(),
            match op {
            match self.follows_le_flat(n, k)? {
            match self.numeral(it).cloned() {
            match self.refuted_under(&cases[k], (true, of))? {
            matches!(self.operation(it), Some(K::Sub | K::Min | K::Max))
            None
            None => 2 - u8::from(self.numbers.values.get(&n).is_some()),
            None => Ok(None),
            None => self.operated(it).unwrap_or(free),
            Of::Type(self.kit.absurd),
            return Err(Stop::Count(Count::Cases));
            return k.clone();
            return k.clone();
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(Some(p));
            return Ok(Some(p));
            return Ok(Some(self.explain(a, b)));
            return Ok(Some(Some(self.both_ways(a, b, [orders[1], orders[0]]))));
            return self.a_row(true, first, other, By::Same(first, other));
            return self.a_row(true, whole, a, By::Proof(by));
            return self.follows_eq(a, b).map(Some);
            return;
            rows,
            rows,
            rows.insert(k, row);
            rows.into_iter().all(|at| self.is_satisfied(at)) && self.what_is_broken().is_none();
            rows.push((at, it));
            same
            self.assumed(place, it);
            self.bound_operations();
            self.changed();
            self.join(path);
            self.lam(place, &[x], no, Of::Untold),
            self.meets(self.root(x), x);
            self.numbers.back.gone_through.0 += 1;
            self.numbers.checked = self.numbers.version;
            self.numbers.denied.0 += 1;
            self.numbers.joined.0 += 1;
            self.numbers.known.bounded.0 += 1;
            self.numbers.known.by_cases.push(q);
            self.numbers.known.gone_through.0 += 1;
            self.numbers.known.orders.insert((a, b), p);
            self.numbers.known.rows[at as usize].sum.clone(),
            self.numbers.known.stands.set(root.0, n.0 + 1);
            self.numbers.seen.0 += 1;
            self.numbers.values.back(&mut &marks[..]);
            self.numbers.values.back(&mut &marks[..]);
            self.numbers.values.back(&mut &values[..]);
            self.numbers.values.insert(x, Int::ZERO);
            self.spares_the_tries(spent.long);
            self.term(a),
            self.term(b),
            self.toil(1 + it.terms.len() as u64 + it.long_work(&Int::ONE));
            self.toil(1);
            self.toil(all[&x].long_work(&k));
            Some([]) => 0,
            Some(_) => 3,
            Some(_) => self.valued(it),
            Some(all + self.times(k, &its))
            Some(Broken::Operation(..)) if self.worked_through() => Ok(None),
            Some(it) => self.in_cases(it),
            Some(t)
            true => (n, had),
            true => A_RUN / 10,
            true => self.equation(a, b),
            vars,
            vars,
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
            } else if (self.operation(n)).is_some_and(|it| it != K::Mul && it != K::Pow)
            } else if it.c < all[k].c {
            } else if op == K::Div {
            } else {
            } else {
            })
            };
            };
            };
            };
            };
        &'a self,
        &mut self,
        &mut self,
        &mut self,
        &self.numbers.known.by_cases
        (0..self.numbers.unequal.len()).find_map(|k| {
        (all.terms.iter().all(|it| told(self, it.0))).then(|| self.value(n))
        (cases, of): (bool, Option<N>),
        (op != K::Mul || a.bits().min(b.bits()) <= BITS).then_some(())?;
        (plan.follows() == goal.is_some()).then_some(())?;
        (self.of_numbers.refuted).push((it, by, Err(goal.map(|it| (it.0, it.1)))));
        (sum.terms.iter()).fold(sum.c.clone(), |all, (x, k)| {
        )))
        );
        *kept = Ok(term);
        // (a sum that stands for a class with an atom in sight gives way to it)
        // (among many, a bound of its own keeps a number apart from all the others at once)
        // (long numerals do not use up the share of a try)
        // (of inequalities over one sum the sharpest serves)
        // (the case that the values of the arguments are in comes first, since it is the likelier to leave values)
        // (the last is asked first, since most numbers have no bound)
        // (the values of the case stay as they are)
        // (what is at most 0 is 0, and calls compute with that; not where the term is read, since a value carried along this path does not)
        // (working it out may come back to the same class)
        // An operation with no value comes to what its arguments give, unless an equation may lead from them back to it.
        /// changes whenever a value may change; `checked` is the version that was last solved
        /// for a class, by its root: the term that stands for it, plus one
        /// for atoms that stand, or stood, for their classes
        /// how many of those that go by cases have their bounds among the rows
        /// how many rows there were when a run last used up its share
        /// rows that the values may break, and how many of them have been gone through
        /// the atoms whose values go by cases
        /// those of which a case is assumed; where a run was too hard, the values may still break that case
        ];
        a * b
        a: N,
        all
        all.dedup();
        all.into_iter()
        all.retain(|&n| self.operation(n).is_some_and(|it| it != K::Pow));
        all.sort_unstable();
        all.sort_unstable();
        all: &[(bool, N, N)],
        Asked {
        atoms: Once<N>,
        b: N,
        bounded: Number,
        by_cases: Stack<N>,
        cased: Once<N>,
        checked: Number,
        denied: Number,
        doubtful: Stack<u32>,
        exs: &'a Exs,
        for &it in kept.iter() {
        for (at, it) in rows {
        for (x, _) in &sum.terms {
        for (x, k) in &sum.terms {
        for at in 0..self.numbers.known.rows.len() {
        for k in 0..self.numbers.known.by_cases.len() {
        for k in [first, 1 - first] {
        for k in it.rows_used() {
        for k in used {
        for n in [q, r, product] {
        for n in all {
        given_up: Number,
        goal: Option<(Says, usize)>,
        goal: Option<(Says, usize, Val)>,
        gone_through: Number,
        holds
        holds
        if !holds {
        if !holds {
        if !may {
        if kept.0 != version {
        if known(a, b) && known(b, a) || self.lin(a) == self.lin(b) {
        if let (false, By::Proof(p)) = (eq, by) {
        if let Err(it) = done {
        if let Pf::Refuted(k, _) = self.proofs.row(no).is {
        if let Some(&p) = self.numbers.known.orders.get(&(a, b)) {
        if let Some(k) = kept.1.get(&it) {
        if let Some(k) = known.or(self.numbers.values.get(&it)) {
        if orders.iter().all(|&p| !self.proofs.names(p, place)) {
        if self.numbers.checked.0 != self.numbers.version.0 {
        if self.numeral(b).is_some_and(Int::is_zero)
        if self.same(a, b) {
        if self.standing(other) == 3 {
        if self.tries > 0 {
        if self.used.cases > self.most(CASES) {
        if self.value(a) > self.value(b) {
        if values.get(&other).is_some()
        it
        it: Rc<Refuted>,
        joined: Number,
        k
        kept.1.insert(it, free.clone());
        kept: &mut Vec<(bool, N, N)>,
        known.doubtful.push(at);
        known.or(self.stands(x)).unwrap_or(self.root(x))
        known.rows.push(Row { says, sum, by });
        known: Known,
        let (a, b) = (self.kid(q, 0), self.kid(q, 1));
        let (above, version) = (self.suc(b), self.numbers.version);
        let (answer, spent) = decide(&all, vars.len(), share);
        let (by, a, b, more, cases): (_, _, _, _, [Vec<_>; 2]) = match it {
        let (eq, x, y) = cases[0][0];
        let (exs, rows) = (&self.of_numbers.exs, &|k| it.rows[&k].clone());
        let (facts, by) = facts.into_iter().unzip();
        let (facts, vars) = (&self.facts[..], &self.vars[..]);
        let (first, other) = match self.standing(n) < self.standing(had) {
        let (it, _, kept) = &mut self.of_numbers.refuted[which as usize];
        let (k, above) = (self.term(less), self.suc(r));
        let (mut all, mut from, mut had) = (Vec::<Constraint>::new(), Vec::new(), Map::default());
        let (mut c, mut terms) = (sum.c.clone(), Vec::new());
        let (mut facts, mut rows, mut put) = (Vec::new(), Map::default(), Map::default());
        let (mut low, mut high) = (0, all.len());
        let (mut marks, cx, place) = (Marks::new(), self.cx, self.a_place());
        let (mut marks, cx, place) = (Marks::new(), self.cx, self.a_place());
        let (mut marks, mut rows) = (Marks::new(), Vec::new());
        let (mut marks, sum) = (
        let (mut todo, mut met, mut rows) = (vec![first], Set::default(), Vec::new());
        let (mut vars, mut places) = (Vec::new(), Set::default());
        let (n, zero) = (self.suc_of(it), self.numeral_term(&Int::ZERO));
        let (ty, denial) = (self.ty(says), self.variable(x));
        let (used, atoms) = (plan.facts.clone(), plan.atoms().to_vec());
        let (x, _) = self.bind(place, Name(0), ty);
        let [a, b] = [0, 1].map(|k| self.valued(self.kid(n, k)));
        let [x, y] = [a, b].map(|it| u64::from(it.bits() / 64));
        let [x, y] = [a, b].map(|n| self.lin(n));
        let [x, y] = [a, b].map(|n| self.summed(n));
        let [x, y] = [x, y].map(|it| self.valued(it));
        let add = |all: Int, (x, k): &(N, Int)| {
        let all = self.lin(self.stands(n).unwrap_or(n));
        let all = Vec::from_iter(self.users_of(a).filter(between));
        let args = (front.into_iter().chain(more)).chain(both.into_iter().flatten());
        let args = [
        let args = [0, 1].map(|k| self.term(self.kid(t, k)));
        let args = [self.term(a), self.term(b), up, down];
        let asked = it.asked(exs, rows, goal.map(|it| (it.0, it.1)));
        let at = known.rows.len() as u32;
        let atom = |it: &N| self.summands(*it).is_none() && self.is_seen(*it);
        let atoms = Vec::from_iter(sum.terms.iter().map(|it| it.0));
        let between = |&it: &N| {
        let by = self.by(K::DivFact, &[x, k], Of::Path(whole, a));
        let by = self.by(K::ModFact, &[x, k], Of::Untold);
        let done = done.and_then(|()| {
        let done = far.into_iter().try_for_each(|it| {
        let f = self.pf(Pf::Tm(law), Of::Untold);
        let far = (kept.len() >= FEW_APART).then_some((false, far, b));
        let far = self.numeral_term(&Int::from(1_009 * kept.len() as i128));
        let first = usize::from(more.is_none() && if eq { x != y } else { x > y });
        let free = Int::from(FREE + 1_009 * i128::from(it.0));
        let front = [self.term(a), self.term(b), self.a_type(self.kit.absurd)];
        let had = self.numbers.known.stands.get(root.0).checked_sub(1).map(N);
        let hard = (vars.iter()).any(|x| self.of_numbers.too_hard.contains(x));
        let hard = |it: &(N, Int)| self.of_numbers.too_hard.contains(&self.put_for(it.0));
        let holds =
        let holds = self.is_satisfied(at);
        let it = Rc::new(Refuted {
        let it = self.over_classes(&sum);
        let it = self.over_classes(&sum);
        let it = self.stands(x).unwrap_or(self.root(x));
        let k = match self.summands(it) {
        let kept = &mut self.of_numbers.worked_out;
        let known = &mut self.numbers.known;
        let known = &self.numbers.known;
        let known = self.form(x).and_then(|it| self.numeral(it));
        let known = self.form(x).filter(|&it| self.numeral(it).is_some());
        let known = |x, y| self.numbers.known.orders.get(&(x, y)).is_some();
        let law = *(self.of_numbers.laws.entry((op as u8, k)))
        let left = self.until.saturating_sub(self.steps());
        let less = (self.numeral(b).filter(|k| k.is_pos())).map(|k| k - &Int::ONE);
        let less = self.numeral_term(&less);
        let long = all.iter().map(|it| u64::from(it.bits() / 128));
        let may = self.refuted_under(all, (true, None))?.is_none();
        let met = met.flat_map(|k| [k - &Int::ONE, k.clone()]);
        let met = self.equal.seen.iter().filter_map(|&it| self.numeral(it));
        let mut all = self.numbers.known.atoms.all().to_vec();
        let mut all = Solved::default();
        let mut all = Vec::from_iter(met.filter(|k| *k >= now).chain(near));
        let mut at = high - 1;
        let mut both = [None; 2];
        let mut list = Vec::from_iter(atoms.into_iter().map(|x| self.term(N(x))));
        let mut marks = Marks::new();
        let mut orders = Vec::new();
        let mut values = Marks::new();
        let mut values = Marks::new();
        let near = (0..=NEAR).map(|k| &now + &Int::from(k));
        let no = self.refuted_under(&[(false, above, a)], (cases, None));
        let no = self.solve(cases);
        let number = self.of_numbers.refuted.len() as u32 - 1;
        let of = if let Broken::Operation(_, t) = it {
        let op = self.operation(n)?;
        let op = self.operation(t).expect("an operation");
        let p = if eq { self.as_path(p, a, b) } else { p };
        let p = self.variable(x);
        let plan = Plan::of(self.tc, &asked, &it.it);
        let product = self.operate(K::Mul, &[b, q]);
        let r = self.operate(K::Mod, &[a, b]);
        let root = self.root(n);
        let Row { says, sum, .. } = self.numbers.known.rows[at as usize].clone();
        let says = self.order(a, b);
        let says: St = match eq {
        let seen = self.is_seen(q) || self.is_seen(r);
        let share = match hard {
        let share = share.min(self.tc.room());
        let Some(down) = self.follows_le(b, a)? else {
        let Some(had) = had.filter(|&it| it != n) else {
        let Some(less) = less else {
        let Some(now) = self.told_value(n) else {
        let Some(up) = self.follows_le(a, b)? else {
        let sum = Rc::new(y.1.plus(&-Int::ONE, &x.1));
        let sum = self.lin(n);
        let sum = self.lin(self.stands(n).unwrap_or(self.root(n)));
        let term = kept.unwrap_or_else(|goal| {
        let tied = self.numbers.known.by_cases.iter().any(tied);
        let tied = |&n: &N| unvalued(self, n) && !self.has_no_equal(n);
        let told = |s: &Self, x: N| s.stands(x).is_some_and(|it| s.standing(it) < 2);
        let ty = goal.map_or(self.kit.absurd, |it| it.2);
        let ty = self.ty(says);
        let unvalued = |s: &Self, n| s.stands(n) == Some(n) && s.standing(n) == 2;
        let values = &self.numbers.values;
        let vars = Vec::from_iter(all.iter().map(|&it| self.assumed(place, it)));
        let vars = Vec::from_iter(vars.iter().map(|x| self.ex(Node::At(x.0))));
        let version = (self.numbers.version.0, self.equal.joined.len());
        let whole = self.operate(K::Add, &[product, r]);
        let worth = it.terms.iter().try_fold(it.c.clone(), add);
        let x = self.term(a);
        Lin { c, terms }
        match answer {
        match if cases { self.what_is_broken() } else { None } {
        match it {
        match self.summands(n) {
        met.insert(first);
        mut by: Vec<By>,
        of.into_iter()
        Ok(all.get(low).cloned())
        Ok(may)
        Ok(no?.map(|(place, vars, no)| self.by_contra([a, b], (place, vars[0]), no)))
        Ok(no?.map(|no| (place, vars, no)))
        Ok(Some(self.both_ways(a, b, [up, down])))
        Ok(Some(self.by(
        orders: Table<(N, N), P>,
        pub back: super::returns::Returns,
        rows.sort_by_key(|it| it.0);
        rows: &'a dyn Fn(usize) -> Vec<(usize, Int)>,
        rows: Stack<Row>,
        rows_of: Lists<N, u32>,
        seen: Number,
        self.a_row(eq, a, b, By::Proof(p));
        self.a_row(false, a, b, By::Proof(by));
        self.a_row(false, above, b, By::Proof(by));
        self.a_row(true, whole, a, By::Proof(by));
        self.add(a);
        self.add(a);
        self.add(b);
        self.add(b);
        self.app(f, &Vec::from_iter(args.into_iter().chain(given)), of)
        self.bound_operations();
        self.by(K::BothWays, &args, Of::Path(a, b))
        self.by(K::ByContra, &args, Of::Type(ty))
        self.catch_up();
        self.catch_up();
        self.catch_up();
        self.catch_up();
        self.changed();
        self.changed();
        self.changed();
        self.changed();
        self.changed();
        self.class(of).into_iter().filter(atom).min()
        self.cx = cx;
        self.cx = cx;
        self.descend();
        self.descend();
        self.follows(a, b, false)
        self.follows(a, b, true)
        self.follows_eq(a, b).map(Some)
        self.give_values(&sum);
        self.hand_back()
        self.has_steps()?;
        self.numbers.checked = self.numbers.version;
        self.numbers.checked = self.numbers.version;
        self.numbers.known.back(&mut &marks[..]);
        self.numbers.known.back(&mut &marks[..]);
        self.numbers.known.mark(&mut marks);
        self.numbers.known.mark(&mut marks);
        self.numbers.known.stands.get(root.0).checked_sub(1).map(N)
        self.numbers.known.stands.set(root.0, first.0 + 1);
        self.numbers.values.back(&mut &marks[..]);
        self.numbers.values.back(&mut &values[..]);
        self.numbers.values.changes() as u64
        self.numbers.values.mark(&mut marks);
        self.numbers.values.mark(&mut marks);
        self.numbers.values.mark(&mut marks);
        self.numbers.values.mark(&mut values);
        self.numbers.values.mark(&mut values);
        self.numbers.version = version;
        self.numbers.version.0
        self.numbers.version.0 = self.of_numbers.versions;
        self.of_numbers.needed_a_case = true;
        self.of_numbers.versions += 1;
        self.of_numbers.worked_out.1.insert(it, k.clone());
        self.planned(it, by, None).expect("a plan")
        self.probe();
        self.probe();
        self.put_in(it, all)
        self.row(Says { eq, a: x.0, b: y.0 }, sum, by);
        self.see(a);
        self.see(b);
        self.sum_valued(&sum)
        self.take_in(atoms);
        self.take_in(x.terms.iter().chain(&y.terms).map(|it| it.0).collect());
        self.tc.spend(spent.steps);
        self.toil(1 + sum.terms.len() as u64 + sum.long_work(&Int::ONE));
        self.toil(1 + sum.terms.len() as u64 + u64::from(sum.c.bits() / 256));
        self.toil(self.equal.seen.len() as u64 + long.sum::<u64>());
        self.toil(self.numbers.known.atoms.all().len() as u64);
        self.toil(sum.terms.len() as u64 + u64::from(sum.c.bits() / 256));
        self.toil(u64::from(a.bits() / 64 + 1) * u64::from(b.bits() / 64 + 1));
        self.toil(x * y / 2 + (x + y) / 4);
        self.until += spent.long * u64::from(self.tries > 0);
        self.used.cases += 1;
        self.valued(n)
        Some(match op {
        Some(self.pf(Pf::Refuted(number, list.into()), Of::Type(ty)))
        stands: ByTerm<u32>,
        sum.terms.iter().for_each(|it| known.rows_of.push(it.0, at));
        term
        terms.dedup_by(|it, had| {
        terms.retain(|it| !it.1.is_zero());
        terms.sort_by_key(|it| it.0);
        u64::from(at) < known.given_up.0 && known.rows[at as usize].sum.terms.iter().any(hard)
        unequal: Stack<(N, N, P)>,
        values: Table<N, Int>,
        vars.sort_unstable();
        version: Number,
        while let Some(&(a, b, no, empty)) = self.denied().get(self.numbers.denied.at()) {
        while let Some(&(went, stayed)) = self.equal.joined.get(self.numbers.joined.at()) {
        while let Some(&at) =
        while let Some(&n) = (self.numbers.back.joined).get(self.numbers.back.gone_through.at()) {
        while let Some(&n) = self.equal.seen.get(self.numbers.seen.at()) {
        while let Some(at) = todo.pop() {
        while let Some(k) = it.terms.iter().position(|it| all.contains_key(&it.0)) {
        while let Some(x) = todo.pop() {
        while low < high {
        while self.used.cases >= MANY
        worth.is_some_and(|it| it.is_zero() || !says.eq && it.is_pos())
        x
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
        } else if let Some(p) = self.same_sum(a, b) {
        } else if self.value(a) != self.value(b) {
        } else {
        })
        })
        })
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
        };
        };
        };
    ) -> Asked<'a> {
    ) -> Option<P> {
    ) -> Try<Option<(Under, Vec<V>, P)>> {
    ) -> Try<Option<Option<P>>> {
    // Solving.
    // Values.
    /// `a ≡ b`, from `a ≤ b` and `b ≤ a`.
    /// `a ≤ b`, from ⊥ under the variable `x : b < a` of this place.
    /// `b - a`
    /// `by` proves `a ≤ b`.
    /// `n`, of the class of `root`, counts for the arithmetic from now on.
    /// `of`: the operation of which they are a case.
    /// a bound, by its place in [`bounds`], that holds of this operation in both its cases
    /// a case of `-`, `min`, `max` or a division has been made, or spared by working the operation out
    /// A law of the operation `t` ([`a_law`]), at its arguments and these proofs.
    /// A numeral ranks first, then an atom that has a value, any atom, a sum.
    /// A proof of `a ≡ b` by the arithmetic alone, noted with its ends.
    /// A proof of `a ≤ b` by the arithmetic alone.
    /// A proof of ⊥ under these assumptions, each an equation or an order, with the place and the variables that stand for them.
    /// A proof of ⊥; else the values are mended so that they satisfy all rows and, with `cases`, respect all that goes by cases.
    /// A proof of ⊥; or of the order `goal`, of this type, if it follows with no use of the fact that denies it.
    /// An atom in sight among the terms of the class.
    /// each with the proofs of its facts, and its term or, until that is written, the order that it proves
    /// Else their equation, if it follows.
    /// Finds values or a clash, if anything has changed, and hands back what follows at once. Whether anything was added.
    /// For write.rs: the closed function of `Pf::Refuted`, which is to be applied to that proof's list.
    /// How often a value has been given on the way to the case: while it stays, so do the values.
    /// It was there when a run used up its share, and names an unknown of such a run.
    /// Its value, if the facts of the case speak of it.
    /// None if the values could be changed so that the two differ and all orders in `kept` hold; the order that parts them joins `kept`.
    /// Once many cases have been made, what holds of an operation in both its cases is a row, which spares most of them.
    /// Puts the rows that share unknowns with this one to the decision procedure.
    /// sums as the writer of proofs takes them; an atom is a term, by its number
    /// Takes in the classes that were joined, the terms that came into sight and the equations that were denied.
    /// The equations among the rows, each solved for its last unknown that has the factor 1 or -1.
    /// The least upper bound that follows with no case, among the numerals in sight, those just below them, and those near its value.
    /// The operations whose values go by cases.
    /// The product, paid for by the lengths of its factors.
    /// The rows that a quotient and its remainder bring.
    /// The same, with no case of `-`, `min`, `max`, a division or `≢`.
    /// the steps that went into keeping many pairs apart
    /// The terms that the cases name beside the operation and its arguments.
    /// the two terms are the same
    /// These atoms count for the arithmetic from now on, with what their operations bring.
    /// unknowns of a run that used up its share
    /// values that were worked out at this version, with so many classes joined
    /// What a number comes to at the values of the case.
    /// What an operation comes to at the values of its arguments.
    /// What is put for an atom: the numeral or the atom that stands for its class.
    /// What is undone after assumptions that the arithmetic makes for itself (`refuted_under`).
    /// Whether all is respected once each operation but a power that has a value is worked out from its arguments, parts first.
    /// Whether the row holds once its unknowns that have no value yet get one: what they compute to, or 0.
    /// Whether the values could be changed so that these orders hold. If so, they are.
    Bound(N, usize),
    by: By,
    facts: Vec<Says>,
    fn a_row(&mut self, eq: bool, a: N, b: N, by: By) {
    fn an_atom(&self, of: N) -> Option<N> {
    fn asked<'a>(
    fn assumed(&mut self, place: Under, (eq, a, b): (bool, N, N)) -> V {
    fn bound_operations(&mut self) {
    fn changed(&mut self) {
    fn divides(&mut self, q: N) {
    fn filled_in(&mut self, at: u32) -> bool {
    fn follows(&mut self, a: N, b: N, cases: bool) -> Try<Option<P>> {
    fn give_values(&mut self, sum: &Lin) {
    fn in_cases(&mut self, it: Broken) -> Try<Option<P>> {
    fn is_given_up(&self, at: u32) -> bool {
    fn is_satisfied(&mut self, at: u32) -> bool {
    fn meets(&mut self, root: N, n: N) {
    fn of_an_atom(&mut self, x: N) -> Int {
    fn over_classes(&mut self, sum: &Lin) -> Lin {
    fn planned(
    fn put_for(&self, x: N) -> N {
    fn put_in(&mut self, mut it: Lin, all: &Solved) -> Lin {
    fn refuted(&mut self, it: Refutation, from: &[u32], vars: &[N]) -> P {
    fn refuted_under(
    fn row(&mut self, says: Says, sum: Rc<Lin>, by: By) {
    fn run_from(&mut self, first: u32) -> Try<Option<P>> {
    fn solve(&mut self, cases: bool) -> Try<Option<P>> {
    fn standing(&self, n: N) -> u8 {
    fn stands(&self, n: N) -> Option<N> {
    fn suc_of(&mut self, it: Broken) -> [N; 2] {
    fn sum_valued(&mut self, sum: &Lin) -> Int {
    fn take_in(&mut self, mut todo: Vec<N>) {
    fn take_in_both(&mut self, a: N, b: N) {
    fn what_is_broken(&mut self) -> Option<Broken> {
    fn worked_through(&mut self) -> bool {
    it: Refutation,
    laws: Map<(u8, usize), Tm>,
    Operation(K, N),
    Proof(P),
    pub exs: Exs,
    pub fn both_ways(&mut self, a: N, b: N, [up, down]: [P; 2]) -> P {
    pub fn by_a_law(&mut self, t: N, k: usize, given: Option<P>, of: Of) -> P {
    pub fn by_cases(&self) -> &[N] {
    pub fn by_contra(&mut self, [a, b]: [N; 2], (place, x): (Under, V), no: P) -> P {
    pub fn catch_up(&mut self) {
    pub fn check_the_numbers(&mut self) -> Try<bool> {
    pub fn equations_solved(&mut self) -> Solved {
    pub fn follows_eq(&mut self, a: N, b: N) -> Try<Option<P>> {
    pub fn follows_le(&mut self, a: N, b: N) -> Try<Option<P>> {
    pub fn follows_le_flat(&mut self, a: N, b: N) -> Try<Option<P>> {
    pub fn greatest(&mut self, n: N) -> Try<Option<Int>> {
    pub fn in_solved_form(&mut self, n: N, all: &Solved) -> Lin {
    pub fn know_an_order(&mut self, a: N, b: N, by: P) {
    pub fn may_keep(&mut self, all: &[(bool, N, N)]) -> Try<bool> {
    pub fn operated(&mut self, n: N) -> Option<Int> {
    pub fn refutation(&mut self, which: u32) -> Tm {
    pub fn times(&mut self, a: &Int, b: &Int) -> Int {
    pub fn told_apart(
    pub fn told_value(&mut self, n: N) -> Option<Int> {
    pub fn value(&mut self, n: N) -> Int {
    pub fn version(&self) -> u64 {
    pub fn version_of_the_values(&mut self) -> u64 {
    pub for_many: u64,
    pub needed_a_case: bool,
    pub struct Known {
    pub struct Numbers {
    pub sums: Map<N, (Ex, Rc<Lin>)>,
    pub(super) fn valued(&mut self, n: N) -> Int {
    refuted: Vec<(Rc<Refuted>, Vec<By>, Result<Tm, Option<(Says, usize)>>)>,
    rows: Map<usize, Vec<(usize, Int)>>,
    Same(N, N),
    says: Says,
    sum: Rc<Lin>,
    too_hard: Set<N>,
    Unequal(N, N, P),
    vars: Vec<Ex>,
    versions: u64,
    worked_out: ((u64, usize), Map<N, Int>),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A class is one unknown, for which one of its terms *stands*: a numeral, else an atom, else a sum. A *row* is an order or an
//! equation with its proof. The values satisfy all rows that have been gone through, short of a run that used up its share, so only
//! Linear arithmetic over the classes of numbers, the cases of `-`, `min`, `max`, division and `≢`, and the values.
//! what a new row touches is solved anew.
/// A number of which nothing is known gets a value of its own from here on.
/// A power is worked out at the values up to so many bits, and a product if one factor has no more.
/// A refutation, with what the writer asks of it.
/// From so many cases on, the bounds of operations are rows.
/// How far above its value a number's bound is looked for.
/// The steps of one run of the decision procedure, and the count of these cases in a search.
/// The steps that a run has more for each row.
/// Unknowns that the equations tell, as sums over the others.
/// Up to so many pairs are kept apart one by one.
/// What lasts for the search.
/// What the values break.
const A_ROW: u64 = 64;
const A_RUN: u64 = 10_000;
const BITS: u32 = 1_024;
const CASES: u64 = 20_000;
const FEW_APART: usize = 6;
const FREE: i128 = 1_000_003;
const MANY: u64 = 12;
const NEAR: i128 = 15;
enum Broken {
enum By {
impl Refuted {
impl Search<'_, '_, '_> {
pub struct Kept {
pub type Solved = Map<N, Lin>;
struct Refuted {
struct Row {
undone! {
undone! {
use antt_values::{Map, Name, Set, Tm, Val, View};
use crate::int::Int;
use crate::linear::{Answer, Constraint, Refutation, decide};
use crate::omega::kit::K;
use crate::omega::write::{Asked, Ex, Exs, Node, Plan, Says};
use std::rc::Rc;
use super::proof::{Of, P, Pf, Under, V};
use super::says::St;
use super::sums::{Lin, a_law, bounds};
use super::terms::N;
use super::told::Count;
use super::trail::{Lists, Marks, Number, Once, Row as ByTerm, Stack, Table, Undo, undone};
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
