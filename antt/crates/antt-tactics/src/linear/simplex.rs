






































                            return self.closed(None, clash, work);
                            return self.closed(None, clash, work);
                            return self.closed(None, clash, work);
                            return self.closed(None, clash, work);
                        (done, stands) = (self.closed(side, clash, work)?, false);
                        (side, self.open) = (None, Vec::new());
                        (side, self.open) = (None, Vec::new());
                        above.filter_map(|&it| self.splits[it / 2].holds.unwrap_or(Some(it)));
                        break 'all;
                        forms.narrow = Some(it);
                        if let Some(clash) = self.anew(work)? {
                        if let Some(clash) = self.anew(work)? {
                        if let Some(clash) = self.anew(work)? {
                        if let Some(clash) = self.bounded(forms, work)? {
                        it.held = before;
                        let bounds = forms.bounds.take().expect("they come first");
                        let clash = self.t.completed(collected(why), work)?;
                        let it = narrow(bounds, &mut self.t, &mut forms.lattice, work)?;
                        let row = self.above(vec![(x, Int::ONE)], work)?;
                        let why = std::mem::take(&mut self.splits[side / 2].why);
                        narrowly += 1;
                        return Ok(done);
                        return Ok(done);
                        return Ok(done);
                        return Ok(None);
                        self.best = Some(self.far(forms, Vec::new(), work)?)
                        self.is_due(None);
                        self.is_due(side);
                        self.is_due(side);
                        self.is_due(side);
                        self.knows(fact);
                        self.open.clear();
                        self.split(side, row, holds.map(|it| (it, usize::MAX)));
                        self.split(side, row, Some((1, x)));
                        self.splits.last_mut().expect("just made").on = Some(j);
                        self.splits[side / 2].done[1 - side % 2] = Some(self.clash(clash));
                        tried += 1;
                        under.map_or(&mut self.known, |it| &mut self.splits[it / 2].known[it % 2]);
                        }
                        }
                        }
                        }
                    && narrowly >= (narrow.forms.len() + PATIENCE) << chosen
                    && narrowly >= peel
                    (narrowly, chosen, peel) = (0, chosen + 1, PEELED[0]);
                    (None, _) => self.best = Some(self.t.basis.clone()),
                    (self.splits.iter_mut()).for_each(|it| it.on = None);
                    (self.splits.iter_mut()).for_each(|it| it.on = None);
                    (Some(On::Last(_)), None) if first && to_bounds => {
                    (Some(On::Last(_)), None) if first && to_narrow => {
                    (Some(On::Last(_)), Some(_)) if first => {
                    (Some(On::Last(x)), _) => {
                    (Some(On::Narrow(j, row, holds)), _) => {
                    (Some(On::Rounds(fact)), _) => {
                    (split.done[side % 2], split.holds) = (Some(proof), Some(under));
                    // (by turns for the whole, and for the side in hand)
                    // (first for the whole, then for the side in hand)
                    // (the equations refute both sides of the split on it)
                    best = k;
                    blocks.push(Block::default());
                    blocks[block].claims.push((claim, inner));
                    blocks[block].clash = std::mem::take(all);
                    break 'all;
                    continue;
                    false => vec![(*column, Int::ONE), (denial, g.clone())],
                    forms.bounds.is_none() && (tried >= FIRST[0] || tried > 0 && spent > soon);
                    forms.bounds.is_some() && (tried >= FIRST[1] || spent > share + 2 * work.long);
                    here = None;
                    if !stands {
                    if (chosen, peel) == (0, PEELED[0]) {
                    if chosen % 2 == 1 {
                    if let done @ Some(_) = self.closed(side, clash, work)? {
                    if let done @ Some(_) = self.peeled(side, narrow, &forms.lattice, work)? {
                    if self.best.is_some() {
                    if self.splits[side / 2].done == [None; 2] {
                    if stands && let Some(clash) = self.t.settle(work)? {
                    it.rounded = vec![(self.t.column(i), [Int::ONE, Int::ZERO], form)];
                    known.push(side ^ 1);
                    let (before, it) = (work.left, &forms.lattice);
                    let (claim, inner) = (self.t.more[2 * split + claimed].clone(), blocks.len());
                    let [a, b] = self.splits[split].done.map(|it| it.expect("a proof"));
                    let above =
                    let above = rests_on.iter().filter(|it| **it != side);
                    let claimed = usize::from(self.proofs[a].nests <= self.proofs[b].nests);
                    let denial = self.sides(side, above) + 1;
                    let known =
                    let middle = narrow.sharpen(&mut self.t, it, work)?;
                    let mut done = self.closed(Some(denial), clash, work)?;
                    let mut stands = done.is_none() && self.takes_up(side, from.clone(), work)?;
                    let named = self.t.row(i).a.iter().map(|it| it.0);
                    let share = (before - work.left) / 8;
                    let sides = all.iter_mut().filter(|it| it.0 >= given);
                    let Some(clash) = self.t.settle(work)? else {
                    let split = &mut self.splits[side / 2];
                    let under = above.max_by_key(|it| self.splits[it / 2].depth);
                    number[split] = next;
                    peel = narrowly + PEELED[1];
                    proof = self.joined(side, proof, work)?;
                    return Ok(it);
                    return Ok(None);
                    return Ok(None);
                    return Ok(On::Narrow(k, row, Some(usize::from(!denied))));
                    row,
                    self.best = work.within(share, |work| self.far(forms, middle, work));
                    self.t.in_force.push(self.given + denial);
                    sides.for_each(|it| it.0 = number[(it.0 - given) / 2]);
                    spare: false,
                    todo.extend(named.filter(|x| vars.insert(*x)));
                    todo.push(([a, b][1 - claimed], inner, next + 1));
                    todo.push(([a, b][claimed], block, next + 1));
                    true => vec![(denial, Int::ONE)],
                    why,
                    work.pay(2 * rests_on.len() as u64)?;
                    work.pay(4 * self.t.row(i).a.len() as u64)?;
                    }
                    }
                    }
                    }
                    }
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
                && !rest.is_zero()
                && let rest = c.rem_euclid(&g)
                &mut Why::Split(split) => {
                (*at, *slope) = (&*at + slope, &*slope + slope);
                (a.iter()).try_fold(c.clone(), |sum, (x, k)| Ok(&sum + &work.times(k, &at[*x])?))
                .cmp(&work.times(&b.1.d, &a.1.c)?))
                .times(&a.1.d, &b.1.c)?
                all[x] = sum(c, a, &at, work)?;
                break;
                claims,
                clash: vec![(i, Int::from(k)), (given, g.clone())],
                due,
                from,
                holds = holds && !sum(&row.c, &row.a, &all, work)?.is_neg();
                if !sides(k).any(|it| (it % 2 == 0) == denied && row_of(it).c == row.c) {
                if !std::mem::replace(&mut rows[i], true) {
                if broken {
                if first && self.best.is_some() {
                if let Some(form) = it.lattice.solve(&self.t.row(i).c, &self.t.row(i).a, work)? {
                if let Some(narrow) = &mut forms.narrow
                if let Some(narrow) = &mut forms.narrow
                if order.then(new.due.cmp(&old.due)).is_lt() {
                if self.proofs[proof].rests_on.binary_search(&side).is_ok() {
                if self.t.raise(&a, work)?.is_some() {
                if split.done[1 - side % 2].is_none() {
                it.held += 1;
                it.rounded.push((*column, [rest, g], form));
                it.slice(&mut self.t, lattice, work)?;
                let (broken, above) = (self.t.is_a_fraction(&a, work)?, self.above(a, work)?);
                let [new, old] = [k, best].map(|k| &self.open[k]);
                let a = Vec::from_iter(a.iter().map(|(y, k)| (*y, k.div_exact(&g))));
                let all = all.into_iter().enumerate().filter(|it| !it.1.is_zero());
                let denial = self.t.column(self.given + 2 * self.splits.len());
                let form = it.lattice.by_variables(&a, work)?;
                let order = order((&new.from, new.past), (&old.from, old.past), work)?;
                let row = self.above(form.clone(), work)?;
                let row_of = |it: Side| &self.t.more[it | 1];
                let spent = began - work.left;
                let to_bounds =
                let to_narrow =
                let why = match g.is_zero() {
                let x = (lattice.vars.binary_search(x)).expect("a variable of the lattice");
                match (self.form(forms, first, work)?, &forms.narrow) {
                None => self.is_due(side),
                None => self.t.value(&Int::ZERO, &[(*column, Int::ONE)], work)?,
                None if due => here = self.is_less((&self.t.basis, None), work)?.then_some(side),
                open(first + 1 - k, Some(x), false),
                open(first + k, None, true),
                past,
                proof = self.joined(side, proof, work)?;
                return Ok(all.map(|(x, c)| (x, Rc::new(Line::whole(c)))).collect());
                return Ok(None);
                return Ok(None);
                return Ok(None);
                return Ok(Some((side, due)));
                return Ok(Some(On::Rounds(Fact {
                return Ok(Some(self.written(proof)));
                return self.on(narrow, j, work).map(Some);
                row.c = &row.c + &Int::ONE;
                self.t.takes(i);
                side,
                slope = &slope + &work.times(k, &ray[x])?;
                Some(_) => {}
                Some(clash) if first => {
                Some(row) => self.t.value(&row.c, &row.a, work)?,
                Why::Clash(all) => {
                width = &(&width - &above.c) - &Int::ONE;
                work.pay(8 + 2 * slope.words() as u64)?;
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
                })));
                };
            (a, b) => a.map(|it| it.0).cmp(&b.map(|it| it.0)),
            (None, None) => return Ok(last),
            (Some(a), Some(b)) if a.0 == b.0 && Rc::ptr_eq(&a.1, &b.1) => continue,
            (Some(a), Some(b)) if a.0 == b.0 => (work
            .as_ref()
            .filter(|_| first)
            .map_or(&[][..], |it| &it.forms);
            .narrow
            .reverse(),
            ],
            all.filter(move |it| self.splits[it / 2].on == Some(j))
            at = split.under;
            at.push(n.div_round(&d));
            bounds,
            depth: under.map_or(0, |it| self.splits[it / 2].depth + 1),
            done: [None; 2],
            due,
            due,
            due,
            for (&x, (c, a)) in lattice.vars.iter().zip(&lattice.of) {
            for (at, slope) in at.iter_mut().zip(&mut slopes) {
            for (x, k) in form.iter().filter(|_| *is == Is::Free) {
            for a in [turned, form] {
            for denied in [true, false] {
            for i in self.t.naming(x) {
            for k in (0..best).rev().take_while(|&k| !deep || split(k) == newest) {
            for row in forms.rows.iter().map(|&i| self.t.row(i)) {
            for side in std::mem::take(known).into_iter().rev() {
            from,
            from,
            from: basis.clone(),
            here = None;
            holds: None,
            idle: false,
            if !self.is_less((&from, past), work)? {
            if *n < work.times(rest, &d)? {
            if g > Int::ONE
            if holds {
            if let Some(mut side) = here {
            if self.t.is_a_fraction(form, work)? {
            if self.t.row(i).eq {
            if self.takes_up(side, from, work)? {
            if split.holds.is_none() && rests_on.binary_search(&side).is_ok() {
            if width.is_zero() {
            it.held = before;
            it.items.push((self.t.column(i), c, a));
            it.items.push((x, c.clone(), a.clone()));
            items,
            known: Default::default(),
            lattice,
            let ((n, d), mut slope) = (self.t.value(&Int::ZERO, form, work)?, Int::ZERO);
            let (c, a) = (it.lattice).by_coordinates(&self.t.row(i).c, &self.t.row(i).a, work)?;
            let (c, given) = (row.c.div_floor(&g), all.len());
            let (n, d) = match column.checked_sub(self.vars).map(|i| self.t.row(i)) {
            let (split, rests_on) = (&self.splits[side / 2], &self.proofs[proof].rests_on);
            let (turned, mut width) = (form.iter().map(|(x, k)| (*x, -k)).collect(), Int::ZERO);
            let a = row.a.iter().map(|(x, k)| (*x, k.div_exact(&g))).collect();
            let all = self.t.in_force.iter().map(|it| it - self.given);
            let block = |claims, k| Block {
            let blocks = vec![block(vec![(claim, 1)], -1), block(Vec::new(), 1)];
            let claim = Constraint { c, a, eq: false };
            let g = (a.iter()).try_fold(Int::ZERO, |g, it| work.gcd(&g, &it.1))?;
            let known = at.map_or(&mut self.known, |it| &mut self.splits[it / 2].known[it % 2]);
            let mut holds = lattice.vars.iter().all(|&x| !all[x].is_neg());
            let mut row = self.above(narrow[k].clone(), work)?;
            let newest = split(best);
            let Open {
            let Some((side, due)) = self.next(first && forms.narrow.is_some(), work)? else {
            let Some(mut best) = self.open.len().checked_sub(1) else {
            let Some(side) = at else {
            let split = |k: usize| self.open[k].side.map(|it| it / 2);
            let sum = |c: &Int, a: &Terms, at: &[Int], work: &mut Work| {
            match &mut self.proofs[proof].why {
            match self.t.settle(work)? {
            narrow,
            nests,
            nests: 0,
            None => [first + 1, first].map(|it| open(it, None, false)),
            on: None,
            past,
            past,
            past,
            rests_on,
            rests_on,
            return Ok(Answer::Values(vec![Int::ZERO; vars]));
            return Ok(false);
            return Ok(None);
            return Ok(order);
            return Ok(Some(Refutation { given, blocks }));
            rounded,
            rows,
            s.closed(None, clash, work)?.expect("the whole"),
            self.splits[side / 2].idle = true;
            side,
            side,
            side: Some(side),
            slopes.push(slope);
            Some((k, x)) => [
            spare: false,
            under,
            why,
            why,
            why: Vec::new(),
            work.pay(2 * self.t.in_force.len() as u64)?;
            work.product(&n, &d)?;
            {
            |it: &Side| self.splits[it / 2].idle || self.splits[it / 2].done[it % 2].is_some();
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } = self.open.remove(best);
            } else if std::mem::replace(&mut sliced, it.held) != it.held {
            } else {
            };
            };
            };
            };
            };
            };
        &mut self,
        &mut self,
        'all: while let Some(form) = it.forms.get(it.held).cloned() {
        (clash.map(|it| self.t.completed(collected(it), work))).transpose()
        (self.known.iter().copied()).filter(|it| !self.splits[it / 2].spare)
        (self.t.basis.iter()).filter_map(move |it| broken(&it.1).then_some(it.0))
        (self.t.basis.iter()).for_each(|(x, line)| all[*x] = line.c.div_floor(&line.d));
        (split.holds, split.why, split.spare) = (Some(None), fact.why, fact.spare);
        ));
        // (how many forms were held when the others were chosen)
        // (the splits on narrow forms since they were chosen, how often they were, and when they are next rounded)
        2 * self.splits.len() - 2
        best,
        clash: Terms,
        facts.into_iter().for_each(|it| self.knows(it));
        for &i in &it.rows {
        for &i in it.rows.iter().filter(|&&i| !self.t.row(i).eq) {
        for (&x, (c, a)) in it.lattice.vars.iter().zip(&it.lattice.of) {
        for (column, [rest, g], form) in &forms.rounded {
        for (column, c, a) in &it.items {
        for (form, is) in lattice.forms.iter().zip(&lattice.is) {
        for (j, form) in narrow.iter().enumerate() {
        for k in (0..j).filter(|_| sides(j).count() > 1) {
        forms.bounds = Some(bounds);
        front.back(all, answer, work)
        given,
        if !all.iter().any(fails) {
        if g > Int::ONE && !row.c.rem_euclid(&g).is_zero() {
        if order.is_ne() {
        if side.is_some() {
        if way.iter().any(gone) {
        it.eq && long(it) && it.a.iter().all(|it| (2..4096).contains(&it.1.bits()))
        it: &mut Narrow,
        known,
        lattice: &Lattice,
        left: whole,
        let (c, a) = (&-&row.c - &Int::ONE, row.a.iter().map(|(x, k)| (*x, -k)));
        let (facts, clash) = bounds.facts(lattice, self.t.column(next), work)?;
        let (first, basis) = (self.sides(under, above), &self.t.basis);
        let (from, before) = (self.t.basis.clone(), it.held);
        let (from, past, due) = (self.t.basis.clone(), None, true);
        let (items, rounded, bounds, narrow) = Default::default();
        let (lattice, next) = (&mut forms.lattice, self.given + 2 * self.splits.len());
        let (lattice, ray) = (&forms.lattice, &forms.narrow.as_ref().expect("a ray").ray);
        let (mut at, mut slopes) = (Vec::new(), Vec::new());
        let (mut blocks, mut number) = (vec![Block::default()], vec![0; self.splits.len()]);
        let (mut here, mut tried, began) = (first.then_some(None), 0, work.left);
        let (mut narrowly, mut chosen, mut peel) = (0, 0, PEELED[0]);
        let (mut todo, mut rows) = (vars.sorted(), vec![false; self.given]);
        let (n, d) = self.t.value(&Int::ZERO, &a, work)?;
        let (past, due) = (None, false);
        let (rests_on, why) = (sides.collect(), Why::Clash(clash));
        let [a, b] = (self.splits[side / 2].done).map(|it| &self.proofs[it.expect("a proof")]);
        let [vars, rows] = self.tied(work)?;
        let a = a.collect();
        let all = open.chain(known).copied().chain(self.facts());
        let answer = answer(&front.rows, front.least.len(), work)?;
        let broken = |it: &Line| !it.d.is_one() && !it.c.rem_euclid(&it.d).is_zero();
        let c = &-&n.div_floor(&d) - &Int::ONE;
        let first = self.best.is_none();
        let first = self.sides(None, fact.row);
        let free = forms.lattice.is.iter().filter(|it| **it == Is::Free);
        let front = Front::of(all, vars, work)?;
        let g = (row.a.iter()).try_fold(Int::ZERO, |g, it| work.gcd(&g, &it.1))?;
        let given = self.given;
        let gone =
        let items = std::mem::take(&mut forms.items);
        let known = way.iter().flat_map(|it| &self.splits[it / 2].known[it % 2]);
        let lattice = Lattice::new(vars);
        let less = |best| Ok(order(at, (best, None), work)?.is_lt());
        let mut all = vec![Int::ZERO; self.vars];
        let mut bounds = bounds(&self.t, &forms.rows, items, &forms.lattice, work)?;
        let mut it = Forms {
        let mut proof = self.clash(clash);
        let mut rests_on = [&a.rests_on[..], &b.rests_on].concat();
        let mut sliced = if side.is_none() { before } else { usize::MAX };
        let mut todo = vec![(proof, 0, given)];
        let mut vars = antt_values::Set::from_iter(self.fractions());
        let narrow = forms
        let nests = a.nests.max(b.nests) + u32::from(a.nests == b.nests);
        let open = way.iter().filter(|it| self.splits[*it / 2].holds.is_none());
        let open = |side, past, due| Open {
        let order = match (a.next(), b.next()) {
        let rows = (0..self.given).filter(|i| rows[*i]);
        let share = 3 * TURN * (free.count() as u64).pow(2);
        let sides = clash.iter().filter_map(|it| it.0.checked_sub(self.given));
        let sides = |j| {
        let Some(last) = self.fractions().next_back() else {
        let split = &mut self.splits[first / 2];
        let way = std::iter::successors(side, |it| self.splits[it / 2].under);
        let way = Vec::from_iter(way);
        let why = Why::Split(side / 2);
        long: 0,
        loop {
        loop {
        loop {
        loop {
        mut at: Option<Side>,
        Ok([vars.sorted(), rows.collect()])
        Ok(Constraint { c, a, eq: false })
        Ok(it)
        Ok(None)
        Ok(On::Narrow(j, self.above(narrow[j].clone(), work)?, None))
        Ok(self.proofs.len() - 1)
        Ok(Some(On::Last(last)))
        Ok(true)
        open,
        proofs,
        Refutation { given, blocks }
        rests_on.dedup();
        rests_on.retain(|it| it / 2 != side / 2);
        rests_on.sort_unstable();
        return Ok(Answer::Refuted(
        return Ok(Answer::Refuted(done));
        return Ok(Answer::Refuted(it));
        return Ok(values(&s.t.basis, vars));
        root,
        self.best.as_ref().map_or(Ok(true), less)
        self.known.push(first + 1);
        self.open.extend(match due {
        self.open.push(Open {
        self.open.push(Open {
        self.proofs.len() - 1
        self.proofs.push(Proof {
        self.proofs.push(Proof {
        self.splits.push(Split {
        self.splits[side / 2].done[side % 2] = Some(proof);
        self.t.in_force = all.map(|it| self.given + it).collect();
        self.t.in_force = self.facts().map(|it| self.given + it).collect();
        self.t.more.extend([Constraint { c, a, eq: false }, row]);
        self.t.settle(work)
        self.t.take_up(from, work)?;
        self.t.take_up(self.root.clone(), work)?;
        set.into_iter().for_each(|(y, it)| at[y] = it);
        side: Option<Side>,
        splits,
        t,
        vars,
        while let Some((proof, block, next)) = todo.pop() {
        while let Some(x) = todo.pop() {
        work.pay(2 * rests_on.len() as u64)?;
        work.pay(2 * way.len() as u64)?;
        work.pay(2)?;
        work.pay(4 * self.t.basis.len() as u64)?;
        work.pay(8 * (a.len() + self.t.basis.len()) as u64)?;
        work.pay(all.len() as u64)?;
        work.pay(self.t.in_force.len() as u64)?;
        work.product(&n, &d)?;
        work.product(&row.c, &g)?;
        work: &mut Work,
        work: &mut Work,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        });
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
    (answer, Spent { steps, long })
    (at.iter()).for_each(|(x, line)| all[*x] = line.c.div_floor(&line.d));
    ) -> Go<Option<Refutation>> {
    ) -> Go<Option<Refutation>> {
    // (the first look at each row is paid by whoever has made it)
    /// `due`: the side that is taken up first, and a variable past which the points of the other are greater. Else both sides are looked
    /// a column whose value is `rest + g·form`, with `rest` below `g`
    /// A form whose value at the point is a fraction.
    /// A split on the narrow form `j`; but if that keeps coming back, the point creeps, and an earlier form is held to its value.
    /// A split whose second side is the row. Its first side.
    /// at before either is split, since one may fail at once.
    /// Back to the whole, with the facts.
    /// bounds are looked at.
    /// how deep its blocks nest
    /// how many splits it stands under
    /// It has no point below that of this basis. If a variable is named, each of its points is greater in a later variable.
    /// it is split without a look at the others
    /// Its denial is refuted when a proof rests on it.
    /// of a fact: the columns that refute its denial, and whether a later fact says more
    /// of each side, the sides that so hold under it
    /// Of each split the side whose proof nests less is the denial.
    /// One side has been refuted, so the other holds under this side, which may lie further up.
    /// Takes in what the bounds say in good coordinates, which may be a clash.
    /// Takes up the open side with the least point, the newest among equals; if `deep`, a side of the newest split.
    /// the basis at which the given rows first held
    /// The bounds of the narrowest form on the side are rounded, and while that leaves it one value, those of the narrowest in the slice.
    /// the columns of the variables, then of the inequalities, by the first coordinates
    /// The form is above the whole number below its value.
    /// the least point at whole numbers so far
    /// the narrow form on which it is
    /// the place of a narrow form, the second side, and the side on which the point lies, if it does
    /// The proof by the split, whose other side is done.
    /// the proofs of its sides
    /// The side is refuted, and so may be those above it. The refutation, if all is.
    /// The side is then to be looked at again, unless it was refuted.
    /// The side is to be split, from the basis in hand.
    /// the sides on which it rests, in order
    /// the sides that hold under none
    /// The sides that hold under none, but for those of which another says more.
    /// The variables and the rows that are tied to a variable whose value is a fraction.
    /// The variables whose values are fractions.
    /// Unless it has been refuted, or lies under what has.
    /// Until all is refuted, or the first values are found; after that, until none can be smaller. `soon`: the work after which the
    /// what it stands under has been refuted
    /// Whole numbers along the ray from the point, but for the coordinates that are `set`. It ends if the bounded ones suit.
    Answer::Values(all)
    best: Option<Basis>,
    bounds: Option<Bounds>,
    Clash(Terms),
    depth: usize,
    done: [Option<usize>; 2],
    due: bool,
    fn above(&self, a: Terms, work: &mut Work) -> Go<Constraint> {
    fn anew(&mut self, work: &mut Work) -> Go<Option<Terms>> {
    fn bounded(&mut self, forms: &mut Forms, work: &mut Work) -> Go<Option<Terms>> {
    fn clash(&mut self, clash: Terms) -> usize {
    fn closed(
    fn facts(&self) -> impl Iterator<Item = Side> {
    fn far(&self, forms: &Forms, set: Terms, work: &mut Work) -> Go<Basis> {
    fn form(&self, forms: &Forms, first: bool, work: &mut Work) -> Go<Option<On>> {
    fn forms(&mut self, work: &mut Work) -> Go<Forms> {
    fn fractions(&self) -> impl DoubleEndedIterator<Item = usize> {
    fn is_due(&mut self, side: Option<Side>) {
    fn is_less(&self, at: (&Basis, Option<usize>), work: &mut Work) -> Go<bool> {
    fn joined(&mut self, side: Side, proof: usize, work: &mut Work) -> Go<usize> {
    fn knows(&mut self, fact: Fact) {
    fn next(&mut self, deep: bool, work: &mut Work) -> Go<Option<(Option<Side>, bool)>> {
    fn on(&self, narrow: &[Terms], j: usize, work: &mut Work) -> Go<On> {
    fn peeled(
    fn search(&mut self, forms: &mut Forms, soon: u64, work: &mut Work) -> Go<Option<Refutation>> {
    fn sides(&mut self, under: Option<Side>, row: Constraint) -> Side {
    fn split(&mut self, under: Option<Side>, above: Constraint, due: Option<(usize, usize)>) {
    fn takes_up(&mut self, side: Option<Side>, from: Basis, work: &mut Work) -> Go<bool> {
    fn tied(&self, work: &mut Work) -> Go<[Vec<usize>; 2]> {
    fn written(&mut self, proof: usize) -> Refutation {
    for (i, row) in all.iter().enumerate().filter(|it| may_be(it.1)) {
    from: Basis,
    given: usize,
    holds: Option<Option<Side>>,
    idle: bool,
    if let Some(clash) = s.t.settle(work)? {
    if let Some(done) = s.search(&mut forms, soon, work)? {
    if let Some(it) = indivisible(all, work)? {
    if s.fractions().next().is_none() {
    items: Vec<(usize, Int, Terms)>,
    known: [Vec<Side>; 2],
    known: Vec<Side>,
    Last(usize),
    lattice: Lattice,
    let (before, mut forms) = (work.left, s.forms(work)?);
    let (last, past) = (a.1.cmp(&b.1), a.1.max(b.1));
    let (splits, proofs, open, root, known, best) = Default::default();
    let (whole, t) = (work.left, Tableau::new(all, vars, work)?);
    let [mut a, mut b] = [a, b].map(|it| it.0.iter().rev().filter(counts));
    let answer = asked(&mut work).unwrap_or(Answer::Stopped);
    let asked = |work: &mut Work| {
    let counts = |it: &&(usize, Rc<Line>)| !it.1.c.is_zero() && Some(it.0) > past;
    let fails = |row: &Constraint| row.c.is_neg() || row.eq && !row.c.is_zero();
    let free = FREE * all.len() as u64;
    let given = all.len();
    let long = steps.min(work.long / STEP);
    let long = |it: &Constraint| it.a.iter().map(|it| it.1.bits()).max() >= Some(64);
    let may_be = |it: &Constraint| {
    let mut all = vec![Int::ZERO; vars];
    let mut s = Search {
    let mut work = Work {
    let share = (whole - work.left).min(SMALLER[1] * TURN) + SMALLER[0] * TURN;
    let soon = 2 * (before - work.left) + 40 * TURN;
    let steps = (whole - work.left).saturating_sub(free).div_ceil(STEP);
    let whole = most.saturating_mul(STEP).saturating_add(free);
    loop {
    Narrow(usize, Constraint, Option<usize>),
    narrow: Option<Narrow>,
    nests: u32,
    Ok(None)
    Ok(values(&s.best.expect("values"), vars))
    on: Option<usize>,
    open: Vec<Open>,
    past: Option<usize>,
    proofs: Vec<Proof>,
    rests_on: Vec<Side>,
    root: Basis,
    rounded: Vec<(usize, [Int; 2], Terms)>,
    Rounds(Fact),
    rows: Vec<usize>,
    s.root = s.t.basis.clone();
    side: Option<Side>,
    spare: bool,
    Split(usize),
    splits: Vec<Split>,
    t: Tableau<'a>,
    under: Option<Side>,
    vars: usize,
    why: Terms,
    why: Why,
    work.within(share, |work| s.search(&mut forms, 0, work));
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Branch and bound (Land and Doig) over the dual simplex method. Where the least point has fractions, the means are, in turn: rows
//! forms, which come to an end. Now and then the narrowest of these are rounded, and those with one value left are set aside.
//! rounded on the lattice of the equations; a few splits on variables; bounds in coordinates that suit the rows; splits on the narrow
/// A side to look at, or the whole.
/// A split has two sides, `2·split` and `2·split + 1`, which are also the places of their rows in `Tableau::more`.
/// After how many of those splits the narrowest forms are first rounded, and after how many more again.
/// How many splits on narrow forms, beside one for each, are made before these are chosen anew.
/// How many splits on variables are tried, at most, before the bounds are looked at, and before the narrow forms are sought.
/// The order of two such lower bounds.
/// The refutation by an equation whose constant is no multiple of the common divisor of its coefficients. It is sought first where
/// The steps that may go into smaller values: so many, and as many as were spent to find the first, up to so many.
/// The work for each row that is not counted.
/// these are long, and pivots dear; but not so long that the divisor is.
/// Where to branch.
const FIRST: [usize; 2] = [3, 12];
const FREE: u64 = 32;
const PATIENCE: usize = 24;
const PEELED: [usize; 2] = [8, 20];
const SMALLER: [u64; 2] = [100, 400];
enum On {
enum Why {
fn answer(all: &[Constraint], vars: usize, work: &mut Work) -> Go<Answer> {
fn indivisible(all: &[Constraint], work: &mut Work) -> Go<Option<Refutation>> {
fn order(a: (&Basis, Option<usize>), b: (&Basis, Option<usize>), work: &mut Work) -> Go<Ordering> {
fn values(at: &Basis, vars: usize) -> Answer {
impl Search<'_> {
pub fn decide(all: &[Constraint], vars: usize, most: u64) -> (Answer, Spent) {
struct Forms {
struct Open {
struct Proof {
struct Search<'a> {
struct Split {
type Side = usize;
use crate::int::Int;
use std::cmp::Ordering;
use std::rc::Rc;
use super::front::Front;
use super::lattice::{Is, Lattice};
use super::narrow::{Bounds, Fact, Narrow, bounds, narrow};
use super::tableau::{Basis, Go, Line, STEP, TURN, Tableau, Terms, Work, collected};
use super::{Answer, Block, Constraint, Refutation, Spent};
}
}
}
}
}
}
}
}
}
}
}
}
}
