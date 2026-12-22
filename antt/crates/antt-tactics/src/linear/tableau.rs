
















































                        (work.times(new.0, &new.1.abs())?).cmp(&work.times(old.0, &old.1.abs())?)
                        let [new, old] = [(slope, &all[0].1), (least, &all[j].1)];
                    && !self.given[j].eq
                    && !self.has_waited[j]
                    && at(&self.given[j].a, *x).is_some_and(|k| k.is_pos() == up)
                    && let Some(up) = self.fails(j, work)?
                    && self.weight(j) <= 2 * self.weight(i)
                    (i, up) = first;
                    (least, kept) = (slope, 0);
                    (out, self.line_of(&row.c, &row.a, work)?)
                    .map(|it| &it.d)
                    .try_fold(Int::ONE, |d, its| work.lcm(&d, its))?;
                    all[kept] = all[j];
                    i as usize
                    kept += 1;
                    let (room, e) = self.value(&row.c, &row.a, work)?;
                    let (room, rate) = (work.times(&room, &d)?, work.times(&slope.abs(), &e)?);
                    let row = self.row(out - self.vars);
                    more += 1;
                    None => Ok(d.clone()),
                    None => true,
                    of_steps[*j] = &of_steps[*j] + &work.times(&k, its)?;
                    order => order,
                    Ordering::Equal if !slope.is_zero() => {
                    return Ok(Some((j, up)));
                    self.a.remove(j);
                    self.in_force[more - 1]
                    self.is_doubtful[i as usize] = false;
                    self.waiting.push(i);
                    self.without_leads(self.given[self.equations[k]].a.clone(), work)?;
                    Some((n, d, _)) => work.times(&room, d)? < work.times(n, &rate)?,
                    Some(it) => work.times(it.at(into).expect("it moves"), &d.div_exact(&it.d)),
                    stops(line.c.clone(), -k, *x, work)?;
                    stops(room, rate, self.vars + i, work)?;
                    sum.push((*x, work.times(k, its)?));
                    }
                (n, d) = (Cow::Owned(work.times(&n, &m)?), work.times(&d, &m)?);
                *its = Rc::new(its.with(into, k, &line, work)?);
                .flat_map(|(row, i)| row.a.iter().map(move |it| (it.0, i)))
                .iter()
                .push(Reverse((self.weight(i), short, i as u32)));
                .zip(0..)
                a.push((*column, work.times(&k, its)?));
                a.push((*x, work.times(&d, k)?));
                all.extend((it.0 != but).then_some((it.0, self.times(m, &it.1)?)));
                all.push((self.equations[of_steps.len()], work.times(&k, &step.m)?));
                all.remove(own);
                break i;
                break;
                continue;
                continue;
                continue;
                d = work.lcm(&d, &by.d)?;
                for (j, its) in step.less.iter().filter(|_| !k.is_zero()) {
                for (x, its) in &self.row(*i).a {
                g = work.gcd(&g, k)?;
                if let Some(k) = line.at(into).filter(|k| k.is_neg()) {
                if order.is_le() {
                if order.is_lt() {
                if self.a[j].1.is_zero() {
                if self.is_doubtful[j]
                if slope.is_neg() || row.eq && slope.is_pos() {
                it.1 = work.times(&m, &it.1)?;
                it.1 = work.times(&times, &it.1)?;
                it.doubt(i);
                least = sooner.then_some((room, rate, column)).or(least.take());
                let (a, m, less) =
                let (slope, d) = self.along(own, &row.a, Some(into), work)?;
                let along = moved.iter().map(rate).collect::<Go<Vec<_>>>()?;
                let d = lines
                let g = work.gcd(&line.d, &d)?;
                let lead = least.map_or(usize::MAX, |it| it.0);
                let least = a.iter().rev().min_by_key(|it| it.1.bits());
                let lines = moved.iter().filter_map(|&x| self.line(x));
                let m = line.d.div_exact(&g);
                let order = match slope.signum().cmp(&least.signum()) {
                let own = at(&row.a, into).unwrap_or(&Int::ZERO);
                let rate = |&x: &usize| match self.line(x) {
                let row = self.row(i);
                let slope = by.at(all[j].0).unwrap_or(&Int::ZERO);
                let sooner = match &least {
                let step = &self.steps[of_steps.len()];
                more = work.times(&more, &d.div_exact(&g))?;
                moved.push(*x);
                None => return self.clash(out, line, work).map(Some),
                None => {
                None if more == self.in_force.len() => return Ok(None),
                Ok(())
                out => {
                own -= 1;
                parts.clear();
                parts.push(part);
                return Ok(Some(collected(moved.into_iter().zip(along).collect())));
                self.a[j].1 = &self.a[j].1 + k;
                self.steps.push(Step { lead, a, m, less });
                Some(into) => self.pivot(out, line, into, work)?,
                Some(Reverse((.., i))) => {
                sum = &sum + &self.times(m, &it.1)?;
                while let Some(first) = self.before(i, up, work)? {
                work.pay(2)?;
                x if x < self.vars => self.taken_out(self.place[x] as usize),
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
                };
                };
                };
            && let Some((_, k)) = self.a.get(parts.len())
            (1, 1) => 0,
            (a, b) => (a + 2) * (b + 2),
            (from..to).for_each(|k| self.doubt(self.named_in[k as usize] as usize));
            (line.a.iter_mut()).for_each(|it| it.1 = -&it.1);
            (line.a.iter_mut()).for_each(|it| it.1 = -&it.1);
            (self.line_of(&Int::ZERO, a, work)?.a.iter()).find(|it| it.1.is_pos())
            .a
            .binary_search_by_key(&into, |it| it.0)
            .expect("a column of the line");
            .get(if own == all.len() { 0 } else { own })
            .map(|it| it.0))
            // (how far it can go, as a fraction, and the column that stops it)
            _ => self.product(a, b).map(|()| a * b),
            a = work.mixed((&times, &a), (&k, &step.a), usize::MAX)?;
            all = collected(all);
            all.extend((!sum.is_zero() && *x != but).then_some((*x, sum)));
            all.push((it.0, self.times(m, &it.1)?));
            all.truncate(kept);
            basis: Vec::new(),
            c = &c + &work.times(&k, &by.c)?;
            doubtful: BinaryHeap::new(),
            equations: Vec::new(),
            Err(j) => self.a.insert(j, (column, k.clone())),
            first.1 = &first.1 + &later.1;
            for (column, its) in &by.a {
            for (i, k) in &all {
            for (x, line) in &self.basis {
            for i in rows {
            for it in &mut all {
            for it in less.iter_mut().filter(|_| !times.is_one()) {
            for j in 1..all.len() {
            for j in self.naming(*x) {
            for k in self.steps.len()..self.equations.len() {
            from,
            from[x + 1] += 1;
            given
            given,
            has_waited: vec![false; given.len()],
            if !by.d.is_one() && by.d != d {
            if all.len() < 2 {
            if let Some(it) = rest.next_if(|it| it.0 == *x) {
            if let Some(k) = its.at(into) {
            if let Some(mut up) = self.fails(i, work)? {
            if line.d != d {
            if row.c.is_neg() || row.eq && !row.c.is_zero() {
            if work.times(&g, &part)? == *k {
            in_force: Vec::new(),
            is_doubtful: vec![false; given.len()],
            less.into_iter().for_each(|(j, k)| of_steps[j] = k);
            less.push((j, k));
            let (_, m, less) = self.without_leads(collected(sum), work)?;
            let (from, to) = (self.from[x], self.from[x + 1]);
            let (mut least, mut kept) = (by.at(all[0].0).unwrap_or(&Int::ZERO), 1);
            let (out, line) = match out {
            let (Some(k), Some(lead)) = (at(&a, step.lead), at(&step.a, step.lead)) else {
            let (times, k) = (lead.abs().div_exact(&g), k.div_exact(&g));
            let g = work.gcd(k, lead)?;
            let its = column.map_or(Some(&line.c), |it| line.at(it));
            let k = if lead.is_pos() { -k } else { k };
            let k = self.basis.partition_point(|it| it.0 < into);
            let k = work.times(&d.div_exact(&by.d), k)?;
            let moved = self.basis.iter().filter(moves).map(|it| it.0);
            let moved = Vec::from_iter(moved.chain((into < self.vars).then_some(into)));
            let moves = |it: &&(usize, Rc<Line>)| it.1.at(into).is_some();
            let mut i = match next.or_else(|| self.doubtful.pop()) {
            let mut least: Option<(Int, Int, usize)> = None;
            let mut more = work.times(k, its)?;
            let mut of_steps = vec![Int::ZERO; self.steps.len()];
            let mut rows = Vec::from_iter(moved.iter().flat_map(|&x| self.naming(x)));
            let mut stops = |room: Int, rate: Int, column, work: &mut Work| {
            let mut sum = self.times(k, of_b)?;
            let next = self.waiting.pop().map(|i| Reverse((0, 0, i as u32)));
            let part = k.div_floor(&g);
            let short = self.given[i].c.to_i128().unwrap_or(0).min(0);
            let Some((.., out)) = least else {
            let Some(by) = self.line(*x) else {
            let Some(its) = its.filter(|it| !it.is_zero()) else {
            let Some(line) = self.line(*x) else { continue };
            line.add(out, &-&line.d);
            line.c = -line.c;
            m = work.times(&times, &m)?;
            match self.entering(&line, work)? {
            more: Vec::new(),
            n = Cow::Owned(&*n + &more);
            named_in,
            named_in[from[x + 1] as usize] = i;
            Ok(j) => {
            own = all.partition_point(|it| it.0 < self.vars);
            place: vec![NONE; vars],
            return Ok(Int::ONE);
            return Ok(None);
            return Ok(Some(self.taken_out(k)));
            rows.dedup();
            rows.extend(&self.in_force);
            rows.sort_unstable();
            self.basis.insert(k, (into, Rc::new(line)));
            self.doubtful
            self.equations.push(i);
            self.pivot(out, line, into, work)?;
            self.placed(k);
            self.takes(out - self.vars);
            Some(-1) => self.pay(3 + b.words() as u64).map(|()| -b),
            Some(1) => self.pay(3 + b.words() as u64).map(|()| b.clone()),
            steps: Vec::new(),
            vars,
            waiting: Vec::new(),
            while all.len() > 1 && own > 0 && all[own - 1].0 > *x {
            while let Some(it) = rest.next_if(|it| it.0 < *x) {
            while let Some(k) = of_steps.pop() {
            work.pay(2 * all.len() as u64)?;
            work.pay(4 * (rows.len() + self.basis.len()) as u64)?;
            work.pay(n.words() as u64)?;
            work.pay(u64::from(to - from))?;
            work.product(k, &g)?;
            || i >= self.given.len()
            || std::mem::replace(&mut self.has_waited[i], true)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            };
            };
            };
            };
            };
            };
            };
        &mut self,
        &self,
        &self,
        (0..rounds).try_for_each(|_| self.product(a, b))?;
        (2..from.len()).for_each(|x| from[x] += from[x - 1]);
        (all.iter_mut()).for_each(|it| it.0 -= self.vars);
        (all.iter_mut()).for_each(|it| it.1 = it.1.div_exact(&g));
        (basis.iter().zip(0..)).for_each(|(it, k)| self.place[it.0] = k);
        (k, b): (&Int, &[(usize, Int)]),
        (m, a): (&Int, &[(usize, Int)]),
        (self.a.iter_mut().zip(parts)).for_each(|(it, part)| it.1 = part);
        (self.basis.iter()).for_each(|it| self.place[it.0] = NONE);
        (self.basis[from..].iter().zip(from as u32..)).for_each(|(it, k)| self.place[it.0] = k);
        (self.d, self.c) = (self.d.div_exact(&g), self.c.div_exact(&g));
        (self.doubtful.drain()).for_each(|it| self.is_doubtful[it.0.2 as usize] = false);
        (self.given.get(i)).unwrap_or_else(|| &self.more[i - self.given.len()])
        (x, Rc::unwrap_or_clone(line))
        a: &[(usize, Int)],
        a: &[(usize, Int)],
        all().for_each(|(x, _)| from[x + 2] += 1);
        all.iter().map(|&i| i as usize)
        at(&self.a, column)
        but: usize,
        c: &'c Int,
        c: &'c Int,
        column >= self.vars && self.row(column - self.vars).eq
        column: Option<usize>,
        done
        for (i, row) in given.iter().enumerate() {
        for (j, step) in self.steps.iter().enumerate() {
        for (x, _) in against.filter(|it| self.place[it.0] == NONE) {
        for (x, by) in self.basis.iter().rev() {
        for (x, i) in all() {
        for (x, its) in &mut self.basis {
        for (x, k) in a {
        for (x, k) in all {
        for (x, of_b) in b {
        for by in all.iter().filter_map(|it| self.line(it.0)) {
        for it in rest.filter(|it| it.0 != but) {
        for x in moved {
        if !self.equations.contains(&i) {
        if !self.equations.is_empty() {
        if !self.is_fixed(out) {
        if !std::mem::replace(&mut self.is_doubtful[i], true) {
        if a.is_one() || b.is_one() {
        if into < self.vars {
        if k.is_pos() {
        if let Some(k) = self.basis.iter().position(|it| it.1.c.is_neg()) {
        if line.c.is_neg() {
        if same {
        if self.doubtful.len() < MANY
        left.map(drop).ok_or(Stop)
        let (d, a) = (Int::ONE, Vec::new());
        let (m, k) = (by.d.div_exact(&g), k.div_exact(&g));
        let (mut all, mut rest) = (Vec::with_capacity(a.len() + b.len()), a.iter().peekable());
        let (mut c, mut a) = (work.times(&d, c)?, Vec::new());
        let (mut m, mut less) = (Int::ONE, Terms::new());
        let (mut n, mut d) = (Cow::Borrowed(c), Int::ONE);
        let (n, d) = self.value(&Int::ZERO, &a, work)?;
        let (x, line) = self.basis.remove(k);
        let a = collected(a);
        let a = Vec::from_iter(a.iter().filter(broken).cloned());
        let a = work.mixed((&m, &self.a), (&k, &by.a), column)?;
        let against = self.given[i].a.iter().filter(|it| it.1.is_neg() == up);
        let all = &self.named_in[self.from[x] as usize..self.from[x + 1] as usize];
        let all = || {
        let broken = |it: &&(usize, Int)| self.line(it.0).is_some_and(|it| !it.d.is_one());
        let c = &work.times(&m, &self.c)? + &work.times(&k, &by.c)?;
        let d = work.times(&m, &self.d)?;
        let done = work(self).ok();
        let g = (all.iter()).try_fold(Int::ZERO, |g, it| work.gcd(&g, &it.1))?;
        let g = self.gcd(a, b)?;
        let g = work.gcd(&by.d, k)?;
        let i = loop {
        let j = line
        let k = line.a.remove(j).1;
        let kept = self.left.saturating_sub(share);
        let left = self.left.checked_sub(units);
        let line = self.line_of(&self.row(i).c, &self.row(i).a, work)?;
        let long = match (a.words() as u64, b.words() as u64) {
        let mut all = sum.split_off(sum.partition_point(|it| it.0 < self.vars));
        let mut all = Vec::from_iter(line.a.iter().filter(|it| it.1.is_pos() == line.c.is_neg()));
        let mut d = Int::ONE;
        let mut from = vec![0; vars + 2];
        let mut g = work.gcd(&self.d, &self.c)?;
        let mut it = Tableau {
        let mut more = 0;
        let mut moved = Vec::from_iter([out, into].into_iter().filter(|x| *x < self.vars));
        let mut named_in = vec![0; from[vars + 1] as usize];
        let mut own = all.partition_point(|it| it.0 < self.vars);
        let mut parts = Vec::with_capacity(if g.is_one() { 0 } else { self.a.len() });
        let n = self.value(&row.c, &row.a, work)?.0;
        let rounds = if a.words() + b.words() > 2 { 6 } else { 2 };
        let row = &self.given[i];
        let row = self.row(i);
        let same = later.0 == first.0;
        let words = (row.a.iter()).fold(row.c.words(), |sum, it| sum + 4 * it.1.words() - 3);
        Line { d, c, a }
        Line { d, c, a }.lowest(work)
        Line { d, c, a }.lowest(work)
        line.add(out, &-&line.d);
        line.d = k.abs();
        match a.to_i128() {
        match self.a.binary_search_by_key(&column, |it| it.0) {
        Ok(())
        Ok(())
        Ok((a, m, less))
        Ok((n, d))
        Ok((n.is_neg() || row.eq && n.is_pos()).then_some(n.is_neg()))
        Ok(a.gcd(b))
        Ok(all
        Ok(all)
        Ok(all)
        Ok(it)
        Ok(None)
        Ok(None)
        Ok(None)
        Ok(self)
        Ok(Some((self.vars + i, line)))
        same
        self.along(c, a, None, work)
        self.basis = basis;
        self.completed(line.a, work)
        self.left += kept;
        self.left -= kept;
        self.left = left.unwrap_or(0);
        self.long += long.min(self.left);
        self.pay(PRODUCT + long)
        self.place[x] = NONE;
        self.placed(k);
        self.times(a, &b.div_exact(&g))
        self.vars + row
        self.waiting.clear();
        Some(&*self.basis.get(self.place[x] as usize)?.1)
        while !g.is_one()
        while let Some(&(into, _)) =
        while let Some((out, line)) = self.failing(work)? {
        words.min(NONE as usize) as u32
        work.pay((16 + 3 * line.a.len() + 2 * self.basis.len()) as u64)?;
        work.pay((c.words() + 4 * all.len()) as u64)?;
        work.pay(16)?;
        work.pay(2 * (basis.len() + self.basis.len()) as u64)?;
        work.pay(2 * a.len() as u64)?;
        work.pay(2 * self.steps.len() as u64)?;
        work.pay(2 + a.len() as u64)?;
        work.pay(a.len() as u64)?;
        work.pay(line.a.len() as u64)?;
        work.pay(named_in.len() as u64 + 2 * given.len() as u64 + vars as u64 / 8)?;
        work.pay(self.basis.len() as u64 / 2)?;
        work.product(&n, &d).map(|()| !n.rem_euclid(&d).is_zero())
        work: &mut Work,
        work: &mut Work,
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
        } else {
        };
        };
        };
        };
    #[inline]
    #[inline]
    #[inline]
    ) -> Go<(Cow<'c, Int>, Int)> {
    ) -> Go<(Cow<'c, Int>, Int)> {
    ) -> Go<Terms> {
    /// `c + Σ k·x` by the columns.
    /// `d·out - Σ k·column` is the constant `c` where the equations hold.
    /// `m·a + k·b`, of sorted terms, without the term at `but`.
    /// `m·a` and so many times each step, which together name no leading variable.
    /// A column that is out of its bounds, with its line; that of a variable is taken out of the basis.
    /// A failing inequality that may raise a variable which works against this row. To take it first keeps the lines of a chain from being
    /// For a product, a quotient or a common divisor of the two, before it is made.
    /// Goes back to a basis at which all given rows held.
    /// If the row fails: whether its value has to rise.
    /// If there is none: a direction in which it grows. The basis is then none from which to [`Tableau::settle`].
    /// In lowest terms.
    /// Moves from a point at which all rows hold to one at which the form is greatest: Dantzig's simplex method, by Bland's rule.
    /// Moves to the least point at which the given rows and those in force hold. If there is none: rows and their factors.
    /// Notes the places of the lines from this one on.
    /// of each variable: its place among the lines; where the list of the given rows that name it begins
    /// Of sorted columns with factors, whose sum is a constant below 0 where the equations hold: the rows, and the equations, with theirs.
    /// rows that are numbered after the given ones, and those of them that are in force
    /// rows that wait for one that moves a variable of theirs, and of each row whether it has waited
    /// The column by which the line is mended at the least cost: that along which the last variable that tells them apart grows least.
    /// The equation may serve in a clash.
    /// The equations that were taken in. They have no column, since they stay at 0: a clash finds their factors from `steps`.
    /// the given rows that may fail: the lightest first, and of those the one that asks most
    /// The given rows that name the variable.
    /// The same; or with the rate at which each basic variable changes along the column in place of its value.
    /// The value of `c + Σ k·x` at the point, as a numerator and a denominator. `c` is not copied if no variable has moved.
    /// What `work` gives within so many units.
    /// With `by` put for the column, of which it has `k`.
    /// written again at each link.
    a: Terms,
    a: Terms,
    all
    all.dedup_by(|later, first| {
    all.retain(|it| !it.1.is_zero());
    all.sort_by_key(|it| it.0);
    doubtful: BinaryHeap<Reverse<(u32, i128, u32)>>,
    equations: Vec<usize>,
    fn add(&mut self, column: usize, k: &Int) {
    fn along<'c>(
    fn at(&self, column: usize) -> Option<&Int> {
    fn before(&mut self, i: usize, up: bool, work: &mut Work) -> Go<Option<(usize, bool)>> {
    fn clash(&mut self, out: usize, mut line: Line, work: &mut Work) -> Go<Terms> {
    fn doubt(&mut self, i: usize) {
    fn entering(&self, line: &Line, work: &mut Work) -> Go<Option<usize>> {
    fn failing(&mut self, work: &mut Work) -> Go<Option<(usize, Line)>> {
    fn fails(&self, i: usize, work: &mut Work) -> Go<Option<bool>> {
    fn is_fixed(&self, column: usize) -> bool {
    fn lcm(&mut self, a: &Int, b: &Int) -> Go<Int> {
    fn line_of(&self, c: &Int, all: &[(usize, Int)], work: &mut Work) -> Go<Line> {
    fn lowest(mut self, work: &mut Work) -> Go<Line> {
    fn pivot(&mut self, out: usize, mut line: Line, into: usize, work: &mut Work) -> Go {
    fn placed(&mut self, from: usize) {
    fn taken_out(&mut self, k: usize) -> (usize, Line) {
    fn weight(&self, i: usize) -> u32 {
    fn with(&self, column: usize, k: &Int, by: &Line, work: &mut Work) -> Go<Line> {
    fn without_leads(&self, mut a: Terms, work: &mut Work) -> Go<(Terms, Int, Terms)> {
    from: Vec<u32>,
    given: &'a [Constraint],
    has_waited: Vec<bool>,
    is_doubtful: Vec<bool>,
    lead: usize,
    less: Terms,
    let place = terms.binary_search_by_key(&x, |it| it.0);
    m: Int,
    named_in: Vec<u32>,
    place.ok().map(|k| &terms[k].1)
    place: Vec<u32>,
    pub basis: Basis,
    pub c: Int,
    pub d: Int,
    pub fn column(&self, row: usize) -> usize {
    pub fn completed(&mut self, mut sum: Terms, work: &mut Work) -> Go<Terms> {
    pub fn gcd(&mut self, a: &Int, b: &Int) -> Go<Int> {
    pub fn is_a_fraction(&self, a: &[(usize, Int)], work: &mut Work) -> Go<bool> {
    pub fn line(&self, x: usize) -> Option<&Line> {
    pub fn mixed(
    pub fn naming(&self, x: usize) -> impl Iterator<Item = usize> {
    pub fn new(given: &'a [Constraint], vars: usize, work: &mut Work) -> Go<Self> {
    pub fn pay(&mut self, units: u64) -> Go {
    pub fn product(&mut self, a: &Int, b: &Int) -> Go {
    pub fn raise(&mut self, a: &[(usize, Int)], work: &mut Work) -> Go<Option<Terms>> {
    pub fn row(&self, i: usize) -> &Constraint {
    pub fn settle(&mut self, work: &mut Work) -> Go<Option<Terms>> {
    pub fn take_up(&mut self, basis: Basis, work: &mut Work) -> Go {
    pub fn takes(&mut self, i: usize) {
    pub fn times(&mut self, a: &Int, b: &Int) -> Go<Int> {
    pub fn value<'c>(
    pub fn whole(c: Int) -> Line {
    pub fn within<T>(&mut self, share: u64, work: impl FnOnce(&mut Work) -> Go<T>) -> Option<T> {
    pub in_force: Vec<usize>,
    pub left: u64,
    pub long: u64,
    pub more: Vec<Constraint>,
    steps: Vec<Step>,
    vars: usize,
    waiting: Vec<usize>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A *column* is a variable, or from `vars` on the value of a row. Only basic variables have a line in the tableau: a row is looked at
//! fractions, or a clash. Points are ordered by their last variable first, so the earliest variables carry what has to be carried.
//! Lemke's dual simplex method in exact arithmetic, with Gomory's lexicographic rule: the least point at which rows hold over the
//! when one of its variables has moved, and taken in when it fails. So a row that never fails costs next to nothing.
/// `d` times a number is `c + Σ k·column`; `d` is above 0, and all columns stand at 0.
/// An equation without the leading variables of those before it: `m` times the given one, and so many times each of those.
/// From so many doubtful rows on, their order is looked to.
/// Sorted, with like terms added up.
/// The basic variables in order, with their lines.
/// The units in which the means of the search get their shares.
/// The units of work in a step, and those of one product of short numbers.
/// What is left of the budget, in units, and what long numbers have taken.
const MANY: usize = 24;
const NONE: u32 = u32::MAX;
const PRODUCT: u64 = 8;
impl Line {
impl Work {
impl<'a> Tableau<'a> {
pub const STEP: u64 = 256;
pub const TURN: u64 = 64;
pub fn at(terms: &[(usize, Int)], x: usize) -> Option<&Int> {
pub fn collected(mut all: Terms) -> Terms {
pub struct Line {
pub struct Stop;
pub struct Tableau<'a> {
pub struct Work {
pub type Basis = Vec<(usize, Rc<Line>)>;
pub type Go<T = ()> = Result<T, Stop>;
pub type Terms = Vec<(usize, Int)>;
struct Step {
use crate::int::Int;
use std::borrow::Cow;
use std::cmp::{Ordering, Reverse};
use std::collections::BinaryHeap;
use std::rc::Rc;
use super::Constraint;
}
}
}
}
}
}
}
}
}
