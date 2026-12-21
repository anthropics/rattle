


























                            self.is_seen(it) || matches!(self.head(it), Head::Code(..))
                            todo.push(it);
                        && !matches!(self.operation(n), Some(K::Sub | K::Min | K::Max | K::Mul))
                        all.push(it);
                        if made || self.inside(it, 1).is_some_and(|whole| whole.0 == it) {
                        let made = matches!(self.head(it), Head::Con(_) | Head::Rec(_));
                        let p = self.same_sum(first, x).expect("one sum");
                        more = true;
                        return Ok(Some(Ok(())));
                        self.join(p);
                        self.join(p);
                        self.numbers.back.to_force.insert(unknown);
                        Vec::from_iter(self.users_of(m).filter(|&it| {
                        }
                        }));
                    // (and the one unknown of a sum)
                    break;
                    continue;
                    continue;
                    false => PEELED,
                    false => self.operate(K::Add, &both),
                    false => Some(self.follows_eq(a, b)?),
                    for it in users {
                    if let [(unknown, _)] = self.lin(x).terms[..] {
                    kept.len() < KEPT || self.of_numbers.for_many < self.how.steps / FOR_MANY,
                    let users =
                    None => continue,
                    None => Lin::of(self.value(n)),
                    None => self.numbers.back.kept_apart.set(kept.clone()),
                    None => self.numbers.back.sums.insert(sum, x),
                    return Ok(Some(Ok(())));
                    self.numbers.back.arguments.insert(x);
                    self.numbers.back.to_force.insert(x);
                    self.operation(n) == Some(K::Add) && self.numeral(self.kid(n, k)).is_some()
                    self.steps(),
                    self.summands(n).is_none()
                    self.toil(1 + users.len() as u64);
                    Some(by) => (by, a, b),
                    Some(first) => {
                    Some(first) if self.same(first, x) => {}
                    Some(it) => self.in_solved_form(n, it),
                    Some(None) => left = left.or(Some(Err(Split::Equal(a, b)))),
                    Some(Some(p)) => {
                    true => both[1 - at],
                    true => self.tc.room() / A_STEP,
                    true => self.told_apart(a, b, &mut kept)?,
                    || !self.numbers.back.peeled.insert(n)
                    || c >= Int::from(i128::from(most))
                    }
                    }
                    }
                    }
                && !self.recurs(n)
                && !self.same(a, b)
                && self.follows_le_flat(x, few)?.is_some()
                && self.form(n).is_none()
                && self.may_be_split(x)
                && self.numbers.back.answered.insert(n)
                && self.numbers.back.forced.insert((t, !depth))
                && self.value(a) == self.value(b)
                && sum.terms.is_empty()
                );
                _ => (t, high),
                _ => 0,
                _ => false,
                _ if again && !moved.contains(&function(self, n)) => false,
                _ if matches!(self.operation(n), Some(K::Sub | K::Min | K::Max)) => 0,
                _ if self.is_a_number(n) => Is::Number(match &all.solved {
                both[at] = self.numeral_term(&c);
                break;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                for m in self.class(n) {
                Head::App => true,
                Head::Data(d, ..) => d != self.kit.le.0 && !self.kids(n).is_empty(),
                Head::Elim(_) => 1,
                Head::Elim(_) | Head::Record(..) => !self.kids(n).is_empty(),
                Head::Op(_) => {
                Head::Op(_) if self.summands(n).is_none() => 2,
                Head::Var(..) | Head::Con(_) | Head::Num(_) | Head::Proj(_)
                if c.is_neg()
                if left.is_some() && !keeps {
                if self.is_a_number(x) {
                if self.join_if(x, to)? {
                if self.numeral(x).is_none() && self.is_a_number(x) {
                if self.value(a) != self.value(b) {
                let ((x, layers), (y, _)) = (self.inside(x, layers)?, self.inside(y, layers)?);
                let (began, keeps) = (
                let at = (0..2).find(|&k| {
                let c = self.numeral(self.kid(n, at)).expect("a numeral") - &Int::ONE;
                let k = self.numeral_term(&sum.c);
                let less = match c.is_zero() {
                let most = match self.ground {
                let mut both = [self.kid(n, 0), self.kid(n, 1)];
                let Some(at) = at else { continue };
                let sum = self.lin(x);
                let to = self.as_a_successor(x);
                let to = self.suc(less);
                let told = match keeps {
                let value = self.value(x);
                match self.numbers.back.sums.get(&sum).copied() {
                match told {
                more = true;
                more |= self.join_if(a, b)?;
                more |= self.join_if(n, to)?;
                more |= self.one_sum(n);
                more |= self.same_sum(n, k).map(|p| self.join(p)).is_some();
                None
                None => Is::Class(self.root(n)),
                None => match self.follows_le_flat(a, b)? {
                open = open.or(Some(x));
                return Ok(false);
                return Ok(Some(Err(Split::Equal(x, self.numeral_term(&value)))));
                return Ok(Some(Err(Split::Term(x))));
                return Ok(true);
                self.answered(n, to);
                self.first_to_differ(x, y, layers)
                self.has_steps()?;
                self.head(n),
                self.numbers.back.compares.push(n);
                self.numbers.back.looked.0 += 1;
                self.numbers.back.matches.push(n);
                self.numbers.back.ordered_looked.0 += 1;
                self.of_numbers.for_many += u64::from(kept.len() > KEPT) * (self.steps() - began);
                self.see(k);
                Some((it, layers)) => self.by_parts(it, layers, all),
                Some((x, y))
                Some(by) => (by, b, a),
                Some(K::Min) => (t, low),
                Some(K::Sub) => (self.operate(K::Add, &[t, b]), a),
                Some(K::Sub) if low == a => (t, self.numeral_term(&Int::ZERO)),
                t
                t
                {
                || by_values && self.is_a_number(n) && self.value(n) == self.value(first)
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }),
                });
                },
                };
                };
                };
            !matches!(
            (all.of).insert((n, layers), *all.known.entry(whole).or_insert(next));
            (self.numbers.back.looked.0, self.numbers.back.looked_at) = (0, self.way.depth);
            (self.numbers.back.scanned).set(([numbers[0], numbers[1], now[0], now[1]], all));
            )
            *all.known.entry(is).or_insert(next)
            ..Looks::default()
            .all()
            .arguments
            .back
            .filter(|_| !again)
            .into_iter()
            .numbers
            .to_vec()
            // (a bounded number has only so many predecessors, whatever brought it)
            // (and only so many values, each of which lets the match compute)
            // (the arguments have other types at the successor)
            // (working it out may come back to the same term)
            _ => {}
            at += 1;
            Err(Split::Order(x, zero))
            false => layers.checked_sub(1),
            for (a, b) in todo {
            for n in self.class(x) {
            for x in if code { self.kids(x).to_vec() } else { vec![x] } {
            for x in Vec::from_iter(self.kids(n).iter().take(waits).copied()) {
            Head::App if self.type_head(n).tag() == Tag::Pi => return Some((n, layers)),
            Head::Code(..) => return Some((n, less?)),
            if !call {
            if !self.ground && self.follows_le_flat(x, few)?.is_some() {
            if !self.node(n).of_the_text || !self.numbers.back.above.insert((x, depth)) {
            if known || self.numbers.back.forced.contains(&(x, depth)) {
            if let Some(to) = self.form(n)
            if matches!(self.head(n), Head::Elim(_)) && self.is_a_number(self.kid(n, 0)) {
            if matches!(self.head(n), Head::Op(_)) && self.is_compare(n) {
            if matches!(self.operation(t), Some(K::Min | K::Max))
            if met.insert(self.root(n)) {
            if op == Some(K::Div) || !self.is_seen(t) || self.numbers.back.settled.contains(&t) {
            if self.alike(first, n)
            if self.follows_le(one, x)?.is_some() {
            if self.ground
            if self.join_if(a, b)? {
            if self.same(x, y) {
            if self.summands(n).is_none() {
            if self.summands(x).is_some_and(|it| !it.is_empty()) && self.is_seen(x) {
            kept.clear();
            let (a, b) = (self.kid(t, 0), self.kid(t, 1));
            let (a, b) = (self.kid(t, 0), self.kid(t, 1));
            let (by, low, high) = match self.follows_le_flat(b, a)? {
            let (next, whole) = (all.known.len() as u32, Is::Class(self.root(n)));
            let (x, y) = (self.kid(a, k), self.kid(b, k));
            let (x, y) = match op {
            let by_cases = (self.operation(x)).is_some_and(|it| it != K::Mul && it != K::Pow);
            let call = match self.head(n) {
            let case = usize::from((low == a) == (op == Some(K::Sub)));
            let code = matches!(self.head(x), Head::Code(..)) && !self.is_seen(x);
            let first = *calls.entry(is).or_insert(n);
            let is = match self.inside(n, layers) {
            let is = self.by_parts(n, layers, &mut looks);
            let it = &self.numbers.back;
            let it = tc.m.apps(it, args.iter().copied());
            let it = tc.m.replay(frame, at);
            let k = self.numeral_term(&k);
            let known = self.form(x).is_some_and(|it| self.numeral(it).is_some());
            let n = self.numbers.back.compares[k];
            let next = all.known.len() as u32;
            let now = [self.equal.seen.len(), self.equal.joined.len()].map(|it| it as u64);
            let op = self.operation(t);
            let other = *first.entry(self.look(x, 0, &mut looks)).or_insert(x);
            let p = self.by(by, &args, Of::Path(a, b));
            let p = self.by_a_law(t, 2 + case, Some(by), Of::Path(x, y));
            let Some(k) = (self.told_value(x)).or_else(|| by_cases.then(|| self.value(x))) else {
            let t = if let Some(&t) = it.ordered.get(it.ordered_looked.at()) {
            let waits = match self.head(n) {
            more |= self.join_if(a, b)?;
            more |= self.join_if(x, k)?;
            near.extend(self.kids(n));
            no_value(tc, kit, cx, it)
            pairs.extend(self.first_to_differ(first, n, layers));
            parts.map(|it| self.look(it, layers, all)).collect(),
            return Ok(changed);
            return Ok(false);
            return Ok(false);
            return Ok(false);
            return Ok(false);
            return Ok(false);
            return Ok(true);
            return Ok(true);
            return pairs;
            return self.join(p);
            self.as_a_successor(x),
            self.equal.joined.len()
            self.equal.seen.len()
            self.head(n),
            self.know_an_order(low, high, by);
            self.numbers.back.arguments.all().len() as u64,
            self.numbers.back.forced.insert((x, depth));
            self.numbers.back.peeled.insert(x);
            self.numbers.back.seen.0 += 1;
            self.numbers.back.seen_to_force.0 += 1;
            self.numbers.back.settled.insert(t);
            self.see_and_join(p);
            self.toil(1);
            self.toil(1);
            self.version(),
            solved,
            then[2] as usize
            then[3] as usize
            todo = self.equal_arguments(None);
            todo.extend([other, x].into_iter().filter(|_| !self.same(other, x)));
            true => Some(ANY),
            Vec::from_iter(args.iter().map(|&it| self.shown(it))),
            {
            {
            {
            {
            {
            || !(self.by_cases().is_empty() || self.call.takes_any_term(self.tc));
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if !self.ground && !self.numbers.back.peeled.contains(&x) {
            } else if let Some(&t) = self.by_cases().get(it.looked.at()) {
            } else if let sum = self.lin(n)
            } else if self.is_a_number(x) {
            } else {
            } else {
            };
            };
            };
            };
            };
            };
            };
        (0..self.kids(a).len()).find_map(|k| {
        (left.or(changed)).map_or_else(|| self.factors_to_equate(true), |it| Ok(Some(it)))
        )
        );
        // (both cases of a `min` or `max` hold where its arguments are equal)
        // (if all are told apart the values have changed, and what waits on them is looked at again)
        // (only what holds a number that looks like one of another class is gone through)
        // (where the goal asks for a value, these come before the cases that could choose another)
        // (with the numbers as they were when nothing was found, only the functions of new calls and of joined parts are looked at)
        /// how many operations had their case looked for, and at what depth of cases; those whose case is settled
        /// how often the goal has gone on at a successor
        /// joins there were; and the calls that may hold two numbers of one value
        /// numbers that were held against their values, with the depth; each `min` or `max` whose arguments were compared, with `!depth`
        /// orders that the values were made to keep though no fact asks for them
        /// sums that were read as successors, and numbers that were asked whether they are above 0
        /// terms whose classes have grown, for numbers.rs
        /// the matches on numbers
        /// the numbers on which an operation or a match waits, and how far the terms in sight have been gone through for them
        /// the numbers that stand in calls and values, and the first for each sum
        /// those between whose arguments an order has become known, and how many of them have been looked at
        /// when the calls were last gone through in vain: the version of the values, and how many arguments, terms in sight and
        ];
        above: Once<(N, u64)>,
        all
        all.dedup();
        all.extend(had.iter().filter(|_| again));
        all.retain(calls);
        all.sort_unstable();
        answered: Once<N>,
        arguments: Once<N>,
        compares: Stack<N>,
        for &n in all.iter() {
        for (_, x) in self.waited_for() {
        for (a, b) in (todo.into_iter()).filter(|it| near.contains(&it.0) || near.contains(&it.1)) {
        for (a, b) in self.equal_arguments(Some(solved)) {
        for (n, x) in self.waited_for() {
        for k in 0..self.numbers.back.compares.len() {
        for t in self.by_cases().to_vec() {
        for x in self
        for x in self.kids(call).to_vec() {
        for x in self.numbers.back.to_force.all().to_vec() {
        forced: Once<(N, u64)>,
        gone_on: Number,
        if !args.is_empty() && self.is_leaned_on(n, 0) {
        if !self.is_a_number(a) {
        if !todo.is_empty() && self.by_the_equations()? {
        if !todo.is_empty() && self.by_the_equations()? {
        if again && all.is_empty() {
        if by == K::CompareEq {
        if by_values && pairs.is_empty() {
        if self.numbers.back.looked_at.0 != self.way.depth.0 {
        if self.says(goal.is) != Says::Opaque || self.numbers.back.gone_on.0 >= PEELED {
        Is::Made(
        kept!(all.of, (n, layers), {
        kept_apart: Now<Vec<(bool, N, N)>>,
        let (a, b) = (self.kid(n, 0), self.kid(n, 1));
        let (a, b) = if by == K::CompareLt { (a, b) } else { (b, a) };
        let (by_values, mut pairs) = (solved.is_none(), Vec::new());
        let (depth, mut open) = (self.way.depth.0, None);
        let (frame, at, cx, kit) = (self.node(n).val, self.shown(to), self.cx, &self.kit);
        let (mut all, mut met) = (new.to_vec(), Set::default());
        let (mut first, mut todo) = (Map::default(), Vec::new());
        let (mut kept, mut left) = (self.numbers.back.kept_apart.get().clone(), None);
        let (mut more, depth) = (false, self.way.depth.0);
        let (mut near, mut at) = (vec![a, b], 0);
        let (n, args) = self.spine(ty);
        let (p, above) = (self.by(by, &args, Of::Untold), self.suc(a));
        let (then, had) = self.numbers.back.scanned.get().clone();
        let (to, args) = (
        let [zero, one] = [Int::ZERO, Int::ONE].map(|k| self.numeral_term(&k));
        let again = by_values && then[..2] == numbers && numbers[1] > 0;
        let all = (self.numbers.back.matches.iter()).map(|&n| (n, self.kid(n, 0)));
        let all = Rc::<[N]>::from(all);
        let all = Vec::from_iter(all.filter(|it| self.form(it.1).is_none()));
        let any = self.tc.a_look(A_LOOK, |tc| {
        let args = [self.term(a), self.term(b), self.explain(n, to)];
        let by = [K::CompareLt, K::CompareEq, K::CompareGt][self.tc.m.con_ref(c).at as usize];
        let calls = |&n: &N| {
        let changed = (!todo.is_empty()).then_some(Ok(()));
        let due = self.of_numbers.needed_a_case
        let few = self.numeral_term(&Int::from(FEW[usize::from(self.ground)]));
        let form = self.form(n)?;
        let found = self.follows_eq(a, b)?;
        let function = |s: &Self, n| (s.head(n), s.root(s.spine(n).0));
        let Head::Con(c) = self.head(to) else { return };
        let joined = &self.equal.joined[if again {
        let layers = if self.ground { ANY } else { LAYERS };
        let less = match layers == ANY {
        let less = self.operate(K::Sub, &[x, one]);
        let made = matches!(self.head(form), Head::Con(_) | Head::Rec(_));
        let moved = Set::from_iter(all.iter().filter(|_| again).map(|&n| function(self, n)));
        let mut calls = Map::<Is, N>::default();
        let mut looks = Looks {
        let mut more = false;
        let mut more = false;
        let mut more = false;
        let mut more = false;
        let mut todo = self.equal_arguments(None);
        let new = &self.equal.seen[if again {
        let numbers = [
        let on = any.or_broken(&self.broken) == Some(true) && self.join_if(x, to)?;
        let on = matches!(self.head(n), Head::Elim(_)).then(|| self.kid(n, 0));
        let on = on.filter(|&x| plain(x) && self.form(x).is_none());
        let one = self.numeral_term(&Int::ONE);
        let parts = self.kids(n).to_vec().into_iter();
        let plain = |x| self.node(x).of_the_text || matches!(self.head(x), Head::Var(..));
        let Says::Eq(a, b) = self.says(goal.is) else {
        let solved = self.equations_solved();
        let Some(x) = on.filter(|&x| self.is_a_number(x) && self.value(x).is_pos()) else {
        let todo = self.equal_arguments(None);
        let ty = self.type_term(goal.is);
        looked: Number,
        looked_at: Number,
        loop {
        made.then_some((form, less?))
        match self.head(n) {
        matches: Stack<N>,
        more
        Ok(found.map(|p| self.see_and_join(p)).is_some())
        Ok(more || due && self.settled_cases()?)
        Ok(more)
        Ok(more)
        Ok(more)
        Ok(on)
        Ok(open.map(|x| {
        Ok(self.factors_to_equate(false)?.is_some() || self.forced_numbers()?)
        ordered_looked: Number,
        pairs
        peeled: Once<N>,
        pub gone_through: Number,
        pub joined: Stack<N>,
        pub ordered: Stack<N>,
        pub settled: Once<N>,
        scanned: Now<([u64; 4], Rc<[N]>)>,
        seen: Number,
        seen_to_force: Number,
        self.catch_up();
        self.know_an_order(above, b, p);
        self.numbers.back.gone_on.0 += u64::from(on);
        self.probe();
        self.probe();
        self.suc(less)
        self.toil(1);
        self.toil(self.by_cases().len() as u64);
        self.toil(self.numbers.back.compares.len() as u64);
        self.toil(self.numbers.back.matches.len() as u64);
        sums: Table<Rc<Lin>, N>,
        to_force: Once<N>,
        todo.extend(joined.iter().map(|it| it.1));
        while left.is_none() && !todo.is_empty() {
        while let Some(&n) = near.get(at).filter(|_| near.len() < NEAR) {
        while let Some(&n) = self.equal.seen.get(self.numbers.back.seen.at()) {
        while let Some(&n) = self.equal.seen.get(self.numbers.back.seen_to_force.at()) {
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
        } else if !todo.is_empty() && !kept.is_empty() && !self.may_keep(&kept)? {
        } else {
        } else {
        })
        })
        }))
        });
        }..];
        }..];
        };
        };
        };
        };
        };
    /// 0 (`Ok`); else `grind` asks for that as a split.
    /// `suc (x - 1)`.
    /// A `compare a b` whose answer is known gives its order, equal sums are joined, and an operation whose case is settled gives its
    /// A match that waits on `t + c` or `c + t` goes on at the successor that it is.
    /// A match that waits on a small number asks for a split. One of the text that waits on `n` goes on at `suc (n - 1)` if `n` is above
    /// A number that terms share if they are alike at the values, through so many layers of constructors.
    /// Before an equation of numbers is taken as two orders: equal arguments, factors and forced numbers that need no split.
    /// Equates the numbers on which an operation or a match waits with their value, if it is the only one possible; and the arguments
    /// equation. Whether anything was added.
    /// For calls whose arguments the values make equal: an equation is proved and joined (`Ok`), or asked for as a split.
    /// For each two calls whose arguments the values make equal, and whose results they do not: the first such numbers that are not
    /// Joins arguments that are one sum, however it is arranged.
    /// Joins arguments that the equations alone make equal.
    /// of a `min` or `max`, if their equation follows.
    /// The goal is a type that waits on a number above 0: it goes on at the successor that this is, up to `PEELED` times. Not if it
    /// The leftmost two numbers at like places that are not the same.
    /// The matches in sight that wait on a number, each with that number.
    /// the same. With `solved`: for each two calls whose arguments are equal by the equations.
    /// The term by whose parts this part of a call is compared, and the layers that are left there.
    /// then asks for a value, which would not compute once it is carried back along the equation.
    /// Two numbers that need not be equal are first given other values, so that a split is made only where that fails.
    Class(N),
    fn answered(&mut self, n: N, to: N) {
    fn as_a_successor(&mut self, x: N) -> N {
    fn by_parts(&mut self, n: N, layers: u32, all: &mut Looks) -> Is {
    fn by_the_equations(&mut self) -> Try<bool> {
    fn equal_arguments(&mut self, solved: Option<Solved>) -> Vec<(N, N)> {
    fn first_to_differ(&mut self, a: N, b: N, layers: u32) -> Option<(N, N)> {
    fn inside(&mut self, n: N, layers: u32) -> Option<(N, u32)> {
    fn join_if(&mut self, a: N, b: N) -> Try<bool> {
    fn look(&mut self, n: N, layers: u32, all: &mut Looks) -> u32 {
    fn one_sum(&mut self, call: N) -> bool {
    fn settled_cases(&mut self) -> Try<bool> {
    fn waited_for(&mut self) -> Vec<(N, N)> {
    known: Map<Is, u32>,
    Made(Head, Vec<u32>),
    Number(Lin),
    of: Map<(N, u32), u32>,
    pub fn above_zero(&mut self) -> Try<Option<Result<(), Split>>> {
    pub fn arguments_to_equate(&mut self) -> Try<Option<Result<(), Split>>> {
    pub fn equate_outright(&mut self, goal: Goal) -> Try<bool> {
    pub fn forced_numbers(&mut self) -> Try<bool> {
    pub fn hand_back(&mut self) -> Try<bool> {
    pub fn sums_as_successors(&mut self) -> Try<bool> {
    pub fn the_goal_goes_on(&mut self, goal: Goal) -> Try<bool> {
    pub struct Returns {
    solved: Option<Solved>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, PartialEq, Eq, Hash)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What the arithmetic hands back to the equations: answers of `compare`, settled cases of operations, equal arguments, numbers
//! with one value, and successors.
/// `grind` reads `t + c` as a successor up to this `c`; `grind_qf` does if it has so many steps left for each unit of `c`.
/// A number on which a match waits is split if it is known to be no more than this: in `grind`, and in `grind_qf`.
/// How many layers of constructors are gone through in arguments that may be equal.
/// How many pairs of numbers the values are made to keep apart, and how many parts of a goal count as near it.
/// One part in so many of a search's steps may go into keeping more pairs apart.
/// The steps in which to see that a type asks for no value at a successor.
/// What a term is at the values.
const A_LOOK: u64 = 5_000;
const A_STEP: u64 = 400;
const ANY: u32 = u32::MAX;
const FEW: [i128; 2] = [8, 256];
const FOR_MANY: u64 = 64;
const KEPT: usize = 16;
const LAYERS: u32 = 4;
const NEAR: usize = 64;
const PEELED: u64 = 8;
enum Is {
impl Search<'_, '_, '_> {
struct Looks {
undone! {
use antt_values::{Map, Set, Tag};
use crate::int::Int;
use crate::omega::kit::K;
use std::rc::Rc;
use super::numbers::Solved;
use super::plain::no_value;
use super::proof::Of;
use super::says::Says;
use super::search::Goal;
use super::splits::Split;
use super::sums::Lin;
use super::terms::{Head, N};
use super::told::OrBroken;
use super::trail::kept;
use super::trail::{Now, Number, Once, Stack, Table, undone};
use super::{Search, Try};
}
}
}
}
