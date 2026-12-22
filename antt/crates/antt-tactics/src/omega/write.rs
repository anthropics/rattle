


































































                        it[0]
                        let e = w.reified(e, true);
                        self.con(ADD, it)
                        w.ev(e, rho, under)
                    all.push((Way::Le, self.tc.numeral(k), numbered[at].0, numbered[at].1));
                    By::Denies(b)
                    By::Var(depth)
                    By::Var(under)
                    continue;
                    goal = Some([k, b, right]);
                    if it.len() == 2 {
                    let fields = [key, x, l.unwrap_or(none), r.unwrap_or(none)];
                    let it = self.var(level, depth + 1);
                    let k = self.con(NUM, &[k]);
                    let k = self.tc.numeral(&k.abs());
                    let key = self.tc.m.nat_node(key);
                    let ty = w.stating(says[j], &|w, e| {
                    lets.push([ty, w.tc.m.shift(t, under - depth)]);
                    no = self.call(K::ByContra, &[x, y, no]);
                    no = self.tc.mk(Tn::Lam(Binder::Term, no));
                    self.tc.m.deeper();
                    self.tc.mk(Tn::Con(ConId(leaf.0 + 1), &fields))
                    self.tc.mk(Tn::ExtLam(it))
                    x.map_or(k, |x| self.con(MUL, &[k, x]))
                    }
                    } else {
                    });
                !seen.insert(e)
                ([Some(a), Some(b)], k.is_some(), k)
                (it.cut, size, height) = (all.cuts.len() as u32, 1, 0);
                (size, height) = (size + below.0, height.max(below.1 + 1));
                (sum, at) = (self.var(depth - 1, depth), self.var(rho, depth));
                *sum = &*sum + &k;
                .iter()
                .map(|b| summed(tc, asked, it.given, &b.clash)),
                // (the block that refuted the denial has ended: its number now stands for the claim)
                all = all.chunks(2).map(pair).collect();
                all.cuts.push(e);
                all.meets(x);
                By::Denies(right) => {
                By::Stays(level) => {
                By::Term(t, at) => self.tc.m.shift(t, depth - at),
                By::Var(level) => self.var(level, depth),
                claims.extend(own.filter(unused).map(|at| (at, &Int::ZERO)));
                continue;
                continue;
                continue;
                depth += 1;
                depth += 1;
                depth += u32::from(bound[*under]);
                depth -= lets.len() as u32;
                depth -= u32::from(matches!(by, By::Var(_)));
                done = Some(self.under_lets(&lets, no));
                facts.len() - 1
                facts.push(f);
                for (at, k) in claims {
                holds |= all.holds_a_cut(p);
                if known[usize::from(summand)].len().is_multiple_of(16) {
                if let By::Var(_) = by {
                it.named += 1;
                it.named > 1
                known.iter_mut().for_each(|it| _ = it.insert(e, t));
                known[usize::from(summand)].insert(e, t);
                let ([up, a], by) = numbered.pop().expect("a denial");
                let (_, lets) = way.pop().expect("a block");
                let [a, b] = self.sides(claim, asked.vars);
                let [x, y] = sides.map(|e| self.ev(e, rho, depth));
                let below = sizes.get(&p).copied().unwrap_or((1, 0));
                let by = if bound[*under] {
                let claims = it.blocks[*b].clash.iter().filter(|c| c.0 >= it.given);
                let from = made.len() - parts.iter().flatten().count();
                let it = all.summands.entry(e).or_default();
                let k = number(a).or(number(b));
                let k = w.tc.numeral(k);
                let mut all = self.added(says, given, &sums[*b]);
                let mut claims = Vec::from_iter(claims.map(|(f, k)| (f - it.given, k)));
                let no = self.clash(&all, rho, depth);
                let own = (numbered.len() - lets.len()).checked_sub(1);
                let pair = |it: &[Tm]| {
                let parts = parts.into_iter().flatten().rev();
                let sides = [a, self.tc.m.terms.children(up)[0]];
                let sides = [self.at(level), self.reified(e, true)];
                let sum = to.entry(e).or_insert(Int::ZERO);
                let t = make(self, self.exs.node(e), &made[from..]);
                let t = unknown(self, self.names.place[x]);
                let unused = |at: &usize| !bound[*b] && claims.iter().all(|it| it.0 != *at);
                let zero = self.tc.m.nat_node(0);
                lets.push([self.order(x, y), no]);
                lets.push([self.tc.app(former, &[at]), sum]);
                made.truncate(from);
                None => all.push((f, more)),
                None => self.tc.mk(Tn::Con(leaf, &[x])),
                None => w.stated(e, depth),
                None => {
                None => {
                None if uses[j] == 1 => By::Term(t, depth),
                numbered.push(([self.con(UP, &[b]), a], by));
                numbered.push((sides, By::Var(depth)));
                numbered.truncate(numbered.len() - lets.len());
                out.push((way(&k), self.tc.numeral(&k.abs()), sides, By::Stays(level)));
                self.con(NUM, &[zero])
                Some(_) => {
                Some(had) => had.1 = &had.1 + &more,
                Some(level) => w.var(level, depth),
                Some(x) => By::Var(depth - 1 - x),
                Some(x) => x,
                t
                t
                t
                unknown(self, level)
                w.con(NUM, &[k])
                way.push((*under, Vec::new()));
                Way::Back => (EQ, &[none, k, a, b, by, sum][..]),
                Way::Forth => (EQ, &[k, none, a, b, by, sum][..]),
                Way::Le => (LE, &[k, a, b, by, sum][..]),
                work.extend(parts.map(|p| (p, summand && summed, false)));
                work.push((e, summand, true));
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
            (parts.into_iter().flatten()).for_each(|p| weigh(self, &mut weights, p, k.clone()));
            *next += 1;
            _ => None,
            _ => w.call(K::Mul, parts),
            _ => w.con(MUL, parts),
            all.pop().unwrap_or_else(|| {
            both[usize::from(k.is_pos())].push(t);
            continue;
            denied.push(Some(claim.1));
            exs,
            facts,
            false => self.order(a, b),
            first,
            for p in parts.into_iter().flatten().filter(|_| summed) {
            given.push(match w.tc.m.terms.var(t) {
            goal,
            if it.named > 1 && size >= SHARED || height >= HIGH {
            if j > 0 && j % NEST == 0 {
            if k.is_zero() {
            if let Node::At(x) = *exs.node(e) {
            if let Some(mut no) = done.take() {
            if w.names.holds_a_cut(e) {
            it.blocks
            it.holds_a_cut = holds;
            kit,
            last = match l.or(r) {
            let (c, fields) = match way {
            let (mut size, mut height, mut holds) = (0, 0, false);
            let (name, factor) = (if eq { way(k) } else { Way::Le }, self.tc.numeral(&k.abs()));
            let (parts, _, factor) = self.exs.parts(e);
            let (parts, summed, _) = exs.parts(e);
            let (parts, summed, _) = self.exs.parts(e);
            let (parts, summed, factor) = exs.parts(e);
            let [l, r] = [key - half, key + half].map(|it| trees.remove(&it));
            let again = if summand {
            let at = *place.entry(f).or_insert(all.len());
            let by = match by {
            let cut = self.cut(e).filter(|_| summand && e != top);
            let half = (1 << key.trailing_zeros()) / 2;
            let it = all.summands.get_mut(&e).expect("met");
            let k = times(self.tc, &k, factor.unwrap_or(&Int::ONE));
            let more = times(tc, k, &j);
            let own = matches!(exs.node(e), Node::Suc(_)) || !summed;
            let parts = parts.into_iter().flatten().filter(|_| !again);
            let Says { eq, a, b } = says[*at];
            let sides = [a, b].map(|e| self.side(e));
            let t = if ready {
            let t = match x.filter(|_| k.abs().is_one()) {
            let under = depth + lets.len() as u32;
            let x = unknown(self, level);
            let x = x.map(|x| self.reified(x, false));
            made.push(t);
            match all.get_mut(at) {
            names,
            names,
            next
            Node::Add(..) => w.call(K::Add, parts),
            Node::Add(..) => w.con(ADD, parts),
            Node::Add(a, b) => ([Some(a), Some(b)], true, None),
            Node::Mul(a, b) => {
            Node::Num(_) | Node::At(_) => ([None; 2], false, None),
            Node::Num(k) => Some(k),
            Node::Num(k) => w.tc.numeral(k),
            Node::Num(k) => {
            Node::Suc(_) => w.con(UP, parts),
            Node::Suc(_) => w.tc.mk(Tn::Con(w.kit.suc, parts)),
            Node::Suc(a) => ([Some(a), None], true, None),
            None => self.call(K::Clash, &[at, sum, zero]),
            out.push((name, factor, sides, given[*at]));
            place.entry(f).or_insert_with(|| {
            self.atoms.len() as u32 - 1
            self.atoms.push(atom);
            self.nodes.push(node);
            self.stating(it, &|w, e| match w.cut(e) {
            self.tc.m.data(self.kit.le.0).first_con,
            self.tc.m.deeper();
            self.tc.m.deeper();
            self.tc.m.nat_node(0),
            size = size + u64::from(own) - u64::from(factor.is_some());
            sizes.insert(e, (size, height));
            Some([k, a, b]) => self.call(K::Follows, &[at, k, a, b, sum, zero]),
            sum = self.tc.mk(Tn::Con(ConId(first.0 + c), fields));
            sums,
            tc,
            tc.m.meter.tick(1);
            trees.insert(key, last);
            true => self.kit.path(self.tc, a, b),
            way.push((claim.1, 0));
            weigh(self, &mut weights, a, -k);
            weigh(self, &mut weights, b, k.clone());
            while all.len() > 1 {
            work.extend(parts.map(|p| (p, summand && summed)));
            |it: &(Says, usize)| has(&sums[0], it.1) && !sums[1..].iter().any(|s| has(s, it.1));
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if let Node::At(x) = self.exs.node(e) {
            } else if let Some(&t) = known[usize::from(summand)].get(&e) {
            } else if let Some((claim, under)) = it.blocks[*b].claims.get(lets.len()) {
            } else if let Some(level) = cut {
            } else if let Some(level) = self.cut(e) {
            } else {
            } else {
            } else {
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
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self.0.atoms
        &self.names.atoms
        &self.nodes[e.0 as usize]
        (asked, it): (&Asked, &Refutation),
        (asked, it, plan): (&Asked, &Refutation, &Plan),
        (exs, a, b): (&Exs, Ex, Ex),
        (lets.iter().rev()).fold(body, |body, &[ty, it]| self.tc.mk(Tn::Let(ty, it, body)))
        (rho, depth): (u32, u32),
        (rho, depth): (u32, u32),
        (says, given, sums): (&[Says], &[By], &[Vec<(usize, Int)>]),
        (self.cut(e).map(|level| self.at(level))).unwrap_or_else(|| self.reified(e, true))
        (self.names.atoms.len() + self.names.cuts.len()) as u32
        (self.summands.get(&e)).is_some_and(|it| it.cut > 0 || it.holds_a_cut)
        (tc, kit): (&mut Tc, &mut Kit),
        (tc, kit): (&mut Tc, &mut Kit),
        (top, summand): (Ex, bool),
        (used.filter_map(|c| denied[c.0 - it.given])).for_each(|of| is[of] |= of != *b);
        );
        );
        *self.known.entry(node.clone()).or_insert_with(|| {
        // (how many summands it has, and its height, up to the cuts)
        // Of each block on the way down: its place, and its claims that have been written. Of each claim's number: what it says, and its proof.
        [ty, last]
        all
        all.iter().zip(first..).map(ty).collect()
        all.map(|f| asked.facts[f]).collect()
        atoms.iter().for_each(|&x| self.0.meets(x));
        base: u32,
        both.map(|mut all| {
        denied.last_mut().map(Option::take);
        denied.truncate(denied.len() - *next);
        done.expect("the first block")
        facts.truncate(facts.len() - usize::from(goal.is_some()));
        for (at, k) in all {
        for (f, j) in (asked.rows)(*row) {
        for (j, &(way, k, [a, b], by)) in all.iter().enumerate() {
        for (j, &t) in proofs.iter().enumerate() {
        for (key, level) in keys {
        for (x, k) in terms.chain([(None, &claim.c)]).filter(|it| !it.1.is_zero()) {
        for e in Vec::from_iter(all.summands.sorted().into_iter().map(|it| *it.0)) {
        for f in others.chain(goal.map(|it| it.1)) {
        given.extend(goal.map(|it| By::Denies(w.side(it.b))));
        given.extend(plan.goal.map(|it| By::Denies(w.side(it.0.b))));
        if let Some(claim) = it.blocks[*b].claims.get(*next) {
        keys.sort_unstable_by_key(|it| (it.0.trailing_zeros(), it.0));
        known: &mut [Map<Ex, Tm>; 2],
        let (bound, mut depth) = (denied_further_in(self.tc, it), base);
        let (c, zero) = (
        let (former, first) = self.kit.data_of(self.tc, K::Clash, true);
        let (mut all, mut seen) = (Names::default(), Set::default());
        let (mut facts, mut place) = (Vec::new(), Map::default());
        let (mut lets, mut at, mut goal) = (Vec::new(), self.var(rho, depth), None);
        let (mut lets, mut given) = (Vec::new(), Vec::new());
        let (mut out, mut weights) = (Vec::new(), BTreeMap::new());
        let (mut trees, mut last) = (Map::default(), none);
        let (mut way, mut numbered, mut done) = (vec![(0, Vec::new())], Vec::new(), None);
        let (mut work, mut made) = (vec![(top, summand, false)], Vec::new());
        let (nat, atoms) = (self.kit.nat.1, self.names.atoms.len());
        let (rho, zero) = (self.var(rho, depth), self.zero_le());
        let (says, n, goal) = (self.says(asked), self.facts.len(), self.goal.map(|it| it.0));
        let (ty, leaf) = self.kit.data_of(self.tc, K::Ev, false);
        let [a, b] = [it.a, it.b].map(|e| side(self, e));
        let [a, b] = both.map(|e| self.reified(e, false));
        let [ty, body] = [ty, body].map(|t| self.under_lets(&cuts, t));
        let all = self.facts.iter().copied().chain(self.goal.map(|it| it.1));
        let atoms = std::mem::take(&mut self.names.atoms);
        let bits = u32::BITS - self.unknowns().leading_zeros();
        let body = self.tc.m.out().lams(atoms as u32, body);
        let body = self.tc.m.out().lams(types.len() as u32, body);
        let body = self.under_lets(&[rho], body);
        let claimed = (it.blocks.iter().flat_map(|b| &b.claims)).flat_map(|c| &c.0.a);
        let cut = self.names.summands.get(&e)?.cut.checked_sub(1)?;
        let cuts = self.names.cuts.clone().into_iter().zip(atoms as u32..);
        let cuts = Vec::from_iter(cuts.map(|(e, depth)| [nat, self.stated(e, depth)]));
        let depth = self.unknowns() + types.len() as u32;
        let end = goal.and_then(|_| types.pop()).unwrap_or(w.kit.bottom.1);
        let exs = Exs::default();
        let first = kit.data_of(tc, K::Ev, true).1;
        let first = self.unknowns();
        let goal = asked.goal.filter(last);
        let goal = goal.filter(|it| whole(asked.facts[it.1].a));
        let has = |sum: &Vec<(usize, Int)>, f| sum.iter().any(|it| it.0 == f);
        let key = self.tc.m.nat_node(self.key(level));
        let last =
        let make = |w: &mut Self, node: &Node, parts: &[Tm]| match node {
        let make = |w: &mut Self, node: &Node, parts: &[Tm]| match node {
        let mut both = [Vec::new(), Vec::new()];
        let mut given = Vec::from_iter((w.unknowns()..rho).map(By::Var));
        let mut keys = Vec::from_iter((0..self.unknowns()).map(|l| (self.key(l), l)));
        let mut known = std::mem::take(&mut self.names.reified);
        let mut sizes = Map::<Ex, (u64, u32)>::default();
        let mut sum = self.tc.mk(Tn::Con(ConId(first.0 + START), &[]));
        let mut sums = Vec::from_iter(
        let mut types = w.types(&Vec::from_iter(says[..n].iter().copied().chain(goal)));
        let mut uses = vec![0; says.len()];
        let mut w = Writer::new(tc, kit, &exs, &mut self.0);
        let mut w = Writer::new(tc, kit, asked.exs, &mut self.0);
        let mut w = Writer::new(tc, kit, asked.exs, &mut self.names);
        let mut work = Vec::from_iter(sides.chain(others.into_iter().map(|e| (e, false))));
        let names = Names::met(tc, asked.exs, &says, claimed.map(|x| asked.vars[x.0]));
        let next = Ex(self.nodes.len() as u32);
        let no = match goal {
        let no = w.blocks((asked, it), (&says, &given, &plan.sums), rho, under);
        let no = w.blocks((asked, it), (&says, &given, &self.sums), rho, rho + 1);
        let none = self.tc.m.nat_node(0);
        let none = self.tc.mk(Tn::Con(leaf, &[zero]));
        let number = |e| match self.node(e) {
        let others = others.filter(|&f| goal.is_none_or(|it| it.1 != f));
        let others = sums.iter().flatten().map(|it| it.0);
        let rho = self.environment(&|w, level| w.var(level, depth));
        let rho = self.var(rho, depth);
        let rho = w.unknowns() + n as u32;
        let says = plan.says(asked);
        let says = Vec::from_iter(facts.iter().map(|&f| asked.facts[f]));
        let sides = facts.iter().flat_map(|it| [(it.b, true), (it.a, true)]);
        let t = self.built((e, summand), &mut known, &Self::at, &make);
        let term = self.tc.mk(Tn::The(ty, body));
        let terms = claim.a.iter().map(|(x, k)| (Some(vars[*x]), k));
        let ty = self.tc.m.out().pis(&vec![nat; atoms], ty);
        let ty = self.tc.m.out().pis(types, end);
        let ty = |(&it, depth)| {
        let under = depth + lets.len() as u32;
        let used = it.blocks[*b].clash.iter().filter(|c| c.0 >= it.given);
        let var = |w: &mut Self, level| w.var(level, depth);
        let way = |k: &Int| if k.is_pos() { Way::Forth } else { Way::Back };
        let weigh = |w: &Self, to: &mut BTreeMap<Ex, Int>, e, k: Int| {
        let whole = |e| names.summands.get(&e).is_none_or(|it| it.cut == 0);
        let zero = self.tc.m.nat_node(0);
        let zero = self.zero_le();
        made[0]
        make: &dyn Fn(&mut Self, &Node, &[Tm]) -> Tm,
        match *self.node(e) {
        match it.eq {
        Names::met(tc, exs, &[], [b, a]).atoms
        out
        Plan {
        plan.sums.iter().flatten().for_each(|it| uses[it.0] += 1);
        proofs: &[Tm],
        rho: u32,
        self.built((e, true), &mut Default::default(), &var, &make)
        self.call(K::Ev, &[rho, e])
        self.call(K::Same, &[rho, a, b, zero])
        self.con(AT, &[key])
        self.goal.is_some()
        self.kit.call(self.tc, k, args)
        self.names.cuts.is_empty()
        self.names.reified = known;
        self.place.entry(atom).or_insert_with(|| {
        self.tc.app(self.kit.le.1, &[a, b])
        self.tc.m.deeper();
        self.tc.m.out().var(depth - 1 - level)
        self.tc.mk(Tn::Con(c, &[zero]))
        self.tc.mk(Tn::Con(ConId(self.first.0 + k), fields))
        self.under_lets(&lets, no)
        Some(self.names.atoms.len() as u32 + cut)
        sums.iter_mut().flatten().for_each(|it| it.0 = place[&it.0]);
        t
        tc.m.meter.tick(1);
        u64::from((level + 1).reverse_bits() >> (u32::BITS - bits))
        unknown: &dyn Fn(&mut Self, u32) -> Tm,
        w.environment(&|_, level| atoms[level as usize])
        w.under_lets(&lets, no)
        w.written(self.facts, &types, end, no)
        way.pop();
        while let Some((b, lets)) = way.last_mut() {
        while let Some((e, k)) = weights.pop_last() {
        while let Some((e, summand)) = work.pop() {
        while let Some((e, summand, ready)) = work.pop() {
        work.reverse();
        Writer {
        Writer::new(tc, kit, exs, &mut self.0).same([a, b], rho, depth)
        Written { term, atoms, facts }
        }
        }
        }
        }
        }
        }
        }
        }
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
        });
        };
        };
        };
        };
        };
        };
    (m * n + m + n) / PRODUCTS
    ) -> Tm {
    ) -> Tm {
    ) -> Tm {
    ) -> Tm {
    /// `body` stands under the unknowns, the facts and their environment; `end`, its type, under the first two.
    /// A term for the node, from `unknown` at a level and `make` at a node and the terms for its parts. A cut that it holds as a summand is an unknown.
    /// an atom, by the caller's number for it
    /// An order, and the fact that denies it. Where [`Plan::follows`], the term proves the order and takes no proof of that fact.
    /// As a closed term of the type `Ex`; of a cut, what it stands for.
    /// As a number under so many variables; of a cut, what it stands for.
    /// fact that it stands for, with `k` = 1; the others are equations.
    /// It is a cut, or holds one.
    /// its denial has the place after the facts
    /// its place among the cuts, from 1
    /// of each block: places in `facts`, with their factors
    /// Of each constraint that the refutation uses: it is the sum of `k·(b - a)` over these facts, multiplied out. The first is the
    /// That `a ≡ b`, likewise.
    /// The atoms of the facts and of the `others`, and the cuts among the facts' summands.
    /// The atoms of two numbers for [`Shared::equal`].
    /// the caller's facts
    /// The claim as `a ≤ b`.
    /// The denial of the goal is used in the last clash alone.
    /// The facts at these places with these factors, and the equations of the cuts that do not cancel.
    /// The key of an unknown: its number with the bits reversed (van der Corput), so that keys which are met in order make a shallow tree.
    /// The level of the variable that stands for the node, where it is a summand.
    /// The parts of a node, and whether they are summands if it is one; of a multiple, the factor.
    /// The statements as types, each under the unknowns and those before it.
    /// the statements of which the caller has proofs
    /// The type and the term of the environment, from a term for each atom.
    /// The type that says it of these terms for its sides.
    /// The unknowns by their keys, with its type: a search tree, built from its lowest level up. `unknown` gives the term for a level.
    /// what each variable stands for: an atom, or a product of atoms
    /// Whether it may stand in a [`Shared`] environment.
    /// ⊥ or the goal under `base` variables, of which that of the level `rho` is the environment.
    /// ⊥ or the goal under `depth` variables, of which that of the level `rho` is the environment, from a term for each of the plan's facts.
    /// ⊥, or the goal if its denial is among the facts, under so many variables. The first fact is added first.
    a * b
    Add(Ex, Ex),
    all
    all.retain(|it| !it.1.is_zero());
    At(u32),
    atoms: Vec<u32>,
    Back,
    cut: u32,
    cuts: Vec<Ex>,
    Denies(Tm),
    exs: &'w Exs,
    first: ConId,
    fn added(&mut self, says: &[Says], given: &[By], all: &[(usize, Int)]) -> Vec<Added> {
    fn at(&mut self, level: u32) -> Tm {
    fn blocks(
    fn built(
    fn call(&mut self, k: K, args: &[Tm]) -> Tm {
    fn clash(&mut self, all: &[Added], rho: u32, mut depth: u32) -> Tm {
    fn con(&mut self, k: u32, fields: &[Tm]) -> Tm {
    fn cut(&self, e: Ex) -> Option<u32> {
    fn environment(&mut self, unknown: &dyn Fn(&mut Self, u32) -> Tm) -> [Tm; 2] {
    fn ev(&mut self, e: Tm, rho: u32, depth: u32) -> Tm {
    fn holds_a_cut(&self, e: Ex) -> bool {
    fn key(&self, level: u32) -> u64 {
    fn meets(&mut self, atom: u32) {
    fn met(tc: &mut Tc, exs: &Exs, facts: &[Says], others: impl IntoIterator<Item = Ex>) -> Names {
    fn new(tc: &'w mut Tc<'a, 'h>, kit: &'w mut Kit, exs: &'w Exs, names: &'w mut Names) -> Self {
    fn order(&mut self, a: Tm, b: Tm) -> Tm {
    fn parts(&self, e: Ex) -> ([Option<Ex>; 2], bool, Option<&Int>) {
    fn reified(&mut self, e: Ex, summand: bool) -> Tm {
    fn same(&mut self, both: [Ex; 2], rho: u32, depth: u32) -> Tm {
    fn says(&self, asked: &Asked) -> Vec<Says> {
    fn side(&mut self, e: Ex) -> Tm {
    fn sides(&mut self, claim: &Constraint, vars: &[Ex]) -> [Tm; 2] {
    fn stated(&mut self, e: Ex, depth: u32) -> Tm {
    fn stating(&mut self, it: Says, side: &dyn Fn(&mut Self, Ex) -> Tm) -> Tm {
    fn types(&mut self, all: &[Says]) -> Vec<Tm> {
    fn under_lets(&mut self, lets: &[[Tm; 2]], body: Tm) -> Tm {
    fn unknowns(&self) -> u32 {
    fn var(&mut self, level: u32, depth: u32) -> Tm {
    fn written(mut self, facts: Vec<usize>, types: &[Tm], end: Tm, body: Tm) -> Written {
    fn zero_le(&mut self) -> Tm {
    for (row, k) in of.iter().filter(|it| it.0 < given) {
    Forth,
    goal: Option<(Says, usize)>,
    holds_a_cut: bool,
    is
    kit: &'w mut Kit,
    known: Map<Node, Ex>,
    Le,
    let (mut all, mut place) = (Vec::<(usize, Int)>::new(), Map::default());
    let (mut is, mut way, mut denied) = (vec![false; it.blocks.len()], vec![(0, 0)], Vec::new());
    let [m, n] = [a, b].map(|it| u64::from(it.bits() / 64));
    let mut w = Writer::new(tc, kit, exs, names);
    let names = &mut Names::met(tc, exs, &[], [b, a]);
    let proof = w.same([a, b], 0, 1);
    let says = w.types(&[Says { eq: true, a, b }])[0];
    Mul(Ex, Ex),
    named: u32,
    names: &'w mut Names,
    names: Names,
    nodes: Vec<Node>,
    Num(Int),
    place: Map<u32, u32>,
    Plan::of(tc, asked, it).closed(tc, kit, asked, it)
    pub a: Ex,
    pub atoms: Vec<u32>,
    pub b: Ex,
    pub eq: bool,
    pub exs: &'a Exs,
    pub facts: &'a [Says],
    pub facts: Vec<usize>,
    pub facts: Vec<usize>,
    pub fn atoms(&self) -> &[u32] {
    pub fn atoms(&self) -> &[u32] {
    pub fn atoms_of(tc: &mut Tc, exs: &Exs, a: Ex, b: Ex) -> Vec<u32> {
    pub fn closed(mut self, tc: &mut Tc, kit: &mut Kit, asked: &Asked, it: &Refutation) -> Written {
    pub fn environment(&mut self, tc: &mut Tc, kit: &mut Kit, atoms: &[Tm]) -> [Tm; 2] {
    pub fn equal(
    pub fn follows(&self) -> bool {
    pub fn may_share(&self) -> bool {
    pub fn mk(&mut self, node: Node) -> Ex {
    pub fn node(&self, e: Ex) -> &Node {
    pub fn of(tc: &mut Tc, asked: &Asked, it: &Refutation) -> Plan {
    pub fn refutation(
    pub fn takes(&mut self, atoms: &[u32]) {
    pub goal: Option<(Says, usize)>,
    pub rows: &'a dyn Fn(usize) -> Vec<(usize, Int)>,
    pub term: Tm,
    pub vars: &'a [Ex],
    reified: [Map<Ex, Tm>; 2],
    Stays(u32),
    Suc(Ex),
    summands: Map<Ex, Summand>,
    sums: Vec<Vec<(usize, Int)>>,
    tc.m.meter.tick(1 + price_of_a_product(a, b));
    tc: &'w mut Tc<'a, 'h>,
    Term(Tm, u32),
    Var(u32),
    w.written(Vec::new(), &[], says, proof)
    while let Some((b, next)) = way.last_mut() {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Default)]
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! From a refutation to a term, by reflection (Boutin): the kernel adds up the facts, each with its factor, and sees that the sum is absurd.
//! nothing to compute may do without that ([`Shared`]). A sum that is shared or deep is *cut*: a `let` names it, it counts as one more
//! The term is a closed function of the atoms and of the facts, so its check never computes inside an atom; atoms in which there is
//! unknown, and the equation that it is joins a sum only where it does not cancel.
/// `a ≡ b` if `eq`, else `a ≤ b`.
/// `term` is closed, and states its type: a function of these atoms and then of proofs of these facts, to ⊥ or to the goal.
/// A function of atoms to a proof of `a ≡ b`, which are equal once both are multiplied out; `facts` is empty.
/// A number as the module's `Ex` has it, by its place in [`Exs`].
/// A sum that is named twice is cut from so many summands on, and any sum at this height.
/// call of `ev`: variables, what is stuck, and calls of the operations. All atoms are taken in before anything is written.
/// Each node once; its parts stand before it.
/// How a fact is added: an order, or an equation forward or back.
/// How many products of machine words count as a unit of the meter.
/// In units of the meter; nothing for short numbers.
/// it denies the order that is to follow, which has this right side.
/// Of a node that stands under sums, successors and multiples alone.
/// Of each block: whether a block further in uses the denial that it refutes.
/// One environment for many proofs, which then restate nothing. It serves atoms that the kernel does not unfold when it holds them against a
/// So many facts stand in one nest of constructors.
/// The caller's facts in a clash, each once, with its factor.
/// The nodes that it makes and its loops are paid for from the meter of `tc`, here and below.
/// The proof of a fact: the variable of this level, the path that stays at it, a term under so many variables, or none:
/// The unknowns of an environment: the atoms, in the order in which the kernel meets them, and then the cuts, parts first.
/// What a refutation uses.
/// What the solver was asked, in the caller's terms.
/// With the factor, its sides and its proof.
const ADD: u32 = 3;
const AT: u32 = 1;
const EQ: u32 = 2;
const HIGH: u32 = 200;
const LE: u32 = 1;
const MUL: u32 = 4;
const NEST: usize = 100;
const NUM: u32 = 0;
const PRODUCTS: u64 = 8;
const SHARED: u64 = 4;
const START: u32 = 0;
const UP: u32 = 2;
enum By {
enum Way {
fn denied_further_in(tc: &mut Tc, it: &Refutation) -> Vec<bool> {
fn summed(tc: &mut Tc, asked: &Asked, given: usize, of: &[(usize, Int)]) -> Vec<(usize, Int)> {
fn times(tc: &mut Tc, a: &Int, b: &Int) -> Int {
impl Exs {
impl Exs {
impl Names {
impl Plan {
impl Shared {
impl<'w, 'a, 'h> Writer<'w, 'a, 'h> {
pub enum Node {
pub fn equal(tc: &mut Tc, kit: &mut Kit, exs: &Exs, a: Ex, b: Ex) -> Written {
pub fn price_of_a_product(a: &Int, b: &Int) -> u64 {
pub fn refutation(tc: &mut Tc, kit: &mut Kit, asked: &Asked, it: &Refutation) -> Written {
pub struct Asked<'a> {
pub struct Ex(pub u32);
pub struct Exs {
pub struct Plan {
pub struct Says {
pub struct Shared(Names);
pub struct Written {
struct Names {
struct Summand {
struct Writer<'w, 'a, 'h> {
type Added = (Way, Tm, [Tm; 2], By);
use antt_values::{Binder, ConId, Map, Node as Tn, Set, Tm};
use crate::int::Int;
use crate::linear::{Constraint, Refutation};
use crate::tc::Tc;
use std::collections::BTreeMap;
use super::kit::{K, Kit, Numerals};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
