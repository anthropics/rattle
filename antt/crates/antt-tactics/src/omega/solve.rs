





















































                        && brought.into_iter().all(|it| self.holds(run, values, it))
                        brought.extend(brings.facts.iter().map(|it| it.0));
                        let brings = self.brought_by(run.cx, x, run.how);
                        let value = self.comes_to(run, values, x).unwrap_or(Int::ZERO);
                        return false;
                        self.push(run, says, proof, 0);
                        values.1.insert(x, value);
                    && !self.hold_anew(run, &mut values)
                    (sum.sides[j].1.iter()).for_each(|it| self.take_in(run, it, level));
                    .all(|&e| self.extent(e)[0] <= AS_A_TREE)
                    .iter()
                    .map_or(Vec::new(), |it| it.2[j].clone()),
                    _ => (false, false),
                    _ => self.worked_out(op, &a, &b),
                    all.extend(says.map(|it| self.closure(cx, it, how)));
                    by,
                    cases[j] = Some(names.into_iter().rev().fold(no, bound));
                    facts,
                    for &x in idle {
                    if run.brought.insert(says) {
                    Is::Op(K::Mod, ..) => (false, true),
                    Is::Op(K::Mul, ..) => (how.products, false),
                    K::Div if b.is_zero() => b,
                    K::Mod if b.is_zero() => a,
                    let atoms = self.closure(run.cx, says, run.how);
                    let bound = |body, name| self.pf(P::Lam(name, body));
                    let by = self.number(cx, b, false);
                    let denied = matches!(stated, Stated::NotLe(..) | Stated::NotEq(..));
                    let idle = atoms.iter().filter(|x| !run.is_active.contains(x));
                    let mut brought = Vec::new();
                    let says = self.as_said(cx, *it, how);
                    let Some(says) = self.as_said(run.cx, *stated, run.how) else {
                    None => Ok(Found::Stopped(Stop::Steps(most))),
                    on.extend(its.into_iter().filter(|&it| it != level));
                    own[1] += 1;
                    own[usize::from(matches!(it, Stated::NotEq(..)))] += 1;
                    return Err(it);
                    return Found::Proof(self.by_absurdity(cx, goal.0, no), on);
                    run.splits.push((Split::Op(x), 0, false));
                    seen.a_product_was_left |= self.multiplied(cx, x).is_none();
                    seen.met_a_division |= self.numeral(by).is_none_or(Int::is_zero);
                    self.above(says.a, says.b),
                    self.by(K::NotLe, &[a, b, proof]),
                    self.holds(run, values, says) != denied
                    self.unknown_of(run, x);
                    Some(k) => Err((k, false)),
                    todo.extend(sum.sides.iter().flat_map(|it| &it.1).rev());
                    unknowns,
                    values.1.insert(*x, values.0[run.unknown_of[x]].clone());
                    Vec::new()
                    }
                    }
                    };
                && [says.a, says.b]
                && form.c.is_zero()
                && self.as_said(cx, its, how) == goal
                && std::mem::discriminant(&its) == std::mem::discriminant(&it)
                (*k, numbers.clone(), None)
                (brings.cases.is_some() || !brings.facts.is_empty()).then_some(())?;
                );
                .extend(it.atoms.iter().filter(|x| met.insert(**x)));
                .for_each(|it| self.take_in(&mut apart, &it.hyp.gives, 0));
                // (a product that is multiplied out counts by its monomials, and a remainder's facts are its quotient's)
                // (of a nest the innermost goes first, so that one of its cases is short)
                _ => {}
                beneath.insert(x, (k, second_first));
                broken = Some(inner.copied().unwrap_or((k, second_first)));
                Came::Fails(shown, self.seen(cx, seen, how))
                continue;
                continue;
                continue;
                deny(self, run, k);
                Err(_) => seen.beyond += 1,
                Err(k)
                failed => return failed,
                for &(says, proof) in &brings.facts {
                for x in &run.active {
                found => return found,
                Found::Proof(no, _) => return Came::Proof(self.by_absurdity(cx, it, no)),
                Found::Proof(no, _) => ways.push(no),
                Found::Proof(no, its) if its.contains(&level) => {
                Found::Proof(no, on) if !on.contains(&DENIED) => {
                Found::Stopped(_) => seen.untried += 1,
                Found::Values(_) => {}
                Gives::Fact(it, _) => {
                Gives::Fact(stated, _) => {
                Gives::Sum(sum) => self.a_side_holds(run, values, sum),
                Gives::Sum(sum) => {
                if brings.cases.is_some() {
                if let Some(it) = self.broken(run, &mut values)
                if matches!(self.class(x).is, Is::Plain) == plain {
                Is::Op(K::Div | K::Mod, _, b) => {
                Is::Op(K::Mul, ..) if how.products => {
                let (a, b) = (of(self, a), of(self, b));
                let (a, b) = (root(&mut of, k), root(&mut of, other));
                let (k, numbers, _) = brings.cases.as_ref().expect("an operation with cases");
                let (name, no) = (self.own().0, self.pf(P::Ends(None, no)));
                let (name, proof) = self.own();
                let (says, proof) = (
                let (whole, twice) = match self.class(x).is {
                let [a, b] = [a, b].map(|v| self.written_number(cx, v));
                let [a, b] = [a, b].map(|v| self.written_number(cx, v));
                let a = self.brought_by(cx, x, how).cases.as_ref()?.1[0];
                let a = self.written_number(cx, a);
                let atoms = self.closure(cx, says, how);
                let back = goal.1.map(|it| (names[1].0, le(it.b, it.a)));
                let back = self.by_contradiction(cx, [b, a], back, ways[1]);
                let both = [self.pf(P::Equal(sides)), self.pf(P::Ends(None, no))];
                let brings = self.brought_by(cx, x, how);
                let brings = self.brought_by(cx, x, how);
                let brings = self.brought_by(cx, x, run.how);
                let brings = self.brought_by(run.cx, x, run.how);
                let cases = [(sum.sides[0].0, a), (sum.sides[1].0, b)];
                let fact = |k: usize| (k, run.facts[k].0, run.facts[k].1);
                let facts = Vec::from_iter(by.rows_used().into_iter().map(fact));
                let first = first.or_else(|| run.splits.iter().position(|it| !it.2));
                let first = run.splits.iter().position(is_a_sum);
                let inner = nest.iter().find_map(|it| beneath.get(it));
                let is_a_sum = |it: &(Split, u32, bool)| !it.2 && matches!(it.0, Split::Sum(_));
                let it = Refuted {
                let me = self.ex(Node::At(x.0));
                let mut on = Vec::from_iter(facts.iter().map(|it| run.facts[it.0].2));
                let mut values = Values(values, Map::default());
                let nest = self.closure(run.cx, le(me, me), run.how);
                let no = self.pf(P::Ends(None, ways[0]));
                let no = self.pf(P::Refuted(Rc::new(it)));
                let other = *first.entry(x).or_insert(k);
                let ours = |x: &&Atom| rooms[0].atoms.contains(x) && !self.class(**x).own;
                let shown = shown.into_iter().map(value).collect();
                let shown = Vec::from_iter(seen.atoms.iter().filter(ours).copied());
                let sides = [a, b].map(|v| self.written_number(cx, v));
                let split = Split::Apart([a, b], [says.a, says.b], proof);
                let there = goal.1.map(|it| (names[0].0, le(it.a, it.b)));
                let there = self.by_contradiction(cx, [a, b], there, ways[0]);
                let to = self.comes_to(run, values, x).expect("an operation");
                let unknowns = run.unknowns.clone();
                let value = self.comes_to(run, values, x).unwrap_or(Int::ZERO);
                let value = |x| (x, self.value_shown(&run, &mut values, x));
                let zero = self.ex(Node::Num(Int::ZERO));
                match first.filter(|_| run.stops <= STOPS) {
                names.push(name);
                new.iter().for_each(|it| _ = room.atoms.remove(it));
                new.push(x);
                of[a.max(b)] = a.min(b);
                Ok(())
                Ok(()) => read.push(it),
                Ok(failed @ Found::Values(_)) => return failed,
                Ok(Found::Proof(self.pf(P::Closes(no)), on))
                Ok(Found::Values(values))
                on.dedup();
                on.sort_unstable();
                other => asked.push(other),
                return Came::Proof(proof);
                return Came::Proof(self.by_absurdity(cx, it, no));
                return Came::Proof(self.pf(P::Refl(a)));
                return Came::Proof(self.pf(P::Same(says.a, says.b)));
                return false;
                return Found::Proof(self.pf(P::Cases(sum.ty, goal, cases, sum.on)), on);
                return sum;
                room.taken = taken;
                rooms.push(Room::default());
                run.active.push(x);
                run.splits.push((split, level, false));
                run.stops += 1;
                seen.beyond += 1;
                seen.untried += 1;
                self.at_the_values(run, values, le(zero, e))
                self.by(K::BothWays, &[a, b, there, back])
                self.by(K::FromFalse, &both)
                self.by_contradiction(cx, [a, b], goal.1.map(|it| (names[0].0, it)), ways[0])
                self.moves(run, values, run.unknown_of[&x], to)
                self.pf(P::Lam(name, no))
                self.pf(P::Lam(names[0].0, no))
                self.take_atoms(run, &atoms);
                self.take_fact(run, says, proof, level);
                self.take_fact(run, says, proof, level);
                self.tc.m.data(self.kit.le.0).first_con,
                self.unknown_of(run, x);
                self.written_number(cx, above),
                Some((&of(self, a) - &Int::ONE).max(Int::ZERO))
                Some(match op {
                Split::Apart(_, [a, b], _) => !self.holds(run, values, eq(*a, *b)),
                Split::Apart(_, [a, b], _) => self.holds(run, values, eq(*a, *b)),
                Split::Apart(_, sides, _) => vec![self.above(sides[1 - j], sides[j])],
                Split::Op(_) => false,
                Split::Op(_) => true,
                Split::Op(x) => (self.brought_by(cx, *x, run.how).cases.as_ref())
                Split::Sum(sum) => !self.a_side_holds(run, values, sum),
                Split::Sum(sum) => self.a_side_holds(run, values, sum),
                Split::Sum(sum) => {
                taken.push(Vec::new());
                taken[0] += usize::from(!whole);
                taken[1] += if twice { 0 } else { brings.facts.len() };
                taken[2] += usize::from(brings.cases.is_some());
                values.0[run.unknown_of[&x]] = value;
                values.0[x] = was;
                values.1.entry(x).or_insert(value).clone()
                {
                |it: &mut Self, case: &[Says]| case.iter().all(|s| it.holds(run, values, *s));
                }
                }
                }
                }
                }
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
                };
                };
            && (run.splits.iter().filter(|it| it.1 <= DENIED)).all(|it| match &it.0 {
            && let Some(proof) = self.above_a_numeral(cx, says, b)
            &sum + &(k * &value)
            (0..3).for_each(|k| self.later.met_for_wide[k] |= wants[k + 1]);
            (_, it) => Vec::from_iter(it),
            (read.iter().position(|it| !it.atoms.is_empty())).filter(|_| goal.is_empty())
            (Stated::Eq(..), Some(it)) => vec![self.above(it.a, it.b), self.above(it.b, it.a)],
            (Stated::Le(..), Some(it)) => vec![self.above(it.a, it.b)],
            );
            *numbers.entry(root(&mut of, k)).or_insert(next)
            .for_each(|it| self.take_in(run, &it.hyp.gives, 0));
            1 => all.swap_remove(0),
            _ => eq(a, b),
            _ => false,
            _ => None,
            _ => Rc::from(all.concat()),
            _ => self.take_fact(run, says, proof, level),
            _ => {
            absurd: None,
            active: Vec::new(),
            Answer::Refuted(by) => {
            Answer::Stopped => {
            Answer::Values(values) => {
            brought: Set::default(),
            Came::Proof(it) => Some(it),
            cx,
            denied: by.map_or_else(|| self.own().0, |it| it.0),
            deny(self, run, 1);
            equation: None,
            facts: Vec::new(),
            failed => failed,
            false => self.tc.more(QUESTION),
            false => values.1.get(&x).cloned().unwrap_or(Int::ZERO),
            for &x in atoms {
            for &x in goal.iter().chain(hyps.iter().flat_map(|it| &*it.atoms)) {
            for says in handed {
            Found::Proof(..) => unreachable!("it was returned"),
            Found::Proof(it, _) => return Came::Proof(it),
            Found::Stopped(stop) => Came::Stopped(stop, self.seen(cx, seen, how)),
            Found::Values(mut values) => {
            Gives::Fact(stated, proof) => (*stated, *proof),
            Gives::Sum(sum) => return run.splits.push((Split::Sum(sum.clone()), level, false)),
            how,
            hyps.iter()
            if !self.holds(run, values, run.facts[k].0) {
            if (self.let_in((cx, how), &mut rooms[group], its, FIRST)).is_err() {
            if cases.iter().any(|case| holds(self, case)) {
            if denials.len() == 2 {
            if group == rooms.len() {
            if let Found::Proof(no, _) = self.refute(&mut alone, DENIED + 1) {
            if let Gives::Fact(its, proof) = hyp.gives
            if let Some(value) = self.comes_to(run, values, x) {
            if mended {
            if room.atoms.insert(x) {
            if room.taken[2] > 0 && with_splits > GROUPS && !how.past_the_counts {
            if run.is_active.insert(x) {
            if says.a == says.b {
            if value.is_zero() {
            Is::Op(K::Mul | K::Pow, ..) | Is::Monomial(_) => None,
            Is::Op(op, a, b) => {
            Is::Plain | Is::Pred(_) => {
            is_active: Set::default(),
            it.at_the_values(run, values, le(zero, e))
            it.map(|it| (it.0, false))
            let (by, _, cases) = brings.cases.as_ref().expect("an operation with cases");
            let (mark, mut names) = (run.mark(), Vec::new());
            let (zero_le, b) = (
            let brings = self.brought_by(run.cx, x, run.how);
            let e = it.number(cx, v, how.products);
            let form = it.form(denials[k]);
            let form = self.form(says);
            let found = self.refute(run, level + 1);
            let handed = match &split {
            let holds =
            let it = others.find(|it| match &it.1.0 {
            let it = self.read(cx, hyp, how);
            let its = (&*it.atoms, it.own);
            let mended = *by != K::ModCases && {
            let mut alone = Run::new(cx, how);
            let mut apart = Run::new(cx, how);
            let mut others = run.splits.iter().enumerate().filter(open);
            let next = asked.next().unwrap_or_else(|| self.ask(run));
            let next = numbers.len();
            let second_first = !holds(self, &cases[0][..1]);
            let Split::Op(x) = it.0 else { continue };
            let stop = [Stop::Atoms, Stop::Facts, Stop::Splits][k](FIRST[k]);
            let value = self.value_of(run, values, *x);
            let wants = self.wants_a_reading(cx, x);
            let zeros = vec![Int::ZERO; run.unknowns.len()];
            made: 0,
            match found {
            match next {
            match next.unwrap_or_else(|split| self.split(run, split, DENIED + 1)) {
            match self.ask(run) {
            match self.class(x).is {
            match self.let_in((cx, how), &mut sorted, (&it.atoms, it.own), SORTED) {
            match self.refute(&mut apart, DENIED + 1) {
            None => it.2 > DENIED || self.holds(run, values, it.0),
            None => {
            None => {
            None if values.1.contains_key(&x) => self.value_of(run, values, x),
            of[k + 1] = 0;
            return Came::Proof(proof);
            return Came::Stopped(stop, self.seen(cx, seen, how));
            return Found::Stopped(Stop::Cases(CASES));
            return known;
            return None;
            return Ok(Found::Proof(self.pf(P::Closes(no)), vec![on]));
            return Ok(Found::Values(Values(zeros, Map::default())));
            return Some(self.pf(P::Con(zero_le, b)));
            return;
            rows: Vec::new(),
            run.absurd = run.absurd.or(Some((proof, level)));
            run.back_to(mark);
            run.facts[0] = (denials[k], names[k].1, DENIED);
            run.rows[0] = it.row(run, &form, false);
            run.splits[k].2 = false;
            run.splits[k].2 = true;
            says: by.map(|it| it.1),
            seen.apart += usize::from(group > 0);
            seen.atoms
            seen.atoms = of_the_goal.to_vec();
            seen.from_fields += usize::from(it.hyp.from == From::Field);
            seen.instances += usize::from(it.hyp.from == From::Instance);
            seen.met_a_product |= wants[0];
            seen.read += 1;
            self.numbered(&mut apart, &[], hyps);
            self.pays_for(k, &value);
            self.take_fact(run, first, name.1, DENIED);
            self.take_in(&mut alone, &one.hyp.gives, 0);
            side.1.iter().all(|it| match it {
            sides: to.map(|v| self.written_number(cx, v)),
            Some(e) => {
            Some(goal) => !self.holds(run, values, goal),
            Some(k) => {
            Split::Apart(sides, _, denied) => (K::NeCases, sides.to_vec(), Some(denied)),
            Split::Op(x) => {
            Split::Sum(sum) => {
            splits: Vec::new(),
            Stated::Absurd => self.pf(P::Ends(None, no)),
            Stated::Eq(..) => form.a.is_empty() && form.c.is_zero(),
            Stated::Eq(a, b) => {
            Stated::Eq(a, b) => {
            Stated::Le(..) => signs(1) && !form.c.is_neg(),
            Stated::Le(..) | Stated::NotLe(..) => le(a, b),
            Stated::Le(a, b) => self.by_contradiction(cx, [a, b], None, no),
            Stated::Le(a, b) => {
            Stated::NotEq(a, b) => {
            Stated::NotLe(..) => signs(-1) && form.c.is_neg(),
            Stated::NotLe(..) | Stated::NotEq(..) => {
            Stated::NotLe(a, b) => {
            stops: 0,
            taken[group].push(it);
            true => self.tc.more(QUESTION).max(room / 2),
            true => values.0[run.unknown_of[&x]].clone(),
            unknown_of: Map::default(),
            unknowns: Rc::default(),
            with_splits += usize::from(room.taken[2] > 0);
            {
            {
            |it: &Constraint| it.a.is_empty() && (it.c.is_zero() || !it.eq && it.c.is_pos());
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if broken.is_none() {
            } else if form.a.is_empty()
            })
            })
            });
            };
            };
        &mut self,
        &mut self,
        (*self.known.exs.node(e) != Node::At(x.0)).then_some(e)
        (1..=read.len()).map(number).collect()
        (atoms, own): (&[Atom], [usize; 2]),
        (cx, how): (Cx, How),
        (seen.atoms).retain(|&x| !matches!(self.class(x).is, Is::Monomial(_)));
        (self.active.drain(active..)).for_each(|it| _ = self.is_active.remove(&it));
        (self.ask(run)).unwrap_or_else(|split| self.split(run, split, level))
        (self.facts.drain(rows..)).for_each(|it| _ = self.brought.remove(&it.0));
        (taken[1], taken[2]) = (taken[1] + own[0], taken[2] + own[1]);
        // (an equation may fail the other way at once)
        // (what is false with no atom needs no case; a group may have lost all that it had)
        [a, b].map(|v| self.number(cx, v, how.products))
        [self.rows.len(), self.active.len(), self.splits.len()]
        _ = self.let_in((cx, how), &mut sorted, own, SORTED);
        a.sort_unstable_by_key(|it| it.0);
        args.extend([goal].into_iter().chain(denied).chain([a, b]));
        broken.or_else(|| {
        Constraint { c, a, eq }
        else {
        for &x in &run.active {
        for &x in atoms {
        for &x in atoms {
        for (it, group) in read.iter().zip(groups) {
        for (k, _) in run.rows.iter().enumerate().filter(|it| names(&it.1)) {
        for (k, atoms) in all.enumerate() {
        for (k, it) in run.splits.iter().enumerate().filter(open) {
        for (room, hyps) in apart.filter(|it| !it.0.atoms.is_empty()) {
        for hyp in hyps {
        for j in if second_first { [1, 0] } else { [0, 1] } {
        for k in 0..denials.len().max(1) {
        for one in (taken.iter().skip(1).flatten()).filter(|it| it.atoms.is_empty()) {
        for plain in [false, true] {
        for x in seen.atoms.clone() {
        form.a.iter().fold(form.c.clone(), add)
        Found::Proof(proof, Vec::new())
        Found::Proof(self.by(k, &args), on)
        goal: (Stated, Option<Says>),
        hyps.iter()
        hyps: &[&Read],
        if a.is_zero() {
        if denials.len() == 2 && asked[0].is_err() {
        if let (Some(&first), Some(name)) = (denials.first(), names.first()) {
        if let (Stated::Eq(a, _), Some(says)) = (it, goal) {
        if let (Stated::Le(_, b), Some(says)) = (it, goal)
        if let Err(k) = self.let_in((cx, how), &mut first, own, FIRST) {
        if let Some(&known) = run.unknown_of.get(&x) {
        if let Some((no, on)) = run.absurd {
        if let Some(k) =
        if run.made >= CASES && !run.how.past_the_counts {
        if run.splits.is_empty() && run.rows.iter().all(holds) {
        k = of[k];
        le(self.ex(next.unwrap_or(Node::Suc(b))), a)
        let (answer, spent) = decide(&run.rows, run.unknowns.len(), most.min(room + 1));
        let (cx, (split, from, _)) = (run.cx, run.splits[k].clone());
        let (cx, how) = (run.cx, run.how);
        let (cx, how, zero) = (run.cx, run.how, self.ex(Node::Num(Int::ZERO)));
        let (cx, mut ways) = (run.cx, Vec::new());
        let (goal, mut seen) = (self.as_said(cx, it, how), Box::<Seen>::default());
        let (k, numbers, denied) = match split {
        let (mut broken, mut beneath) = (None, Map::default());
        let (mut cases, mut on) = ([None; 2], vec![from]);
        let (mut first, mut sorted) = (Room::default(), Room::default());
        let (mut of, mut first) = (Vec::from_iter(0..=read.len()), Map::default());
        let (mut rooms, mut taken) = (vec![first], vec![Vec::new()]);
        let (mut taken, mut new) = (room.taken, Vec::new());
        let (mut todo, mut own, mut all) = (vec![&hyp.gives], [0; 2], Vec::new());
        let (stated, proof) = match it {
        let (Stated::Le(a, b) | Stated::Eq(a, b) | Stated::NotLe(a, b) | Stated::NotEq(a, b)) = it
        let [a, b] = [&a - &Int::ONE, b].map(|n| self.tc.numeral(&n));
        let [a, b] = cases.map(|it| it.expect("each case is closed"));
        let [a, b] = self.both_numbers(cx, [a, b], how);
        let a = self.numeral(it.a)?.clone();
        let add = |sum: Int, (x, k): &(Atom, Int)| {
        let all = [goal].into_iter().chain(read.iter().map(|it| &*it.atoms));
        let apart = rooms.iter().zip(&taken).skip(1);
        let at = |(x, k): &(Atom, Int)| (self.unknown_of(run, *x), k.clone());
        let atoms = match all.len() {
        let atoms = self.closure(run.cx, says, run.how);
        let b = self.numeral(it.b).filter(|b| a <= **b)?.clone();
        let c = form.c.clone();
        let denials = match goal {
        let deny = |it: &mut Self, run: &mut Run, k: usize| {
        let e = self.number(cx, self.writings(x)[0], true);
        let end = End {
        let fact = |it: &(Says, Pf, u32)| match run.equation.filter(|_| it.2 == DENIED) {
        let failed = match self.of_the_goal(&mut run, (it, goal), &taken[0]) {
        let form = self.form(it);
        let form = self.form(says);
        let form = self.form(says);
        let goal = self.pf(P::End);
        let groups = self.groups(&of_the_goal, &read);
        let holds =
        let holds = match it {
        let how = How::default();
        let most = match run.how.past_the_counts {
        let mut a = Vec::from_iter(form.a.iter().map(at));
        let mut args = Vec::from_iter(numbers.into_iter().map(|v| self.written_number(cx, v)));
        let mut asked = asked.into_iter();
        let mut asked = vec![self.ask(run)];
        let mut met = Set::from_iter(of_the_goal.iter().copied());
        let mut numbers = Map::from_iter([(0, 0)]);
        let mut read = Vec::new();
        let mut run = Run::new(cx, how);
        let mut with_splits = 0;
        let names = Vec::from_iter(denials.iter().map(|_| self.own()));
        let names = |row: &&Constraint| row.a.binary_search_by_key(&x, |it| it.0).is_ok();
        let next = self.numeral(b).map(|n| Node::Num(n + &Int::ONE));
        let number = |k| {
        let of = |it: &mut Self, v| {
        let of_the_goal = goal.map_or(Rc::from([]), |it| self.closure(cx, it, how));
        let open = |it: &(usize, &(Split, u32, bool))| !it.1.2;
        let own = (&*of_the_goal, [usize::from(goal.is_some()), 0]);
        let passed = (0..3).find(|&k| taken[k] > most[k]);
        let proof = match goal.0 {
        let proof = self.kit.below(self.tc, a, b);
        let room = self.tc.more(self.tc.room());
        let row = self.row(run, &form, says.eq);
        let says = self.as_said(cx, it, how)?;
        let signs = |sign: i32| form.a.iter().all(|it| it.1.signum() == sign);
        let Some(says) = self.as_said(cx, stated, how) else {
        let sum = self.at_the_values(run, values, it);
        let was = std::mem::replace(&mut values.0[x], to);
        let whole = run.how.products && matches!(self.class(x).is, Is::Op(K::Mul, ..));
        match answer {
        match failed {
        match goal {
        match holds.then(|| self.attempt(cx, it, &[], how))? {
        match passed.filter(|_| !how.past_the_counts) {
        match run.is_active.contains(&x) {
        match self.class(x).is {
        match stated {
        match whole.then(|| self.multiplied(run.cx, x)).flatten() {
        most: [usize; 3],
        of[k] = of[of[k]];
        on.dedup();
        on.sort_unstable();
        Rc::make_mut(&mut run.unknowns).push(self.unknown(x));
        Read { hyp, atoms, own }
        room: &mut Room,
        Run {
        run.equation = goal.1.filter(|_| denials.len() == 2);
        run.facts.iter().all(fact)
        run.facts.push((says, proof, level));
        run.made += 1;
        run.rows.push(row);
        run.unknown_of.insert(x, run.unknowns.len() - 1);
        run.unknowns.len() - 1
        run: &mut Run,
        seen
        seen.atoms = of_the_goal.to_vec();
        seen.splits = run.made;
        self.absurd = None;
        self.known.atoms.writes = false;
        self.numbered(&mut run, &of_the_goal, &taken[0]);
        self.pf(P::Ends(Some(end), no))
        self.push(run, says, proof, level);
        self.rows.truncate(rows);
        self.splits.truncate(splits);
        self.take_atoms(run, &atoms);
        self.tc.m.deeper();
        self.tc.m.meter.probe();
        self.tc.m.meter.probe();
        self.tc.spend(spent.steps);
        self.toil(1 + atoms.len() as u64 / 2);
        self.toil(1 + form.a.len() as u64 / 2);
        self.toil(1 + form.a.len() as u64 / 4);
        self.toil(run.rows.len() as u64 / 4);
        self.toil(run.rows.len() as u64);
        Some(match it {
        Some(self.pf(P::Tm(proof, 0)))
        sum.is_zero() || !it.eq && sum.is_pos()
        sum.sides.iter().any(|side| {
        true
        values.1.clear();
        while let Some(next) = todo.pop() {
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
        })
        })
        })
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
        };
    ) -> Found {
    ) -> Result<(), usize> {
    /// `b < a`
    /// A proof of the statement. `hyps` stand in the order in which they are to be read.
    /// a proof of ⊥ among the facts
    /// A proof of ⊥ in the case at hand, whose binders get levels from `level` on.
    /// A proof that needs no hypothesis, no split and no solver.
    /// all atoms that were read, the goal's first, in the order met
    /// An atom that only the sides name gets the value that it comes to.
    /// An order from 0 up, or between two numerals, by the native comparison.
    /// division by an unknown is read; it comes with the sums, which are taken apart whenever they are handed in
    /// Its atoms, those of all sides of a sum too, and its own facts and splits.
    /// its own facts and splits
    /// Lets it in, unless it passes one of the counts: that one's place.
    /// Notes what a further means could serve.
    /// nothing stands against it.
    /// of a lemma
    /// of one question to the solver
    /// that the goal brings
    /// the atoms of the goal's group that a text has written, in the order met, with values
    /// the atoms whose facts and splits have been taken
    /// The first split whose cases all fail at the values, and whether its second case goes first. An operation's value is mended where
    /// The goal is denied at level 1.
    /// the goal, if it is an equation: it fails either way
    /// The group of each hypothesis, numbered as they are met; the goal's is 0. A goal with no atom joins the nearest hypothesis that has one.
    /// the list, the goal's binders, the context
    /// the questions that the solver has left open
    /// The solver makes the last unknowns least, so what follows from other atoms goes first.
    /// what a further means could serve: a product or a numeral's power at a successor; a division by an unknown
    /// What a product multiplies out to, if it is not left whole.
    /// What an operation comes to at the values of its operands.
    /// What the solver says of the case at hand. `Err`: the split to make, and whether its second case goes first.
    /// What the statement says of its sides; of a denied equation, the equation.
    /// What they bring rests on no binder.
    /// Whether all rows hold with this value for the unknown; if so, it is put in.
    /// Whether all that rests on no case holds once each operation has the value that it comes to.
    /// which of the wider readings are on, 0 to 3
    /// with its level, and whether it has been made on the way here
    /// with the levels on which it rests, sorted
    absurd: Option<(Pf, u32)>,
    active: Vec<Atom>,
    Apart([Val; 2], [Ex; 2], Pf),
    AtHand,
    Atoms(usize),
    atoms: Rc<[Atom]>,
    atoms: Set<Atom>,
    brought: Set<Says>,
    Cases(usize),
    cx: Cx,
    equation: Option<Says>,
    Fact(Stated, Pf),
    Facts(usize),
    facts: Vec<(Says, Pf, u32)>,
    Fails(Vec<(Atom, Int)>, Box<Seen>),
    Field,
    fn a_side_holds(&mut self, run: &Run, values: &mut Values, sum: &Sum) -> bool {
    fn above_a_numeral(&mut self, cx: Cx, it: Says, above: Val) -> Option<Pf> {
    fn as_said(&mut self, cx: Cx, it: Stated, how: How) -> Option<Says> {
    fn ask(&mut self, run: &mut Run) -> Result<Found, (usize, bool)> {
    fn at_the_values(&mut self, run: &Run, values: &Values, it: Says) -> Int {
    fn back_to(&mut self, [rows, active, splits]: [usize; 3]) {
    fn both_numbers(&mut self, cx: Cx, [a, b]: [Val; 2], how: How) -> [Ex; 2] {
    fn broken(&mut self, run: &Run, values: &mut Values) -> Option<(usize, bool)> {
    fn by_absurdity(&mut self, cx: Cx, goal: Stated, no: Pf) -> Pf {
    fn by_contradiction(&mut self, cx: Cx, to: [Val; 2], by: Option<(Own, Says)>, no: Pf) -> Pf {
    fn comes_to(&mut self, run: &Run, values: &Values, x: Atom) -> Option<Int> {
    fn groups(&mut self, goal: &[Atom], read: &[Read]) -> Vec<usize> {
    fn hold_anew(&mut self, run: &Run, values: &mut Values) -> bool {
    fn holds(&mut self, run: &Run, values: &Values, it: Says) -> bool {
    fn let_in(
    fn mark(&self) -> [usize; 3] {
    fn moves(&mut self, run: &Run, values: &mut Values, x: usize, to: Int) -> bool {
    fn multiplied(&mut self, cx: Cx, x: Atom) -> Option<Ex> {
    fn new(cx: Cx, how: How) -> Run {
    fn numbered(&mut self, run: &mut Run, goal: &[Atom], hyps: &[&Read]) {
    fn of_the_goal(
    fn push(&mut self, run: &mut Run, says: Says, proof: Pf, level: u32) {
    fn read<'x>(&mut self, cx: Cx, hyp: &'x Hyp, how: How) -> Read<'x> {
    fn refute(&mut self, run: &mut Run, level: u32) -> Found {
    fn row(&mut self, run: &mut Run, form: &Form, eq: bool) -> Constraint {
    fn seen(&mut self, cx: Cx, mut seen: Box<Seen>, how: How) -> Box<Seen> {
    fn split(&mut self, run: &mut Run, (k, second_first): (usize, bool), level: u32) -> Found {
    fn take_atoms(&mut self, run: &mut Run, atoms: &[Atom]) {
    fn take_fact(&mut self, run: &mut Run, says: Says, proof: Pf, level: u32) {
    fn take_in(&mut self, run: &mut Run, it: &Gives, level: u32) {
    fn unknown_of(&mut self, run: &mut Run, x: Atom) -> usize {
    fn value_of(&self, run: &Run, values: &Values, x: Atom) -> Int {
    fn value_shown(&mut self, run: &Run, values: &mut Values, x: Atom) -> Int {
    how: How,
    hyp: &'x Hyp,
    Instance,
    is_active: Set<Atom>,
    k
    made: usize,
    Op(Atom),
    own: [usize; 2],
    Proof(Pf),
    Proof(Pf, Vec<u32>),
    pub a_product_was_left: bool,
    pub apart: usize,
    pub atoms: Vec<Atom>,
    pub beyond: usize,
    pub fn above(&mut self, a: Ex, b: Ex) -> Says {
    pub fn at_sight(&mut self, cx: Cx, it: Stated) -> Option<Pf> {
    pub fn attempt(&mut self, cx: Cx, it: Stated, hyps: &[Hyp], how: How) -> Came {
    pub from: From,
    pub from_fields: usize,
    pub gives: Gives,
    pub instances: usize,
    pub met_a_division: bool,
    pub met_a_product: bool,
    pub on: Pf,
    pub past_the_counts: bool,
    pub products: bool,
    pub read: usize,
    pub sides: [(Own, Vec<Gives>); 2],
    pub splits: usize,
    pub sums: bool,
    pub ty: Val,
    pub untried: usize,
    pub wide: u8,
    rows: Vec<Constraint>,
    Splits(usize),
    splits: Vec<(Split, u32, bool)>,
    Steps(u64),
    Stopped(Stop),
    Stopped(Stop, Box<Seen>),
    stops: usize,
    Sum(Rc<Sum>),
    Sum(Rc<Sum>),
    taken: [usize; 3],
    unknown_of: Map<Atom, usize>,
    unknowns: Rc<Vec<Ex>>,
    Values(Values),
    while of[k] != k {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
#[derive(Clone, Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A split is dropped if the proof of a case does not rest on it (Gaschnig's backjumping).
//! One attempt at one statement: what is at hand is read within the counts, sorted into groups and decided, with splits on demand.
/// A hypothesis as it is read.
/// A term of a sum's type, in head form, and what each side gives under the name of its field.
/// After so many questions that were left open a split is still tried.
/// It is taken or left out whole, and counts once.
/// The cases that are not proved at once; the groups apart from the goal's that have splits.
/// The first counts of atoms, facts and splits: for each group, and for all that is sorted into groups.
/// The level of the goal's denial; those of cases come after it.
/// The means of an attempt that concern reading and solving.
/// The question about one group, in the case at hand. A *level* counts the binders on the way to the case; what rests on none has level 0.
/// The steps of one question to the solver.
/// The values of a run's unknowns, and of atoms that follow from them.
/// Two sides that multiply out alike are compared as trees up to so many nodes; a refutation names what is shared.
/// What a hypothesis gives.
/// What an attempt has read, for a refusal and for the choice of the next means.
/// What has been let in under some counts.
const AS_A_TREE: u64 = 1_000;
const CASES: usize = 128;
const DENIED: u32 = 1;
const GROUPS: usize = 16;
const SORTED: [usize; 3] = [512, 1_024, 256];
const STOPS: usize = 8;
enum Found {
enum Split {
fn root(of: &mut [usize], mut k: usize) -> usize {
impl Call<'_, '_, '_> {
impl Run {
pub const FIRST: [usize; 3] = [64, 128, 24];
pub const QUESTION: u64 = 200_000;
pub enum Came {
pub enum From {
pub enum Gives {
pub enum Stop {
pub struct How {
pub struct Hyp {
pub struct Seen {
pub struct Sum {
struct Read<'x> {
struct Room {
struct Run {
struct Values(Vec<Int>, Map<Atom, Int>);
use antt_values::{Cx, Map, Set, Val};
use crate::int::Int;
use crate::linear::{Answer, Constraint, decide};
use std::rc::Rc;
use super::atoms::Is;
use super::Call;
use super::forms::{Form, eq, le};
use super::kit::{K, Numerals};
use super::proof::{End, Node as P, Own, Pf, Refuted};
use super::read::{Atom, Stated};
use super::write::{Ex, Node, Says};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
