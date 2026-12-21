



































                        && s.kids(a).iter().zip(s.kids(b)).any(differ)
                        let cod = s.tc.m.pi_cod(pi, value);
                        return Ok(s.lam(place, &vars, rest, Of::Type(whole)));
                        return true;
                        s.stated(cod)
                        self.follows_le(a, b)?.is_some() || self.follows_le(above, a)?.is_some();
                        || s.at_the_goals_variables(true)?))
                        || s.conclude_so(false)?
                    && (s.all_implications()?
                    (!told).then_some(Split::Order(a, b))
                    .find(|&n| self.form(n).is_none() && self.may_be_split(n))
                    .map(Split::Term),
                    _ => {
                    binds = true;
                    Err(split) => split.map_or(Stand::Open, Stand::Asks),
                    if let Some(rest) = s.at_hand(end) {
                    if matches!(s.head(a), Head::Code(Code::Lam, _))
                    let above = self.suc(b);
                    let differ = |(x, y)| written(x) != written(y);
                    let dom = self.tc.m.pi_dom(pi);
                    let end = self.end_at_a_variable(pi, dom);
                    let pi = self.former(it);
                    let told =
                    let written = |&n: &N| s.numeral(n).is_some();
                    Ok(p) => Stand::Proved(p),
                    s.settle()?;
                    Says::Implies(_, end) => end,
                    todo.extend(s.kids(a).iter().copied().zip(s.kids(b).iter().copied()));
                    todo.extend(self.inner(it).into_iter().rev())
                    todo.push((self.stated(end), owed));
                    todo.push(self.stated(inside));
                    Vec::from_iter(parts.filter(|it| !self.same(*it.0, *it.1)).map(|it| *it.1));
                    {
                    }
                    }
                    }
                && let Ok(p) = self.outright_or_tried(premise, false, 0)?
                && self.says(end) == Says::Opaque
                && self.type_term(end) == own
                (rests.entry(s.tc.m.text_in(pi))).or_insert((vars.len(), end));
                (s.witnesses.unopened.0, s.witnesses.but_the_goals.0) = (true, true);
                (split.or_else(|| self.a_side_waits(it))).map_or(Stand::Open, Stand::Asks)
                ..Inside::default()
                // (a part that waits on a term whose value is known computes once it is in sight)
                [(outer, dom.1), (inner, end.1)].map(|(cx, ty)| quoted(s.tc.m, cx, ty, Val::NONE));
                _ => continue,
                _ => None,
                _ => {}
                _ if !met.insert(it) => {}
                _ if !owed && found.further_in => {}
                a_law: true,
                apart.into_iter().for_each(|n| self.see(n));
                continue;
                end = match s.says(end) {
                end,
                Err(_) => return Ok(None),
                had,
                if a != b && s.head(a) == s.head(b) && met.insert((a, b)) {
                if vars.len() <= RESTS && s.says(end) == Says::ForAll {
                it = s.stated(end);
                let (dom, name) = (s.tc.m.pi_dom(pi), s.tc.m.terms.binder(s.tc.m.text_in(pi)));
                let (x, value) = s.assume(place, name, dom, From::Goal)?;
                let apart =
                let args = Vec::from_iter(run.vars[k..].iter().map(|&x| self.variable(x)));
                let end = s.end_at_a_variable(pi, dom);
                let f = self.moved(path, law.by, self.ty(rest));
                let found = if may { self.follows_eq(a, b)? } else { None };
                let may = self.value(a) == self.value(b);
                let n = s.type_term(it);
                let p = self.app(law.by, &[p], Of::Type(self.ty(it)));
                let parts = self.kids(from).iter().zip(self.kids(to));
                let path = self.explain(from, to);
                let pi = s.former(end);
                Ok(p) => p,
                rests,
                return Err(Stop::Outside(Outside::TypeNotTold));
                return false;
                return Ok(found);
                return Ok(found);
                return Ok(found);
                return Ok(found.map_or(Stand::Open, Stand::Proved));
                return Ok(match self.outright_or_tried(it, false, 0)? {
                return Ok(open);
                return Ok(p);
                return Ok(self.absurd(no, self.ty(it)));
                return Ok(Some(p));
                return Ok(Some(Stand::Proved(p)));
                return Ok(Stand::Proved(p));
                return Some(self.app(f, &args, Of::Type(self.ty(goal.is))));
                s.prove_by_form(it)
                s.top(n)
                s.way.bound.push(x);
                s.way.depth.0 += 1;
                says => atoms.push(says),
                Says::Each => todo.extend(self.parts(it).iter().map(|&it| (it, owed))),
                Says::Eq(a, b) => ([a, b].into_iter())
                Says::Eq(a, b) if self.is_a_number(a) => Some(Split::Equal(a, b)),
                Says::Eq(a, b) if self.same(a, b) || self.is_denied(a, b) => None,
                Says::ForAll => {
                Says::Implies(premise, end) => todo.extend([(premise, false), (end, owed)]),
                Says::Le(a, b) => {
                Says::Opaque if let Some((inside, _)) = self.holds_inside(it) => {
                Says::Record => found.a_value |= owed,
                Says::Record | Says::ForAll => binds = true,
                Says::Sum => todo.extend(self.inner(it).into_iter().map(|it| (it, false))),
                Says::Sum | Says::Each | Says::Implies(..) => {
                self.chooses_on(since)?;
                self.close(whole)
                self.follow().ok()?;
                self.follow()?;
                self.see(its);
                self.see(own);
                self.see_statement(it);
                vars.push(x);
                vars: all,
                View::Data(d, ..) if d != self.kit.le.0 => {}
                View::Pi(..) | View::Record(..) | View::RecTy(..) => {}
                || s.ground
                }
                }
                }
                }
                }
                }
                });
                };
            && let found @ Some(_) = self.a_field_that_converts(it, BY_NAME)?
            && self.same(a, b)
            && self.whole.is_none_or(|it| it.0 != place)
            &[x, y, up, down],
            (&|s, k| s.prove(parts[k]), &whole),
            (None, Some(_)) => a,
            (s.says(it) == Says::Opaque).then(|| {
            (self.kids(name).to_vec().into_iter()).for_each(|n| self.see(n));
            (self.of_witnesses.inside).extend(met.into_iter().map(|it| (it, found)));
            (Some(_), None) => b,
            .filter(|_| left > 0 && !(found.a_law && found.a_value))
            .filter(|_| plain)
            .find(|&k| self.former(self.facts.all[k].says) == head);
            .map(Split::Term)
            .pop()
            // (equations and computing alone: the numbers wait)
            [from, to].into_iter().for_each(|n| self.add(n));
            _ => Ok(None),
            _ => return Ok(None),
            _ => return Ok(None),
            _ => return Ok(self.at_hand(it).map_or(Stand::Open, Stand::Proved)),
            _ => work(self)?,
            _ => {
            Err(split) => {
            false
            false => return None,
            false if self.may_come_in_a_case(it) => WHOLE,
            first.or_else(|| self.at_hand(it))
            found.a_law |= owed && law;
            found.further_in |= law || says == Says::Record;
            found.unwrap_or(Inside {
            Head::Con(c) if !self.has_no_paths(c) => match self.a_try(WHOLE, work) {
            if let found @ Some(_) = self.at_hand(it) {
            if let found @ Some(_) = self.at_hand_so(it, true) {
            if let found @ Some(_) = self.at_hand_so(it, true) {
            if let Ok(p) = self.a_try(WHOLE, unopened) {
            if let open @ Some(_) = self.unless_made(open, goal) {
            if let Says::Implies(premise, end) = self.says(law.says)
            if let Some(no) = self.clash() {
            if self.head(from) == self.head(to) {
            if self.head(its) == self.head(own) {
            if self.same(from, to) {
            it,
            K::BothWays,
            kept!(self.of_witnesses.ends, law, self.stuck_end(law)) == Some(top)
            left -= 1;
            let (a, b) = s.ends_of(body);
            let (all, had) = (vars.clone(), s.facts.functions.len());
            let (from, to) = (self.type_term(law.says), self.type_term(rest));
            let (mut todo, mut met) = (vec![s.ends_of(path)], Set::default());
            let (mut vars, mut end, mut rests) = (Vec::new(), it, Map::default());
            let (u, v) = pairs[differ[j]];
            let (x, _) = s.assume(place, Name(0), s.ty(contrary), From::Goal)?;
            let (x, value) = s.assume(place, name, dom, From::Goal)?;
            let [dom, end] = [(outer, dom), (s.cx, s.ty(end))];
            let [i, p] = [0, n - k].map(|ix| self.tc.m.out().var(ix));
            let [Some(dom), Some(end)] = both else {
            let body = s.an_equation(sides, cod)?;
            let body = s.close(Goal { is, ..goal })?;
            let body = s.prove(end)?;
            let both =
            let cod = s.tc.m.pi_cod(pi, value);
            let contrary = s.below(b, a);
            let cut = self.tc.met_a_bound;
            let end = s.equation(a, b);
            let field = s.tc.m.field_type(ty, x, k);
            let found = crate::tc::within(self, |s| s.tc, A_LOOK, |s| s.look_inside(whole));
            let head = self.force(self.ty(it));
            let inner = s.tc.m.outer(end.0, outer.depth + 1);
            let innermost = self.proofs.places(self.proofs.row(p).needs).next();
            let is = s.stated(s.kit.absurd);
            let it = s.equation(u, v);
            let its = self.type_term(says);
            let law = self.facts.functions[k].says;
            let law = self.predicate(it).is_some() || says == Says::ForAll;
            let mut it = law;
            let n = self.type_term(it);
            let name = self.type_term(it);
            let open = match says {
            let outer = s.cx;
            let p = self.explain(a, b);
            let paths = differ.iter().map(|&k| k as u32).zip(paths);
            let Pf::Moved(path, _) = s.proofs.row(p).is else {
            let pi = self.former(law.says);
            let run = Run {
            let says = self.says(it);
            let sides = [f, g].map(|n| s.tc.m.app(s.shown(n), value));
            let sides = [x, y].map(|v| s.tc.m.proj(v, names[k]));
            let since = self.breaks();
            let Some(&(k, rest)) = run.rests.get(&self.tc.m.text_in(pi)) else {
            let ty = s.tc.m.eval_in(outer.env, ty);
            let ty = s.tc.m.out().pi(name, dom, end);
            let unopened = |s: &mut Self| {
            match says {
            match self.says(it) {
            match self.view(head) {
            met.push(it);
            met.truncate(if left > 0 { met.len() } else { met.len() / 2 });
            None
            Of::Path(a, b),
            Ok(p) => Stand::Proved(p),
            Ok(s.by_contra([a, b], (place, x), body))
            Ok(s.lam(place, &[x], body, Of::Type(ty)))
            Ok(s.lam(place, &vars, body, Of::Type(whole)))
            Ok(s.open_a_layer()?
            parts.len(),
            return Err(Stop::Count(Count::Nesting));
            return false;
            return false;
            return None;
            return None;
            return Ok(found);
            return Ok(found);
            return Ok(found);
            return Ok(found);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(p);
            return Ok(p);
            return Ok(self.by_its_name(whole));
            s.an_equation(sides, field)
            s.close(goal)
            s.close(whole)
            s.pf(Pf::Along(x, paths.collect(), y), Of::Path(x, y))
            s.prove(it).map(|p| s.as_path(p, u, v))
            s.see_statement(it);
            s.way.bound.push(x);
            s.way.depth.0 += 1;
            s.way.run.set(Some(Rc::new(run)));
            s.witnesses.by_name.0 = true;
            s.witnesses.stays.0 = true;
            Says::Cube => (self.at_hand(it)).ok_or(Stop::Outside(Outside::GoalOverTheInterval)),
            Says::Data if let Some(p) = self.some_datum(it) => Ok(p),
            Says::Each => self.by_fields(it),
            Says::Each | Says::Record | Says::Implies(..) | Says::ForAll
            Says::Empty => return Ok(Stand::Open),
            Says::Eq(a, b) if let Some(p) = self.an_equation_at_hand(it, a, b) => {
            Says::Eq(a, b) if self.is_a_number(a) => (a, b),
            Says::Eq(a, b) if self.is_a_number(a) => {
            Says::Eq(a, b) if self.same(a, b) => return Ok(Stand::Proved(self.explain(a, b))),
            Says::Implies(..) | Says::ForAll => self.entered(it),
            Says::Le(a, b) => self.by_the_contrary(whole, a, b),
            Says::Opaque if (self.ground || self.witnesses.stays.0) && self.a_law_may_give(it) => {
            Says::Opaque if let Some(p) = self.as_computed(it)? => return Ok(Stand::Proved(p)),
            Says::Opaque if let Some(p) = self.by_the_run(goal) => return Ok(Stand::Proved(p)),
            Says::Opaque if let Some(p) = self.still_whole(goal) => return Ok(Stand::Proved(p)),
            Says::Opaque if let Some(stand) = self.as_it_stands(it)? => return Ok(stand),
            Says::Opaque if self.holds_inside(it).is_none() => {}
            Says::Record => self.with_values_for_fields(whole),
            Says::Sum | Says::Eq(..) => {}
            self.as_path(across, x, y),
            self.explain(a, x),
            self.explain(y, b),
            self.follow().ok()?;
            self.follow()?;
            self.ground && self.tc.m.kind_of(head).is_some() && self.tc.m.parts(head).len() == 2;
            self.of_witnesses.proved.insert(first, p);
            self.says(it),
            self.see(n);
            self.settle()?;
            self.settle()?;
            self.tc.met_a_bound = cut;
            self.tc.mk(Node::ExtApp(p, &[i]))
            self.toil(1);
            self.toil(1);
            self.toil(1);
            self.whole = innermost.is_none_or(|it| it < place).then_some((place, p));
            true => BY_NAME,
            Vec::new(),
            View::Data(..) => self.under_one_constructor(a, b),
            View::Pi(..) => self.at_a_new_variable(a, b, ty),
            View::RecTy(..) | View::Record(..) => self.field_by_field(a, b, ty),
            while let Some((a, b)) = todo.pop() {
            while let Some((dom, pi)) = s.tc.term_pi(s.ty(it)) {
            while matches!(s.says(end), Says::Implies(..) | Says::ForAll) {
            while self.clash().is_none() && self.take_in_what_is_new()? {
            {
            |s: &mut Self| s.part_by_part(whole, differ.len(), Vec::new(), (&field, &across));
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if let Some(p) = self.as_a_whole(it)? {
            } else if self.held_inside(it).a_value {
            })
            })
            },
            };
            };
            };
            };
            };
            };
        (0..self.facts.functions.len()).any(|k| {
        (may.then(|| self.split_so(Split::Term(t), goal, false))).transpose()
        (self.says(it) == Says::Sum).then_some(())?;
        (self.says(law) == Says::ForAll).then_some(())?;
        (self.witnesses.by_name.0, self.witnesses.stays.0) = (false, false);
        )
        ) {
        )))
        // (0 counts as met from here on, among the numbers that are tried as values)
        // (`grind_qf` has no lemma to give it by its name, but an implication may end in it)
        // (a field may name only some of a predicate's arguments, and need a lemma that another one shows)
        // (a path constructor may join the two though their fields differ)
        // (a term of one field may bring what proves another)
        // (an implication at hand may give it whole)
        // (the arguments of a named record compute by the equations)
        // (what holds nothing need not be gone through again for each of its parts)
        // (work that was broken off may have left the proof of another equation)
        ];
        all.find_map(|n| self.waits_for(n).filter(|&on| self.is_flat(on)))
        cons.len() == 2 && cons.iter().all(|c| c.fields.is_empty()) && self.has_plain_cases(n)
        for (says, _) in self.facts.sums.so_far() {
        for law in new {
        for law in self.facts.functions.so_far() {
        for says in atoms.into_iter().filter(|_| binds) {
        found
        found
        found.map_or(done, |it| Ok(Some(it.1)))
        found.ok()
        if !(found.a_law || found.a_value || found.further_in) {
        if !(inside.a_value || inside.a_law || inside.further_in) {
        if !like || !self.witnesses.by_fields.insert((x, y)) {
        if !self.ground && self.predicate(it).is_some() {
        if (differ.iter()).any(|&k| k >= fields || self.is_leaned_on(x, k)) {
        if inside.a_value && !self.ground && self.has_shut_hypotheses() {
        if let found @ Some(_) = self.at_equal_records(it)? {
        if let found @ Some(_) = self.at_hand(it) {
        if let found @ Some(_) = self.at_hand_so(it, true) {
        if let Some((a, b, place)) = *self.way.whole.get()
        if let Some(p) = had.filter(|&p| self.serves_here(p)) {
        if let Some(p) = self.at_hand(goal.is) {
        if matches!(
        if matches!(self.says(it), Says::Le(..) | Says::Eq(..)) {
        if self.form(n).is_none_or(|form| form == n) {
        if self.ground || self.predicate(it).is_none() {
        if self.ground || self.witnesses.stays.0 || left == 0 || !self.a_law_may_give(goal.is) {
        if self.has_shut_records()
        if self.implications_into(n)? && self.conclude()? {
        if self.predicate(it).is_some() {
        if self.says(goal.is) != Says::Sum || self.sides(goal.is).iter().all(Option::is_some) {
        if self.tc.stands.unread || !self.at_hand(it).is_some_and(|p| moved(self, p)) {
        if self.way.inside.0 > NESTED_PARTS {
        if tele.iter().enumerate().any(names_another) || self.is_shut(it) {
        kept!(self.of_witnesses.inside, whole, {
        let (a, b) = match self.says(goal.is) {
        let (inside, whole) = (self.held_inside(it), Goal { is: it, part: it });
        let (mut todo, mut atoms, mut binds) = (vec![goal.is], Vec::new(), false);
        let (mut todo, mut left, mut found) = (vec![(whole, true)], INSIDE, Inside::default());
        let (n, [x, y]) = (tele.len() as u32, [a, b].map(|n| self.shown(n)));
        let (names, whole) = (self.tc.m.terms.labels(labels), self.equation(a, b));
        let (own, seen) = (self.type_term(goal.is), self.equal.seen.len());
        let (Some(x), Some(y)) = (self.form(a), self.form(b)) else {
        let (tele, labels) = (self.tc.m.tele(ty, FIELDS), self.tc.m.labels(ty));
        let (ty, head) = (self.ty(it), self.former(it));
        let (ty, head) = (self.ty(it), self.former(it));
        let (ty, place, outer) = (self.type_head(a), self.a_place(), self.whole.take());
        let [a, b] = [a, b].map(|v| self.read(v, ty));
        let [up, down] = [self.order(a, b), self.order(b, a)].map(|is| Goal { is, ..goal });
        let [x, i, h] = [0, 1, 2].map(|k| self.tc.m.out().var(k));
        let [x, y] = [a, b].map(|n| self.term(n));
        let across = match self.head(x) {
        let across = |s: &mut Self, paths: Vec<P>| {
        let all = [
        let around = *self.way.whole.get();
        let at = self.tc.app(h, &[x]);
        let at = self.tc.mk(Node::ExtApp(at, &[i]));
        let at = |k| {
        let began = self.steps();
        let body = self.tc.m.out().lam(name, Binder::Term, at);
        let body = self.tc.mk(Node::Rec(labels, &fields));
        let by_name = |s: &mut Self| {
        let cons = of_one_sort.map_or(&[][..], |it| &it.0.cons);
        let differ = Vec::from_iter((0..pairs.len()).filter(|&k| pairs[k].0 != pairs[k].1));
        let done = match self.view(ty) {
        let down = self.by_the_contrary(down, b, a)?;
        let each = self.under(|s, place| {
        let field = |s: &mut Self, j: usize| {
        let field = |s: &mut Self, k: usize| {
        let fields = self.fields(x).len();
        let fields = Vec::from_iter((0..n).map(at));
        let first = (0..self.facts.all.len())
        let first = first.map(|k| self.facts.all[k].by);
        let first = self.first_to_say(it);
        let found = self.a_try(left, |s| {
        let found = self.a_try(steps, by_name).ok();
        let found = self.with_tries(it);
        let found = std::mem::replace(&mut self.whole, outer).filter(|it| it.0 == place);
        let had = if self.ground {
        let had = self.of_witnesses.proved.get(&first).copied();
        let head = self.former(it);
        let head = self.former(it);
        let it = goal.is;
        let it = self.equation(a, b);
        let it = self.stated(ty);
        let it = whole.is;
        let labels = self.tc.m.labels(head);
        let left = STAYS.saturating_sub(self.of_witnesses.stayed).min(WHOLE);
        let like = matches!(self.head(x), Head::Con(_)) && self.head(x) == self.head(y);
        let line = Pf::Line(body, self.call.cx.depth, [].into(), from.into());
        let line = |s: &mut Self, paths| s.closed_line(body, paths, a, b);
        let look = |s: &mut Self| {
        let may = self.has_two_constants(t) && self.may_be_split(t);
        let more = |s: &mut Self| {
        let moved = |s: &Self, p| {
        let mut all = self.sides_named(it).into_iter();
        let mut met = Set::default();
        let mut met = Vec::new();
        let n = self.type_term(it);
        let n = self.type_term(it);
        let name = self.tc.m.terms.binder(self.tc.m.text_in(pi));
        let names_another = |(k, &t): (usize, &Tm)| self.tc.m.terms.mentions(t, 0, k as u32);
        let new = self.facts.functions.get(run.had..)?.to_vec();
        let now = self.stated(self.shown(form));
        let of_one_sort = self.data_of(ty).filter(|it| it.0.sorts.len() == 1);
        let own = self.type_term(it);
        let p = self.part_by_part(whole, n as usize, Vec::new(), (&field, &line))?;
        let p = self.prove_by_form(it)?;
        let p = self.under(|s, _| s.prove(it))?;
        let pairs = self.side_by_side(x, y);
        let parts = self.parts(it);
        let path = self.explain(form, n);
        let plain =
        let run = self.way.run.get().clone().filter(|it| it.end == goal.is)?;
        let Says::Eq(a, b) = self.says(goal.is) else {
        let Says::Eq(a, b) = self.says(goal.is) else {
        let Some((dom, _)) = self.tc.term_pi(pi) else {
        let Some(form) = self.form(n).filter(|&form| form != n) else {
        let Some(p) = self.unless_met(form, |s| s.prove(now)).transpose()? else {
        let steps = match self.may_come_whole(it, true) {
        let t = match (self.form(a), self.form(b)) {
        let top = self.top(n);
        let ty = self.type_head(n);
        let until = self.steps() + WHOLE;
        let up = self.by_the_contrary(up, a, b)?;
        let value = *self.constants_of(head).first()?;
        let wanted = std::mem::take(&mut self.met.wants.wide);
        let whole = Goal { is: it, part: it };
        let whole = had.filter(|&p| !matches!(self.proofs.row(p).is, Pf::Proj(..)));
        let whole = self.equation(x, y);
        let whole = self.ty(it);
        let whole = |s: &mut Self, all: Vec<P>| s.pf(Pf::Rec(labels, all.into()), Of::Type(ty));
        let work =
        match self.says(it) {
        match self.says(it) {
        None
        Ok(match found? {
        Ok(None)
        Ok(p)
        Ok(self.as_path(p, a, b))
        Ok(self.by_its_name(whole))
        Ok(self.is_read_again().then_some(Stand::Open))
        Ok(Some(self.as_path(p, a, b)))
        Ok(Some(self.by(
        Ok(Some(self.closed_line(body, vec![each], f, g)))
        Ok(Some(self.moved(path, p, self.ty(it))))
        Ok(Some(self.trans(&all)))
        self.at_a_look(A_LOOK, look)?
        self.descend();
        self.equal.seen.len() > seen
        self.has_a_private_field(head)
        self.has_steps()?;
        self.met.a_name_waits |= found.is_none() && self.met.wants.wide;
        self.met.wants.wide |= wanted;
        self.numeral_term(&Int::ZERO);
        self.of_witnesses.stayed += u64::from(found.is_err()) * (self.steps() - began);
        self.part_by_part(
        self.pf(line, Of::Path(a, b))
        self.see_statement(now);
        self.toil(new.len() as u64);
        self.toil(self.facts.functions.len() as u64);
        self.under(|s, place| {
        self.under(|s, place| {
        self.way.inside.0 += 1;
        self.way.whole.set(around);
        self.way.whole.set(Some((a, b, place)));
        self.witnesses.for_the_goal.0 = false;
        self.witnesses.for_the_goal.0 = true;
        Some(self.val(value, ty))
        while let Some((it, owed)) = todo
        while let Some(it) = todo.pop().filter(|_| atoms.len() < PARTS as usize) {
        while self.steps() < until && self.clash().is_none() && more(self)? {
        whole.or_else(|| self.a_bare_constructor(it)).or(had)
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
        } else if self.witnesses.brief.0 {
        } else if self.witnesses.unopened.0 {
        } else {
        })
        })
        })
        })
        })
        });
        })?;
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
        };
        };
        };
        };
    /// `a ≤ b`, by refuting `b < a`.
    /// `f ≡ g`, from the equation of their results at a new variable.
    /// `grind_qf` takes an element at hand before a constant, and a field of one after it.
    /// `grind` seeks such a goal whole on a share.
    /// `t ≡ c`, where the type has just two constants: by a split on `t`.
    /// A named predicate from a lemma or an implication that gives it whole.
    /// A proof of the statement, with all means.
    /// A split on flat data on which a term in a side of the sum waits.
    /// An equation of functions, records or values of one constructor, from the equations of the parts.
    /// An equation of numbers, from the two orders.
    /// and waits for a reading in which that may serve.
    /// Both sides are values of one constructor, and no type depends on the fields that differ.
    /// Enters a run of binders at one place, and takes the arguments as facts. What is left after a binder may be at hand.
    /// For a part that holds a law or a value: a proof from a hypothesis, a field of one, or a lemma that gives it whole.
    /// For a stuck type that has computed: a proof at hand, else one of what it has come to.
    /// For a sum with a side that binds a variable or is a truncation, so that the values do not tell how it stands: a split on an order
    /// For a sum with a side whose fields name each other: its type and those of its kind at hand come into sight, so that their
    /// If the two sides are joined while a part is being proved, by nothing that was bound since, that is the proof of the whole: it
    /// Its type has two constructors, both with no field.
    /// may need none of the cases that showed the parts.
    /// numbers are compared.
    /// or equation in it that is still open.
    /// Proves each field from the same facts.
    /// stays the goal until no split is left.
    /// The end of a run of binders, from a function that has come since and states what was left before one of them.
    /// The equation between these values of type `ty`, proved as a goal of its own.
    /// The first constructor with no field, of data with no index and no path.
    /// The path whose body stands under a variable for each of these proofs and the dimension, and names nothing else.
    /// The record type has a field that the call's author could not write.
    /// The stuck type has computed, and a function at hand that binds a variable ends in a type with its head: for `grind_qf` it
    /// Where the term may be read, a proof that is moved along an equation to a numeral in the text of a λ yields to an implication that ends in just this type,
    /// Whether what is left of the goal holds by now.
    fn a_law_may_give(&mut self, it: St) -> bool {
    fn a_side_waits(&mut self, it: St) -> Option<Split> {
    fn an_equation(&mut self, [a, b]: [Val; 2], ty: Val) -> Try<P> {
    fn as_a_whole(&mut self, it: St) -> Try<Option<P>> {
    fn as_it_stands(&mut self, it: St) -> Try<Option<Stand>> {
    fn by_fields(&mut self, it: St) -> Try<P> {
    fn by_its_name(&mut self, whole: Goal) -> Option<P> {
    fn by_the_contrary(&mut self, goal: Goal, a: N, b: N) -> Try<P> {
    fn by_the_run(&mut self, goal: Goal) -> Option<P> {
    fn closed_line(&mut self, body: Tm, from: Vec<P>, a: N, b: N) -> P {
    fn entered(&mut self, it: St) -> Try<P> {
    fn field_by_field(&mut self, a: N, b: N, ty: Val) -> Try<Option<P>> {
    fn look_inside(&mut self, whole: St) -> Inside {
    fn prove_by_form(&mut self, it: St) -> Try<P> {
    fn still_whole(&mut self, goal: Goal) -> Option<P> {
    fn stuck_end(&mut self, law: St) -> Option<Top> {
    fn under_one_constructor(&mut self, a: N, b: N) -> Try<Option<P>> {
    pub fn a_bare_constructor(&mut self, it: St) -> Option<P> {
    pub fn a_side_turns_on(&mut self, goal: Goal) -> Try<Option<Split>> {
    pub fn as_computed(&mut self, it: St) -> Try<Option<P>> {
    pub fn at_a_new_variable(&mut self, f: N, g: N, pi: Val) -> Try<Option<P>> {
    pub fn by_the_other_constant(&mut self, goal: Goal) -> Try<Option<P>> {
    pub fn by_the_parts_of_an_equation(&mut self, goal: Goal) -> Try<Option<P>> {
    pub fn by_two_orders(&mut self, goal: Goal) -> Try<Option<P>> {
    pub fn has_two_constants(&mut self, n: N) -> bool {
    pub fn held_inside(&mut self, whole: St) -> Inside {
    pub fn is_shut(&mut self, it: St) -> bool {
    pub fn note_the_whole(&mut self) {
    pub fn prove(&mut self, it: St) -> Try<P> {
    pub fn see_the_types_of_sums(&mut self, goal: Goal) -> bool {
    pub fn some_datum(&mut self, it: St) -> Option<P> {
    pub fn test(&mut self, goal: Goal) -> Try<Stand> {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The goal taken apart by its form: functions, records, orders, and equations by their parts.
/// After each of so many first binders of a run, what is left is sought among the facts.
/// How many orders and equations of a sum are looked at.
/// How many parts may be proved one inside the other, so that the stack holds them.
/// How many parts of a goal are looked through for a law or a value, and in how many steps.
/// The steps in which a part is sought whole among the facts; and among the fields of shut records, or from lemmas by its name.
/// The steps that a search may lose on stuck goals that have computed and are still sought whole.
const A_LOOK: u64 = 10_000;
const BY_NAME: u64 = 200_000;
const INSIDE: u32 = 2_000;
const NESTED_PARTS: u64 = 120_000;
const PARTS: u32 = 64;
const RESTS: usize = 8;
const STAYS: u64 = 120_000;
const WHOLE: u64 = 30_000;
impl Search<'_, '_, '_> {
use antt_values::cube::FIELDS;
use antt_values::{Binder, Map, Name, Node, Set, Tm, Val, View};
use crate::int::Int;
use crate::omega::kit::K;
use std::rc::Rc;
use super::facts::From;
use super::matching::Top;
use super::proof::{Of, P, Pf};
use super::read::quoted;
use super::says::{Says, St};
use super::search::{Goal, Run, Stand};
use super::splits::Split;
use super::terms::{Code, Head, N};
use super::told::{Count, Outside};
use super::trail::kept;
use super::witness::Inside;
use super::{Search, Stop, Try};
}
