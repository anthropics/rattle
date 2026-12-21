



























                            && !notes.has_each_of(&[p])
                            && lemma.levels.contains(&p)
                            (self.tc.m.terms.atom(l), self.tc.m.sort_of(cx.depth, v))
                            closed,
                            continue;
                            follows: false,
                            notes.levels.push((p, at));
                            told: false,
                            twice,
                        (self.at_a_look(A_LOOK[1], |s| s.type_in(cx, v))).flatten()
                        .flatten(),
                        .or_broken(&self.broken)
                        1,
                        if let (Some((p, 0)), Sort::Kan(at)) =
                        Lets {
                        return found;
                        self.type_in(cx, v)
                        tc.read_on_late(cx, vars, (arg.ty, ty), &mut more);
                        true
                        {
                        }
                        },
                    (
                    (terms.level_pairs(l).map(|it| it.1)).chain([terms.level_constant(l)])
                    (value, form),
                    ),
                    *notes = more;
                    .any(|it| all.iter().all(|had| had.0 != it.0))
                    .find(|it| it.0 == q)
                    .fits(lemma, (p, t), from, (Lets::default(), 1))
                    .is_ok_and(|it| !it.is_empty())
                    .level_pairs(l)
                    .level_pairs(p)
                    .map_or(0, |it| it.1);
                    _ if let Some(l) = self.force(arg.ty).as_universe() => {
                    continue;
                    found = self.fits(lemma, (part, n), shown.clone(), how)?.pop();
                    if let Some(found) = self.solved(lemma, (&met, true), known) {
                    known.push((name, asks.then(|| self.an_instance_of(dom))??));
                    lemma,
                    let asks = arg.in_brackets && !self.tc.names_a_rigid(dom);
                    let how = (Lets::default(), 1);
                    let met = self.levels_met(p, t);
                    let says = self.stated(dom);
                    let v = notes.of(named(lemma, k))?;
                    met.extend(pairs(terms.levels(a), terms.levels(b)));
                    None => (self.tc.a_look(A_LOOK[1], |tc| tc.type_in(cx, v)))
                    None if !self.is_in_scope(v) => {
                    return Ok(None);
                    self.levels_in_texts(a, b, &mut met)
                    shown,
                    Some(n) => self.type_of(n).some(),
                    Some(self.read(v, Val::NONE))
                    tc.instance(cx, vars, (arg.ty, ty), &mut more) && {
                    term = self.at_hand(says).map(|p| self.as_value(p, dom));
                    }
                    }
                    }
                    }
                && all.iter().all(|it| it.0 != p)
                && had(&known).is_none()
                && lemma.levels.contains(&p)
                && let Some((x, by)) = settled.pop()
                && terms
                (.., Some((k, l))) => met.extend(pairs(terms.levels(k), terms.levels(l))),
                (at.map(|k| fit.at[k])).or_else(|| self.part_at(lemma, (side, Val::NONE), &shown));
                (Head::Code(_, a), Head::Code(_, b)) | (Head::Unknown(a), Head::Unknown(b)) => {
                (Head::Const(_, a), Head::Const(_, b))
                (Head::Type(a), Head::Type(b)) => met.push((a, b)),
                (known.iter().find(|it| it.0 == named(lemma, k))).map(|it| it.1)
                (Node::Type(k), Node::Type(l), _) => met.push((k, l)),
                (self.head(N(k)), self.node(N(k)).of_the_text)
                (term, value) = (term.map(|v| self.tc.m.con_value(self.kit.suc, &[v])), None);
                )?
                .copied(),
                .filter(waits)
                .fits(
                .flat_map(|n| self.kids(n))
                .in_sight_at(Top(head, had + args.len() as u32))
                .level_pairs(l)
                .map(|(p, k)| Some((p, k.checked_sub(by)?))),
                .pop()
                .to_vec()
                _ => todo.extend(pairs(terms.children(a), terms.children(b))),
                _ => {}
                all = all.or(&lemma.args[k].names);
                all.extend(self.lowered(at, by).map(|l| (q, l)));
                all.push((p, self.lowered(at, by.into())?));
                at(self, self.shown(ty), known)
                continue;
                continue;
                continue;
                false => self.tc.type_of_lemma(cx, term),
                Head::Code(Code::Cases, _) | Head::Elim(_)
                Head::Con(_) | Head::Rec(_) | Head::Code(Code::Lam, _)
                if found.is_none() {
                if let (None, Some(_)) = (term, arg.premise) {
                if self
                if self.tc.a_look(A_LOOK[0], fits).or_broken(&self.broken) == Some(true) {
                if types != arg.a_type || !open && notes.has_each_of(&lemma.levels) {
                known.extend(term.map(|v| (named(lemma, k), v)));
                known.push((named(lemma, x as usize), v));
                let arg = &lemma.args[k];
                let by = terms
                let each = each.flat_map(|&l| {
                let each = terms.levels(ls).iter();
                let fits = |tc: &mut crate::Tc| {
                let from = Vec::from_iter((0..lemma.args.len()).map(|k| {
                let k = (l - lemma.first) as usize;
                let mut more = notes.clone();
                let open = (arg.names.iter()).any(|j| notes.of(named(lemma, j)).is_none());
                let Some(ty) = ty else { continue };
                let Some(v) = v.map_or(Ok(None), |v| self.settled_by(key, by, v))? else {
                let ty = match shown[k] {
                let ty = self.read(arg.ty, Val::NONE);
                let v = self.checked_at(lemma, (by, k), shown, (&mut known, &levels));
                most = each.fold(most, u64::max);
                next += 1;
                None => return Ok(None),
                None => return Ok(None),
                None => {
                return Ok(None);
                return Ok(None);
                return Ok(None);
                return Ok(None);
                return Ok(None);
                self.head(n),
                self.head(self.spine(n).0),
                self.see(it);
                Some(&(_, v)) => self.has_the_type(shown[k], v, dom).then_some(())?,
                Some(way) => shown = way,
                Some(way) => shown = way,
                term = self.an_instance_of(dom);
                term = Some(v);
                term.filter(|&v| value.is_none() && arg.premise.is_none() && !told(self, v))
                terms.levels_at(a).zip(terms.levels_at(b)),
                terms.node(a),
                terms.node(b),
                true => Some(lemma.ty),
                value = Some(self.read(v, dom));
                {
                | (Head::Data(_, _, a), Head::Data(_, _, b))
                | (Head::Record(_, a), Head::Record(_, b)) => {
                }
                }
                }
                }
                }
                }
                }
                }
                }));
                });
                };
                };
                };
            !matches!(
            && matches!(self.and_the_values(lemma, key, fit), Ok(Some(_)))
            (notes.terms).extend(shown[k].map(|n| (named(lemma, k), self.shown(n))));
            )
            )
            ) {
            .collect()
            .filter(|it| terms.atom(it.0).is_none() && sought(it.0));
            .iter()
            // (a record that the look-up gives is told by the types, and is not read)
            // (ahead of its stage a key makes no new term of unknown value come into sight, at which it could fit again)
            // (as it is written, the type may name what it drops)
            all.clone()
            all.extend(it.map(|it| Instance { for_levels, ..it }));
            false => None,
            false if self.call.takes_any_term(self.tc) => self.look_up_here(ty),
            for n in self
            for t in self.in_sight_at(top).to_vec() {
            for_levels: false,
            head,
            height(at) <= most && (joined(p) || self.tc.level_with(p, &whole) == at)
            if !self.node(p).holes || matches!(self.head(p), Head::Hole(_)) || !seen.insert((p, t))
            if a == b || !seen.insert((a, b)) {
            if all.has(k) {
            if arg.put == Put::Successor {
            if let (Head::Const(_, ls) | Head::Data(_, _, ls) | Head::Record(_, ls), true) =
            if let [q] = self.tc.only_in_joins(self.cx, lemma.ty, &open)[..] {
            if let Put::Given(v) = arg.put {
            if let Some((p, by)) = self.tc.m.terms.atom(p)
            if let Some(it) = term.filter(|_| due) {
            if let Some(v) =
            if term.is_none() && arg.premise.is_none() {
            lemma: lemma.origin,
            let (arg, name) = (&lemma.args[k], named(lemma, k));
            let (f, args) = self.spine(part);
            let (Top(head, had), mut found) = (self.top(f), None);
            let a_match = matches!(self.head(self.spine(call).0), Head::Elim(_));
            let at = key.calls.iter().position(|&it| it == side);
            let dom = at(self, arg.ty, known).or_else(|| {
            let due = form.is_some() || !self.node(side).holes || self.may_bring_terms(lemma, key);
            let form = term.and_then(|it| self.form(it));
            let had = |known: &[(Named, Val)]| {
            let it = (*values.get(l.wrapping_sub(lemma.first) as usize)?)?;
            let it = self.force(it);
            let it = self.tc.m.replaced(self.node(self.kid(power, k)).val, &by);
            let it = self.typed_at(lemma, key, (&shown, &notes), &levels)?;
            let like = ([t].into_iter().chain(self.class_alike(t))).find(|&it| self.top(it) == top);
            let mut next = 0;
            let mut term = had(&known);
            let mut value = shown[k];
            let open = Vec::from_iter(terms.level_pairs(p).map(|it| it.0).filter(open));
            let open = |q: &u32| lemma.levels.contains(q) && all.iter().all(|it| it.0 != *q);
            let p = self.type_term(premise);
            let Some((dom, pi)) = self.tc.term_pi(ty) else {
            let Some(f) = self.place(lemma, f).and_then(|k| shown[k]) else {
            let Some(form) = form else {
            let Some(t) = like.filter(|&it| self.kids(it).len() == self.kids(p).len()) else {
            let term =
            let term = self.tc.lemma_term(&entry.head, cx.depth, &own);
            let terms = self.tc.m.terms;
            let told = |s: &mut Self, v| arg.in_brackets && s.force(v).tag() == Tag::Rec;
            let top = self.top(p);
            let top = self.top(p);
            let ty = match own.is_empty() {
            match (
            match (self.head(p), self.head(t)) {
            match found {
            match known.iter().find(|it| it.0 == name) {
            match self
            matches!(
            met[usize::from(a_match)].extend(self.levels_met(call, term));
            None => self.lies_in(v, dom),
            notes.terms.len() == lemma.vars.len() && notes.has_each_of(&lemma.levels)
            return Ok(None);
            return Ok(Some(v));
            return Ok(Vec::new());
            return vec![(notes.levels.clone(), false)];
            second = self.shown_by_a_hypothesis(lemma, notes, &first);
            self.tc.number(it)
            self.toil(1);
            self.toil(1);
            Some((self.node(hole).val, self.node(it).val))
            Some(ty) => self.one_type(ty, dom),
            Source::AtHand(p) => return Some((p, lemma.ty)),
            Source::List(k) => k as usize,
            term.into_iter().for_each(|it| self.add(it));
            terms
            terms,
            terms.atom(l).is_none()
            terms.push(term);
            text &= self.node(term).of_the_text;
            todo.extend(self.side_by_side(p, t).into_iter().rev());
            true => self.tc.look_up(self.call.cx, ty),
            ty = (self.tc.m).pi_cod(pi, term.unwrap_or(self.node(arg.hole).val));
            ty.map(|ty| (self.pf(Pf::Tm(term), Of::Type(ty)), ty))
            ty: whole,
            values,
            values.push(value);
            while arg.is_a_variable()
            while let Some(&(Named::Rigid(l), v)) = notes.terms.get(next).filter(|_| !done(notes)) {
            {
            {
            {
            {
            {
            {
            {
            |l| (terms.level_pairs(l).map(|it| it.1)).fold(terms.level_constant(l), u64::max);
            |s: &mut Self, v, known: &[_]| (s.tc).written_in(s.cx, v, &lemma.vars, known, levels);
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if term.is_none() && arg.in_brackets {
            } else if term.is_some_and(|v| !self.has_the_type(shown[k], v, dom)) {
            })?;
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
        &mut self,
        (agree && all.len() > known.len()).then_some(all)
        (known, levels): (&mut Vec<(Named, Val)>, &Levels),
        (met, text): (&[(Level, Level)], bool),
        (part, from): (N, usize),
        (part, ty): (N, Val),
        (self.tc.m.out().level_raised(less, by, 0) == l).then_some(less)
        (shown, notes): (&[Option<N>], &Binds),
        (x.zip(y)).is_some_and(|(x, y)| self.costs_too_much(grows, &x, &y))
        );
        )?;
        // (if just one open level of a join stands only in joins, it is put at the level of the join)
        // (what calls of names tell, and what matches tell)
        // (what is put for a type tells its level first)
        all
        all.extend(other.then_some((second, true)));
        all.filter(|n| grows(n) && self.node(self.kid(*n, 1)).holes && !waiting.contains(n))
        at(self, self.shown(part), known).filter(|&v| !self.tc.names_a_rigid(v))
        fit: &Fit,
        for &(p, at) in met {
        for &(p, at) in met.iter().filter(|it| terms.atom(it.0).is_none()) {
        for &(side, value) in &key.is {
        for &part in &key.then {
        for (&call, &term) in key.calls.iter().zip(&fit.at) {
        for (k, arg) in lemma.args.iter().enumerate() {
        for (levels, for_levels) in self.levels_for(lemma, key, fit, &notes) {
        for k in (from..lemma.args.len()).rev() {
        for k in 0..self.terms.len() as u32 {
        for k in all.iter().filter(|&k| k >= from) {
        for k in lemma.variables() {
        for premise in lemma.premises() {
        for types in [true, false] {
        if !key.at_the_greatest || !self.is_a_number(by) {
        if notes.has_each_of(&lemma.levels) {
        if second.is_empty() && open(&first) {
        joined.joins.extend(joins);
        kept!(self.of_lemmas.at_levels, key, {
        key: &Key,
        key: &Key,
        known.is_none_or(|x| self.same(fit.at[0], x) || self.of_one_value(x, fit.at[0]))
        known: &Levels,
        lemma: &Lemma,
        lemma: &Lemma,
        lemma: &Lemma,
        lemma: &Lemma,
        lemma: &Lemma,
        let (cx, vars) = (self.cx, Vars::new(&lemma.vars, &lemma.levels, true));
        let (entry, cx) = (&self.call.list[k], self.call.cx);
        let (mut met, mut text) = ([Vec::new(), Vec::new()], true);
        let (mut shown, twice, closed) = (fit.terms.clone(), true, false);
        let (mut todo, mut seen, mut met) = (vec![(call, term)], Set::default(), Vec::new());
        let (mut ty, mut terms, mut values) = (whole, Vec::new(), Vec::new());
        let (terms, mut joined) = (self.tc.m.terms, notes.clone());
        let (terms, mut most) = (self.tc.m.terms, 0);
        let (terms, mut todo, mut seen) = (self.tc.m.terms, vec![(a, b)], Set::default());
        let [y, x] = [1, 0].map(|k| {
        let agree = (met.iter()).all(|&(p, at)| {
        let all = (from as u32..self.terms.len() as u32).map(N);
        let all = self.holes_in(part).into_iter().map(place);
        let at =
        let besides = known[notes.levels.len()..].to_vec();
        let bound = self.read(v, self.kit.numbers);
        let by = Vec::from_iter(holes.into_iter().filter_map(value));
        let costly = (lemma.powers.iter()).any(|&it| self.would_cost_too_much(lemma, it, &values));
        let done = |notes: &Binds| {
        let first = joined.levels_at_last(self.tc, self.cx, lemma.ty, &lemma.levels, &besides);
        let grows = self.operation(power).is_some();
        let grows = |&n: &N| self.may_be_long(n);
        let height =
        let holes = self.holes_in(power);
        let joined = |l| {
        let joins = met[0]
        let k = match lemma.of {
        let key = (lemma.origin, self.tc.m.levels(&own));
        let known = key.known_equal.and_then(of);
        let known = known.unwrap_or_else(|| notes.levels.clone());
        let known = self.solved(lemma, (&met[0], text), &notes.levels);
        let less = (self.tc.m).level(terms.level_constant(l).saturating_sub(by), pairs);
        let levels = self.or_zero(lemma, &notes.levels);
        let levels = self.or_zero(lemma, levels);
        let most = if text { u64::MAX } else { self.highest_level() };
        let most = self.greatest(bound)?;
        let mut all = BitSet::from_iter(all.filter(|&k| k < lemma.args.len()));
        let mut all = known.clone();
        let mut all = vec![(first, false)];
        let mut all = Vec::new();
        let mut known = notes.terms.clone();
        let mut notes = Binds::default();
        let mut notes = self.notes_of(lemma, shown);
        let mut second = (self.solved(lemma, (&met[1], text), &known)).unwrap_or_default();
        let mut settled = Vec::from_iter(key.settled.iter().copied().rev());
        let notes = self.notes_of(lemma, &shown);
        let of = |p: &u32| lemma.fixed.iter().chain(levels).find(|it| it.0 == *p);
        let of = |x| self.place(lemma, x).map_or(Some(x), |k| fit.terms[k]);
        let open = |all: &Levels| lemma.levels.iter().any(|p| all.iter().all(|it| it.0 != *p));
        let other = open(&first) && !second.is_empty();
        let own = (entry.function.levels.iter()).map(|p| of(p).map_or(zero, |it| it.1));
        let own = Vec::from_iter(own);
        let pairs = Option::from_iter(
        let place = |it: (u32, N)| it.0.wrapping_sub(lemma.first) as usize;
        let Some((head, whole)) = self.lemma_at(lemma, levels) else {
        let Some(shown) = self.and_the_values(lemma, key, fit)? else {
        let sought = |l| terms.level_pairs(l).any(|it| lemma.levels.contains(&it.0));
        let tells = |n| {
        let terms = self.tc.m.terms;
        let terms = self.tc.m.terms;
        let v = self.checked_at(lemma, (part, 0), shown, (&mut notes.terms, &levels))?;
        let value = |(l, hole): (u32, N)| {
        let waiting = Set::from_iter(
        let waits = |&n: &N| {
        let whole = self.or_zero(lemma, &all);
        let zero = self.tc.m.level_nat(0);
        let zero = self.tc.m.level_nat(0);
        levels: &Levels,
        match (term.filter(|&n| tells(n))).and_then(|n| self.type_of(n).some()) {
        match self.bound_in(ty).is_empty() {
        met
        most
        notes
        notes.in_a_type = true;
        notes: &Binds,
        Ok((!costly).then_some(Instance {
        Ok((most.map(|n| self.numeral_term(&n))).map(|n| self.node(n).val))
        Ok(all)
        Ok(Some(shown))
        self.is_in_scope(ty).then_some(())?;
        self.see(bound);
        self.toil(self.terms.len() as u64 / 8);
        self.told_by_types(lemma, shown, &mut notes);
        shown: &[Option<N>],
        shown: &[Option<N>],
        Some(self.read(v, ty))
        Vec::from_iter((levels.iter().copied()).chain(lemma.levels.iter().map(|&p| (p, zero))))
        Vec::new()
        while let Some((a, b)) = todo.pop() {
        while let Some((p, t)) = todo.pop() {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        }))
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
    ) -> Option<Levels> {
    ) -> Option<N> {
    ) -> Option<Val> {
    ) -> Try<Option<Instance>> {
    ) -> Vec<(Levels, bool)> {
    /// `v` is what `by` comes to.
    /// A part of the lemma at these terms, if they have the right types and tell all that it names but for what the look-up finds.
    /// Adds 0 for the levels that are not given.
    /// Adds the variables and levels that the types of the terms tell.
    /// At these terms the power would be computed, and the steps that are left do not pay for it. Inner powers are asked first.
    /// More levels, if with them the lemma's levels agree with those met and, away from the `text`, climb no higher than it does.
    /// of a later one is computed at it.
    /// The fit, with what [`Key::is`] and [`Key::then`] tell. A term that the key's calls do not show is made, and comes into sight.
    /// The greatest `+ n` among the levels of names that the text applies.
    /// The instance, if each variable gets a term of its type.
    /// The lemma and its type at these levels, with 0 for those that are not given.
    /// The levels at like places of a call and of the term that it fits.
    /// The levels at which a premise fits the first term in sight that it can.
    /// The levels of the first instance, and maybe of a second, which is marked.
    /// The powers and shifts among the terms from `from` on whose second argument names a variable, but for those that a match may drop.
    /// The same as a value. The variables before `from` are known to have their types. An earlier one is asked first, since the type
    /// The well-typed instances at a fit: none, one, or a second at other levels.
    /// What fills a `⦃ ⦄` where the call stands. A type that names what the search has bound is asked for only where any term serves.
    /// Whether the case has what the key asks for beside its calls.
    a.iter().copied().zip(b.iter().copied())
    fn an_instance_of(&mut self, ty: Val) -> Option<Val> {
    fn and_the_values(&mut self, lemma: &Lemma, key: &Key, fit: &Fit) -> Try<Option<Way>> {
    fn checked_at(
    fn has_the_type(&mut self, term: Option<N>, v: Val, dom: Val) -> bool {
    fn highest_level(&mut self) -> u64 {
    fn levels_for(
    fn levels_in_texts(&mut self, a: Tm, b: Tm, met: &mut Vec<(Level, Level)>) {
    fn levels_met(&mut self, call: N, term: N) -> Vec<(Level, Level)> {
    fn lowered(&mut self, l: Level, by: u64) -> Option<Level> {
    fn notes_of(&mut self, lemma: &Lemma, shown: &[Option<N>]) -> Binds {
    fn or_zero(&mut self, lemma: &Lemma, levels: &Levels) -> Levels {
    fn settled_by(&mut self, key: &Key, by: N, v: Val) -> Try<Option<Val>> {
    fn shown_by_a_hypothesis(&mut self, lemma: &Lemma, notes: &Binds, known: &Levels) -> Levels {
    fn solved(
    fn told_by_types(&mut self, lemma: &Lemma, shown: &[Option<N>], notes: &mut Binds) {
    fn typed_at(
    fn would_cost_too_much(&mut self, lemma: &Lemma, power: N, values: &[Option<N>]) -> bool {
    Named::Rigid(lemma.first + k as u32)
    pub fn instances_at(&mut self, lemma: &Rc<Lemma>, key: &Key, fit: &Fit) -> Try<Vec<Instance>> {
    pub fn is_due(&mut self, key: &Key, lemma: &Lemma, fit: &Fit) -> bool {
    pub fn part_at(
    pub(super) fn lemma_at(&mut self, lemma: &Lemma, levels: &Levels) -> Option<(P, Val)> {
    pub(super) fn powers_in(&mut self, from: usize) -> Vec<N> {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
//! From a fit to instances: the variables that the key does not show, the levels, and the types.
/// The steps in which to match a variable's type, and to infer a term's type.
const A_LOOK: [u64; 2] = [5_000, 30_000];
fn named(lemma: &Lemma, k: usize) -> Named {
fn pairs<T: Copy>(a: &[T], b: &[T]) -> impl Iterator<Item = (T, T)> {
impl Search<'_, '_, '_> {
type Levels = Vec<(u32, Level)>;
use antt_values::{BitSet, Level, Node, Set, Sort, Tag, Tm, Val};
use crate::matcher::{Binds, Key as Named, Vars};
use crate::omega::kit::Numerals;
use std::rc::Rc;
use super::keys::{Fit, Instance, Key, Lemma, Put, Source};
use super::matching::{Lets, Top, Way};
use super::proof::{Of, P, Pf};
use super::terms::{Code, Head, N};
use super::told::OrBroken;
use super::trail::kept;
use super::{Search, Try};
}
}
}
