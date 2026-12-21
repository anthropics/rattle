





































































                        .all(|it| *it != Entry::Dead)
                        .filter(|_| under > 0 || m.reading.over.len() > mark);
                        .is_some_and(|it| args.get(it.1).is_some_and(|&on| self.is_solved(on))),
                        .iter()
                        .last()
                        .map(|cx| self.entry_at(cx, level))
                        .map_or(1, |it| it.1)
                        .over
                        .over
                        .push((is_let, name.rotate_left(7) ^ u64::from(is_let)));
                        .reading
                        .wrapping_mul(0x9E37_79B9_7F4A_7C15);
                        // (where a let is not given, a blank may stand for its value)
                        _ => (count, x),
                        _ => m.read_afresh(home, stale, ty),
                        Entry::Let => (count, x.filter(gives)),
                        false
                        let new = self.solution_for(id, node, (cx, under), head);
                        self.fill_in(r, new, under, false)
                        Tm(0) => m.folded_reading(&Ren::bare(cx), v, ty),
                        work.push(inner);
                    "a solution names a variable that its place does not give"
                    && !self.row(id).guard
                    && [inner, outer]
                    && let Node::Rec(..) = self.node(whole.tm) =>
                    && let whole = self.own_term(id)
                    && self.solution(id).is_some()
                    (1, (!other).then(|| self.out().var(place.depth - 1 - l)))
                    .then(|| self.out().var(place.depth - 1 - l)),
                    // (for a let the place gives a let)
                    _ => false,
                    false => node,
                    false => self.count(self.common(cx.born, front.born)),
                    false => self.free(t, false),
                    let (stale, home) = (m.row(id).texts.stale, m.home(id));
                    let gives = |&x: &Tm| there(x).is_some_and(|l| self.is_let_at(cx, under, l));
                    let name = m
                    let name = name
                    let named = self.support(id, !by.lenient);
                    let other = l < front.depth && self.entry_at(front, l) == Entry::Let;
                    let other = other && said(self, cx, l) != said(self, front, l);
                    let t = match stale {
                    let there = |x| (cx.depth + under).checked_sub(1 + self.terms.var(x)?);
                    let v = self.later(env, x);
                    let x = x.map(|x| self.fill_in(r, x, under, false));
                    lost.iter().any(|l| named.binary_search(l).is_ok())
                    m.as_found(cx, t, ty)
                    m.reading
                    match self.entry_at(self.row(id).cx, l) {
                    Node::App(f, args) => (self.terms.cases(f))
                    Node::Moved(inner, _) => {
                    Node::Proj(on, _) | Node::ExtApp(on, _) | Node::OutS(on) => self.is_solved(on),
                    open,
                    return false;
                    return self.out().var(cx.depth + under - 1 - level);
                    self.0.row_mut(self.1).busy = false;
                    self.link(list, v, 0)
                    true => place.shared,
                    true => self.written(t, false),
                    true => {
                    || named.any(|x| self.names_open(it, self.at_index(at, x)))
                    }
                    }
                    }
                    };
                "a context that does not extend the blank's"
                );
                .filter(|&l| l < shared && self.entry_at(text.cx, l) == Entry::Let);
                // (of another binder's lets it shares those that have the value and the type of its own)
                // (one binder has two types on two faces)
                1,
                _ => m.without_lets(m.home(id), given),
                _ if lost.is_empty() => false,
                all.push((1, new));
                all.push((count, new));
                assert!(
                assert!(fits, "a blank's node in another context");
                continue;
                false => self.free(text.tm, false),
                fn drop(&mut self) {
                for _ in 0..more {
                if let Node::Blank(id) = self.node(on)
                if let Some(level) = both.into_iter().find_map(is_let) {
                if own != other
                let (both, front) = ([row.head, row.solved()], place.shared.min(cx.depth));
                let (mark, is_let) = (m.reading.over.len(), matches!(m.node(t), Node::Let(..)));
                let (place, row) = (self.place(t), self.row(id));
                let [own, other] = [inner, outer].map(|cx| self.binders_of(cx, level + 1));
                let all = [Vec::from_iter((kept..place.shared).map(given)), all].concat();
                let all = Vec::from_iter(place.runs().map(each));
                let bare = self.without_lets(self.home(id), t);
                let depths = [place.home, place.depth, shared];
                let each = |(l, count, x): (u32, u32, Option<Tm>)| {
                let field = self.out().remake(t, &[whole]);
                let field = self.reduced(field);
                let fits = self.extends(cx, front);
                let folds = folds || row.a_name && self.reading.names_stay;
                let front = self.outer(row.cx, front);
                let given = self.row(id).guard || read.binary_search(&l).is_ok();
                let given = |l| {
                let is_let = |v| own.then(|| self.as_variable(r, v))?;
                let kept = match self.is_made_from(cx, front) {
                let l = self.solved_level(l);
                let ls = self.solved_levels(ls);
                let mut named = match self.terms.rooted(t) {
                let new = given.then(|| level(self, l)).flatten();
                let new = inside(self);
                let new = m.fill_in(r, c, under + more, Some(k) == eliminated);
                let new = x.and_then(|x| self.move_under(x, under, by, done));
                let node = self.node_at(id, kept, place.depth, &all);
                let open = self.solution(id).is_none();
                let own = own && solved && place.is_home() && place.home > 0;
                let own = self.cut(cx.env.list, place.home) == self.home(id).env.list;
                let said = |m: &Self, cx: Cx, l| [m.at_level(cx.env, l), m.type_at(cx, l)];
                let solved = self.solution(id).is_some();
                let t = self.instantiate(inner, with);
                let tm = m.without_lets(it.cx, it.tm);
                let whole = self.in_place_of(on, whole);
                lost.extend((given && new.is_none()).then_some(l));
                lost.extend((x.is_some() && new.is_none()).then_some(l));
                m.class_of(it)
                m.moved_so(t, depths, &entry, [false, lenient], None)
                m.node(new),
                m.reading.over.truncate(mark);
                m.strengthen(At { tm, ..it }, home.depth)
                match solved && !folds {
                new
                Node::Lam(..) | Node::Rec(..) | Node::ExtLam(_) | Node::InS(_)
                none += count;
                None => !by.lenient && lost.iter().any(|l| read.binary_search(l).is_ok()),
                None => self.without_values(list, count),
                plain = false;
                return Val::NONE;
                self.at_levels(t, ls)
                self.blanks.short.insert((id, l));
                self.fill_in(r, field, under, head)
                self.fill_in(r, t, under, head)
                self.is_given_at(id, l)
                self.is_made_from(it.cx, home),
                self.levels_named(bare, home.depth, false)
                self.meter.walk(1);
                self.out().mk(Node::Type(l))
                self.reduced(new)
                self.text_names_open(it, t)
                Some(_) => {
                Some(x) => {
                stale = match self.node(t) {
                t = self.bare(id).0;
                text = self.own_term(id);
                texts.bare.0
                texts.written
                Tm(0) => {
                true => self.written(text.tm, false),
                work.extend(self.terms.children(t));
                {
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
                };
            "a context that does not extend the blank's"
            "a context that does not extend the blank's"
            "a context that is not like the term's"
            "a term names a variable that its context lacks"
            "a term names a variable that its context lacks"
            "a term of another context"
            && !self.terms.children(tm).is_empty() | (self.terms.loose(tm) > 0)
            && !self.terms.hole(tm)
            (
            (!named).then(|| self.node_at(id, kept, if by.loose { 0 } else { by.to + under }, &all))
            (a, b) = (self.part(a, 0), self.part(b, 0));
            (l < home).then(|| (l, next.min(home) - l, (none == 0).then_some(x)))
            (m.row_mut(id).texts.bare, m.reading.but) = (Bare(t), but);
            (row.texts.bare, row.texts.ty) = Default::default();
            (row.texts.finished, row.cost) = (Tm(0), (0, 0));
            (self.at_home(id, it)).expect("a text names a variable that its blank may not read");
            (self.at_home(id, it)).expect("a text names a variable that its blank may not read");
            (self.row_mut(id).texts.ty, self.reading.lasts) = (Bare(t), older);
            (texts.bare, texts.written, texts.stale) = (Bare::default(), Tm(0), old);
            )
            );
            );
            .blank(id, home.depth, cx.depth + under - home.depth, &[])
            .expect("a solution names a variable that its place does not give")
            .expect("a solution names a variable that its place does not give")
            .expect("a variable of the term was given no value")
            .find(|&l| f(l) != Some(l))
            .map(|x| self.out().var(x));
            .rev()
            .unwrap_or(from.min(to));
            // (a let may have the blank's own solution for its value)
            // (a reading that was kept may have written that value by the blank)
            // (of a record, the field alone)
            // (written text names the binder, whatever a face has made of its value)
            0 => it.tm,
            0 => m.moved_so(t, [place.home, 0, 0], &entry, [true, lenient], None),
            0 => {}
            [] => Vec::new(),
            [Tm(0), t] | [t, _] => t,
            [Tm(0), Tm(0)] => self.bare(id).0,
            _ => (by.f)(m, l).map(|it| m.shift(it, under)),
            _ => Given::Nothing,
            _ => heads.then_some(0),
            _ => inside(self),
            _ => {
            _ if heads => {
            _ if l < by.fixed => Some(m.out().var(by.to + under - 1 - l)),
            _ if l >= by.from => Some(m.out().var(by.from + under - 1 - l)),
            _ if let Some(ls) = terms.levels_at(t) => {
            _ if level < self.shared => Given::Shared,
            assert!(
            assert!(live, "a term names what is dead where it goes");
            by => self.shifted(it.tm, by, under),
            by.stamp = stamp;
            depth: prefix + skip,
            done.put(key, new.map_or(u64::MAX, |it| it.0.into()));
            Entry::Let | Entry::Dead
            env,
            f(l).map(|l| m.out().var(to - 1 - l))
            f,
            fixed,
            for (l, count, x) in place.runs() {
            for l in kept..place.shared {
            for l in Vec::from_iter(lost.iter().copied().filter(|l| !named && bound(l))) {
            forms && !m.row(id).guard
            from,
            Given::Nothing => None,
            Given::Shared => Some(self.out().var(place.depth - 1 - level)),
            Given::Term(x) => Some(x),
            home,
            if !alike || told && self.differ(inner.depth, Val::NONE, 1 << 8, |_| [x, y]) {
            if !lets.all(|l| self.is_let_at(cx, under, l) && same(l)) {
            if matches!(self.node(t), Node::Blank(it) if it == id) && self.solution(id).is_some() {
            if named.iter().any(|&l| self.at_level(at, l) == Val::DEAD) {
            if self.terms.hole(t) && seen.insert(t) {
            impl Drop for Busy<'_, '_> {
            known => return (known != u64::MAX).then_some(Tm(known as u32)),
            lenient,
            let (cx, ty, older) = (row.cx, row.ty, self.reading.lasts);
            let (cx, v, ty, given) = (row.cx, row.solved(), row.ty, row.texts.written);
            let (l, none) = (next, nothing(terms, x));
            let (mut all, mut lost) = (Vec::new(), Vec::new());
            let (x, y, class) = (self.part(a, 1), self.part(b, 1), |m: &Self, it| {
            let alike = class(self, a) == class(self, b) || lets(self, a) && lets(self, b);
            let binder = |l| self.cut(cx.born, l + 1) == self.cut(text.cx.born, l + 1);
            let bound = |l: &u32| read.binary_search(l).is_ok() || dead(l);
            let Busy(m, _) = &mut Busy(self, id);
            let but = std::mem::replace(&mut m.reading.but, v);
            let but = std::mem::replace(&mut self.reading.but, self.blanks.value_of(id));
            let dead = |l: &u32| self.row(id).dead().binary_search(l).is_ok();
            let each = |(k, (c, more))| {
            let forms = matches!(
            let id = BlankId(self.aux(head));
            let kept = place.shared.min(by.fixed);
            let kids = Vec::from_iter(terms.kids(t).enumerate().map(each));
            let lets = |m: &Self, it| m.class_of(it) <= Entry::Let;
            let live = named.iter().all(|&l| self.entry_at(to, l) != Entry::Dead);
            let mut lets = (named.map(|x| text.cx.depth - 1 - x))
            let mut read = self.bound_from(self.row(id).cx, kept);
            let mut t = self.without_lets(self.home(id), t);
            let named = match self.solution(id) {
            let named = match self.terms.rooted(text.tm) {
            let named = self.levels_named(it.tm, it.cx.depth, false);
            let named = self.levels_named(t.0, home, false);
            let new = self.over_kids(t, |m, c, more| m.move_under(c, under + more, by, done));
            let old = if texts.bare.0 == Tm(0) {
            let older = m.reading.lasts;
            let place = self.place(t);
            let row = self.row_mut(id);
            let same = |l| l >= cx.depth || value(l) || self.row(id).guard && binder(l);
            let since = m.meter.steps();
            let Some(x) = x else {
            let t = match given {
            let t = self.folded_reading(&Ren::bare(cx), ty, Val::NONE);
            let told = (x.flags() | y.flags()) & (ATOMS | META | SYM) == 0;
            let value = |l| self.at_level(cx.env, l) == self.at_level(text.cx.env, l);
            let without = |m: &mut Self| {
            let young = self.frozen_below()[0] > 0 && !self.is_frozen(id);
            level -= 1;
            list = match x {
            loose,
            m.hold(Held::Read(m.home(id), t, [v, ty]));
            m.out().remake(t, &kids)
            m.reading.lasts = older;
            m.reading.lasts |= m.is_frozen(id);
            m.was_written(id, since);
            new.map(|new| self.reduced(new))
            next += none.max(1);
            Node::App(..) | Node::Proj(..) | Node::ExtApp(..) | Node::OutS(_)
            Node::Blank(id) => {
            Node::Both(..) if head => Some(0),
            Node::Let(..) if head => Some(2),
            Node::Moved(inner, []) => self.fill_in(&Ren::own(Cx::empty(cx.env.lv)), inner, 0, head),
            Node::Moved(inner, with) => {
            Node::Proj(on, _)
            Node::Type(l) => {
            none = 0;
            None => self.entry_at(cx, level) == Entry::Let,
            put(self, t, true)
            read.retain(|l| self.row(id).dead().binary_search(l).is_err());
            rest.extend((count > 0).then_some(x));
            rest.extend((none > 0).then(|| self.out().mk(Node::Nothing(none))));
            rest: if home > prefix { rest } else { &[] },
            return inner.depth >= outer.depth;
            return known;
            return level(self, by.from + under - 1 - x);
            return new;
            return node;
            return self.move_under(t, 0, &by, done);
            return Some(self.shift(t, place.depth.saturating_sub(place.home)));
            return Some(t);
            return t;
            return true;
            return;
            row => self.outer(row.born, row.cx.depth),
            row if row.pruned == 0 => row.cx,
            row.solved(),
            self.blanks.supports.clear();
            self.cut(at.list, self.row(id).cx.depth),
            self.entry_at(self.row(id).cx, level),
            self.extends(cx, home),
            self.extends(to, it.cx),
            self.given_up_met = self.given_up_met.or(self.is_given_up(id).then_some(id));
            self.hold(Held::Read(cx, tm, [row.solved(), row.ty]));
            self.is_made_from(cx, self.row(id).cx),
            self.keep_finished(key, new, self.reading.tried != tried);
            self.meter.walk(1);
            self.node(t),
            self.reading.but = but;
            self.reading.fronts.put(key, 1);
            self.reading.lasts |= self.is_frozen(id);
            self.reading.tried += u32::from(young || self.is_given_up(id));
            self.row(id).cx.depth,
            self.row_mut(id).busy = true;
            self.row_mut(id).taken_apart = true;
            self.row_mut(id).texts.held = true;
            self.strengthen(it, home.depth).or_else(|| without(self))?
            self.terms.fits(it.tm, it.cx.depth + under),
            self.terms.fits(it.tm, it.cx.depth),
            self.terms.fits(t, from) && fixed <= from.min(to),
            self.weaken(it, home)
            shared => {
            shared: prefix.min(home),
            Some((.., Some(x))) => Given::Term(x),
            Some(k) => self.reading.over[self.reading.over.len() - (under - k) as usize].0,
            Some(row.texts.written).filter(|&t| t != Tm(0) && (row.guard || self.terms.hole(t))),
            stamp: 0,
            struct Busy<'a, 'h>(&'a mut Machine<'h>, BlankId);
            terms: self.terms,
            texts.finished = Tm(0);
            to,
            ty.expect("a type names a variable that its blank may not read"),
            unreachable!("this term is no blank")
            unreachable!("this term is no blank")
            unreachable!("this term is no blank")
            unreachable!("this term is no blank")
            {
            |&(it, l): &(&(u32, Option<Tm>), u32)| l < depth && var(it.1) == Some(depth - 1 - l);
            |_: &mut Self, l| Some(given[given.binary_search_by_key(&l, |it| it.0).ok()?].1);
            || self.names_open(it, self.row(id).entry)
            || t.is_some_and(|t| {
            }
            }
            }
            }
            }
            }
            }
            }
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
            })
            });
            };
            };
            };
            };
            };
            };
            };
            };
        !matches!(
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (!named.iter().any(dead)).then_some(t)
        (row.texts.bare, row.texts.written, row.cost) = (Bare::default(), written, (0, 0));
        (row.texts.stale, row.texts.held) = (Tm(0), false);
        (row.ty, row.texts.ty) = (value, Bare::default());
        (self.at_place(id, t, at).some())
        (self.put_in_place(node, it))
        )
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        // (an open blank in it loses an entry only if that has no text without the lets either)
        // (only a term that shares shows that its depth is what it is said to be)
        // (what a let's value computes away is named at the blank's own place alone)
        // (where that cannot be had, this is a copy in what was found for another blank, and computes)
        [from, to, fixed]: [u32; 3],
        [from, to]: [u32; 2],
        [off, lenient]: [bool; 2],
        _ => 0,
        all.extend(place.runs().map(|it| (it.1, it.2)));
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!self.is_frozen(id));
        assert!(at.len() == self.row(id).cx.depth as usize);
        assert!(same, "a context that does not extend the term's");
        assert!(ty.is_some() || !self.place(node).is_home());
        At { tm, cx }
        At { tm, cx }
        at: &[(u32, Option<Tm>)],
        by: &Move<'_, 'h>,
        depth: u32,
        depths: [u32; 3],
        done.clear();
        done: &mut Exact<2>,
        else {
        else {
        f: &dyn Fn(u32) -> Option<u32>,
        f: &Goes<'_, 'h>,
        f: &Goes<'_, 'h>,
        for &(count, x) in at[more..].iter().chain([&(0, Some(Tm(0)))]) {
        for (_, count, x) in place.runs() {
        for id in (0..self.blanks_made()[0]).map(BlankId) {
        given != Tm(0) && matches!(self.node(given), Node::Blank(_))
        id: BlankId,
        if !head || self.infers(new) || computes(self) {
        if !row.texts.held
        if !terms.hole(t) {
        if inner.depth < outer.depth || a == b || self.reading.fronts.get(key) != 0 {
        if kept && let Some(known) = self.finished(key) {
        if kept {
        if let Node::Blank(id) = self.node(t) {
        if let Some((stamp, done)) = kept {
        if let Some(x) = terms.var(t) {
        if new.is_some() || by.stamp == 0 || !terms.hole(t) {
        if place.is_home() {
        if plain {
        if row.texts.bare.0 == Tm(0) {
        if row.texts.seen == now || row.guard || row.busy {
        if row.texts.ty.0 == Tm(0) {
        if self.has_dead(list) {
        if self.has_dead(to.env.list) {
        if self.is_made_from(inner, outer) {
        if self.kind(head) == Kind::Blank {
        if stale {
        if terms.loose(t) <= under && !terms.rooted(t) {
        if text.cx.lets != Val::NONE {
        inner.depth >= outer.depth && self.cut(inner.born, outer.depth) == outer.born
        kept: (u32, &mut Exact<2>),
        kept: Option<(u32, &mut Exact<2>)>,
        let (home, list) = (
        let (id, at) = (BlankId(self.aux(v)), self.place_of(v));
        let (mut a, mut b) = (self.cut(inner.tys, outer.depth), outer.tys);
        let (mut level, mut plain) = (outer.depth, true);
        let (mut seen, mut stale) = (Set::default(), false);
        let (mut text, shared) = (self.finished_term(id), self.place(node).shared);
        let (Node::Blank(id), (1.., ..)) = (self.node(node), self.terms.placing(node)) else {
        let (Node::Blank(id), (prefix, skip, _)) = (self.node(node), self.terms.placing(node))
        let (Node::Blank(id), (prefix, skip, rest)) = (self.node(node), self.terms.placing(node))
        let (Node::Blank(id), place) = (self.node(node), self.place(node)) else {
        let (Node::Blank(id), place) = (self.node(node), self.place(node)) else {
        let (row, at) = (self.row(id), self.home(id).env);
        let (row, now) = (self.row(id), self.blanks.taken);
        let (shared, mut rest, mut none) = (shared + more as u32, Vec::new(), 0);
        let (t, home) = (self.bare(id).0, self.row(id).cx.depth);
        let (terms, cx, folds) = (self.terms, r.home, self.reading.folds);
        let (terms, home, mut next) = (self.terms, self.home, self.shared);
        let (tm, cx) = (self.at_home(id, it), self.row(id).cx);
        let (tm, cx) = (self.bare(id).0, self.home(id));
        let (ty, cx) = (self.bare_type(id).0, self.home(id));
        let (ty, env) = (self.at_home(id, it), self.row(id).cx.env);
        let (v, t) = (
        let all = [&Vec::from_iter(inner), kids].concat();
        let all = Vec::from_iter(place.runs().map(|it| (it.1, it.2.map(|x| f(self, x)))));
        let at = Scope { list, ..at };
        let computes = |m: &Self| {
        let cx = self.home(id);
        let dead = |l| self.row(id).dead().binary_search(l).is_ok();
        let depths = [depth + with.len() as u32, depth, depth];
        let eliminated = match self.node(t) {
        let entry =
        let entry = |l| {
        let fixed = (0..from.min(to))
        let from = self.terms.loose(t);
        let given = self.row(id).texts.written;
        let given = Vec::from_iter(place.terms());
        let head = self.stuck_head(on);
        let heads = matches!(
        let home = self.row(id).cx.depth;
        let home = self.row(id).cx;
        let home = self.row(id).cx;
        let inner = (skip..under.min(skip + prefix))
        let inside = |m: &mut Self| {
        let itself =
        let kept = prefix - under.saturating_sub(skip).min(prefix);
        let kept = terms.weight(t) > 8 || terms.tag(t) == crate::term::tag::BLANK;
        let key = [a.0 | 1, b.0];
        let key = [pair(t.0, by.stamp), pair(by.from, under)];
        let key = [t.0.into(), cx.env.list.0, way, lets.map_or(0, |it| it.1)];
        let lets = self.reading.over.last().filter(|_| under > 0);
        let level = |m: &mut Self, l: u32| match l {
        let loose = off || !self.terms.rooted(t);
        let more = at.iter().zip(shared..).take_while(itself).count();
        let mut all = Vec::from_iter((0..place.shared).map(entry));
        let mut by = Move {
        let mut done = self.reading.memos.pop().unwrap_or_default();
        let mut list = self.root_of(env, place.depth, place.shared);
        let mut work = vec![row.texts.bare.0, row.texts.written, row.texts.finished];
        let named = match self.row(id).dead() {
        let named = self.variables_in(t);
        let new = if let Node::Blank(id) = self.node(t) {
        let new = match self.node(t) {
        let new = self.in_place_of(node, text);
        let new = self.move_under(t, 0, &by, &mut done);
        let new = self.moved_off(t, from, &|m, l| Some(f(m, from - 1 - l)));
        let own = self.blank(id, env);
        let pair = |a: u32, b: u32| u64::from(a) << 32 | u64::from(b);
        let place = self.place(node);
        let place = self.place(node);
        let place = self.place(node);
        let put = |_: &mut Self, l: u32| Some(with[(l - depth) as usize]);
        let put = |m: &mut Self, t, lenient| match place.shared {
        let row = self.row(id);
        let row = self.row(id);
        let row = self.row(id);
        let row = self.row_mut(id);
        let row = self.row_mut(id);
        let same = self.is_made_from(to, it.cx);
        let t =
        let t =
        let t = Bare(self.without_lets(self.home(id), t));
        let t = if it.cx.depth <= home.depth {
        let t = match [self.row(id).texts.finished, self.row(id).texts.written] {
        let terms = self.terms;
        let texts = &mut self.row_mut(id).texts;
        let tm = self.zonk(cx, t);
        let tm = self.zonk(cx, ty);
        let tm = tm.expect("a solution names a variable that its blank may not read");
        let tried = self.reading.tried;
        let ty = self.put_in_place(node, At { tm, cx });
        let value = self.eval_in(
        let value = self.later_in(cx.env, tm);
        let var = |x: Option<Tm>| self.terms.var(x?);
        let way = u64::from(under) << 32 | u64::from(self.count(r.lets)) << 2;
        let way = way | u64::from(folds) << 1 | u64::from(head);
        let way = way | u64::from(self.reading.names_stay) << 63;
        let written = self.at_home(id, it);
        let written = written.expect("a solution names a variable that its blank may not read");
        match done.get(key) {
        match level.checked_sub(cx.depth) {
        match place.gives(level) {
        match self.row(id) {
        match self.runs().find(|it| level < it.0 + it.1) {
        match to.depth - it.cx.depth {
        matches!(self.node(self.terms.head_of(t)), Node::Blank(id) if self.solution(id).is_some())
        move |level| named.has((home - 1 - level) as usize)
        new
        new
        new
        new.expect("a variable of the term was given no value")
        Node::Nothing(levels) => levels,
        Place {
        put(self, t, false).or_else(|| {
        row.texts.finished = Tm(0);
        Scope { list, lv: env.lv }
        self.0
        self.blank_node_under(id, cx, 0)
        self.blanks.supports.clear();
        self.blanks.supports.clear();
        self.cut(cx.born, n)
        self.deeper();
        self.deeper();
        self.depth - self.shared..self.depth
        self.eval_in(at, t.0)
        self.freshen(id);
        self.freshen(id);
        self.give_text(id, it);
        self.hands_on_its_age(id, value);
        self.moved_by(it.tm, [it.cx.depth, depth, depth], &|_, _| None)
        self.moved_by(t, [from, to, fixed], &|m, l| {
        self.moved_by(t, depths, &put)
        self.moved_so(t, [from, 0, 0], f, [true, false], None)
        self.moved_so(t, depths, f, [false, true], Some(kept))
        self.moved_so(t, depths, f, [false; 2], None)
        self.names_open(it, v)
        self.node_at(id, 0, 0, &all)
        self.node_at(id, 0, 0, &Vec::from_iter(at.iter().map(|&x| (1, x))))
        self.node_at(id, 0, depth, &all)
        self.out()
        self.out().blank(BlankId(n), 0, 0, &[])
        self.out().blank(id, kept, skip.max(under) + by, &all)
        self.out().blank(id, shared, depth - shared, &rest)
        self.reading.anywhere.clear();
        self.reading.forget_texts();
        self.reading.memos.push(done);
        self.reading.within.clear();
        self.rest.iter().map_while(move |&x| {
        self.row(id).guard || self.may_read(id, level)
        self.row(id).texts.bare
        self.row(id).texts.ty
        self.row_mut(id).texts.finished = tm;
        self.runs().filter_map(|it| Some((it.0, it.2?)))
        self.set_cell(own, value);
        self.shared == self.home
        self.shift(it.tm, to.depth - it.cx.depth)
        self.solve(id, value, Some(At { tm, cx }));
        self.weaken_under(it, 0, to)
        shared: u32,
        t: Tm,
        t: Tm,
        t: Tm,
        t: Tm,
        texts.seen = now;
        true
        ty.map_or(new, |ty| self.out().mk(Node::The(ty, new)))
        under: u32,
        while a != b {
        while let Some(t) = work.pop().filter(|_| !stale) {
        work.retain(|&t| t != Tm(0));
        written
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
        } else {
        } else {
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
        };
    #[cold]
    #[track_caller]
    #[track_caller]
    ) -> Option<Tm> {
    ) -> Option<Tm> {
    ) -> Option<Tm> {
    ) -> Option<Tm> {
    ) -> Tm {
    // Nodes.
    // Texts.
    /// `Blanks::taken` when these were last looked at
    /// `names_open` of its solution, and of its text: what fills a guard may name more than its value holds, and so may what names it.
    /// `to` that `f` gives. None: it names a level for which there is none, or an open blank in it may come to.
    /// A name for the first `n` binders of the context, whatever has become of them.
    /// A node that is a number for another task, and no blank of this one.
    /// A solution where its node stands. Where it is eliminated it gets its type, unless it was found and computes there.
    /// A spelling has been taken back: all that may have taken it in is written anew.
    /// A term of `r`'s own context, under so many more variables, with all put in that has been solved. No value is read for
    /// A term of depth `from` at depth `to`: the levels below `fixed` stay, and each other level goes to the term of depth
    /// A term under `with.len()` more variables than `depth`, at these terms of that depth, the outermost first.
    /// A text of the blank's context, put where this node of the blank stands.
    /// A text that is put in its place may name that level: a written term may name a let, and what a let computes away.
    /// A text that takes a blank apart which has been solved since names more than its value does: it is read again.
    /// an open blank may stand at a level that goes nowhere; if it comes to name it, its solution cannot be put there
    /// and `f`.
    /// As `moved_by`, to a place whose depth is not in hand.
    /// By more binders, faces, or what is said anew of its entries.
    /// From now on that is how its solution is written.
    /// It was solved by another blank.
    /// it, so that all that was written stays. `head`: it is eliminated.
    /// Its context with nothing dead.
    /// Its node in a context that was made from its own.
    /// Its node with all written out, for each level of its context.
    /// Its solution as it is written at its own place, with all put in.
    /// Its solution, written otherwise.
    /// Its type, written otherwise.
    /// Its value at a place of the blank; none if that is open, and was moved past what the text names.
    /// more as far as a term IS the variable of its level.
    /// names it in a memo that is kept
    /// Of a node that shares nothing, at this depth, with `f` of each term.
    /// Of a term that is being filled in: the variable of this level is a let's.
    /// of the place, if anything is shared; of the blank's context
    /// Solves it by a text.
    /// that, or the bare one, with all put in that had been solved
    /// the depths count only by their difference, so that no blank comes to share anything
    /// The environment that a node denotes in a frame.
    /// the finished term has been noted for the hold (hold.rs)
    /// The first variables of `inner` are those of `outer`, as far as can be seen: faces and solutions may have changed types, and
    /// The head of the applications is the node of a solved blank.
    /// The indices of the levels that are shared.
    /// the level is a let's or is dead, or the blank has lost it
    /// The levels past those that are shared, in runs: the first, how many, and the term for it if there is one.
    /// The node at this depth that shares so many levels, and then gives a term for one level or nothing for some. It shares
    /// The same in one that is like such a context, under so many more variables.
    /// The same node under `by` more variables, past the innermost `under`; `kids` have been moved so.
    /// The same node with what it shares written out, but for what is dead.
    /// The same of a term that stands under so many more variables, which stay innermost.
    /// The same where levels go to levels.
    /// The same, but an open blank may stand at such a level; with a memo that is kept, in which the number names the depths
    /// The term in a context that was made from its own.
    /// The term in a context whose first variables were bound again as those of its own.
    /// The term in the first `depth` variables of its context. None: it names another.
    /// the term that it was given, which may name lets
    /// The term with `f` put for each free variable, by its index; `f` gives terms of the new context.
    /// The text in the blank's context, which may have lost levels since it was written. None: it names one of them.
    /// The text of its solution that names no let.
    /// The text of its solution, in which other solved blanks may stand.
    /// the text of which these are to be read again, so that they name nothing that it did not
    /// The value that a text of the blank's context has where the blank's value `v` stands.
    /// To be looked at.
    /// What a node gives for a level, as a term of its place.
    /// what is dead in either may be anything.
    /// Whether the text of its solution names that level.
    bare: Bare,
    depth: u32,
    f: &'a Goes<'a, 'h>,
    finished: Tm,
    fixed: u32,
    fn freshen(&mut self, id: BlankId) {
    fn home(&self, id: BlankId) -> Cx {
    fn is_given_at(&self, id: BlankId, level: u32) -> bool {
    fn is_let_at(&self, cx: Cx, under: u32, level: u32) -> bool {
    fn move_under(
    fn moved_so(
    fn put_in_place(&mut self, node: Tm, it: At) -> Option<Tm> {
    fn runs(&self) -> impl Iterator<Item = (u32, u32, Option<Tm>)> + use<'h> {
    fn solution_for(&mut self, id: BlankId, node: Tm, (cx, under): (Cx, u32), head: bool) -> Tm {
    from: u32,
    held: bool,
    home: u32,
    lenient: bool,
    loose: bool,
    match terms.node(t) {
    Nothing,
    pub cx: Cx,
    pub fn at_home(&mut self, id: BlankId, it: At) -> Option<Tm> {
    pub fn binders_of(&self, cx: Cx, n: u32) -> Val {
    pub fn blank_at(&mut self, id: BlankId, at: &[Option<Tm>]) -> Tm {
    pub fn blank_node(&mut self, id: BlankId, cx: Cx) -> Tm {
    pub fn blank_node_under(&mut self, id: BlankId, cx: Cx, under: u32) -> Tm {
    pub fn entry_of(&mut self, node: Tm, level: u32) -> Option<Tm> {
    pub fn extends(&mut self, inner: Cx, outer: Cx) -> bool {
    pub fn finished_term(&mut self, id: BlankId) -> At {
    pub fn forget_spellings(&mut self) {
    pub fn gives(&self, level: u32) -> Given {
    pub fn in_place_of(&mut self, node: Tm, it: At) -> Tm {
    pub fn is_made_from(&self, inner: Cx, outer: Cx) -> bool {
    pub fn moved_by(&mut self, t: Tm, depths: [u32; 3], f: &Goes<'_, 'h>) -> Option<Tm> {
    pub fn moved_off(&mut self, t: Tm, from: u32, f: &Goes<'_, 'h>) -> Option<Tm> {
    pub fn moved_with(
    pub fn numbered(&mut self, n: u32) -> Tm {
    pub fn own_term(&mut self, id: BlankId) -> At {
    pub fn place(&self, node: Tm) -> Place<'h> {
    pub fn put_for(&mut self, t: Tm, depth: u32, with: &[Tm]) -> Tm {
    pub fn rebound(&mut self, it: At, to: Cx) -> Tm {
    pub fn renamed(
    pub fn respell(&mut self, id: BlankId, it: At) {
    pub fn retype(&mut self, id: BlankId, it: At) {
    pub fn shared_indices(&self) -> std::ops::Range<u32> {
    pub fn solve_by(&mut self, id: BlankId, it: At) {
    pub fn strengthen(&mut self, it: At, depth: u32) -> Option<Tm> {
    pub fn substitute(&mut self, t: Tm, f: &dyn Fn(&mut Self, u32) -> Tm) -> Tm {
    pub fn terms(&self) -> impl Iterator<Item = (u32, Tm)> + use<'h> {
    pub fn value_in_place_of(&mut self, v: Val, it: At) -> Val {
    pub fn weaken(&mut self, it: At, to: Cx) -> Tm {
    pub fn weaken_under(&mut self, it: At, under: u32, to: Cx) -> Tm {
    pub shared: u32,
    pub tm: Tm,
    pub(crate) fn at_place(&mut self, id: BlankId, t: Bare, at: Scope) -> Val {
    pub(crate) fn bare(&mut self, id: BlankId) -> Bare {
    pub(crate) fn bare_type(&mut self, id: BlankId) -> Bare {
    pub(crate) fn fill_in(&mut self, r: &Ren, t: Tm, under: u32, head: bool) -> Tm {
    pub(crate) fn give_text(&mut self, id: BlankId, it: At) -> Tm {
    pub(crate) fn is_an_alias(&self, id: BlankId) -> bool {
    pub(crate) fn is_home(&self) -> bool {
    pub(crate) fn is_solved(&self, t: Tm) -> bool {
    pub(crate) fn mark_taken_apart(&mut self, on: Val) {
    pub(crate) fn may_name(&mut self, id: BlankId) -> impl Fn(u32) -> bool + use<> {
    pub(crate) fn may_read(&self, id: BlankId, level: u32) -> bool {
    pub(crate) fn node_at(
    pub(crate) fn node_weakened(&mut self, node: Tm, by: u32, under: u32, kids: &[Tm]) -> Tm {
    pub(crate) fn place_in(&mut self, env: Env, node: Tm) -> Scope {
    pub(crate) fn sharing(&mut self, node: Tm, depth: u32, f: impl Fn(&mut Self, Tm) -> Tm) -> Tm {
    pub(crate) fn solution_names_open(&mut self, it: Option<(BlankId, u32)>, id: BlankId) -> bool {
    pub(crate) fn text(self) -> Tm {
    pub(crate) fn written_out(&mut self, node: Tm) -> Tm {
    rest: &'h [Tm],
    seen: u32,
    Shared,
    stale: Tm,
    stamp: u32,
    Term(Tm),
    terms: &'h Terms,
    to: u32,
    ty: Bare,
    written: Tm,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! a level for which the place gives nothing. Nodes are made and taken apart here alone, and so are the texts of blanks kept.
//! A node shares a level only if the place's variable of that level IS the entry; and no text that is put at a place may name
//! A text belongs to the context in which it was written, and goes to another by a map on levels alone. A blank's node is such a
//! map too, from the blank's context to its place: the first levels go to themselves, and each other to a term or to nothing.
/// A node, as it counts now that its blank may have lost levels.
/// A term with the context in which it stands.
/// A text of a blank's context that names no let, and so may be put at any place.
/// For how many levels a child of a node gives nothing.
/// From one depth to another: the levels below `fixed` stay, and the others go to terms of the new depth, or nowhere.
/// Of a blank, in its context as it is now; 0 until they are there.
/// What a place gives for a level of the blank's context.
fn nothing(terms: &Terms, t: Tm) -> u32 {
impl Bare {
impl<'h> Machine<'h> {
impl<'h> Place<'h> {
pub enum Given {
pub struct At {
pub struct Place<'h> {
pub(crate) struct Bare(Tm);
pub(crate) struct Texts {
struct Move<'a, 'h> {
type Goes<'a, 'h> = dyn Fn(&mut Machine<'h>, u32) -> Option<Tm> + 'a;
use crate::hash::Set;
use crate::hold::Held;
use crate::machine::{Exact, Machine};
use crate::read::Ren;
use crate::scope::{Cx, Entry, Scope};
use crate::term::{BlankId, Node, Terms, Tm};
use crate::value::*;
}
}
}
}
}
}
}
}
}
