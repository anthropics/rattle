



































                            _ => None,
                            let t = self.show_tm(cx, it.terms[p]);
                            say.push((Hovered::Node(e), Shows::Term(t, Some(ty))));
                            Some([Some(ty), Some(body)]) => Some(m.out().mk(Node::The(ty, body))),
                        (&mut prefix.head, rounds.is_empty())
                        (levels.all, open) = (*found, Some(not));
                        _ => unreachable!("it has a type"),
                        Const::Data(d, sort) => Node::Data(d, sort, ls),
                        Const::Def(d) => Node::Def(d, ls),
                        Const::Record(r) => Node::Record(r, ls),
                        continue;
                        filled.push(self.filling(*cx, at, BlankOrigin::Written, None, t))
                        filled.push(self.filling(*cx, at, origin, None, t))
                        if term {
                        let both = both.map(|it| it.map(|t| done.get(&t).copied().flatten()));
                        let both = el.items.withdrawn.get(&m.terms.def(part)?.0)?.1;
                        let ty = self.m.eval_with(it.scope, &values[..p], slot.dom);
                        let ty = self.show(cx, ty);
                        Node::Interval | Node::CofSort | Node::PrfSort(_)
                        say.extend(typed.then_some((Hovered::Node(e), Shows::Checked(ty))));
                        self.fillings_of_a_name(*cx, (e, t, left_out), &mut filled)
                        self.m.node(slot.dom),
                        Some(match both {
                        }
                        })
                    &Noted::LeftOut(at, origin, t) => {
                    &Noted::ReadAs(e, t, left_out) => {
                    &Noted::Written(at, t) => {
                    (met, lost) = (met || its != Some(part), lost || its.is_none());
                    );
                    _ => {}
                    all.push((slot.at, name, Ok(self.m.zonk(cx.k, t))));
                    binder,
                    break;
                    break;
                    by_result: false,
                    con: head,
                    continue;
                    field: binder,
                    head,
                    hovers.push(Hover { at, is, copy: 0 });
                    if let (Head::Const(_, _, levels, _), true) =
                    if typed || term {
                    into.push(self.filling(cx, at, BlankOrigin::Written, None, t));
                    its.or(Some(part))
                    let (at, is) = (Hovered::Node(e), Shows::Goal(self.show(*cx, ty)));
                    let (At::Text(e) | At::Blank(e), false) = (slot.is, sorted) else {
                    let (typed, term) = (inside(self, Hovered::Node(e)), around(self, e));
                    let at = self.tree.at(e);
                    let f = self.m.reference(match what {
                    let its = done.get(&part).copied().or_else(|| {
                    let ls = first.scope.lv.levels();
                    let sorted = matches!(
                    Noted::Round(it) => self.fillings_of(*cx, it, &mut filled),
                    return;
                    Some(self.m.out().app(f, &first.terms[..first.silent]))
                    types.push(self.m.eval_with(it.scope, &values[..p], slot.dom));
                    whole = true;
                    {
                    }
                    }
                    }
                    }
                    }
                    });
                    })?;
                    };
                && self.wording
                &Noted::Broken(of) if of == number => break,
                &Noted::Used(of) if of == number => {
                (!lost).then_some(if met { new } else { t })
                (Head::Const(what, ..), Some(first)) => {
                (Head::Term(out, _), _) => Some(out.tm),
                (implicit, skeleton) = self.place(skeleton);
                *at = Hovered::LabelOf(e);
                .is_none_or(|it| covers(it, el.place_hovered(at)))
                .within
                [&data.names[..], &data.sorts[sort as usize].names].concat()
                _ => (At::Found, self.tree.at(of)),
                _ => continue,
                _ => matches!(it.1, Noted::Plain(..) | Noted::Bound(_)),
                _ => None,
                _ => {}
                applied,
                at,
                At::Blank(e) => {
                At::Instance(name) => (name, true),
                At::Omitted(name) => (name, false),
                binder: binder(self.m.name(&it.name), it.instance),
                by_name,
                by_result: false,
                continue;
                continue;
                dom,
                false => BlankOrigin::Implicit {
                for (p, slot) in it.slots.iter().enumerate() {
                head: Thing::Item(g),
                hovers.extend(said.drain(..).map(|(at, is)| Hover { at, is, copy }));
                if asking.iter().any(|&it| covers(self.tree.at(e), it)) {
                if implicit.is_none() {
                if let (At::Omitted(name), true) | (At::Instance(name), false) = (slot.is, braces) {
                if let Node::Interval | Node::CofSort | Node::PrfSort(_) = self.m.node(slot.dom) {
                is,
                lacks: None,
                let (mut met, mut lost) = (false, false);
                let (t, ty) = (self.show_tm(cx, t), ty.some().map(|ty| self.show(cx, ty)));
                let copy = self.ambient(*cx).copy;
                let data = self.m.data(d);
                let implicit;
                let new = el.m.rewrite(t, &mut |m, part, _| {
                let star = self.mk(Node::Star);
                let ty = self.m.former(ty);
                let values = self.passed_in(cx, first);
                let values = self.passed_in(cx, it);
                match it {
                Noted::Refused(it, found, not) if it.head == number => {
                Noted::Round(it) if it.head == number => rounds.push(&**it),
                Noted::Typed(_, _, ty) => self.uncounted(|el| el.first_open(ty)) == Some(None),
                return self.hover_node(cx, e, Shows::Checked, tm, self.m.universe_at(l));
                say.push((at, how(self.show(cx, ty))))
                say.push((Hovered::Binder(x), Shows::Bound(self.show_tm(cx, star))));
                say.push((Hovered::Node(e), Shows::Term(t, ty)));
                say.push((Hovered::Token(at), Shows::Name(self.show(cx, ty))));
                self.fillings_of(*cx, it, &mut filled);
                self.past_leading(first.scope, ty, &values[..first.silent])
                Some((ArgKind::Explicit(e), upto)) => (At::Text(e), upto),
                true => BlankOrigin::Field {
                was,
                {}
                }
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
                },
                },
            &Noted::Bound(x) if inside(self, Hovered::Binder(x)) => {
            &Noted::Head(e, prefix) => self.of_a_head((cx, e, prefix), first, &all[1..], say),
            &Noted::Label(at, ty) if inside(self, Hovered::Token(at)) => {
            &Noted::Term(e, t, ty) if around(self, e) => {
            &Noted::Typed(at, how, ty) if inside(self, at) => {
            &p,
            (c.open, c.left_out.0) = (open.clone(), open.clone());
            (Head::Const(_, ty, ..), Some(first)) => {
            (Head::Const(Const::Con(_) | Const::Short(_) | Const::PathCon(_), ..), _) => None,
            (Head::Term(_, ty), _) => Some(ty),
            *ty = self.with_its_names(*what, *ty);
            _ => (NONE, &mut []),
            _ => (self.head_and_args(e).0, false),
            _ => None,
            _ => return ty,
            _ => return,
            _ => self.type_unapplied(cx, prefix, open),
            _ => {}
            _ if !typed => return,
            all.drain(from..all.len() - 1);
            all.push((x, dom));
            asked
            at,
            cod = rest;
            cod,
            cod: c.cod,
            cod: c.cod,
            con: c.con.is_some(),
            con: c.con.is_some(),
            con: true,
            Const::Data(d, sort) => {
            Const::Record(r) => self.m.record(r).names.to_vec(),
            done.insert(t, written.flatten());
            el.looks.passes(antt_tree::looks::Door::ForAReader);
            false => say.push((Hovered::Head(h), Shows::Name(self.show(cx, ty)))),
            false if matches!(prefix.thing, Thing::Decl(d) if self.being_compiled(cx, d).is_some()) =>
            for (p, slot) in it.slots.iter().enumerate().skip(it.silent) {
            for (slot, t) in it.slots.iter().zip(it.terms) {
            head,
            head,
            head: NONE,
            Hovered::Binder(x) => self.tree[x].at,
            Hovered::Node(e) | Hovered::Head(e) | Hovered::LabelOf(e) => self.tree.at(e),
            Hovered::Token(at) | Hovered::Formula(at) => at,
            if let &Noted::Goal(e, ty) = it {
            if let (Noted::Refused(it, ..), Some(_)) = (it, self.mode.asked.fillings)
            if let (Some(e), Some((_, Noted::Plain(at, _)))) = (of, all.last_mut()) {
            if self.mode.asked.fillings.is_some() {
            if self.unless_it_stops(work).is_some() {
            into.push(self.filling(cx, at, origin, Some(it.of), t));
            into.push(self.filling(cx, self.tree.at(e), origin, Some(e), t));
            last = self.m.eval_with(it.scope, &values, it.cod);
            Leading::Blocks(_) => Some(self.block_parameter(cx, k, p.at).ok()?.0.val),
            Leading::ParamsOf(of) => Some(self.m.params(of).get(k)),
            Leading::Passed(of) => Some(self.m.part(of, k)),
            Leading::Shown(of) => Some(self.m.part(of, k)).filter(|&it| it != Val::STAR),
            Leading::Stated(..) => None,
            let (by_name, applied, was) = (false, false, None);
            let (head, binder) = (it.thing, binder(name, instance));
            let (head, terms) = it.terms();
            let (is, at) = match arg.map(|it| (it.kind, it.upto)) {
            let (name, instance) = match slot.is {
            let (record, k) = (self.m.outer_id(r.0).1, k as u32);
            let (values, mut skeleton) = (self.passed_in(cx, it), it.skeleton);
            let arg = (slots.len().checked_sub(silent)).map(|k| self.tree[args][k]);
            let at = if it.con { self.tree.at(it.of) } else { slot.at };
            let it = stands.map_or(Noted::Broken(head), |()| it);
            let Noted::Round(it) = it else { continue };
            let origin = BlankOrigin::Implicit {
            let origin = match it.con {
            let put = |t: &mut Tm| done.get(t).map_or(Some(*t), |it| *it).map(|it| *t = it);
            let shown = t.map(|t| Shows::Term(self.show_tm(cx, t), Some(self.show(cx, ty))));
            let stands = terms.iter_mut().try_for_each(put);
            let t = match (prefix.head, rounds.first()) {
            let work = |el: &mut Self| el.worked_out(k as u32, &all[k..], &mut said);
            let written = self.unless_it_stops(|el| {
            levels,
            match it {
            Node::Pi(_, cod) => Some(cod),
            None,
            Noted::Plain(at, it) => say.push((*at, it.clone())),
            Noted::Round(it) => (it.head, &mut it.terms),
            Noted::Round(it) => {
            Noted::Term(_, t, _)
            of,
            of,
            of,
            of,
            origin,
            read,
            return cx;
            return NONE;
            return None;
            return;
            return;
            return;
            return;
            return;
            return;
            said.clear();
            say.extend(shown.map(|it| (Hovered::Node(h), it)));
            scope,
            scope: c.scope,
            scope: c.scope,
            Scope::empty(Lenv::new(levels.all, cx.k.held())),
            self.noted(cx, it());
            self.noted(cx, Noted::Goal(e, ty));
            self.noted(cx, Noted::Plain(at, Shows::Field { record, k, given }));
            self.noted(cx, Noted::Term(e, tm, ty));
            self.noted(cx, Noted::Term(e, tm, Val::NONE));
            self.noted(cx, Noted::Typed(Hovered::Node(e), how, ty));
            self.told.head = Some(self.noted(cx, Noted::Head(e, prefix)));
            self.told.hovers.push((cx, it));
            self.told.refused_hovers = (from, these);
            self.tree[e],
            silent,
            silent,
            silent: 0,
            skeleton,
            skeleton,
            skeleton: 0,
            slots,
            slots,
            slots,
            slots.push(Slot {
            Sort::Cof => Sortless::Cofibrations,
            Sort::Interval => Sortless::Interval,
            Sort::Kan(l) => {
            Sort::Pre => Sortless::Pretype,
            Sort::Proof => Sortless::Proofs,
            term,
            terms,
            terms: [&vec![Tm(0); silent], fields].concat(),
            terms: vec![star; slots.len()],
            Text::Lam(..) | Text::Elim { subject: None, .. } | Text::Unfold(..)
            Text::Section(h, _) => (h, true),
            these.retain(|it| match it.1 {
            thing,
            thing: c.head,
            thing: c.head,
            true => {}
            true if h != e => say.push((Hovered::Node(h), Shows::Synthesized(self.show(cx, ty)))),
            ty = rest;
            ty,
            values,
            values: self.calls.values[c.base..][..c.len].to_vec(),
            values: Vec::new(),
            View::Call(d, ..) | View::Rigid(d, ..) => (Table::Def, d.0, 0),
            View::Data(d, sort, ..) => (Table::Data, d.0, sort),
            View::Record(r, ..) => (Table::Record, r.0, 0),
            work(el)
            {
            | Noted::LeftOut(_, _, t) => (NONE, std::slice::from_mut(t)),
            | Noted::ReadAs(_, t, _)
            | Noted::Written(_, t)
            }
            }
            }
            }
            }
            }
            }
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
            };
            };
            };
            };
            };
        !binds && self.place(goal.ahead).0.is_some()
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (all.into_iter().rev()).fold(ty, |t, (x, dom)| self.m.out().pi(x, dom, t))
        (c, slots, terms): (&Call, Vec<Slot>, Vec<Tm>),
        (cx, e, mut prefix): (Cx, TmId, Prefix),
        (cx, of): (Cx, TmId),
        (cx, of, head): (Cx, TmId, u32),
        (e, t, left_out): (TmId, Tm, usize),
        (hovers, filled)
        (leading, skeleton): (Option<Leading>, u32),
        (scope, all): (Scope, Val),
        (thing, skeleton, mut cod): (Thing, u32, Tm),
        );
        );
        // (each body names earlier ones alone, and a term comes after its parts: so a part is gone through once)
        all
        at: Place,
        cx: Cx,
        cx: Cx,
        done.map_err(|it| self.looks.felt(crate::limit_of(it))).ok()
        else {
        fields: &[Tm],
        Filled {
        for (_, it) in later {
        for (cx, it) in &all {
        for (cx, it) in std::mem::take(&mut self.told.hovers) {
        for (cx, mut it) in all {
        for (it, &t) in all.iter().skip(given).flatten().zip(&args[given..]) {
        for (k, (cx, it)) in all.iter().enumerate() {
        for (slot, &t) in it.slots.iter().zip(&it.terms) {
        for it in rounds {
        for t in todo {
        if !self.mode.hovers {
        if !self.mode.hovers {
        if !self.nothing_open() {
        if !typed && !term {
        if (self.looks).parts_are_wanted(Ref(table, self.m.outer_id(id).1), sort) {
        if *at != from || before.len() <= these.len() {
        if all.is_empty() {
        if all.len() > from {
        if let (true, Some(r)) = (self.mode.hovers, r) {
        if let Head::Const(what, ty, ..) = &mut prefix.head {
        if let Some(open) = open {
        if projects || section || h == e || !whole {
        if self.ambient(cx).again != 0 {
        if self.mode.hovers {
        if self.mode.hovers {
        if self.mode.hovers {
        if sort == Sort::Pre {
        if term {
        into: &mut Vec<Filled>,
        it.terms.iter().zip(&it.values).map(each).collect()
        later: &[(Cx, Noted)],
        let (all, args) = (&self.looks.row(g).telescope, spine(self.m.terms, t).1);
        let (args, mut values) = (self.head_and_args(of).1, self.m.parts(all).to_vec());
        let (asked, head) = (self.mode.asked, self.tree.at(h));
        let (at, before) = &self.told.refused_hovers;
        let (bodies, some) = (todo.len(), !gone.is_empty());
        let (cx, asked) = (all[0].0, self.mode.asked);
        let (h, section) = match self.tree[e] {
        let (levels, star) = (self.instance(c).levels(), self.mk(Node::Star));
        let (mut hovers, mut filled, mut said) = (Vec::new(), Vec::new(), Vec::new());
        let (mut rounds, mut whole, mut open) = (Vec::new(), false, None);
        let (mut types, mut last) = (Vec::new(), ty);
        let (silent, mut slots) = (values.len() - fields.len(), Vec::new());
        let (table, id, sort) = match self.m.view(head) {
        let (Text::Global(g, _) | Text::FromOutside(g)) = self.tree[e] else {
        let (Text::Var(_)
        let all = &mut self.told.hovers;
        let all = std::mem::take(&mut self.told.hovers);
        let around = |el: &Self, e| (asked.terms_over).is_some_and(|it| covers(el.tree.at(e), it));
        let asked = self.mode.asked.fillings.expect("asked");
        let binds = matches!(
        let copy = self.told.copies;
        let done = antt_values::view::for_a_reader(self, |el| el.m, work);
        let each = |(&t, &v)| if t == Tm(0) { v } else { self.later(cx, t) };
        let each = |k| match leading {
        let form = self.lifts.for_a_form;
        let given = args.len().saturating_sub(left_out);
        let gone = self.items.withdrawn.sorted();
        let head = self.m.open(ty);
        let Head::Const(_, ty, levels, leading) = p.head else {
        let inside = |el: &Self, at| {
        let it = Noted::Plain(Hovered::Node(e), Shows::Sortless(sortless));
        let it = Round {
        let it = Round {
        let it = Round {
        let left_out = |it: &&Slot| matches!(it.is, At::Omitted(_) | At::Instance(_));
        let levels = self.instance(&mut c).levels();
        let mut all = std::mem::take(&mut self.told.refused_hovers.1);
        let mut all = Vec::new();
        let mut all = Vec::new();
        let mut c = self.call(
        let mut done: Map<Tm, Option<Tm>> = Map::default();
        let mut these = self.told.hovers.split_off(from);
        let mut todo = Vec::from_iter(gone.iter().filter_map(|it| it.1.1).flatten());
        let n = self.how_many(Some(leading));
        let names = match what {
        let operator = self.tree.marks(e).has(Marks::OPERATOR);
        let past = |t, _| match self.m.node(t) {
        let projects = matches!(self.tree[h], Text::Proj(..) | Text::ProjN(..)) && !operator;
        let read = at.start <= asked.end && asked.start <= at.end;
        let scope = Scope::empty(Lenv::new(levels, cx.k.held()));
        let silent = self.how_many(leading);
        let slots = Vec::from_iter(all.iter().filter(left_out).copied());
        let Some(ty) = ty else { return };
        let sortless = match sort {
        let t = if read { t } else { self.mk(Node::Star) };
        let term = h != e && !operator && asked.terms_over.is_some_and(|it| covers(head, it));
        let term = self.show_tm(cx, t);
        let terms = all.iter_mut().flat_map(|it| &*it.1.terms().1);
        let text = values.iter().try_fold(ty, past)?;
        let ty = match (prefix.head, rounds.first()) {
        let typed = operator || asked.within.is_none_or(|it| covers(it, head));
        let types = types.into_iter().chain([last]).map(|ty| self.show(cx, ty));
        let values = (0..n).map(each).collect::<Option<Vec<_>>>()?;
        let work = |el: &mut Self| {
        match &all[0].1 {
        match at {
        match projects {
        match self {
        number: u32,
        of: Option<TmId>,
        origin: BlankOrigin,
        say.push((Hovered::Head(h), Shows::AtItsUse(types.collect())));
        say: &mut Vec<(Hovered, Shows)>,
        self.hover(cx, || Noted::Typed(at, Shows::Name, ty));
        self.lifts.for_a_form = form;
        self.make_all_levels(&mut c);
        self.noted(cx, it);
        self.noted(cx, Noted::Refused(Box::new(it), levels, c.open.clone()));
        self.noted(cx, Noted::Round(Box::new(it)));
        self.noted(cx, Noted::Round(Box::new(it)));
        self.past_leading(scope, ty, &values)
        self.told.copies += 1;
        self.told.hovers.len() as u32 - 1
        self.told.hovers.push((cx, it));
        self.with_ambient(cx, |it| it.copy = copy)
        Some(self.m.eval_with(scope, values, text))
        t: Tm,
        todo.extend(terms.filter(|t| some && **t != Tm(0)));
        todo[bodies..].sort_unstable_by_key(|t| t.0);
        values.push(Val::STAR);
        while let (Node::Pi(dom, rest), Some(&x)) = (self.m.node(ty), names.get(all.len())) {
        while let Node::Pi(dom, rest) = self.m.node(cod) {
        | Text::Con(_)
        | Text::Derived { .. }
        | Text::FromOutside(_)
        | Text::Global(..)
        | Text::OwnCon(..)
        | Text::Proj(..)
        | Text::ProjN(..)) = self.tree[h]
        | Text::Sibling(_)
        | Text::Where(_)
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    ) -> Filled {
    ) {
    ) {
    ) {
    ) {
    /// `how`: `Shows::Checked` or `Shows::Synthesized`.
    /// A constructor `of` a chain, as a round of its own. `all`: the values of its parameters, then anything for its fields.
    /// a label, with the type of its value
    /// a name that a tactic has read as this term, whose last so many arguments the text leaves out
    /// A note that cannot be worked out is passed over. `asking`: the places whose goals are told.
    /// A λ that the text does not write stands around `e`, which has its type beneath.
    /// Adds the notes kept from a dropped try, with withdrawn definitions written out. A note that names one with no body tells nothing more.
    /// an argument in a declaration's own types
    /// Each argument in braces, or else in `⦃ ⦄`, that a whole call leaves out, with what was found for it.
    /// how many places lead, and the skeleton after them
    /// Of the fields noted since `from`, on the way to one, that one counts; `of`: the projection.
    /// the application that it heads is refused: the level arguments so far, and which of them are not known
    /// the application that it heads is whole
    /// the head of that number is applied to something that is no function
    /// The head of the application that is applied next.
    /// The head whose round it is, and its terms.
    /// The text beneath is one more reading of a clause.
    /// The type of a constant at what leads, where no round tells its levels. `open`: those that a refused round had not found.
    /// The type of a declared type, with its binders as they are declared.
    /// The values of the arguments, where `terms` has them.
    /// What one note comes to. `all`: the notes from this one on.
    /// What was noted since `from` is told if the run ends here, as far as nothing in it is given up.
    /// Work for a reader, whose steps are not the run's. Nothing, if it meets a limit.
    Bound(Var),
    Broken(u32),
    cod: Tm,
    con: bool,
    fn filling(
    fn fillings_of(&mut self, cx: Cx, it: &Round, into: &mut Vec<Filled>) {
    fn fillings_of_a_name(
    fn noted(&mut self, cx: Cx, it: Noted) -> u32 {
    fn of_a_head(
    fn passed_in(&mut self, cx: Cx, it: &Round) -> Vec<Val> {
    fn past_leading(&mut self, scope: Scope, ty: Tm, values: &[Val]) -> Option<Val> {
    fn place_hovered(&self, at: Hovered) -> Place {
    fn terms(&mut self) -> (u32, &mut [Tm]) {
    fn type_unapplied(&mut self, cx: Cx, p: Prefix, open: Option<&BitSet>) -> Option<Val> {
    fn with_its_names(&mut self, what: Const, mut ty: Tm) -> Tm {
    fn worked_out(&mut self, first: u32, all: &[(Cx, Noted)], say: &mut Vec<(Hovered, Shows)>) {
    Goal(TmId, Val),
    Head(TmId, Prefix),
    head: u32,
    Label(Place, Val),
    LeftOut(Place, BlankOrigin, Tm),
    of: TmId,
    outer.start <= inner.start && inner.end <= outer.end
    Plain(Hovered, Shows),
    pub fn hover(&mut self, cx: Cx, it: impl FnOnce() -> Noted) {
    pub fn hover_field(&mut self, cx: Cx, at: Hovered, r: Option<RecId>, k: usize, given: bool) {
    pub fn hover_head(&mut self, cx: Cx, e: TmId, prefix: Prefix) {
    pub fn hover_link(
    pub fn hover_name(&mut self, cx: Cx, at: Hovered, ty: Val) {
    pub fn hover_node(&mut self, cx: Cx, e: TmId, how: fn(Shown) -> Shows, tm: Tm, ty: Val) {
    pub fn hover_refused(&mut self, (cx, of, head): (Cx, TmId, u32), c: &mut Call, all: &[Slot]) {
    pub fn hover_round(
    pub fn hover_type(&mut self, cx: Cx, e: TmId, tm: Tm, sort: Sort) {
    pub fn in_a_copy(&mut self, cx: Cx) -> Cx {
    pub fn inserts_before(&self, e: TmId, goal: crate::Goal) -> bool {
    pub fn keep_hovers_aside(&mut self, from: usize) {
    pub fn note_the_goal(&mut self, cx: Cx, e: TmId, ty: Val) {
    pub fn omitted_in_calls(&mut self, braces: bool) -> Vec<(Place, Name, Result<Tm, BlankId>)> {
    pub fn the_last_field_counts(&mut self, from: usize, of: Option<TmId>) {
    pub fn uncounted<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
    pub(crate) fn hovers_worked_out(&mut self, asking: &[Place]) -> (Vec<Hover>, Vec<Filled>) {
    pub(crate) fn takes_the_hovers_kept_aside(&mut self) {
    ReadAs(TmId, Tm, usize),
    Refused(Box<Round>, Levels, BitSet),
    Round(Box<Round>),
    scope: Scope,
    silent: usize,
    skeleton: u32,
    slots: Vec<Slot>,
    Term(TmId, Tm, Val),
    terms: Vec<Tm>,
    thing: Thing,
    Typed(Hovered, fn(Shown) -> Shows, Val),
    Used(u32),
    values: Vec<Val>,
    Written(Place, Tm),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
//! A run takes notes, and looks no further than at a goal's head as it stands. The notes are worked out when the group
//! ends, beside its meter, so that no verdict hangs on the editor.
//! What an editor is told: types at nodes, names and binders, fields at labels, and what was filled in.
/// A constant or term at as many arguments as its type shows places.
/// no head is noted
fn covers(outer: Place, inner: Place) -> bool {
impl El<'_, '_> {
impl Noted {
pub const NONE: u32 = u32::MAX;
pub enum Noted {
pub struct Round {
use antt_tree::finding::parts::Sortless;
use antt_tree::finding::{BlankOrigin, Shown, Thing};
use antt_tree::ids::{Ref, Table};
use antt_tree::made::{Filled, Hover, Hovered, Shows};
use antt_tree::Place;
use antt_tree::syntax::{ArgKind, Marks, Tm as Text, TmId, Var};
use antt_values::data::spine;
use antt_values::hash::Map;
use antt_values::{BitSet, BlankId, Lenv, Levels, Name, Node, RecId, Scope, Tm, Val, View};
use crate::call::{Const, Head, Leading, Prefix, binder};
use crate::fit::{At, Call, Slot};
use crate::{Cx, El, Sort};
}
}
}
}
}
