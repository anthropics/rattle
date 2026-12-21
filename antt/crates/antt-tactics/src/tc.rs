











































































































                    .then(|| vec![("part", Part::Word("value"))])
                    .withholds(l)
                    Some(outside(p).map_or(p, |k| declared + k))
                "the type that this term is checked against still has unknowns; state it",
                "went-by-what-is-known",
                && let to = self.m.solved_level(to)
                && self.m.level_is_open(p)
                && self.m.terms.level_pairs(to).all(|it| it.0 != p)
                && self.m.terms.mentions(t, cx.depth - 1 - l, cx.depth - l)
                (self.m.terms.atom(l), t.map(|t| self.m.node(t)))
                (self.what_is_open("type", ty)).or_else(|| self.what_is_open("value", value));
                .chain(level)
                .collect(),
                .into_iter()
                // (a text that waited goes into the term as it is written)
                0 => (*t)?,
                _ => return ty,
                _ => with_levels(self.m, (*t)?, &|p| {
                at,
                continue;
                goal = less;
                it.push(("of", Part::Entry(l)));
                let (v, cx) = (self.m.eval_in(self.cx.env, t), self.cx);
                let written = matches!(it.1, For::Check | For::Recursion | For::Guard);
                Part::Row(it)
                return None;
                self.around
                self.m.solve(it.0, v, written.then_some(At { tm: t, cx }));
                self.m.solve_level(p, to);
                self.matcher.refused.insert(goal);
                self.tree.at(text),
                Some(outside(p).map_or(p, |k| FIRST_BLANK + k))
                vec![("open", Part::List(open))],
                View::Sub(a, ..) => ty = a,
                }),
            && !(self.stands.tried || self.stands.in_a_try || self.read_by_others())
            && !self.follows().any(F::A_READING)
            && self.has_the_last_word()
            && self.m.open_blanks() == [0; 2];
            && std::mem::take(&mut self.m.reads_empty_types)
            (!m.conv_ty(cx.depth as usize, its, bare)).then_some(())?;
            (m.entry_at(cx, l) == antt_values::Entry::Var).then_some(())?;
            (marks.take(64).zip(0..)).fold(0, |all, (it, k)| all | u64::from(marked(it)) << k)
            );
            );
            *t = with_levels(self.m, *t, &|p| {
            .back([left + units, aside, whole, done.saturating_sub(units)]);
            .collect()
            .iter()
            .map(|it| it.and_then(|_| all.next()))
            .meter
            .roots
            [("part", Part::Word(part))]
            _ => return false,
            antt_values::limit::limit(antt_values::Limit::Body)
            antt_values::limit::limit(antt_values::Limit::Body)
            antt_values::limit::limit(antt_values::Limit::Ids)
            Err("TypeMismatch")
            Err((self.without_words()).unwrap_or_else(|| crate::task::broke_off(self, ceiling)))
            Err(p) => p >= FIRST_BLANK + levels,
            f
            false => !self.looks.is_an_axiom(self.m.outer_id(d.0).1),
            found.push((!self.m.terms.has_blank(l)).then(|| self.mk(Node::Type(l))));
            goal = m.out().pi(Name(0), of, goal);
            if found.roots == [None] {
            if let (None, Some(t)) = (self.m.solution(it.0), t) {
            if let (Some((p, 0)), Some(Node::Type(to))) =
            if let Some(less) = m.moved_by(goal, [l + 1, l, l], &|_, _| None) {
            it.push(("entry", Part::Clipped(Part::Text(entry).into(), 60)));
            let (at, code) = (
            let (outer, of) = (m.outer(cx, l), m.type_at(cx, l));
            let (ty, value) = (self.m.type_at(self.cx, l), self.m.value_at(self.cx, l));
            let asked = self.written_down(&[Some(goal)]);
            let due = self.for_words(due);
            let fields = Machine::with_terms_for_nothing(self, |tc| tc.m, fields);
            let fields = |tc: &mut Self| tc.for_an_editor(fields);
            let found =
            let found = self.around.look_up(&asked)?;
            let found = self.read_in(&found)[0]?;
            let its = beneath(m, its);
            let its = m.type_at(cx, l);
            let l = self.m.solved_level(l);
            let marked = |it: &Option<Implicit>| it.as_ref().is_some_and(|it| it.instance);
            let marks = row.iter().flat_map(|&it| &looks.row(it).telescope);
            let of = m.quote(outer, of);
            let row = looks.row_of(of(self.m.outer_id(item).1));
            let t = match open {
            let v = tc.m.solution(b)?;
            let withheld = || {
            match m.view(ty) {
            named.push(l);
            None
            None => self.check_what_is_made(self.cx, t, self.goal),
            Ok(())
            Ok(b) => b.0 as usize >= self.open.len(),
            open.extend(found.or_else(withheld).map(|mut it| {
            return due(self);
            return Err(No::in_words(at, code).about(open));
            return Err(No::new(Kind::CannotInfer, Class::Kept, "", self.at));
            return None;
            return Ok(());
            return;
            self.ends_for_a_type();
            self.hovered = fields.map(|it| (code, it));
            self.left_out.set(due);
            self.m.out().app(f, args)
            self.m.type_at(cx, l) == Val::NONE
            self.matcher.cut_short.set(true);
            self.note(
            self.notes.truncate(notes);
            self.stands.follows.0 &= !Follows::A_WORD;
            self.stands.follows.0 |= Follows::A_WORD;
            self.unsettled.remove(k)
            self.unsettled[k].clone()
            self.went_by(at, vec![Part::Row(it)]);
            Some(holds) => holds.then_some(()).ok_or("TypeMismatch"),
            Some(Record | RecordPart) => Kernel::Record,
            Some(Rigid | Call | Op) => Kernel::Def,
            Some(self.m.eval_in(here.env, found))
            Some(w.term(self.m, t))
            std::panic::resume_unwind(it)
            tc.looks.passes(antt_tree::looks::Door::ForAReader);
            tc.m.first_open(v).is_none().then(|| tc.m.quote(tc.cx, v))
            true => self.m.unfolds(d, self.cx.held()),
            ty = m.force(ty);
            work(tc)
            {
            || closes.is_some_and(|it| self.is_a_statement(self.cx, it))
            || self.leaves_out_a_try())
            || self.m.entries(s).any(|it| it.0 < self.cx.depth)
            || self.puts_off_a_try()
            }
            }
            }
            }
            }
            }));
            });
            };
            };
        !(self.met_a_bound || self.matcher.cut_short.get())
        !(self.stands.follows.any(F::A_SOLUTION)
        !self.is_brief() && self.has_the_last_word() || self.advice
        &mut self,
        &mut self,
        &mut self,
        (!self.asks_nothing_new || self.looked_up.contains_key(&goal)).then_some(())?;
        (level, self.m.var(level as usize, ty))
        (m.outer(cx, n).env == here.env && m.first_open(ty).is_none()).then_some(())?;
        (self.entries.get(level as usize)).is_none_or(|it| it.ty.is_some())
        (self.is_sealed(d).then(|| self.m.terms.def(head)).flatten()).map(|it| it.0)
        (self.m).every_open_in_term(stated, &mut Default::default(), &mut open);
        (self.m.data_id(s.data), s.sort)
        (self.m.meter).back([left + units, aside, whole, done]);
        (self.matcher.spared_less).update(|was| was || done.is_none());
        (self.solver).unify(self.m, self.looks, self.cx, ty, [a, b])
        (self.stands.tried || self.stands.in_a_try) && !self.advice
        (self.stretch).map_or(count, |[asked, usual]| count.saturating_mul(asked) / usual)
        (self.stretch).map_or(steps, |[asked, usual]| steps.saturating_mul(usual) / asked)
        )
        // (if `ask` unwinds, `Machine::stopped` puts the flag back)
        ask: impl FnOnce(&mut Machine<'h>) -> Result<T, antt_values::limit::No>,
        blanks: &[(BlankId, For)],
        ceiling: u64,
        cx: Cx,
        done
        done
        done.ok()
        done.unwrap_or_else(|it| std::panic::resume_unwind(it))
        done.unwrap_or_else(|| {
        done?
        false
        Follows(self.stands.follows.0 | self.around.follows().0)
        for &l in levels {
        for (&l, t) in levels.iter().zip(back.iter().skip(blanks.len())) {
        for (it, &t) in blanks.iter().zip(&back) {
        for l in (n..cx.depth).rev() {
        for l in n.max(self.entered)..cx.depth {
        for l in self.reach.clone() {
        for t in all.iter_mut().filter(|_| open > 0) {
        if !(self.may_be_passed_over() || self.left_out.get()) {
        if !open.is_empty() {
        if !self.around.hands_the_hypotheses() {
        if !self.is_brief() {
        if (first.max(self.cx.depth)..cx.depth).any(untyped) {
        if args.is_empty() {
        if done.is_none() {
        if gives_up {
        if let Some(mut it) = self.what_is_open("type", ty) {
        if let Some(open) = open.into_iter().find(own) {
        if p >= antt_tree::call::NAMED_LEVELS {
        if self.around.begins_anew(self.m.meter.steps()) {
        if self.around.hovers() {
        if std::mem::replace(&mut self.told_what_is_open, true) {
        it
        it
        it.downcast_ref() == Some(&antt_values::Limit::Nesting)
        it.map_err(|no| no.0)
        last: bool,
        leaves
        let (began, ceiling) = (self.steps(), self.ceiling);
        let (cut, done) = (self.met_a_bound, self.within(steps, work));
        let (declared, open) = self.outside;
        let (item, looks) = (self.m.aux(head), self.looks);
        let (m, here) = (&mut *self.m, self.of_the_call);
        let (mut goal, mut named) = (m.quote(cx, ty), Vec::new());
        let (mut w, mut nodes, (declared, open)) = (Writer::default(), Vec::new(), self.outside);
        let (path, equal) = (self.path(constant), self.path_type(family, term, by));
        let (stated, (_, levels)) = (self.m.quote(self.cx, ty), self.outside);
        let (steps, doing, notes) = (self.for_a_step(steps), self.doing.clone(), self.notes.len());
        let (table, id) = self.m.outer_id(item);
        let (text, blanks, levels) = if last {
        let (units, [left, aside, whole, done]) = (self.more(steps) * UNITS, self.m.meter.apart());
        let (units, [left, aside, whole, done]) = (self.more(steps) * UNITS, self.m.meter.apart());
        let [family, constant] = [family, term].map(|t| self.m.shift(t, 1));
        let args = Vec::from_iter(named.iter().rev().map(|&l| self.m.value_at(cx, l)));
        let asked = closed.then(|| self.written_down(&[Some(t)]));
        let back = self.read_in(&back).into_iter();
        let back = Vec::from_iter(back.map(|t| Some(self.at_levels(t?, levels))));
        let bare = beneath(m, ty);
        let beneath = |m: &mut Machine, mut ty| loop {
        let closed = self.m.open_blanks() == [0; 2];
        let done = antt_values::view::for_a_reader(self, |tc| tc.m, work);
        let done = not_too_deep(self, |tc| tc, |tc| tc.within(steps, work));
        let done = self.a_look(steps, work);
        let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| work(self)));
        let done = up_to(self, &|tc| tc, (ceiling, true), work);
        let family = self.m.quote(self.cx, ty);
        let first = cx.depth.saturating_sub(self.m.terms.loose(t));
        let found = found?;
        let found = self.looked_up.get(&goal).copied().unwrap_or_else(|| {
        let found = self.written_down(&found);
        let head = self.m.terms.head_of(u);
        let it = (self.solver).blank(self.m, self.looks, (self.cx, ty), at, true);
        let it = ask(self.m);
        let it = self.check(cx, t, ty);
        let kept = || No::new(Kind::CannotInfer, Class::Kept, "", self.at);
        let known = |tc: &mut Self, b| {
        let leaves = self.stands.unread
        let level = level.map(|p| ("lacks", Part::Level(p)));
        let level = RIGID + self.rigid - 1;
        let level = self.first_open(self.cx, v)?.err();
        let levels = self.m.levels(levels);
        let looks = self.looks;
        let marks = *self.brackets.entry(item).or_insert_with(|| {
        let may = self.tries_again && !self.stands.follows.any(more);
        let more = !(Follows::THE_HOST | Follows::A_WORD | Follows::MORE_STEPS);
        let more = self.stands.follows.any(Follows::MORE_STEPS);
        let mut all = all.into_iter();
        let mut all = self.m.terms_from(&terms.nodes, &roots).expect("terms");
        let mut found = Vec::from_iter(blanks.iter().map(|it| known(self, it.0)));
        let mut open = Vec::new();
        let mut open = Vec::new();
        let n = here.depth;
        let Node::Sub(_, _, u) = self.m.node(ty) else {
        let of = match self.m.kind_of(head) {
        let outer = self.m.reads_empty_types;
        let outer = std::mem::replace(&mut self.spells, true);
        let outer = std::mem::take(&mut self.m.reads_empty_types);
        let outside = |p: u32| p.checked_sub(declared).filter(|k| *k < open);
        let outside = |p: u32| p.checked_sub(FIRST_BLANK).filter(|k| *k < open);
        let own = |it: &Result<BlankId, u32>| match *it {
        let p = self.first_pattern + j;
        let refused = self.matcher.refused.contains(&goal);
        let root = |t: &Option<Tm>| {
        let roots = terms.iter().map(root).collect();
        let roots = Vec::from_iter(terms.roots.iter().flatten().copied());
        let Some(back) = self.around.settle(text, &found, last) else {
        let Some(k) = self.unsettled.iter().position(|it| it.0 == entry.text) else {
        let stated = self.written_down(&[Some(stated)]);
        let steps = steps.min(MORE - self.allowed);
        let t = if closed { self.m.zonk(self.cx, t) } else { t };
        let table = [ids::Table::Def, ids::Table::Data, ids::Table::Record][usize::from(table)];
        let term = self.around.check(text, &stated).ok_or_else(kept)?;
        let term = self.read_in(&term)[0].expect("a term");
        let ty = self.m.declared_type(d);
        let units = self.more(steps).saturating_mul(UNITS);
        let untyped = |l| {
        let wanted = self.around.advises();
        let work = |tc: &mut Self| {
        level < self.of_the_call.depth && self.around.has_a_value_to_come(level)
        levels: &[Level],
        marks >> k & 1 == 1
        match asked.and_then(|it| self.around.holds(&it)) {
        match self.is_sealed(d) {
        matches!(self.m.view(ty), View::Data(d, ..) if d == self.m.con_ref(c).data)
        may && !(self.puts_off_a_try() || self.leaves_out_a_try() || self.follows().any(more))
        more
        Ok(())
        Ok(term)
        p
        RIGID + self.rigid
        self
        self.advice
        self.advice
        self.allowed += steps;
        self.around.has_a_hole()
        self.as_measured((self.m.meter.spent() + self.m.meter.tolls()) / UNITS)
        self.as_measured(self.m.meter.left() / UNITS) < self.room() / 10 * 9
        self.as_measured(self.m.meter.spent() / UNITS)
        self.asked.push((text, term, ty));
        self.ceiling
        self.ceiling = ceiling.saturating_add(self.steps() - began);
        self.ceiling = self.ceiling.saturating_add(steps);
        self.ceiling = self.ceiling.saturating_add(steps);
        self.ceiling.saturating_sub(self.charged())
        self.doing = doing;
        self.dropped.push((text, term, ty));
        self.ends_for_a_type();
        self.follows() == Follows::default()
        self.is_brief()
        self.left_out.update(|was| was || more);
        self.left_out.update(|was| was || self.is_brief());
        self.look_ups
        self.look_ups += 1;
        self.looked_up.insert(goal, found);
        self.looks.field_is_hidden(self.m.outer_id(r.0).1, k)
        self.looks.looks_through(self.m.outer_id(r.0).1, k, None)
        self.looks.name_of(ids::Ref(table, id))
        self.m
        self.m.has_met_an_empty_type()
        self.m.held_by(s) != antt_values::Held::NONE
        self.m.is_made_from(self.cx, self.m.row(b).cx)
        self.m.is_sealed(d)
        self.m.meter.tick(steps * UNITS);
        self.m.meter.tick(units);
        self.m.out().mk(node)
        self.m.out().var(0)
        self.m.out().var(cx.depth - 1 - level)
        self.m.reads_empty_types &= self.spells;
        self.m.reads_empty_types = outer;
        self.m.reads_empty_types = outer;
        self.m.reference(Node::Def(d, levels))
        self.matcher.cut_short.update(|was| was || refused);
        self.met_a_bound = cut;
        self.needs_the_hypotheses();
        self.notes.push((at, code, fields));
        self.origins.push((it.0, vec![("at", Part::Place(at))]));
        self.pattern_bounds.iter().any(|it| it.0 == p)
        self.refused = Some(Box::new(no.clone()));
        self.replaced.push((text, path, equal));
        self.rests.push((text, ty));
        self.rigid += 1;
        self.settled(text, &blanks, &levels, last)
        self.solver.give_units(self.m, self.looks);
        self.spells = outer;
        self.stands.follows.0 &= !Follows::THE_HOST;
        self.stands.follows.any(Follows::A_SOLUTION) || self.around.bars_the_hypotheses()
        self.stands.follows.any(Follows::A_WORD)
        self.stands.signature || self.stands.abbrev
        self.tells_what_is_open_in_reach(at);
        self.tries_again
        self.typed(cx, t)?;
        self.typed(self.cx, t)?;
        self.typing(cx, t, |m| m.check_in(cx, t, ty))
        self.typing(cx, t, |m| m.infer_in(cx, t))
        self.typing(cx, t, |m| m.sort_in(cx, t))
        self.unadvised.update(|it| it || !self.advice);
        self.unadvised.update(|it| it || wanted && !self.advice);
        self.unchecked |= leaves;
        self.went_by(at, open);
        Some(
        Some(looks.row(looks.row_of(Kernel::Def(self.m.outer_id(d.0).1))?))
        Some(self.local_names[self.locals.iter().position(|&it| it == d)?])
        Some(self.m.apps(found, args))
        Some(self.m.def_id(self.looks.built_in(whole)?))
        Some(self.refused.take()?.with("@untold", Part::Flag(true)))
        steps
        steps.min(self.room() - self.room().div_ceil(16))
        t: Tm,
        tc(holder).m.narrow(units),
        tc(holder).m.widen(narrowed, result)
        tc(holder).matcher.other_roads.on,
        tc(holder).notes.truncate(notes);
        tc(holder).refused = refused;
        terms
        Terms { nodes, roots }
        text: TmId,
        use antt_values::Kind::{Call, Op, Record, RecordPart, Rigid};
        use Follows as F;
        w.finish(&mut nodes);
        wanted && self.advice
        within(self, |tc| tc, steps, work)
        work: impl FnOnce(&mut Self) -> Res<T>,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        } else {
        } else {
        })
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
    #[must_use]
    (steps, whole): (u64, bool),
    ) -> Res {
    ) -> Res<T> {
    ) -> Result<T, &'static str> {
    );
    // Items. Each look records its read.
    // Steps.
    // Terms and types.
    // The text.
    // Unknowns, for a tactic whose match solves an entry's blanks.
    /// [`crate::Code::tries_again`]
    /// [`crate::Code::tries_again`]
    /// [`Tc::within`], leaving `met_a_bound` as it was.
    /// `NONE` in a shape that states its type
    /// `rw` seeks the places of its last equation: no search follows that may need what this one passes by
    /// A blank of this type in the call's context.
    /// A count, raised as far as the call asks; of a number of [`Tc::steps`], what the work really took.
    /// a data type whose derived definitions were wanted, and were refused when it was declared
    /// A definition of the prelude by its whole name.
    /// A last attempt chooses no value by a count: nothing was cut short, or the call has to close this goal, which is a statement.
    /// a last try was left out, since the call is brief or has a second course to come
    /// A look that chooses nothing: broken off, it bars no last attempt.
    /// a look-up that has not been made yet finds nothing
    /// A second course is to come, where such a try is due. That course makes it, unless the goal fails or the core has moved.
    /// A step that the call can do without: it is broken off at [`Tc::for_a_step`], or where it nests too deep.
    /// a step was broken off at a bound
    /// A term that was read and does not stand in what the tactic gives.
    /// A term that was read, and for which another stands: the kernel is asked whether the two are equal, as they are written.
    /// A variable that stands in no context: a pattern's, or what stands for a proof to be found.
    /// Adds so many to [`Tc::steps`].
    /// advice was wanted, and is left to another run
    /// and an earlier run has given the refusal
    /// and is no work of the call's.
    /// another term to try asks [`Tc::check_the_proof`] in place of this.
    /// As `dropped`, unless the term stands in the tactic's answer.
    /// as given, or else by default
    /// Asks for the run that seeks advice, unless this is it. Whether it is.
    /// by a round of `simp` over its goal
    /// Compares at `ty`, or as types, and solves what that forces. Whether it has held; what is solved stays solved.
    /// Counts work of the tactic's own.
    /// empty type apart by how they are written. To the kernel they are equal.
    /// Ends the task if it is to be made again with more types.
    /// Ends the task if the hypotheses were not handed over: the call is then made again with them. To be called before they are read.
    /// first, that is met and told.
    /// for an editor: see `Around::was_read_as`
    /// For words alone: a no of this run may be gone past untold.
    /// From here on any two elements of an empty type are equal, if that is new, may matter, and a no would stand.
    /// Gives each open blank whose type has one element that element.
    /// how many level parameters the declaration has, and how many levels are open outside the call
    /// How many look-ups the call has made.
    /// If a part waits for what is open outside the call, the call gives no term.
    /// in [`Tc::by_spelling`]
    /// In a second course: the steps that the call asks for, and the default. [`Tc::steps`] then counts fewer steps by that ratio, so each
    /// In a signature, or in the body of an `abbrev`.
    /// It asks for fewer steps than the default. Then the tries that come last, and seldom serve, are left out.
    /// It is not brief, no second course or reading follows, and nothing is open for which the call may yet wait.
    /// It names no variable that was bound at no type (`NONE`).
    /// more of the call's dimensions.
    /// None where `cx` has since bound a variable of that type, has bound a let, a dimension or a face that the type names, or assumes
    /// Notes a listed term of this type, if something in the type is open.
    /// Notes the call's refusal. It stands if the work for its words meets the call's ceiling or nests too deep; a limit of the run ends the task.
    /// Notes, once, the hypotheses that are passed over because something in them is open.
    /// Nothing at all follows a no.
    /// Of a sealed constant, the definition that holds its body.
    /// Of a term that is to be a type.
    /// of definitions and records, which of their first arguments stand in `⦃ ⦄`
    /// of each entry
    /// share of steps goes further.
    /// Something is open around the call, for which it may come to wait.
    /// The call asks for fewer steps, or the run's limit comes first, by more than a tenth.
    /// the call begins with `only`, and some variable stands around it
    /// The call is the text's own, and nothing follows its no. What is known without asking is looked at first.
    /// The call's author could not write this field.
    /// The call's term is built under one more variable for each rest, which is the term given: shift what was made before by one.
    /// The ceiling and the allowances that are running move out by these steps, up to [`MORE`] in a call; the limit stays. By how many.
    /// The ceiling and the limit move out by these steps, which were taken in vain.
    /// The checks in the entry that waited for its blanks are run by the core; the blanks that stand for them are solved by
    /// the count of steps at which the nearest ceiling stands that is the call's, or that it has set
    /// the definitions of the declaration in hand: `where`-bound functions and what a block shares
    /// the depth to which the call has gone under its goal's binders before it took its list
    /// the entries at blanks, by their texts and first numbers
    /// the first level parameter that is no parameter of the declaration, nor open outside
    /// The kernel's typing, in `cx`. `Err`: the kind of its refusal.
    /// The level of the next variable that `rigid` makes.
    /// the levels of the hypotheses, in their order; a tactic adds those of the goal's binders that it enters.
    /// The no of the tactic that is called next is the call's. It counts only of a tactic that goes by the hypotheses.
    /// the number by which an answer names each of their blanks
    /// The parameter that stands for a lemma's level number `j` while it is matched.
    /// The record opens this field for the call's author.
    /// The refusal for whose words the work was broken off.
    /// The same as `check`, by the kernel's rule also in [`Tc::by_spelling`].
    /// The same for a tactic that has cut its reach down to what the goal names.
    /// the same, also while one tactic works for another under binders
    /// the same, were there no `only`
    /// The same, where such a try is due; the refusal tells of it.
    /// The step count at which the call is stopped.
    /// The steps that are left under that ceiling. A call that sizes or leaves out a try goes by this; if the run's limit comes
    /// The text is to be checked against `ty`, or the goal, after the task.
    /// The text, checked now against `ty`. The core puts the term to the kernel, so it need not stand in what the tactic gives.
    /// The variable of this level is a `let` whose value is, or holds, a hole or a term that waits.
    /// The variable of this level, as a term of `cx`.
    /// the variables of the text, each with its level
    /// the whole call, and the tactic's name in it
    /// The whole name of a definition, data type or record.
    /// The work of the whole call, which is refused if it takes more steps than `ceiling`.
    /// this run seeks advice
    /// those that have not been settled for the last time
    /// To be read after [`Tc::needs_the_hypotheses`].
    /// what [`Tc::allows_more`] has allowed
    /// What [`Tc::spend`] adds to [`Tc::steps`], rounded down.
    /// What `work` gives if [`Tc::check`], [`Tc::infer`] and [`Tc::sort`] compare terms as the task does, which tells two elements of an
    /// What `work` gives within so many steps. It may be broken off anywhere, so it must solve nothing.
    /// What a ceiling is held against: the steps, and what the meter charges to allowances alone.
    /// What a step may take that the call can do without: a sixteenth of the room is kept, so that it can still go on or tell its refusal.
    /// What an editor shows at the tactic's name.
    /// What fills an omitted `⦃x⦄` of type `ty` in `cx`, which extends the call's context (s4 §4.11a).
    /// what is dropped unless it stands in what the tactic gives
    /// what is open outside the call: the first blanks
    /// what is told if a rest is refused
    /// what it is deciding, as a form, for a call that breaks off
    /// What may follow a no, as things stand now.
    /// what the other blanks of the task stand for, for words
    /// what they give. `last`: one that still waits is refused.
    /// where the call stands
    /// Whether a no of this run may be the one that is told. Unlike `is_the_last_run`, it doesn't ask for another run.
    /// Whether advice that takes more tries is sought in this run. If it is wanted and this is not the run, another run is asked for.
    /// Whether argument `k` of this head, one of the first 64, stands in `⦃ ⦄`.
    /// Whether it assumes a symbol, or something of the call's own dimensions.
    /// Whether such a try is due. In a brief call none is, but it is asked for the words of a no that is told.
    /// Whether the blank stands in the context in hand, or in a front of it.
    /// Whether the check of the proof may be left to the kernel; a yes is noted. If the kernel refuses, that stands, so a tactic that has
    /// Whether the constructor is of the declaration of this type, which is in head form.
    /// Whether the entry of this level was handed over. If not, nothing names it, and its type has no term and equals no other.
    /// Whether the term is a proof of the call's goal. The kernel itself is asked, if nothing is open: its check may be long,
    /// Whether this parameter of a pattern has a least value.
    /// Whether this run is the one that seeks advice.
    /// Work whose steps are not the call's. Nothing, if it meets a limit.
    At, BlankId, ConId, Cx, DataId, DefId, FIRST_BLANK, Level, Machine, Name, Node, RecId, Sort,
    done
    done
    done.unwrap_or_else(|it| {
    fn ends_for_a_type(&self) {
    fn read_in(&mut self, terms: &Terms) -> Vec<Option<Tm>> {
    fn typed(&self, cx: Cx, t: Tm) -> Result<(), &'static str> {
    fn typing<T>(
    fn went_by(&mut self, at: Place, open: Vec<Part>) {
    fn what_is_open(&mut self, part: &'static str, v: Val) -> Option<Fields> {
    holder: &mut S,
    holder: &mut S,
    holder: &mut S,
    if !whole {
    if done.is_none() {
    let (around, narrowed) = (tc(holder).ceiling, tc(holder).m.narrow(u64::MAX));
    let (around, now) = (tc(holder).ceiling, tc(holder).charged());
    let (doing, notes) = (tc(holder).doing.clone(), tc(holder).notes.len());
    let (narrowed, roads) = (
    let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
    let done = tc(holder).m.widen(narrowed, result);
    let done = up_to(holder, &tc, (steps, false), work);
    let gives_up = result.as_ref().err().is_some_and(too_deep);
    let refused = tc(holder).refused.take();
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| work(holder)));
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| work(holder)));
    let roads = tc(holder).matcher.other_roads.on;
    let too_deep = |it: &Box<dyn std::any::Any + Send>| {
    let units = tc(holder).more(steps).saturating_mul(UNITS);
    pub at: Place,
    pub bound: &'a [(antt_tree::syntax::Var, Option<u32>)],
    pub by_its_list_alone: bool,
    pub cx: Cx,
    pub doing: Part,
    pub entered: u32,
    pub entries: &'a [antt_tree::call::Entry],
    pub first_pattern: u32,
    pub fn a_later_step<T>(&mut self, steps: u64, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
    pub fn a_look<T>(&mut self, steps: u64, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
    pub fn a_no_stands(&self) -> bool {
    pub fn advises(&self) -> bool {
    pub fn allows_more(&mut self, steps: u64) -> u64 {
    pub fn app(&mut self, f: Tm, args: &[Tm]) -> Tm {
    pub fn as_measured(&self, steps: u64) -> u64 {
    pub fn assumes_of_the_call(&self, s: antt_values::Subst) -> bool {
    pub fn blank(&mut self, ty: Val, at: Place) -> (BlankId, Tm, Val) {
    pub fn builds(&self, c: ConId, ty: Val) -> bool {
    pub fn built_in(&mut self, whole: &str) -> Option<DefId> {
    pub fn by_spelling<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> T {
    pub fn ceiling(&self) -> u64 {
    pub fn check(&mut self, cx: Cx, t: Tm, ty: Val) -> Result<(), &'static str> {
    pub fn check_the_proof(&mut self, t: Tm) -> Result<(), &'static str> {
    pub fn check_what_is_made(&mut self, cx: Cx, t: Tm, ty: Val) -> Result<(), &'static str> {
    pub fn checked(&mut self, text: TmId, ty: Val) -> Res<Tm> {
    pub fn def(&mut self, d: DefId, levels: &[Level]) -> Tm {
    pub fn dropped(&mut self, text: TmId, term: Tm, ty: Val) {
    pub fn dropped_unless_kept(&mut self, text: TmId, term: Tm, ty: Val) {
    pub fn field_hidden(&self, r: RecId, k: u32) -> bool {
    pub fn follows(&self) -> Follows {
    pub fn for_a_step(&self, steps: u64) -> u64 {
    pub fn give_units(&mut self) {
    pub fn gives_back(&mut self, steps: u64) {
    pub fn hands_the_call_on(&mut self) -> &mut Self {
    pub fn has_a_bound(&self, p: u32) -> bool {
    pub fn has_a_hole(&self) -> bool {
    pub fn has_a_value_to_come(&self, level: u32) -> bool {
    pub fn has_less_room(&self) -> bool {
    pub fn has_refused(&mut self, no: &No) {
    pub fn has_the_last_word(&self) -> bool {
    pub fn holder(&mut self, d: DefId) -> Option<DefId> {
    pub fn hover(&mut self, code: &'static str, fields: impl FnOnce(&mut Self) -> Fields) {
    pub fn in_brackets(&mut self, head: Val, k: usize) -> bool {
    pub fn in_sight(&self, level: u32) -> bool {
    pub fn infer(&mut self, cx: Cx, t: Tm) -> Result<Val, &'static str> {
    pub fn is_brief(&self) -> bool {
    pub fn is_of_the_call(&self, b: BlankId) -> bool {
    pub fn is_sealed(&mut self, d: DefId) -> bool {
    pub fn is_the_last_run(&self) -> bool {
    pub fn is_told(&self) -> bool {
    pub fn leaves_out_a_try(&self) -> bool {
    pub fn leaves_the_check(&mut self) -> bool {
    pub fn local_name(&self, d: DefId) -> Option<&'a str> {
    pub fn look_up(&mut self, cx: Cx, ty: Val) -> Option<Val> {
    pub fn look_ups(&self) -> u64 {
    pub fn looks_through(&self, r: RecId, k: u32) -> bool {
    pub fn may_answer_last(&mut self, closes: Option<Val>) -> bool {
    pub fn may_be_passed_over(&self) -> bool {
    pub fn may_try_again(&self) -> bool {
    pub fn may_wait(&self) -> bool {
    pub fn mk(&mut self, node: Node<'_>) -> Tm {
    pub fn more(&self, count: u64) -> u64 {
    pub fn name_of(&self, item: u32) -> &'a str {
    pub fn needs_the_hypotheses(&self) {
    pub fn next_rigid(&self) -> u32 {
    pub fn note(&mut self, at: Place, code: &'static str, fields: Fields) {
    pub fn pattern_level(&self, j: u32) -> u32 {
    pub fn puts_off_a_try(&self) -> bool {
    pub fn read_by_others(&self) -> bool {
    pub fn replaced(&mut self, text: TmId, [term, by]: [Tm; 2], ty: Val) {
    pub fn rest(&mut self, text: TmId, ty: Option<Val>) -> Tm {
    pub fn rigid(&mut self, ty: Val) -> (u32, Val) {
    pub fn room(&self) -> u64 {
    pub fn row_of_def(&self, d: DefId) -> Option<&'a Row> {
    pub fn seeks_advice(&self) -> bool {
    pub fn settle(&mut self, entry: &crate::list::Opened, last: bool) -> Res {
    pub fn sort(&mut self, cx: Cx, t: Tm) -> Result<Sort, &'static str> {
    pub fn sort_id(&mut self, s: ids::Sort) -> (DataId, u32) {
    pub fn spend(&mut self, steps: u64) {
    pub fn spend_as_measured(&mut self, steps: u64) {
    pub fn steps(&self) -> u64 {
    pub fn tells_of_an_open_entry(&mut self, at: Place, entry: TmId, ty: Val) {
    pub fn tells_what_is_open(&mut self, at: Place) {
    pub fn tells_what_is_open_in_reach(&mut self, at: Place) {
    pub fn to_spare_work<T>(&mut self, steps: u64, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
    pub fn tries_again(&self) -> bool {
    pub fn turns_to_eta(&mut self) -> bool {
    pub fn under_the_ceiling<T>(
    pub fn unfolds_here(&mut self, d: DefId) -> bool {
    pub fn unify(&mut self, ty: Option<Val>, a: Val, b: Val) -> bool {
    pub fn unless_brief(&mut self, due: impl FnOnce(&mut Self) -> bool) -> bool {
    pub fn var(&mut self, cx: Cx, level: u32) -> Tm {
    pub fn within<T>(&mut self, steps: u64, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
    pub goal: Val,
    pub is_refused: bool,
    pub later: Vec<(antt_tree::call::Remark, (Place, &'static str, Fields))>,
    pub local_names: Vec<&'a str>,
    pub local_rows: &'a [antt_tree::call::Local],
    pub locals: Vec<DefId>,
    pub looks: &'a dyn Looks,
    pub m: &'a mut Machine<'h>,
    pub matcher: crate::matcher::State,
    pub met_a_bound: bool,
    pub name_at: Place,
    pub names: Vec<Name>,
    pub notes: Vec<(Place, &'static str, Fields)>,
    pub numbers: Vec<(BlankId, u32)>,
    pub open: &'a [antt_tree::call::Open],
    pub options: Vec<u64>,
    pub outside: (u32, u32),
    pub placed: &'a [(u32, u32)],
    pub reach: Vec<u32>,
    pub reads_texts: bool,
    pub refused_a_line: bool,
    pub stands: Stands,
    pub tree: &'a Tree,
    pub underived: Option<(DataId, u32)>,
    pub written: Vec<u32>,
    pub(crate) advice: bool,
    pub(crate) allowed: u64,
    pub(crate) around: &'a mut dyn Around,
    pub(crate) asked: Vec<(TmId, Tm, Val)>,
    pub(crate) asks_nothing_new: bool,
    pub(crate) brackets: antt_values::Map<u32, u64>,
    pub(crate) ceiling: u64,
    pub(crate) clauses: crate::clauses::Clauses,
    pub(crate) dropped: Vec<(TmId, Tm, Val)>,
    pub(crate) fn charged(&self) -> u64 {
    pub(crate) fn for_an_editor<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
    pub(crate) fn settled(
    pub(crate) fn without_words(&mut self) -> Option<Box<No>> {
    pub(crate) fn written_down(&mut self, terms: &[Option<Tm>]) -> Terms {
    pub(crate) hovered: Option<(&'static str, Fields)>,
    pub(crate) left_out: std::cell::Cell<bool>,
    pub(crate) level_numbers: Vec<(u32, u32)>,
    pub(crate) level_origins: Vec<(u32, (antt_tree::Item, Place, u32))>,
    pub(crate) look_ups: u64,
    pub(crate) looked_up: antt_values::Map<Tm, Option<Val>>,
    pub(crate) made: antt_values::Map<DefId, crate::calls::Made>,
    pub(crate) normals: crate::written::Written,
    pub(crate) of_the_call: Cx,
    pub(crate) opened: Vec<((TmId, u32, u32), crate::list::Opened)>,
    pub(crate) origins: Vec<(BlankId, Fields)>,
    pub(crate) pattern_bounds: Vec<(u32, Level)>,
    pub(crate) read_as: Vec<(TmId, u32, Tm, Val)>,
    pub(crate) refused: Option<Box<No>>,
    pub(crate) replaced: Vec<(TmId, Tm, Tm)>,
    pub(crate) rests: Vec<(TmId, Option<Val>)>,
    pub(crate) rigid: u32,
    pub(crate) solver: Solver,
    pub(crate) spells: bool,
    pub(crate) stretch: Option<[u64; 2]>,
    pub(crate) told_what_is_open: bool,
    pub(crate) tries_again: bool,
    pub(crate) unadvised: std::cell::Cell<bool>,
    pub(crate) unchanged: antt_values::Map<(Tm, u32), Val>,
    pub(crate) unchecked: bool,
    pub(crate) unsettled: Vec<(TmId, Vec<(BlankId, For)>, Vec<Level>)>,
    pub(crate) ways: crate::calls::Ways,
    steps: u64,
    tc(holder).ceiling = around.min(now.saturating_add(steps));
    tc(holder).ceiling = around;
    tc(holder).ceiling = around;
    tc(holder).doing = doing;
    tc(holder).matcher.other_roads.on &= roads || result.is_ok();
    tc(holder).matcher.other_roads.on &= roads || result.is_ok();
    tc(holder).met_a_bound |= done.is_none();
    tc: &impl Fn(&mut S) -> &mut Tc<'a, 'h>,
    tc: impl Fn(&mut S) -> &mut Tc<'a, 'h>,
    tc: impl Fn(&mut S) -> &mut Tc<'a, 'h>,
    Tm, Val, View, Writer,
    work: impl FnOnce(&mut S) -> T,
    work: impl FnOnce(&mut S) -> T,
    work: impl FnOnce(&mut S) -> T,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    }));
    };
) -> Option<T> {
) -> Option<T> {
) -> Option<T> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `eval_in`, `assume`, `define`, `under`.
//! Values are asked of the machine itself: `tc.m.view`, `force`, `open`, `step`, `to_call`, `conv`, `type_of`, `quote`,
//! What a tactic works with: the machine of its task, the call's context, and what it may ask beside.
/// [`Tc::within`], for whoever holds the `Tc`.
/// [`within`], but [`Tc::doing`] stays as the work left it; if it is the `whole` call's, so does its refusal.
/// By how many steps a call may move its ceiling for work that it does a second time.
/// No context is so deep: variables from here on stand in none.
/// The units of the machine's meter in one step.
/// What `work` gives, unless it nests deeper than a call may.
const MORE: u64 = 1_000_000;
impl<'a, 'h> Tc<'a, 'h> {
pub const RIGID: u32 = 1 << 30;
pub fn not_too_deep<'a, 'h: 'a, S, T>(
pub fn up_to<'a, 'h: 'a, S, T>(
pub fn within<'a, 'h: 'a, S, T>(
pub struct Tc<'a, 'h> {
pub(crate) const UNITS: u64 = 5;
use antt_refiner::Solver;
use antt_tree::call::{Around, Follows, For, Stands, Terms};
use antt_tree::finding::Kind;
use antt_tree::ids;
use antt_tree::looks::Looks;
use antt_tree::rows::{Implicit, Kernel, Row};
use antt_tree::syntax::TmId;
use antt_tree::{Place, Tree};
use antt_values::{
use crate::no::{Class, Fields, No, Part, Res};
use crate::task::with_levels;
}
}
}
}
}
};
