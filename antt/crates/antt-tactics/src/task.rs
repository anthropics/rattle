

























































                        .chain(number)
                        .chain(origin),
                        .into_iter()
                    "antt hit a bug while writing out this tactic's term. State the step as a lemma or write the term, and please report it"
                    .all(|(l, x)| m.terms.var(x) == (cx.depth + under).checked_sub(1 + l));
                    .filter(|k| *k < open)
                    .find(|it| it.0 == b)
                    .find(|it| it.0 == b)
                    .is_some_and(|ls| m.terms.levels(ls).iter().any(|&l| m.terms.has_blank(l)));
                    .iter()
                    .iter()
                    .map(|it| ("own", Part::Number(it.1.into())));
                    .map_or(p, |k| FIRST_BLANK + k),
                    .map_or(Vec::new(), |it| it.1.clone());
                    .numbers
                    .origins
                    .unwrap_or_else(|| m.put_off_with(env, later, value));
                    // (a lower ceiling ends the call and shortens no try, so it chooses nothing)
                    [("ty", Part::Val(tc.cx, ty))]
                    args: head.args.iter().map(|&t| terms.at(t)).collect(),
                    around,
                    done
                    Is::Where(read(it.text, f), term.as_ref().map(|t| read(it.text, t)))
                    it.1 <= 1 && terms.loose(it.0) >= terms.loose(there[it.1]) && seen.insert(*it)
                    item: head.item,
                    let both = tc.written_down(&both.map(Some));
                    let done = (code.run)(tc, given);
                    levels: head.levels.iter().map(|&l| level(tc, l)).collect(),
                    m.are_held(all).is_some(),
                    moved,
                    stopped: &stopped,
                    tc.around.was_read_as(text, left_out, &both);
                    tc.ceiling += CEILING.saturating_sub(ceiling);
                    tolls.set(tc.charged() - tc.steps());
                    wants: &wants,
                "derived-definitions-were-refused",
                &mut Outside {
                &mut tc,
                (all.list, all.list_at, all.list_text) = (Some(entries), tree.at(text), Some(text))
                (at, "doing", doing),
                (call, at, row, code),
                (said.said, said.notes, run.second) = (first.said, first.notes, false);
                );
                );
                .any(|it| it != (0, 0));
                .blanks
                .checked_sub((cx.depth - l) as usize)
                .collect(),
                .expect("it was met") as u32;
                .filter_map(shares)
                .into_iter()
                .iter()
                .iter()
                .iter()
                .len()
                .levels(m.terms.levels_at(t)?)
                .map(String::from)
                .map(|&l| level(m, l)),
                .map(|b| (met.push(b), t).1)
                .map(|k| names[k])
                .or((!m.terms.hole(t)).then_some(t))
                .or(of_a_name(p)),
                .or(of_an_entry(p))
                .or(tc.names.get(l as usize).copied());
                .position(|it| it.0 == b)
                .then_some(declared + k)
                .with("deciding", tc.doing.clone()),
                .with("recurs", recurs(&mut tc, false))
                .with("takes_only", Part::Flag(row.by_hypotheses && !only))
                .with("which", Part::Number(sort.into()));
                .zip(all)
                // (a small term may compute for long: a successor asks whether it stands on a numeral)
                // (of a part that was split off under binders the type has no term here)
                // (two elements of an empty type are told apart, but where a tactic says otherwise)
                all.rests.push(text);
                all.subjects.push(read(text, it));
                assert!(
                c::Is::Name(heads) => Is::Name(Vec::from_iter(heads.iter().map(|head| Head {
                c::Is::Name(heads) if heads.is_empty() => Is::Name(tc.plain_heads(it.text)),
                c::Is::Term(term) => Is::Term(read(it.text, term)),
                c::Is::Where(f, term) => {
                c::Remark::Doing,
                continue;
                continue;
                false => (Err(Stopped::Limit(Limit::Body)), reads, said),
                if both.iter().all(|&t| tc.m.first_in_term(t).is_none()) {
                Kind::DependsOnUnadmitted,
                let (env, value) = (cx.env, terms.at(value));
                let both = [tc.m.zonk(tc.cx, term), tc.m.quote(tc.cx, ty)];
                let fields = Vec::from_iter(
                let holds = |it: &(Tm, usize)| {
                let kids = terms.kids(t).filter(|it| it.1 as usize <= most);
                let l = tc.m.level_param(p);
                let most = usize::from(matches!(terms.node(t), Node::Let(..)));
                let number = tc
                let number = tc.numbers.iter().find(|it| it.0 == id && own);
                let origin = tc
                let own = (m.place(t).terms())
                let row = datum(tc, self, &Part::Row(fields));
                let ty = if tc.is_of_the_call(b) { ty } else { Val::STAR };
                let ty = tc.m.row(b).ty;
                let value = (m.within(A_GLANCE, |m| m.later_with(env, later, value)))
                m.by_spelling(work)
                m.define(cx, ty, value)
                None
                None
                None
                None => n = n.max(k),
                notes,
                open |= (m.terms.levels_at(t))
                open |= m.terms.has_blank(l);
                open |= number.is_none();
                p.checked_sub(declared)
                return (!m.terms.hole(t)).then_some(t);
                said: Said::Limit(limit_of(met)),
                self.blanks.push((b, row));
                self.looks.felt(limit_of(it));
                self.looks.passes(antt_tree::looks::Door::Task);
                Some(it)
                Some(m.numbered(number?.1))
                Some(p) => pairs.push((p, k)),
                std::panic::resume_unwind(stop)
                steps,
                Stopped::Broke => std::panic::resume_unwind(Box::new(said)),
                Stopped::Limit(it) => Said::Limit(limit_of(it)),
                task,
                tc.dropped(text, term, ty);
                tc.m.universe_at(l)
                tc.pattern_level(levels.get() - tc.first_pattern);
                tc.under_the_ceiling(ceiling, |tc| {
                term(tc, *cx, *t, &[]),
                todo.extend(args.iter().rev())
                todo.extend(kids.map(|it| (it.0, lets + it.1 as usize)).filter(holds));
                true => (done, reads, said),
                ty.some().map(|ty| tc.m.quote(*cx, ty)),
                }
                }
                })
                }))),
                },
                };
            && !moved.get()
            && !moved.get()
            && !no.goal_fails
            && !stands.follows.any(Follows::A_WORD)
            && !tried
            && (looked(no) || left_out.get())
            && no.wants_advice()
            && steps_asked(call.0, call.1, code.1).is_some_and(|it| has_two_courses(code.0, it))
            &mut tc,
            (it.fields).extend(no.fields.into_iter().filter(|it| it.0 == "called"));
            (it.fields.iter()).filter(|it| matches!(&*it.0, "called" | "count" | "too_deep"));
            (m.keeps_folded, m.meter.all_counts) = (true, true);
            (m.leaves_matches, m.by_identity) = (true, true);
            (n.unsigned_abs().try_into()).map_or(D::Wide(*n), |size| D::Number(*n < 0, size))
            (name, w.term(tc, outer, ty))
            (run.advice, run.refused) = (true, true);
            (run.second, run.raised) = (true, looked(no));
            (task.open.get(b.0 as usize)).is_none_or(|it| it.stands.is_a_hole())
            )
            );
            );
            );
            )];
            ..task.stands
            .blanks
            .collect(),
            .collect();
            .filter(|k| *k < open)
            .goal
            .iter()
            .map(|(&root, &t)| (root, with_levels(m, t, &blank)))
            .map(|b| (terms.at(b.ty), b.at, b.stands))
            .map(|k| declared + k)
            .map_or(Val::NONE, |goal| m.eval_in(cx.env, terms.at(goal))),
            .or(own.iter().find(|it| it.0 == p).map(|it| it.1))
            .or(Some(p))
            .or_else(|| of_a_name(p))
            // (each run has the limit to itself)
            // (if the last tries don't serve, the first refusal stands: it tells of the steps that were asked for)
            // (something is to be held only in test builds)
            // (the numbers of blanks begin anew with each task)
            // it may stand under one let
            ["head", "at", "k"]
            _ => None,
            _ => todo.push(terms.at(root)),
            _ => unreachable!("a level is handed as its universe"),
            _ => unreachable!("a term"),
            _ => {
            _ => {}
            _ if seen.insert(t) => todo.extend(tc.m.terms.children(t).iter().rev()),
            advice: stands.seeks,
            answer(m, (tree, self.looks), call, (task, run), around)
            antt_values::limit::limit(Limit::Body)
            around.advice_took(advised.steps);
            around.advice_took(said.steps);
            as_parameters(m, task.levels, (&tc.level_numbers, &of_a_name), t)
            at: tree.at(it.text),
            back: it.back,
            by: it.by,
            bytes,
            c::Arg::List(listed) => listed,
            c::Arg::Rest => {
            c::Arg::Subject(it) => {
            c::Datum::Item(head),
            c::Datum::Number(false, k.into()),
            c::Datum::Place(at),
            cx = m.under(cx, clause);
            D::Kernel(t.into(), ty.map(|ty| w.term(tc, *cx, ty)))
            D::Term(root, binders) => D::Written(root, binders),
            else {
            Err(p) => {
            false => "stands-where-others-may-unfold",
            false => worker.task_kept(&Items(self.looks), limits, work),
            false => {
            false if all.list.is_some() => all.more.push(entries),
            floor,
            follows: Follows(known | more_steps | fewer | Follows::THE_HOST),
            found |= tc.tree[all]
            if !(run.raised || moved.get()) && matches!(said.said, Said::No(_)) {
            if let Segment::Made(it) = it {
            if let Some(it) = m.felt() {
            if self.blanks.iter().all(|it| it.0 != b) {
            if todo.is_empty() {
            is: match &it.is {
            it
            left_out: &left_out,
            let (call, around) = (
            let (cx, terms) = context(m, self.looks, &mut Solver::default(), task);
            let (kind, code) = (
            let (outer, ty) = (tc.m.outer(cx, l), tc.m.type_at(cx, l));
            let (t, ty) = (
            let (terms, mut seen) = (tc.m.terms, antt_values::Set::default());
            let advised = self.once(call, code, (task, None, run), (around, &moved));
            let again = self.once(call, code, (task, None, run), (around, &moved));
            let all = m.to_be_held(true);
            let clause = m.clauses(face).next().expect("a face of the call's branch");
            let doing = vec![("doing", tc.doing.clone()), named(&tc, task, &terms)];
            let done = done.and_then(|it| m.catch(held).map(|()| it));
            let done = m.catch(|m| {
            let face = m.eval_with(cx.env, &later[1..], terms.at(face));
            let first = std::mem::replace(&mut said, again);
            let held = |m: &mut Machine| {
            let k = self
            let l = level(m, l);
            let mut it = No::in_words(no.at, BY_SPELLING);
            let mut reads = Vec::new();
            let mut todo = vec![(made.term, 0)];
            let name = name.map_or("x".into(), |it| tc.m.text_of(it));
            let name = names
            let no_room = Err(Stopped::Limit(Limit::Memory));
            let notes = vec![remark(
            let said = m.broke.drain(..).next_back().unwrap_or_default();
            let Some(&met @ (Limit::Steps | Limit::Bytes | Limit::Stack)) = stop.downcast_ref()
            let Some(b) = own(m, t) else {
            let steps = tc.m.meter.steps();
            let t = tc.m.quote(*cx, *v);
            let t = tc.m.quote(*cx, *v);
            let there = [0, 1].map(|lets| tc.m.shift(term, tc.rests.len() as u32 + lets));
            let ty = tc.m.quote(outer, ty);
            m.meter.nests_at_most(NESTING);
            m.reads_so_far(|what, id| reads.push((what, id)));
            m.terms
            m.zonk(cx, t)
            match put(p) {
            match self.looks.has_read(&reads) {
            may_go_on = done.is_ok() && m.blanks_made() == [0; 2] && !m.is_spoiled();
            named.push(origin);
            no = (No::new(kind, no.class, code, at).with("sort", Part::Ref(d.0)))
            no = no.with("@beside", Part::Word("LastTriesWereLeftOut"));
            no = no.with("recurs", recurs(&mut tc, true));
            no.fields.push(named(&tc, task, &terms));
            no.says_little = Some(0);
            No::new(Kind::TacticRefused, Class::BoundMet, TOO_DEEP, tc.at)
            Node::App(_, args) if task.args.iter().any(|it| listed(it, root)) => {
            Node::Blank(id) if id.0 >= first => Some(id),
            Node::Blank(id) if id.0 as usize >= task.open.len() => {
            Node::Def(d, _) if !all.contains(&d.0) => all.push(d.0),
            Node::Type(l) => l,
            Node::Type(l) => {
            None
            None => (p < declared + open).then_some(p),
            None => m.assume(cx, ty).0,
            None => return Part::Absent,
            None => self.rests(worker),
            None if matches!(done.0, Err(Stopped::Broke)) => {}
            notes: Vec::new(),
            Ok(b) => tc.m.blank(b, tc.m.row(b).cx.env),
            own(m, t)
            raised: false,
            refused: false,
            return (no_room, Vec::new(), String::new());
            return Answer {
            return Ok(made);
            return Some(m.out().mk(Node::Type(l)));
            return Some(t);
            return w.term(m, t);
            said = said.with_the_words_of(advised);
            said: match stopped {
            second: false,
            self.looks.felt(*met);
            self.rests(it);
            self.stopped.set(Some(it));
            Some(
            Some(it)
            Some(it) => tc.local_name(it).unwrap_or_else(|| tc.name_of(it.0)),
            Some(k) => (k < open)
            Some(m.numbered(first + k))
            Some(row) => self.rows.0.borrow_mut().push((row, worker)),
            Some(value) => {
            std::panic::resume_unwind(it)
            steps,
            steps: 0,
            t
            t
            t
            tc.for_an_editor(|tc| {
            tc.m.zonk(cx, t)
            tc.settled(text, &blanks, &levels, true)?;
            term(tc, *cx, t, &[])
            term(tc, *cx, t, names)
            text: it.text,
            true => "stands-where-others-read",
            true => all.own = entries,
            true => worker.go_on(&Items(self.looks), limits, work),
            unread: task.stands.unread && code.unread,
            while let Some((t, lets)) = todo.pop_if(|it| it.0 != there[it.1]) {
            whole: it.whole,
            work(m, cx, &terms)
            |p| Some(c::NAMED_LEVELS + tc.level_origins.iter().position(|it| it.0 == p)? as u32);
            |tc| tc,
            |tc| {
            }
            }
            }
            }
            }
            }
            }
            }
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
            });
            });
            },
            },
            },
            };
            };
            };
            };
        !found && !blocks.is_empty()
        "@blanks".into(),
        && antt_refiner::is_plainly_data(tc.m, tc.cx, tc.goal)
        &self,
        &self,
        &self,
        &self,
        ("@cut", cut || tc.matcher.spared_less.get()),
        ("@unadvised", tc.unadvised.get()),
        ("function", Part::Name(bare)),
        ("of_another_library", Part::Flag(abroad)),
        ("opened", Part::Flag(opened)),
        (0..open).for_each(|_| _ = solver.level(m, looks, Default::default()));
        (around, moved): (&mut dyn Around, &std::cell::Cell<bool>),
        (it.dropped).push((text, root(m, cx, path), root(m, cx, equal)));
        (row, code): (&Tactic, &Code),
        (row.shapes[tree[call].shape as usize].takes.iter()).all(|it| *it == c::Takes::List);
        (task, of_a_row, run): (&Task, Option<u32>, Run),
        (tc.m).rewrite(t, &mut |m, t, _| {
        (tc.notes).retain(|it| it.1 != "went-by-what-is-known");
        (tree, call, at): (&Tree, CallId, Place),
        )
        )
        ),
        );
        ..Default::default()
        ..Default::default()
        .args
        .chain(hover)
        .chain(std::mem::take(&mut tc.later));
        .collect()
        .collect();
        .filter(|_| seen.len() < 1 << 14 && all.len() < 64)
        .filter(|_| tc.local_name(d).is_some() || declared(tc.m.outer_id(d.0).1));
        .hovered
        .into_iter()
        .iter()
        .map(|(code, fields)| (c::Remark::Hover, (tc.name_at, code, fields)));
        .map(|(is, it)| remark(&mut tc, task, is, it))
        .map(|it| (c::Remark::Note, it))
        .map(|it| (it.0.into(), datum(tc, w, &it.1)))
        .pop()
        .take()
        .with("about", about)
        .with("ceiling", Part::Number(tc.more(ceiling).into()))
        .with("deciding", tc.doing.clone())
        .zip(texts.chain(tree[call].own.map(|text| (text, true))))
        // (a refusal that names something open may yet be waited out)
        // (the first answer then stands without the advice)
        // (those that say what they searched in vain are asked about that)
        ];
        _ => CEILING,
        _ => false,
        _ => None,
        _ => None,
        _ => whole,
        _ if code.always_ends => u64::MAX,
        advice: run.advice,
        allowed: 0,
        answer
        around,
        around.unfolded(&mut reads.iter().filter(|it| it.0 == 1).map(|it| it.1));
        around: &mut dyn Around,
        asked: Vec::new(),
        asks_nothing_new: false,
        at,
        at,
        at: no.at,
        at_its_ceiling(no)
        blanks,
        blanks: it
        bound: &task.written,
        brackets: Default::default(),
        by_its_list_alone: only && cx.depth > 0,
        c::Datum::List(w.blanks.drain(..).map(|it| it.1).collect()),
        c::Datum::Row(
        call: (&Tree, CallId, Place),
        ceiling: u64::MAX,
        clauses: Default::default(),
        code,
        code: (&Tactic, &Code),
        code: no.code.into(),
        crate::tc::not_too_deep(
        cx = match it.value {
        cx,
        d = tc.m.unfolded_to(d).unwrap_or(d);
        D::Term(w.term(tc, cx, t), binders)
        doing: Part::Absent,
        done
        done.unwrap_or_else(|it| {
        dropped: Vec::new(),
        each_root(&mut |root| roots.push(*root));
        each_root: impl FnOnce(&mut dyn FnMut(&mut u32)),
        entered: 0,
        entries: &task.entries,
        Err(no) => no,
        Err(no) if no.class == Class::Declined => return Said::Declined(no.code.into()),
        Err(No::not_determined(at, Part::Val(tc.cx, shown), what).about(open))
        Err(p) => Some((true, p)).filter(|it| it.1 < antt_values::FIRST_BLANK + task.levels.1),
        Err(stop) => {
        false => no,
        fields: row(tc, &mut w, fields),
        fields: vec![("@untold".into(), c::Datum::Flag(true))],
        first: count.replace(count.get() + it.blanks.len() as u32),
        first_level: levels.replace(levels.get() + it.levels),
        first_pattern: task.levels.0 + task.levels.1,
        for &(_, face) in task.faces.iter().filter(|it| it.0 as usize == l + 1) {
        for (p, k) in m.terms.level_pairs(l) {
        for (text, blanks, levels) in std::mem::take(&mut tc.unsettled) {
        for (text, left_out, term, ty) in std::mem::take(&mut tc.read_as) {
        for (text, term, ty) in std::mem::take(&mut tc.asked) {
        for b in met {
        goal: task
        goal_fails: no.goal_fails,
        handed
        hovered: None,
        if !worker.has_room() {
        if crate::grind::nested_too_deep(&no) && tc.is_told() {
        if k == named.len() {
        if let (Said::Limit(met), true) = (&answer.said, is_felt) {
        if let (Some((d, sort)), true) = (tc.underived, no.looked()) {
        if let Said::No(no @ c::No { open: None, .. }) = &said.said
        if let Said::No(no) = &said.said
        if let Segment::User(it) = it {
        if let Some(it) = self.of_the_row(row) {
        if let Some(it) = stopped.take() {
        if let syntax::Tm::Con(all) = tc.tree[t] {
        if m.first_in_term(t).is_none() {
        if m.terms.flags(t) & antt_values::LEVEL == 0 && !m.terms.hole(t) {
        if tc.left_out.get() && fewer != 0 && no.open.is_none() {
        if wide && no.looked() && !no.goal_fails && no.fields.iter().all(|it| it.0 != "@vain") {
        in_brackets: it.in_brackets.clone(),
        is,
        is_refused: run.refused,
        it.dropped.push((text, root(m, cx, term), root(m, cx, ty)));
        it.fields.push(("@gave-up".into(), told));
        it.fields.push((mark.into(), c::Datum::Flag(true)));
        it.rests.push((text, ty.map(|ty| root(m, cx, ty))));
        kind: no.kind.name(),
        later: Vec::new(),
        left = left.take().or(open.then_some(Part::Tm(cx, whole)));
        left_out: Default::default(),
        let ((declared, open), first) = self.outside;
        let (declared, open) = task.levels;
        let (done, reads, said) = self.reading(task, of_a_row, work);
        let (mut n, mut pairs) = (m.terms.level_constant(l), Vec::new());
        let (origin, mut named) = (*origins.get(&p)?, named.borrow_mut());
        let (stands, [moved, left_out]) = (task.stands, [false; 2].map(std::cell::Cell::new));
        let (steps, bytes, floor) = task.room;
        let (stopped, wants) = (std::cell::Cell::new(None), std::cell::Cell::new(false));
        let (whole, mut open) = (t, false);
        let a_hole = |b: antt_values::BlankId| {
        let all = [
        let all = m.levels(&all);
        let all = Vec::from_iter(
        let answer = done.unwrap_or_else(|stopped| Answer {
        let binder = |l: u32| {
        let binders = (from..cx.depth).map(binder).collect();
        let blank = |p: u32| {
        let chosen = ("chosen", Part::Tm(tc.cx, made.term));
        let code = match tc.read_by_others() {
        let done = match goes_on {
        let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| ask(self.around)));
        let entries = listed.iter().map(entry).collect();
        let entry = |it: &c::Listed| Entry {
        let from = tc.cx.depth;
        let goal = tc.m.quote(tc.cx, tc.goal);
        let goes_on = kept.is_some();
        let handed = self.around.hands_the_hypotheses();
        let idle = || self.idle.lock().expect("no panic").pop();
        let is_felt = run.advice && !(wants || around.begins_anew(0));
        let k = *numbers.borrow_mut().entry(origin).or_insert(named.len());
        let k = kept.iter().rposition(|it| it.0 == row)?;
        let kept = row.and_then(|row| self.of_the_row(row));
        let later = &dead[l..];
        let level = |tc: &Tc, root| match tc.m.node(terms.at(root)) {
        let limits = Limits {
        let listed = match arg {
        let looked = |no: &c::No| no.looked && no.code != TOO_DEEP;
        let mut all = tc.solver.waited_for.iter();
        let mut kept = self.rows.0.borrow_mut();
        let mut may_go_on = false;
        let mut met = Vec::new();
        let mut roots = Vec::new();
        let mut run = Run {
        let mut said = self.once(call, code, (task, row, run), (around, &moved));
        let mut worker = (kept.or_else(idle)).unwrap_or_else(|| Worker::new(self.session));
        let of_a_name =
        let of_an_entry = |p| tc.level_numbers.iter().find(|it| it.0 == p).map(|it| it.1);
        let own = |m: &Machine, t| match m.node(t) {
        let row = if tried { around.row() } else { None };
        let shown = match open {
        let Some(&open) = all.find(|it| !it.is_ok_and(a_hole)) else {
        let t = if m.blanks_made() == [0; 2] {
        let t = if m.open_blanks()[1] == 0 {
        let t = if tc.m.blanks_made() == [0; 2] {
        let t = m.rewrite(t, &mut |m, t, under| match m.node(t) {
        let t = tc.m.rewrite(t, &mut |m, t, _| {
        let t = with_levels(tc.m, t, &|p| match p.checked_sub(FIRST_BLANK) {
        let terms = m.terms_from(nodes, &roots).expect("terms");
        let told =
        let told = c::Datum::Form("AnotherCallGaveUp".into(), told.cloned().collect());
        let tried = stands.seeks || stands.tried || stands.in_a_try;
        let ty = (it.ty).map_or(unseen, |ty| m.eval_with(cx.env, later, terms.at(ty)));
        let ty = m.eval_in(cx.env, terms.at(it.ty));
        let ty = ty.map(|ty| value(m, ty));
        let ty = value(m, ty);
        let wants = wants.get() && self.looks.has_read(&reads);
        let what = "what this call has compared";
        let wide = row.by_hypotheses || no.class == Class::BoundMet;
        let work = |m: &mut Machine| {
        let work = |m: &mut Machine| {
        let work = |m: &mut Machine| {
        level_numbers: Vec::new(),
        level_origins: Vec::new(),
        levels: it.levels,
        Loaded(roots.into_iter().zip(terms).collect())
        local_names: task.locals.iter().map(|it| &*it.name).collect(),
        local_rows: &task.locals,
        locals: task.locals.iter().map(|it| m.def_id(it.id)).collect(),
        look_ups: 0,
        looked: no.looked(),
        looked_up: Default::default(),
        looks,
        m,
        m.level(n, pairs)
        m: &mut Machine,
        made: Default::default(),
        match own {
        match row.filter(|_| may_go_on) {
        match tc.m.node(t) {
        match tc.m.node(terms.at(root)) {
        matcher: Default::default(),
        met_a_bound: false,
        name_at: tree[call].name_at,
        names: task.entries.iter().map(|it| m.name(&it.name)).collect(),
        no.says_little = no.says_little.or((no.code == TOO_DEEP).then_some(2));
        no.with("called", called)
        nodes: &[u8],
        nodes: Vec::new(),
        None
        None => Err(
        None if let Some(no) = tc.without_words() => Err(no),
        normals: Default::default(),
        notes,
        notes: Vec::new(),
        numbers: Vec::new(),
        of_the_call: cx,
        Ok(b) => Some((false, task.open.get(b.0 as usize)?.number)),
        Ok(done) => done,
        Ok(it) => return Said::Term(it),
        Ok(made)
        open: &task.open,
        open: no.open.and_then(outside),
        opened: Vec::new(),
        options,
        options[k] = code.options[k];
        origins: Vec::new(),
        outside(p)
        outside: (task.levels, task.open.len() as u32),
        outside: task.levels,
        p.checked_sub(FIRST_BLANK)
        Part::Absent
        Part::Absent => D::Absent,
        Part::Clipped(it, most) => D::Clipped(datum(tc, w, it).into(), *most),
        Part::Entry(l) => D::Entry(*l),
        Part::Flag(it) => D::Flag(*it),
        Part::Form("about", vec![("doing", tc.doing.clone())])
        Part::Form(form, all) => D::Form((*form).into(), row(tc, w, all)),
        Part::Item(it) => D::Item(*it),
        Part::Kernel(cx, t, ty) => tc.check(cx, t, ty).is_ok(),
        Part::Kernel(cx, t, ty) => {
        Part::Kernel(cx, t, Val::NONE) => tc.sort(cx, t).is_ok(),
        Part::Level(p) => D::Level(p - FIRST_BLANK),
        Part::List(all) => D::List(all.iter().map(|it| datum(tc, w, it)).collect()),
        Part::Name(n) => D::Word(tc.m.text_of(*n)),
        Part::No(no) => D::No(no.code.into(), no.at, row(tc, w, &no.fields)),
        Part::Number(n) => {
        Part::Open(it, what) => D::Open(datum(tc, w, it).into(), (*what).into()),
        Part::Place(at) => D::Place(*at),
        Part::Ref(it) => D::Ref(tc.m.outer_id(*it).0, tc.m.outer_id(*it).1),
        Part::Row(all) => D::Row(row(tc, w, all)),
        Part::Row(ref more) => is_typed(tc, more),
        Part::Text(t) => D::Text(*t),
        Part::Tm(cx, t) => match term(tc, *cx, *t, &[]) {
        Part::TmUnder(cx, t, names) => term(tc, *cx, *t, names),
        Part::Under(cx, v, names) => {
        Part::Val(cx, v) => {
        Part::Word(it) => D::Word((*it).into()),
        Part::Writable(it) => D::Writable(tc.m.outer_id(*it).0, tc.m.outer_id(*it).1),
        parts,
        parts: words(tc, task, &no),
        pattern_bounds: Vec::new(),
        placed: &task.placed,
        reach: if only { Vec::new() } else { written.clone() },
        read_as: Vec::new(),
        reads_texts: false,
        refused: None,
        refused_a_line: false,
        replaced: Vec::new(),
        rests: Vec::new(),
        return false;
        return Ok(it);
        return Part::Absent;
        return Part::Absent;
        return Part::Absent;
        rigid: 0,
        row.shapes[tree[call].shape as usize].only,
        row: Option<u32>,
        rows::Kind::Con { sort } => tc.looks.row(sort).shared_with(blocks),
        said
        said,
        says_little: no.says_little.unwrap_or(if at_fault { 1 } else { 3 }),
        segments(name).find_map(|it| {
        self.0[&root]
        self.around.advises()
        self.around.bars_the_hypotheses()
        self.around.begins_anew(spent)
        self.around.follows()
        self.around.has_a_hole()
        self.around.has_a_value_to_come(entry)
        self.around.hovers()
        self.around.withholds(entry)
        self.asked(|it| it.check(text, ty))
        self.asked(|it| it.holds(proof))
        self.asked(|it| it.is_a_term(name))
        self.asked(|it| it.look_up(ty))
        self.asked(|it| it.settle(entry, found, last))
        self.asked(|it| it.was_read_as(name, left_out, both))
        self.idle.lock().expect("no panic").push(worker);
        self.moved.set(true);
        self.moved.set(true);
        self.moved.set(true);
        self.reading(task, None, work).0
        self.w.term(tc.m, t)
        self.wants.set(!handed);
        solver,
        solver.blank(m, looks, (cx, ty), it.at, false);
        Some(&("ceiling", Part::Number(n))) => Some(n as u64),
        Some([asked, CEILING]) if more.is_none() => asked,
        Some(c::NAMED_LEVELS + k as u32)
        Some(done) => done,
        Some(kept.swap_remove(k).1)
        Some(m.at_levels(t, all))
        Some(Made::Shared(_)) if own => match tc.m.unfolded_to(d) {
        spells: false,
        stands: c::Stands {
        steps: tc.m.meter.steps(),
        stretch: more.filter(|_| run.raised),
        task.in_reach(tree),
        task: &Task,
        task: &Task,
        task: &Task,
        tc.goal = tc.determined(cx, goal).unwrap_or(goal);
        tc.note(tc.at, "chose-data", vec![chosen]);
        tc.note(tc.at, "goes-by-spelling", Vec::new());
        tc.note(tc.at, code, Vec::new());
        tc.sort(tc.cx, goal).is_ok()
        tc.tells_what_is_open(at);
        term: root(m, under, made.term),
        term: terms.at(it.term),
        terms.0 = (terms.0.sorted().into_iter())
        text,
        told_what_is_open: false,
        tree,
        tries_again: code.tries_again,
        true => {
        ty: terms.at(it.ty),
        unadvised: Default::default(),
        unchanged: Default::default(),
        unchecked: false,
        unchecked: tc.unchecked,
        under = m.assume(under, ty.unwrap_or(tc.goal)).0;
        underived: None,
        unsettled: Vec::new(),
        w,
        w.term(m, t)
        ways: Default::default(),
        work: impl for<'h> FnOnce(&mut Machine<'h>) -> T,
        work: impl for<'h> FnOnce(&mut Machine<'h>, Cx, &Loaded) -> T,
        worker.rest();
        written,
        {
        {
        || tc.may_be_passed_over() && !tc.is_the_last_run()
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if let Node::Type(l) = m.node(t) {
        } else {
        } else {
        } else {
        } else {
        })
        })
        });
        });
        });
        });
        });
        },
        },
        },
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
    ("@named", Part::List(all.collect()))
    (at, code, fields): (Place, &str, Fields),
    (call, at, row, code): (CallId, Place, &Tactic, &Code),
    (cx, terms)
    (declared, open): (u32, u32),
    (it.fields).push(("@wanting".into(), c::Datum::List(wanting)));
    (own, of_a_name): (&[(u32, u32)], &dyn Fn(u32) -> Option<u32>),
    (task, run): (&Task, Run),
    (tree, looks): (&Tree, &dyn Looks),
    (tree[tree[call].options].iter()).for_each(|&(k, n)| options[k as usize] = n);
    ) -> (Result<T, Stopped>, Vec<(u8, u32)>, String) {
    ) -> Answer {
    ) -> Answer {
    ) -> Loaded {
    ) -> Result<T, Stopped> {
    ));
    );
    // (a constructor in the list takes the parameters of the blocks around, so they decide where the call rewrites)
    // (a part that is shared lies in the function's body, or in what holds that)
    // (a term over rests is the writer's own text)
    // (left out, so that a call has to ask: the no of one that didn't ask is kept for the next reading too)
    // (what is derived for a data type has no row, and is run by a function of the text)
    // (what is open outside the call is rigid to it)
    // (what is out of sight has a type that equals no other)
    /// `at`: the call's place. A refusal comes with its words.
    /// `work` where the call stands, with the task's terms by their numbers.
    /// A call that asks for more steps than its default, and finds nothing, is made a second time, with more. If it is refused in another
    /// A level that is the task's own, and neither an entry's nor a name's, is shown as 0.
    /// all bounds are raised as far as the call asks
    /// for [`Tc::left_out`], as the run leaves it
    /// If it is not tried, one more run seeks advice; it meets the same bounds.
    /// it asked for hypotheses that weren't handed over, and ends by `Limit::Body` for that alone
    /// it seeks advice; for a refusal that has been given
    /// no other course follows
    /// One run of the call. `moved` is set if the core is asked something that changes it: no other run may follow then.
    /// the declaration's levels, and those that are open outside; how many blanks are
    /// those that no call of any thread uses now
    /// way, and has put off a last try, it is made as at its default.
    /// What its calls have computed is needed no more.
    /// With what was read, and what was said if it broke.
    ])
    ];
    advice: bool,
    all
    all.iter()
    all.shape = tree[call].shape;
    Answer {
    around: &'a mut dyn Around,
    around: &mut dyn Around,
    asked > usual && !row.matches
    blanks: Vec<(antt_values::BlankId, c::Datum)>,
    c::Note {
    const A_GLANCE: u64 = 1 << 14;
    Cx, FIRST_BLANK, Lenv, Levels, Limit, Limits, Machine, Map, Node, Session, Stopped, Tm, Val,
    Err(No::not_determined(tc.at, left, "what this call gives"))
    fields.iter().any(|it| match it.1 {
    fn advises(&self) -> bool {
    fn asked<T>(&mut self, ask: impl FnOnce(&mut dyn Around) -> T) -> T {
    fn bars_the_hypotheses(&self) -> bool {
    fn begins_anew(&self, spent: u64) -> bool {
    fn check(&mut self, text: TmId, ty: &c::Terms) -> Option<c::Terms> {
    fn follows(&self) -> Follows {
    fn hands_the_hypotheses(&self) -> bool {
    fn has_a_hole(&self) -> bool {
    fn has_a_value_to_come(&self, entry: u32) -> bool {
    fn holds(&mut self, proof: &c::Terms) -> Option<bool> {
    fn hovers(&self) -> bool {
    fn is_a_term(&mut self, name: TmId) -> bool {
    fn look_up(&mut self, ty: &c::Terms) -> Option<c::Terms> {
    fn made(name: &str) -> Option<Made<'_>> {
    fn of_the_row(&self, row: u32) -> Option<Worker> {
    fn once(
    fn reading<T>(
    fn rests(&self, mut worker: Worker) {
    fn settle(&mut self, entry: TmId, found: &c::Terms, last: bool) -> Option<c::Terms> {
    fn term(&mut self, tc: &mut Tc, cx: Cx, t: Tm) -> u32 {
    fn was_read_as(&mut self, name: TmId, left_out: u32, both: &c::Terms) {
    fn withholds(&self, entry: u32) -> bool {
    for &(_, ty) in &tc.rests {
    for &(text, path, equal) in &tc.replaced {
    for &(text, term, ty) in &tc.dropped {
    for &(text, ty) in &tc.rests {
    for &root in roots.iter().rev() {
    for (arg, (text, own)) in task
    for (it, l) in task.entries.iter().zip(0..) {
    for (mark, _) in marks.into_iter().filter(|it| it.1) {
    for it in &task.open {
    found
    if !(tc.m.reads_empty_types && tc.m.has_met_an_empty_type())
    if done.as_ref().is_err_and(|no| no.open.is_some()) {
    if done.is_ok() && rewrites && read && list.is_some_and(|it| names_a_blocks_own(&tc, it)) {
    if let (cx, Some(goal)) = (tc.cx, tc.goal.some()) {
    if let (Ok(made), true) = (&done, chooses)
    if let (Some(k), true) = (code.steps, run.second) {
    if looked && task.goal.is_some() && !tc.stands.tried && only_by_eta(&mut tc, sorts) {
    if no.class == Class::BoundMet {
    if own && !(here.is_some() && segments(whole).all(|it| it != Segment::Made(Made::Where))) {
    if own && !matches!(made(holder), None | Some(Made::Unfolding)) {
    if row.by_hypotheses {
    if task.levels.1 > 0 {
    if written == [None; 2] && tc.local_name(d).is_none() && made(tc.name_of(d.0)).is_none() {
    is: c::Remark,
    it
    it
    it == Some(true)
    it.fields.push((
    it.fields.push(("@levels".into(), c::Datum::List(levels)));
    it.levels = named.take();
    it.ty = made.ty.map(|ty| value(m, ty)).map(|ty| root(m, cx, ty));
    left_out: &'a std::cell::Cell<bool>,
    let (before, cut) = (tc.m.meter.apart(), tc.met_a_bound);
    let (began, tolls) = (tc.steps(), std::cell::Cell::new(0));
    let (blocks, mut found) = (&tc.looks.around().blocks, false);
    let (code, parts) = (code.into(), parts(tc, task, &fields));
    let (cx, terms) = context(m, looks, &mut solver, task);
    let (k, mut written) = (code.steps?, tree[tree[call].options].iter());
    let (mut left, named) = (None, std::cell::RefCell::new(Vec::new()));
    let (mut roots, mut own) = (Vec::from_iter(task.goal), Task::default());
    let (mut seen, mut all) = (antt_values::Set::default(), Vec::new());
    let (mut w, cx, m) = (Writer::default(), tc.cx, &mut *tc.m);
    let (tree, mut all) = (tc.tree, Given::default());
    let (w, blanks) = Default::default();
    let (written, only) = (
    let about = if let Part::Absent = tc.doing {
    let abroad = tc.local_name(d).is_none() && whole.split('.').next() != prefix.split('.').next();
    let all = all.into_iter().map(Part::Ref);
    let asked = written.find(|it| it.0 as usize == k).map(|it| it.1);
    let at_fault = !no.looked() && !built;
    let at_its_ceiling = |no: &No| match no.fields.first() {
    let bare = tc.m.name(function);
    let both = |tc: &mut Tc| !holds(tc) && std::mem::take(&mut tc.m.reads_empty_types) && holds(tc);
    let broke_off = if let Ok(Some(Err(no))) = &done {
    let built = no.class == Class::KernelRefusedWhatWasBuilt;
    let called = Part::Item(tree[call].tactic);
    let ceiling = match steps {
    let chooses = lists_alone && task.goal.is_some() && tc.rests.is_empty();
    let code = "tactic-broke-off-at-its-ceiling";
    let count = std::cell::Cell::new(task.open.len() as u32);
    let dead = vec![Val::DEAD; task.entries.len()];
    let declared = |id| tc.looks.is_declared_here(Ref(Table::Def, id));
    let done = done.and_then(|made| {
    let done = done.and_then(|made| {
    let done = done.map_err(|mut no| {
    let done = match done {
    let done = match done {
    let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(work));
    let fewer = Follows::A_WORD * u8::from(steps.is_some_and(|[asked, usual]| asked < usual));
    let found = crate::tc::not_too_deep(tc, |tc| tc, write).flatten();
    let function = here.unwrap_or_else(last);
    let given = given(&mut tc, call, task, &terms);
    let held = m.held_of(symbols);
    let here = (made_for(whole).strip_prefix(&*tc.looks.around().prefix))
    let holder = match made(whole) {
    let hover = tc
    let id = tc.m.outer_id(d.0).1;
    let it = tc.for_a_note(STEPS_FOR_WORDS, |tc| tc.by_spelling(both));
    let known = task.stands.follows.0 & !Follows::A_READING;
    let last = || segments(whole).map_while(written).last().unwrap_or(whole);
    let level = |m: &mut Machine, l| {
    let levels = std::cell::Cell::new(task.levels.0 + task.levels.1);
    let levels = tc.level_origins.iter().map(row).collect();
    let list = given.list_text;
    let listed = |arg: &c::Arg, root| matches!(arg, c::Arg::List(all) if all.iter().any(|it| listed(it, root)));
    let listed = |it: &c::Listed, root| matches!(&it.is, c::Is::Term(it) if it.term == root);
    let lists_alone =
    let looked = (done.as_ref()).is_err_and(|no| no.looked() && no.open.is_none());
    let lowest = m.level_nat(0);
    let marks = [
    let more = steps.filter(|&it| has_two_courses(row, it));
    let more_steps = Follows::MORE_STEPS * u8::from(more.is_some() && !run.second);
    let most = MOST_STEPS * usual.min(CEILING) / CEILING;
    let mut cx = Cx::empty(Lenv::new(Levels::NONE, held));
    let mut it = c::Parts {
    let mut it = c::Term {
    let mut it = found.unwrap_or_else(|| c::Parts {
    let mut options = code.options.clone();
    let mut root = |m: &mut Machine, cx: Cx, t: Tm| {
    let mut solver = Solver::default();
    let mut tc = Tc {
    let mut term = |tc: &mut Tc, cx: Cx, t: Tm, names: &[antt_values::Name]| {
    let mut terms = Loaded::of(m, &task.nodes, |f| task.clone().each_root(f));
    let mut todo = Vec::new();
    let mut under = cx;
    let mut w = Showing {
    let no = match built && no.open.is_none() && only_by_eta(tc, |tc| is_typed(tc, &no.fields)) {
    let no = match done.and_then(|made| term(tc, task, made)) {
    let notes = notes
    let notes = std::mem::take(&mut tc.notes)
    let numbers = std::cell::RefCell::new(Map::default());
    let of_a_name = |p: u32| {
    let opened = made(holder) == Some(Made::Unfolding) || own && tc.m.is_sealed(d);
    let origins = Map::from_iter(tc.level_origins.iter().copied());
    let outside = |it: Result<antt_values::BlankId, u32>| match it {
    let outside = |p: u32| {
    let prefix = &tc.looks.around().prefix;
    let read = tc.read_by_others() || tc.stands.unfoldable;
    let read = |text: TmId, it: &c::Read| Read {
    let rewrites = (row.shapes.iter()).any(|it| it.takes.contains(&c::Takes::Rest));
    let row = |&(_, (head, at, k)): &(_, (_, _, u32))| {
    let said = said(&mut tc, task, done);
    let shares = |&g: &Item| match tc.looks.row(g).kind {
    let Some(left) = left else {
    let Some(mut d) = tc.m.recurred_in() else {
    let sorts = |tc: &mut Tc| {
    let steps = steps_asked(tree, call, code);
    let symbols = task.symbols.iter().map(|&p| m.symbol_id(p)).collect();
    let texts = tree[tree[call].args].iter().map(|&text| (text, false));
    let unseen = m.var(crate::tc::RIGID as usize - 1, m.universe_at(lowest));
    let usual = code.options[k];
    let value = |m: &mut Machine, v: Val| m.quote(cx, v);
    let wanting = tc.m.found_wanting().into_iter();
    let wanting = wanting.map(|d| c::Datum::Ref(0, d)).collect();
    let whole = tc.local_name(d).unwrap_or_else(|| tc.name_of(d.0));
    let work = || {
    let write = |tc: &mut Tc| tc.within(STEPS_FOR_WORDS, |tc| parts(tc, task, &no.fields));
    let written = [Kernel::Def(id), Kernel::Sealed(id)].map(|it| tc.looks.row_of(it));
    let written = |it| {
    looks.a_call_took(broke_off.unwrap_or(tc.more(tc.steps() - began + tolls.get())));
    m.freeze();
    m.rewrite(t, &mut |m, t, _| {
    m: &mut Machine,
    m: &mut Machine,
    match part {
    moved: &'a std::cell::Cell<bool>,
    No::new(Kind::TacticRefused, Class::BoundMet, code, tc.at)
    outside: ((u32, u32), u32),
    own.args.clone_from(&task.args);
    own.each_root(&mut |it| roots.push(*it));
    Part::Row(vec![
    pub fn answer(
    pub fn at(&self, root: u32) -> Tm {
    pub fn inside<T>(
    pub fn of(
    pub fn row_ends(&self, row: u32) {
    pub idle: &'a Mutex<Vec<Worker>>,
    pub looks: &'a dyn Looks,
    pub rows: &'a Rows,
    pub session: &'a Session,
    raised: bool,
    refused: bool,
    roots.extend(task.entries.iter().rev().filter_map(|it| it.ty));
    run.left_out.set(tc.left_out.get());
    Said::No(c::No {
    second: bool,
    Some([asked.unwrap_or(usual).min(most), usual])
    stopped: &'a std::cell::Cell<Option<Box<dyn std::any::Any + Send>>>,
    t: Tm,
    task: &Task,
    tc.m.lazily = true;
    tc.m.meter.back(before);
    tc.m.meter.probe();
    tc.m.meter.probe();
    tc.m.reads_empty_types = true;
    tc.pattern_level(levels.get() - tc.first_pattern);
    tc.tree.walk(text, |t| {
    tc: &mut Tc,
    use antt_tree::ids::{Ref, Table};
    use antt_tree::names::{Made, Segment, made_for, segments};
    use c::Datum as D;
    w.finish(&mut it.nodes);
    w.w.finish(&mut it.nodes);
    w: Writer,
    wants: &'a std::cell::Cell<bool>,
    while let Some(t) = todo
    with_levels(m, t, &|p| {
    Worker, Writer,
    {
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    })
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
    };
    };
#[derive(Clone, Copy)]
#[derive(Default)]
) -> Answer {
) -> c::Note {
) -> Tm {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A task into a machine of its own, and the answer out of it.
/// `Err`: the term still names a blank or level of the task's own.
/// A match settles an entry's blanks, so a call that matches is made once.
/// antt's tactics, for the calls of one group.
/// For words: whether it holds if any two elements of an empty type are equal, and not else. A no that may be passed over leaves that to the run that seeks advice.
/// How deep the computations of one call may nest.
/// How many steps it may take to write out what a refusal shows.
/// How many steps the work of one call may take.
/// Of the term that a refusal holds as ill typed.
/// The call's context. What is open outside becomes the first blanks and level blanks of the task.
/// The definitions that the goal names, then the call's own terms (not what a listed term applies), then the types around, the nearest first.
/// The function in which the work nested too deep, and whether a line has opened it. `own`: only one that the module in hand declares.
/// The levels that are open outside the call, or are an entry's own or a name's, written as an answer writes them.
/// The machines on which the next calls of rows go on, by the rows' numbers.
/// The most that `steps n` can make of it. It lies under the default step limit, so a call that takes it all is refused.
/// The nodes of parts, and the task's own blanks that they show, each after those that its type shows.
/// The refusal of a call whose work has taken so many steps.
/// The steps that the call asks for, and the default. A default below the ceiling is that of one search among several.
/// The task's terms, by their numbers.
/// What stops the core while the task asks it is kept here, and ends the task by a limit that no tactic takes for its own.
/// What the refusal shows; a mark alone, if that takes too long to write out. A limit of the run ends the task.
/// Whether the text names a constructor whose data type has levels or parameters of the blocks around.
/// With another parameter for each, or 0.
const BY_SPELLING: &str = "a step of this call is well typed only because any two proofs of `⊥` or of a negation are equal (also in the law fields of a record), which this tactic does not use: write the step as a term, or state it with one such proof where it has two";
const NESTING: u32 = 306_000;
const STEPS_FOR_WORDS: u64 = 800_000;
const TOO_DEEP: &str = "tactic-nested-too-deep";
fn answer(
fn as_parameters(
fn context(m: &mut Machine, looks: &dyn Looks, solver: &mut Solver, task: &Task) -> (Cx, Loaded) {
fn datum(tc: &mut Tc, w: &mut Showing, part: &Part) -> c::Datum {
fn given(tc: &mut Tc, call: CallId, task: &Task, terms: &Loaded) -> Given {
fn has_two_courses(row: &Tactic, [asked, usual]: [u64; 2]) -> bool {
fn is_typed(tc: &mut Tc, fields: &Fields) -> bool {
fn named(tc: &Tc, task: &Task, terms: &Loaded) -> (&'static str, Part) {
fn names_a_blocks_own(tc: &Tc, text: TmId) -> bool {
fn only_by_eta(tc: &mut Tc, holds: impl Fn(&mut Tc) -> bool) -> bool {
fn parts(tc: &mut Tc, task: &Task, fields: &Fields) -> c::Parts {
fn recurs(tc: &mut Tc, own: bool) -> Part {
fn remark(
fn row(tc: &mut Tc, w: &mut Showing, all: &Fields) -> Vec<(String, c::Datum)> {
fn said(tc: &mut Tc, task: &Task, done: Res<Made>) -> Said {
fn steps_asked(tree: &Tree, call: CallId, code: &Code) -> Option<[u64; 2]> {
fn term(tc: &mut Tc, task: &Task, made: Made) -> Res<c::Term> {
fn words(tc: &mut Tc, task: &Task, no: &No) -> c::Parts {
impl Around for Outside<'_> {
impl Loaded {
impl Outside<'_> {
impl Showing {
impl Tactics<'_> {
impl Tactics<'_> {
pub const CEILING: u64 = 10_000_000;
pub const MOST_STEPS: u64 = 32_000_000;
pub fn broke_off(tc: &Tc, ceiling: u64) -> Box<No> {
pub struct Loaded(antt_values::Map<u32, Tm>);
pub struct Rows(std::cell::RefCell<Vec<(u32, Worker)>>);
pub struct Tactics<'a> {
pub(crate) fn with_levels(m: &mut Machine, t: Tm, put: &dyn Fn(u32) -> Option<u32>) -> Tm {
struct Outside<'a> {
struct Run<'a> {
struct Showing {
use antt_refiner::{Items, Solver, limit_of};
use antt_tree::call::{self as c, Answer, Around, Follows, Said, Tactic, Task};
use antt_tree::finding::Kind;
use antt_tree::looks::Looks;
use antt_tree::rows::{self, Kernel};
use antt_tree::syntax::{self, CallId, Item, TmId};
use antt_tree::{Place, Tree};
use antt_values::{
use crate::list::{Entry, Given, Head, Is, Read};
use crate::no::{Class, Fields, No, Part, Res};
use crate::tc::Tc;
use crate::{Code, Made};
use std::sync::Mutex;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
