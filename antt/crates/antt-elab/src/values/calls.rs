





















































                                    || hands_its_eliminator_on(ts, body))
                                && (through == Some(ByCases::ThroughAMemo)
                            !alone
                        && self.the_call_alone_waits(&link, waiting.len()))
                        (&stuck, waiting.len()),
                        .is_some_and(|clause| !clause.of.unsure.is_empty())
                        calls,
                        Some(_) if heads.is_none() => true,
                        std::slice::from_ref(link),
                        through => {
                        }
                    && !self.another_call_is_stuck(
                    && (calls.kept.borrow().last()).is_some_and(|kept| kept.computed == computed)
                    && (self.clause_of(&stuck, outermost, calls))
                    && self.spines(r, x.frames(), y.frames())
                    )
                    .all(|(a, b)| held.values(self, *a, b))
                    .is_some()
                    .the_proposed_call(stuck, k, &Clause { of, motive })
                    _ => parts - 1,
                    _ => return None,
                    a = of;
                    ArgumentFrom::Con(_, fields) => parts - 1 + fields,
                    Frame::App(a) => *a,
                    heads => match calls.by_cases(def) {
                    let (c, d) = (r.eliminator(c), r.eliminator(d));
                    let a = self.force_full(a);
                    let a = self.held(clause.motive, level);
                    let c = self.m.con_id(c.data.0, c.con);
                    let fields = args.split_off(args.len().checked_sub(fields as usize)?);
                    let fields = args.split_off(args.len().checked_sub(n as usize)?);
                    let ty = r.m.entry_type(ty, new::FIELDS, k, |_, j| fields.get(j));
                    matches!(self.stuck(a), Some((head @ Head::Var(_), _)) if head == stuck.0)
                    return false;
                    self.argument(q, &At::Unknown, a, unf, computes)
                    self.constructor_at(c, &fields)
                    self.m.con_value(c, &fields)
                    self.value(r, fields.get(k), ty)
                    self.values(r, c, d)
                    Some(Heads::AnEliminator) => true,
                    || calls.seen.can_be_written_here(def)
                    },
                && !link.rest().iter().any(is_elim)
                && (alone
                && (args.iter().zip(arguments(link.frames())))
                && calls.seen.can_be_written_here(link.def)
                && calls.seen.is_a_pattern(link.def)
                && calls.seen.is_a_written_definition(def)
                && let Some(body) = self.body_through_a_seal(def)
                && let Some(its) = r.m.type_of(w).some()
                && link.rest().is_empty()
                && link.spine.arguments() == args.len()
                && match headed_by_an_elimination(ts, body) {
                && self.types(r, its, ty)
                (0..fields.len()).try_for_each(|k| {
                (_, Some((_, body))) => parts.push((body, binders)),
                (Frame::App(x), Frame::App(y)) => self.values(r, x, y),
                (Frame::Elim(c), Frame::Elim(d)) => {
                (handed_on, t) = (false, bound_to);
                (labels == r.m.labels(ty)).then_some(())?;
                (r.m.con_ref(c).data == sort).then_some(())
                (Some(i), _) => free.push(i - binders),
                (View::Con(_, fields), Tm::Con(..)) | (View::Rec(_, fields), Tm::Rec(_)) => fields,
                (x.def, x.lv.levels()) == (y.def, y.lv.levels())
                ..it.of.clone()
                ..unf
                .all(is_app)
                .and_then(|clause| self.call_of_the_clause(q, &parts[k..=end], clause, unf));
                .args
                .data(c.data)
                .filter(|a| matches!(a, ArgumentFrom::Con(d, _) if d == c));
                .filter(|it| !it.of.proposed || self.the_proposed_call(&stuck, k, it).is_some())
                .get(k + 1 + clause.of.after as usize..)
                .is_some_and(|it| &*it.sorts[0].name == "Prim.Id")
                .iter()
                .iter()
                .then_some((clause.of.function, args))
                .unwrap_or_default();
                // (what the function is applied to in its own body is no eliminator handed on)
                _ => continue,
                _ => false,
                _ => parts.extend(r.m.terms.kids(part).map(|(c, k)| (c, binders + k))),
                _ => unreachable!("asked above"),
                _ if r.m.terms.loose(part) <= binders || !met.insert((part, binders)) => {}
                _ if r.same_frame(x, y) => true,
                ArgumentFrom::After(j) => match upto.get(k + 1 + j as usize)? {
                ArgumentFrom::After(k) => *after.get(k as usize)?,
                ArgumentFrom::Con(c, fields) => {
                ArgumentFrom::Con(c, n) => {
                ArgumentFrom::Env(level) => self.held(clause.motive, level),
                ArgumentFrom::Env(level) => {
                ArgumentFrom::StuckOn => self.upto(stuck, k),
                ArgumentFrom::StuckOn => stuck_on,
                as_it_stands: true,
                before -= 1;
                binders.push(None);
                binders.push(Some(v));
                binders.truncate(at);
                break;
                clause,
                env = r.m.push_on(env, *value);
                Frame::App(a) => Tm::App(call, self.quote_at_how(q, &stuck.1.at(j), a, unf)),
                Frame::Proj(label) => Tm::Proj(call, self.name(label)),
                handed_on |= matches!(ts.get(a), Tm::Elim(..));
                Head::Sealed(d, lv.levels())
                held,
                k,
                last = Some(link);
                let (c, _) = r.m.as_con(v)?;
                let (its, args) = r.m.function(eliminator);
                let (its, args) = r.m.function(v);
                let (x, y) = (r.m.scope_of(a), r.m.scope_of(b));
                let alike = |&i: &u32| self.values(r, r.m.at_index(x, i), r.m.at_index(y, i));
                let at = binders.len().checked_sub(1 + i as usize);
                let dom = self.m.pi_dom(pi);
                let eliminator = r.eliminator(frame);
                let field = |r: &mut Reader<'_, 'h>, j, ty| self.value(r, values.get(j), ty);
                let field = |r: &mut Reader<'_, 'h>, j: usize, ty| self.step(r, fields[j], ty);
                let fields = self.last_steps(step, n as usize);
                let free = self.mentions(r, r.m.text_in(a));
                let its = r.m.along(its, args, false);
                let pi = Some(self.m.force(ty)).filter(|it| it.tag() == Tag::Pi)?;
                let Some((at, bound_to)) = at.and_then(|at| Some((at, binders[at]?))) else {
                let values = Vec::from_iter(fields.iter().map(|field| self.made[*field]));
                link.rest().is_empty()
                made,
                None => self.argument(q, &link.spine.at(k), a, unf, calls.computes_arguments),
                None => self.quote_at_how(q, &link.spine.at(k), a, unf),
                parts = match self.clause.args[before] {
                parts.push((self.m.force(field), read));
                r.m.along(its, args, true).some()
                read.push((*x, u));
                return false;
                return false;
                return free.is_some_and(|free| free.iter().all(alike));
                return self.constructor(r, (c, &values), ty, &field);
                return Some(());
                self.constructor(r, (r.con(c), &values.to_vec()), ty, &field)
                self.held.values(r, its, ty).then_some(())
                self.same_eliminator(a, b)
                self.step();
                Some((_, read)) => *read,
                Some((_, u)) => *u,
                stuck,
                stuck_on = Some(part);
                t = b;
                t = b;
                t = f;
                ty = self.m.pi_cod(pi, typing.made[step]);
                typing.step(self, step, dom)?;
                unf
                Unfolding::Nothing.into()
                unsure,
                while let Tm::App(of, _) = ts.get(a) {
                |a: &ArgumentFrom| matches!(a, ArgumentFrom::Con(d, _) if d.data == c.data);
                || arguments(given).any(|a| {
                || self
                }
                }
                }
                }
                }
                }
                })
                });
                },
                };
                };
            !several
            && last.as_ref().is_some_and(|link| {
            && let Some(part) = below(self.ts, &waiting[told - 1], parts[told])
            && xs.iter().zip(ys).all(|(x, y)| match (*x, *y) {
            (_, Some((d, lv))) => Head::Assumed(d, lv.levels()),
            (_, Some((d, lv))) if self.g.def(d).is_some_and(|it| it.body == DefBody::Sealed) => {
            (_, View::Data(sort, ..)) if r.is_a_literal(v) => {
            (a, b) = (r.m.pi_cod(p, x), r.m.pi_cod(q, x));
            (ArgumentFrom::After(j), _) => r.type_at(&self.stuck.at(self.k + 1 + j as usize)),
            (ArgumentFrom::Con(c, n), _) => {
            (ArgumentFrom::StuckOn, Frame::Elim(frame)) => {
            (Frame::App(a), Frame::App(b)) => a == b,
            (Frame::ExtApp(a), Frame::ExtApp(b)) | (Frame::Elim(a), Frame::Elim(b)) => {
            (Frame::Proj(a), Frame::Proj(b)) => a == b,
            (Some(x), Some(y)) => {
            (View::Con(c, values), _) => {
            (View::Data(..) | View::Record(..), View::Type(_)) => {
            (View::Rec(labels, fields), View::RecTy(..) | View::Record(..)) => {
            (View::Var(x), _) => Head::Meta(x),
            (View::Var(x), _) if x < METAS => Head::Var(x),
            .enumerate()
            .filter(|it| it.env == around)
            .into_iter()
            .iter()
            .map(|(body, around)| (motive, body, around))
            .map(|of| Clause { of, motive });
            .skip(k + 1 + clause.of.after as usize)
            // (An argument that the constructors hold has been read.)
            // (what the eliminator is applied to beyond what it takes, the call is applied to)
            [] => link.v,
            _ => false,
            _ => false,
            _ => Head::Unstable(spine.head),
            _ => None,
            _ => None,
            _ => return false,
            _ => self.upto(&link.spine, link.spine.arguments()),
            _ => v,
            _ if !self.clause.unsure[step] => return Some(()),
            a == b || self.head_forms(r, a, b)
            a,
            all.iter().any(|it| it.args.iter().any(of_its_type))
            all.retain(fits);
            args.extend(arguments(beyond));
            args.push(a);
            args.push(u);
            at,
            at,
            beyond
            call = ts.add(match frame {
            call = ts.add(Tm::App(call, self.argument(q, &At::Unknown, a, unf, false)));
            call = ts.add(Tm::App(call, u));
            call = ts.add(Tm::App(call, u));
            call,
            call,
            call,
            calls.kept.borrow_mut().pop();
            calls.patterns.get() < PATTERNS_KEPT
            clippy::disallowed_methods,
            Clo | Pi if levels() => {
            computed,
            computed,
            computed: computed_,
            computes_arguments: false,
            Data | Record | ElimPart | DataPart | RecordPart | PathConPart if levels() => 1,
            def,
            depth,
            depth,
            depth,
            each(v);
            each.extend(kept);
            false => self.value(r, self.made[step], ty),
            field(r, j, its)?;
            for (field, read) in fields.iter().zip(ts.children(its)) {
            for step in typing.last_steps(typing.made.len(), usize::MAX) {
            found: Default::default(),
            given => given,
            glued: true,
            head => return handed_on && matches!(head, Tm::Def(..)),
            hidden.set(of.is_none_or(|of| self.is_hidden((of, label), calls)));
            How {
            if !self.types(r, dom, other) {
            if [p.tag(), q.tag()] != [Tag::Pi; 2] || self.held.left.get() == 0 {
            if calls.seen.label_is_hidden(RecordId(self.m.outer_id(id.0).1), label))
            if computes {
            if k == outermost {
            if let (Frame::App(x), Tm::App(_, u)) = (frame, ts.get(part)) {
            if let new::globals::Field::Ext(_) = con.fields[j] {
            if w.neutral()
            if waits
            its.count() >= cases.iter().filter(|d| **d == c).count()
            its.frames.len() + link.rest().len() == waiting && its.frames.iter().any(is_elim)
            kept: Default::default(),
            last = Some(next);
            left: HELD_PAIRS.into(),
            let (a, b) = (r.force_full(a.v), r.force_full(b.v));
            let (clause, held) = (&clause.of, OneValue::new());
            let (def, alone) = (link.def, link.rest().is_empty());
            let (dom, other) = (r.m.pi_dom(p), r.m.pi_dom(q));
            let (p, q) = (r.m.force(a), r.m.force(b));
            let a = match *from {
            let beyond = waiting
            let clause = self.clause_of(stuck, k, calls).filter(|c| c.of.proposed)?;
            let end = (k + 1..all).find(|&j| !is_app(&waiting[j])).unwrap_or(all);
            let fields = match (self.m.view(part), ts.get(its)) {
            let given = &link.frames()[..link.spine.arguments()];
            let index = r.m.eval_in(env, index);
            let its = it
            let its = r.m.entry_type(ty, r.m.con_ref(c).at, j, |_, k| values[k]);
            let kept = (self.clause_of(&stuck, k, calls))
            let mut args = self.the_proposed_call(stuck, k, &clause)?;
            let mut parts = 1;
            let mut ty = self.m.def_type(d, lv);
            let of = EliminatorOf {
            let of = self.type_at(at);
            let of_its_type =
            let Some(of) = below(ts, frame, part) else {
            let typing = Typing {
            let u = match *from {
            let u = match parts.iter().find(|(part, _)| *part == value) {
            let u = match read.iter().find(|(x, _)| *x == a) {
            let unsure = vec![true; it.of.args.len()];
            let value = self.m.force(a);
            let waits = alone
            let x = r.m.variable(METAS - 1 - self.held.left.get(), dom).1;
            lets: None,
            link.def == function
            lv,
            made.push(a);
            match (r.m.terms.var(part), super::marks::under(r.m, part)) {
            mentioned: Default::default(),
            names: None,
            new::Levels::NONE => self.m.out().identity(n),
            next += 1;
            next = self.unfolding(link.whnf());
            next = self.unfolding(next);
            nodes_left: HELD_NODES.into(),
            part = of;
            parts[told] = part;
            patterns: Default::default(),
            q
            q,
            q,
            q.within(self.steps() + ARGUMENT_STEPS)
            read,
            reason = "the name of a type that the body in hand eliminates"
            Rec | Con => 0,
            return false;
            return false;
            return false;
            return false;
            return false;
            return None;
            return None;
            return None;
            return None;
            return Ok(w);
            return Ok(w);
            return Ok(w);
            return self.through_a_pattern(q, at, (v, w), unf, calls);
            return Some((call, true));
            return Some((computed, true));
            return Some(Rc::clone(known));
            return true;
            return true;
            return x.0 == y.0 && self.spines(r, &x.1.frames, &y.1.frames);
            room: None,
            seen,
            self.found.borrow_mut().insert((a.v, b.v));
            self.g
            self.held.values(r, index, its)
            self.m.def_id(clause.of.function.0),
            self.m.scope_of(clause.motive).lv,
            self.nodes_left.set(self.nodes_left.get().checked_sub(1)?);
            self.step();
            shortens: None,
            Some(Cases) => r.m.elim_part(v, None),
            spec,
            spine,
            statements: None,
            steps.push(before - 1);
            stuck_on,
            stuck_on,
            stuck_on,
            Tm::App(f, mut a) => {
            Tm::Lam(_, b) | Tm::LamP(_, b) => {
            Tm::Let(_, _, v, b) => {
            Tm::The(_, b) => t = b,
            Tm::Var(Ix(i)) => {
            told -= 1;
            true => Some(()),
            v = self.m.cell(v);
            v: self.v,
            v: w.v,
            w.v,
            weighed: Default::default(),
            while parts > 0 {
            whole &= kept.is_some();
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
            } else {
            })
            });
            });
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
        !links.iter().any(|link| {
        #[expect(
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self,
        &self.spine.frames
        &self.spine.frames[self.spine.arguments()..]
        ((data, sort) == (of, con.sort)).then_some(())?;
        (c, values): (ConRef, &[Val]),
        (calls.kept.borrow_mut()).push(WrittenCall {
        (calls.kept.borrow_mut()).push(WrittenCall {
        (clause.of.proposed && through_a_memo && calls.seen.can_be_written_here(f)).then_some(())?;
        (d, Lenv::new(levels, lv.held()))
        (Frame::App(_), Tm::App(of, _)) | (Frame::Proj(_), Tm::Proj(of, _)) => of,
        (Frame::Elim(_), Tm::App(_, of)) => of,
        (Frame::ExtApp(_), Tm::ExtApp(run)) => ts.arg(run, 0),
        (head, stuck): &(Head, Spine),
        (its == *head && OneValue::new().spines(self, &come_to.frames, upto)).then_some(args)
        (self.seen).eliminators_are_shown_as_calls(t, &self.spec.place.symbols, self.read)
        (stuck, nframes): (&(Head, Spine), usize),
        (v, w): (Val, Whnf),
        (xs.from(from).iter().zip(ys.from(from).iter())).all(|(x, y)| self.values(r, x, y))
        )
        );
        );
        )]
        // (not those of a type that no call shows, as an index equation's)
        // (one alone may be of another case than this one, which has no call)
        // (what the eliminator's own type says of what it eliminates, and of what it is applied to)
        // (Where one of them is not told, the caller may know a call that stands written for the whole, whose arguments are read from values.)
        // (Where the closure's call has an `unsure` list and is the very call that stands written, the written one stays: its arguments read as their author wrote them.)
        // `parts[k]`: the part of `computed` that the head and the first `k` frames are, as far down as it is told
        // A link that has a projection or dimensions after its arguments, `(gb tt n).1`, is that value only together with those: its call is what stands beneath them. It counts only if the value
        // An argument of the call that the stuck value still holds has been read. Read again, a nest of such calls would cost twice as much at each level.
        // Each eliminator that waits, with the arguments that follow it. All of the value is told if each of them is.
        // is stuck on the variable at the head of one of its arguments, and the call alone is stuck.
        // the parts of the value with what was read for them, outermost first
        // what the call itself has come to: `computed`, beneath what follows the call's arguments
        _ => None,
        _ => return None,
        alike.then_some(())
        all.next().filter(|_| all.next().is_none())
        at: &At<'_>,
        at: &At<'_>,
        at: &At<'_>,
        calls.kept.borrow_mut().extend(each);
        calls.patterns.set(calls.patterns.get() + 1);
        calls: &WrittenCalls<'_>,
        calls: &WrittenCalls<'_>,
        calls: &WrittenCalls<'_>,
        calls: &WrittenCalls<'_>,
        calls: &WrittenCalls<'_>,
        calls: &WrittenCalls<'_>,
        clause: &Clause,
        clause: Clause,
        clippy::disallowed_fields,
        clippy::disallowed_methods,
        each.retain(|kept: &WrittenCall| whole || !read_anyway || kept.computed != computed);
        else {
        Err(computed)
        Err(computed)
        field: &dyn Fn(&mut Reader<'_, 'h>, usize, Val) -> Option<()>,
        for (j, &frame) in waiting
        for (j, value) in values.iter().enumerate() {
        for (k, a) in arguments(&link.frames()[..link.spine.arguments()]).enumerate() {
        for (k, a) in arguments(link.frames()).enumerate() {
        for (k, frame) in waiting.iter().enumerate().rev() {
        for a in args {
        for from in &clause.of.args {
        for from in &clause.of.args {
        for k in (told..all).filter(|&k| is_elim(&waiting[k])) {
        for w in [folded, v] {
        Frame::App(x) => Some(*x),
        free.dedup();
        free.sort_unstable();
        if !calls.computes_arguments && calls.shown_as_calls(computed) {
        if !read_anyway && (0..waiting.len()).all(|k| self.clause_of(&stuck, k, calls).is_none()) {
        if (kind, r.m.aux(a)) != (other, r.m.aux(b)) || matches!(kind, Big | Str) {
        if a == b {
        if a == b || self.found.borrow().contains(&(a.v, b.v)) {
        if all.len() > 1 {
        if bound && self.steps() > q.until {
        if clause.of.unsure.contains(&true) {
        if let (Some(x), Some(y)) = (r.stuck(a), r.stuck(b)) {
        if let Some((hidden, calls)) = how.checks() {
        if let Some(call) = self.confirmed_call(q, &stuck, unf, calls) {
        if let Some(known) = self.mentioned.borrow().get(&t) {
        if one {
        if stays {
        if w.v.tag() == Tag::Con {
        if xs.len() != ys.len() {
        k: usize,
        k: usize,
        let (&stuck_on, &computed) = (parts.first()?, parts.last()?);
        let (a, b) = (r.force(a), r.force(b));
        let (cases, others): (Vec<&ConRef>, Vec<_>) = cases.iter().partition(shown);
        let (computed_, depth) = (come_to, q.lvl);
        let (d, lv) = (
        let (d, lv) = self.function_of(clause);
        let (def, lv) = self.reference(spine.head)?;
        let (folded, v) = (r.force(v).v, r.m.force(v));
        let (its, come_to) = self.stuck(come_to)?;
        let (motive, body, around) = self.motive_of(frame)?;
        let (mut args, mut made): (Vec<Val>, _) = (Vec::new(), Vec::new());
        let (mut next, mut last) = (self.force(v), None);
        let (mut next, mut last) = (self.force(v), None);
        let (mut parts, mut free, mut met) = (vec![(t, 0)], Vec::new(), new::Set::default());
        let (mut parts, mut next) = (vec![(w.v, computed)], 0);
        let (mut parts, mut told) = (vec![computed; all + 1], all);
        let (mut read, mut part, mut stuck_on) = (Vec::new(), computed, None);
        let (mut whole, mut each) = (told == 0, Vec::new());
        let (Some(kind), Some(other)) = (r.m.kind_of(a), r.m.kind_of(b)) else {
        let (stuck_on, depth) = (None, q.lvl);
        let (stuck_on, depth) = (Some(stuck_on), q.lvl);
        let (ts, computed) = (self.ts, self.quote_at_how(q, at, w.v, unf));
        let (ts, waiting) = (self.ts, &stuck.1.frames);
        let (ty, c) = (r.m.force(ty), r.m.con_id(c.data.0, c.con));
        let (View::Data(data, sort, lv, _), (of, _, con, _)) = (r.m.view(ty), r.m.con_of(c)) else {
        let (w, ts) = (self.force_full(v), self.ts);
        let (xs, ys) = (r.m.parts(a), r.m.parts(b));
        let [a, b] = [a.v, b.v].map(|v| match r.m.kind_of(v) {
        let after = Vec::from_iter(parts[2..].iter().map(|part| ts.children(*part)[1]));
        let alike = indices.all(|(&index, its)| {
        let all = all
        let all = waiting.len();
        let alone = self.force_full(call);
        let an_equation = |c: &&ConRef| {
        let args = self.the_proposed_call(stuck, k, &clause)?;
        let at = 2 + self.m.params(part).len() + self.m.aux(frame) as usize;
        let beyond = after.get(clause.of.after as usize..)?;
        let bound = !clause.of.unsure.is_empty();
        let call = (args.iter().chain(beyond)).fold(head, |f, &u| ts.add(Tm::App(f, u)));
        let call = match link.rest() {
        let call = self.m.call_value(d, lv, &args);
        let cases = super::marks::of(self.m, &super::copy_of(self.g).marked, motive)?.2;
        let clause = self.clause_of(stuck, k, calls)?;
        let come_to = (link.rest().iter()).try_rfold(computed, |t, frame| below(ts, frame, t));
        let come_to = come_to.ok_or(computed)?;
        let come_to = self.force_full(call);
        let computed = self.quote_at_how(
        let computes = computes || self.stuck(w).is_some();
        let computes = unf.written_calls.is_some_and(|it| it.computes_arguments);
        let f = clause.of.function;
        let fits = |it: &EliminatorOf| cases.iter().all(|c| has(it, c));
        let folded = match (r.link(a), r.link(b)) {
        let Frame::Elim(frame) = stuck.1.frames[k] else {
        let free: Rc<[u32]> = free.into();
        let from = match kind {
        let has = |it: &EliminatorOf, c: &ConRef| {
        let head = match (self.m.view(spine.head), self.reference(spine.head)) {
        let head = self.quote_function(&clause);
        let held = OneValue::new();
        let k = waiting.iter().position(|it| !plain(it))?;
        let levels = match lv.levels() {
        let levels = || Lenv::of(xs.get(0)).levels() == Lenv::of(ys.get(0)).levels();
        let link = last.and_then(|it| self.link(it)).filter(|link| {
        let link = last.filter(|_| !told || stays).ok_or(computed)?;
        let lv = self.function_of(clause).1;
        let motive = self.m.open(self.m.part(part, at));
        let mut all = all.filter(|it| {
        let mut all = calls.seen.clauses(body);
        let mut args: Vec<TmId> = Vec::new();
        let mut call = self.quote_def_ref(link.def, link.lv);
        let mut call = self.quote_def_ref(link.def, link.lv);
        let mut call = self.quote_function(&clause);
        let mut env = r.m.push_all(Scope::empty(lv), r.m.params(ty).iter());
        let mut indices = con.indices.iter().zip(r.m.indices(ty).iter());
        let mut steps = Vec::new();
        let n = self.m.levels_of(d);
        let of = self.m.force(of);
        let one = folded || {
        let part = self.m.elim_part(self.m.part(frame, 1), None);
        let plain = |it: &Frame| matches!(it, Frame::App(_) | Frame::Proj(_));
        let q = if bound {
        let several = all.len() > 1 || !all.iter().all(fits) || !others.iter().all(an_equation);
        let shown = |c: &&ConRef| {
        let Some((computed, told)) = self.stuck_as_calls(q, at, w, last.is_some(), unf, calls)
        let Some((function, args)) = told else {
        let Some(left) = self.left.get().checked_sub(1) else {
        let Some(link) = link else { return Ok(w) };
        let Some(outermost) = waiting.iter().rposition(is_elim) else {
        let Some(stuck) = self.stuck(w) else {
        let spine = stuck.then(|| self.spine(w.v))?;
        let spine = w.glued.then(|| self.spine(w.v))?;
        let stays = told
        let stuck = !w.glued && w.v.stuck() && self.m.kind(w.v) != Kind::StuckHCom;
        let stuck = self.stuck(w)?;
        let through_a_memo = calls.by_cases(f) == Some(ByCases::ThroughAMemo);
        let told = match (self.clause.args[step], self.stuck.frames[self.k]) {
        let told = waiting.iter().rposition(is_elim).and_then(|k| {
        let ts = self.ts;
        let ty = r.m.force(ty);
        let upto = stuck.frames.get(..k + 1 + clause.of.after as usize)?;
        let w = self.force_full(a);
        let waiting = &stuck.1.frames;
        let waiting = &stuck.1.frames;
        let waiting = &stuck.1.frames[..nframes];
        links: &[Link],
        match (*a, *b) {
        match (r.m.view(v), r.m.view(ty)) {
        match told.is_some_and(|told| self.types(r, told, ty)) {
        match ts.get(t) {
        matches!(self.m.view(of), View::Record(id, ..)
        mut unf: How<'_>,
        one
        OneValue {
        parts: &[TmId],
        q: Q,
        q: Q,
        q: Q,
        q: Q,
        q: Q,
        r.m.deeper();
        r.m.deeper();
        r.m.meter.probe();
        r.step();
        r: &mut Reader<'_, 'h>,
        read: &'a crate::elab::BodiesRead,
        read_anyway: bool,
        reason = "the task has looked at it"
        seen: Seen<'a>,
        self.held.left.set(self.held.left.get().checked_sub(1)?);
        self.left.set(left);
        self.m.at_level(self.m.scope_of(motive), level)
        self.m.meter.probe();
        self.m.meter.probe();
        self.marked(motive)
        self.mentioned.borrow_mut().insert(t, Rc::clone(&free));
        self.quote_at_how(
        self.quote_def_ref(clause.of.function, lv)
        self.seen.by_cases(d, &self.spec.place.symbols)
        self.seen.left_out_at(&self.spec.place, head)
        self.spec.names.unwritable.get(level as usize) == Some(&true)
        self.stuck(alone).is_some_and(|(_, its)| {
        Some((computed, whole))
        Some((head, spine))
        Some(call)
        Some(free)
        Some(Link {
        Some(WrittenCall {
        spec: &'a crate::elab::NfSpec,
        steps
        steps.reverse();
        stuck: &(Head, Spine),
        stuck: &(Head, Spine),
        super::marks::of(self.m, &super::copy_of(self.g).marked, f).map(|it| (it.0, it.1))
        true
        ty: Val,
        unf.calls = Some(unf.calls.map(|_| Stands::Inside)?);
        unf: How<'_>,
        unf: How<'_>,
        unf: How<'_>,
        unf: How<'_>,
        use Kind::*;
        v
        v: Val,
        w: Whnf,
        waiting[k + 1..].iter().all(plain).then_some(())?;
        while !self.held.values(r, a, b) {
        while let Some(&(part, its)) = parts.get(next).filter(|_| parts.len() < PATTERNS_KEPT) {
        while let Some((part, binders)) = parts.pop() {
        while let Some(link) = self.link(next) {
        while next.glued {
        while steps.len() < n && before > 0 {
        while told > 0
        while v.tag() == Tag::Cell && self.m.cell(v) != Val::NONE {
        Whnf {
        whole = whole || calls.computes_arguments && calls.shown_as_calls(computed);
        WrittenCalls {
        xs.len() == ys.len()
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
    #[expect(
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    ) -> bool {
    ) -> Option<()> {
    ) -> Option<(TmId, bool)> {
    ) -> Option<Clause> {
    ) -> Option<TmId> {
    ) -> Option<Vec<Val>> {
    ) -> Option<WrittenCall> {
    ) -> Result<Whnf, TmId> {
    ) -> Result<Whnf, TmId> {
    ) -> Self {
    )]
    /// `None`, and nothing is read, if `w` is not stuck, or none of them is such an eliminator and `read_anyway` is not set.
    /// `Some`: a long call gives way to a form that seems much shorter, and this is set when one has
    /// `Some`: a λ that states something is computed under, and this is set when that was tried
    /// `Some`: how many more values are read. The rest is left out.
    /// `Some`: the reading measures a form. While the cell is true it counts words and checks nothing; once it is cleared, a field that the place cannot write sets it again.
    /// `v` forced through every call; or, `Err`, the term that it reads back to, where it has come to a stuck eliminator. If the match would not show that
    /// `w`, the constructor that `v` comes to; or, `Err`, the term that it reads back to, if the last call on the way is of a definition marked `pattern`: `calls` is told it.
    /// a sealed constant that does not unfold here
    /// All arguments of a call that is kept are computed: `2 + x` for `two + x`.
    /// An argument that is not stuck itself has been used up, is never used, or stands in the eliminator's own arguments: like those, it is read as it was written.
    /// and evaluation confirms the call.
    /// around it, or whose call alone is found to compute to it.
    /// as a call, `calls` is told what [`Self::stuck_as_calls`] finds, or else the last call on the way there of a function by cases that has a name.
    /// for that applied to one argument more each.
    /// how many calls for constructors were begun
    /// how many more values such a reading reads
    /// how many pairs may still be looked at, and how many nodes of terms
    /// If set, the part in hand is not read.
    /// In a form that keeps calls: the call that the stuck value is, written without a reading of its one eliminator, if the function recurses through a memo, the place can write its name,
    /// Of a head form that is stuck.
    /// Of the term that was read for a stuck value: whether every eliminator that waits in it will be shown as a call.
    /// Sets [`Asked::counting`] if the record literal that stands at `at` may have a field so labeled that the place cannot write.
    /// The arguments of the call that `clause` proposes, if that call computes to the stuck value under its first frames: up to the eliminator at frame `k` and the arguments that this takes.
    /// the bodies that count as read
    /// The call must be well typed: whoever proposes it sees to that, or marks the arguments that it is not sure of, and those are typed here before anything is applied.
    /// The call that a stuck eliminator with its arguments is. `parts`: the terms that were read for what it is stuck on, for it applied to that, and
    /// the calls that were kept: because the match would not show one, or for constructors
    /// the context's definitions whose values are written by their variables
    /// the form that was chosen for a value, by where it stands and whether it was only measured
    /// The free variables of `t`. `None`: there are no nodes left to go over.
    /// The function, at the levels of its eliminator.
    /// The motive of the eliminator, for the sort that it eliminates, if it is a marked λ: with what it marks and the number of variables around it.
    /// The steps that make the last `n` terms on the stack, or all of them, as it stands before the step `before`: the first first.
    /// the stuck value, and which of its frames the eliminator is
    /// The term that the stuck value `w` reads back to (or its call: [`Self::confirmed_call`]), and whether all of it will be shown as a call. `calls` is told the call that each eliminator
    /// the value of each entry of the clause's `args`. An entry is a step: it puts a term on a stack, and a `Con` first takes its fields off.
    /// The whole link has come to a stuck value of `waiting` frames. Whether the call ALONE is stuck with an eliminator waiting in it: then the link's other frames have only been put on that value.
    /// the written `let`s that a computed form may show by name
    /// waiting in it is, where that is an eliminator of a function by cases and the match does not name them all; a call that is only proposed, if evaluation confirms it.
    /// What a cell has come to so far.
    /// What stands after its arguments.
    /// What the motive holds for the variable of this level.
    /// Whether `v` has the type `ty`: a stuck value or a call by its own type, a constructor or a record value by its fields, a literal by its sort, a declared type by its former's type.
    /// Whether the constructor at `values` has the type `ty`: that is its sort, each field has its type, which `field` is asked, and the constructor's indices are the type's.
    /// Whether the field so labeled of the type `of` is private to another module than the place's.
    /// Whether the stuck value, in its first `nframes` frames, is confirmed to be a call other than each of `links`.
    /// Whether two types are one. Two function types are held at a variable of their domain, which nothing reads back.
    /// Whether what the step makes has the type `ty`.
    /// Which eliminator of which function by cases the frame `k` of a stuck value is. Of several, the one that has the constructors of the cases
    /// Which of the first 64 arguments of a head a text at the place leaves out as a rule.
    Assumed(DefId, new::Levels),
    clause: &'a EliminatorOf,
    fn argument(&mut self, q: Q, at: &At<'_>, a: Val, unf: How<'_>, computes: bool) -> TmId {
    fn call_of_the_clause(
    fn clause_of(
    fn confirmed_call(
    fn constructor(
    fn function_of(&mut self, clause: &Clause) -> (new::DefId, Lenv) {
    fn head_forms(&self, r: &mut Reader<'_, '_>, a: Whnf, b: Whnf) -> bool {
    fn last_steps(&self, mut before: usize, n: usize) -> Vec<usize> {
    fn mentions(&self, r: &mut Reader<'_, '_>, t: new::Tm) -> Option<Rc<[u32]>> {
    fn new() -> OneValue {
    fn shown_as_calls(&self, t: TmId) -> bool {
    fn spines(&self, r: &mut Reader<'_, '_>, xs: &[Frame], ys: &[Frame]) -> bool {
    fn step(&self, r: &mut Reader<'_, 'h>, step: usize, ty: Val) -> Option<()> {
    fn the_proposed_call(
    fn through_a_pattern(
    fn types(&self, r: &mut Reader<'_, 'h>, mut a: Val, mut b: Val) -> bool {
    fn value(&self, r: &mut Reader<'_, 'h>, v: Val, ty: Val) -> Option<()> {
    fn values(&self, r: &mut Reader<'_, '_>, a: Val, b: Val) -> bool {
    found: RefCell<Set<(Val, Val)>>,
    frames.iter().filter_map(|f| match f {
    held: OneValue,
    k: usize,
    left: Cell<u32>,
    let mut binders: Vec<Option<TmId>> = Vec::new();
    let mut handed_on = false;
    loop {
    made: Vec<Val>,
    matches!(f, Frame::App(_))
    matches!(f, Frame::Elim(_))
    mentioned: RefCell<Map<new::Tm, Rc<[u32]>>>,
    Meta(u32),
    nodes_left: Cell<u32>,
    pub(crate) computes_arguments: bool,
    pub(crate) fn as_computed(&self, mut v: Val, mut each: impl FnMut(Val)) -> Val {
    pub(crate) fn at(
    pub(crate) kept: RefCell<Vec<WrittenCall>>,
    pub(crate) lets: Option<LetsShown<'a>>,
    pub(crate) names: Option<&'a Lets>,
    pub(crate) read: &'a crate::elab::BodiesRead,
    pub(crate) room: Option<&'a Cell<u32>>,
    pub(crate) seen: Seen<'a>,
    pub(crate) shortens: Option<&'a Cell<bool>>,
    pub(crate) spec: &'a crate::elab::NfSpec,
    pub(crate) statements: Option<&'a Cell<bool>>,
    pub(super) counting: Option<Cell<bool>>,
    pub(super) def: DefId,
    pub(super) fired: Cell<bool>,
    pub(super) fn another_call_is_stuck(
    pub(super) fn by_cases(&self, d: DefId) -> Option<ByCases> {
    pub(super) fn checks_a_field(&mut self, at: &At<'_>, label: Name, how: &How<'_>) {
    pub(super) fn frames(&self) -> &[Frame] {
    pub(super) fn held(&self, motive: Val, level: u32) -> Val {
    pub(super) fn is_hidden(&mut self, (of, label): (Val, Name), calls: &WrittenCalls<'_>) -> bool {
    pub(super) fn is_out_of_scope(&self, level: u32) -> bool {
    pub(super) fn left_out(&self, head: Tm) -> u64 {
    pub(super) fn link(&mut self, w: Whnf) -> Option<Link> {
    pub(super) fn marked(&self, f: Val) -> Option<(Eliminator, u32)> {
    pub(super) fn motive_of(&mut self, frame: Val) -> Option<(Val, Eliminator, u32)> {
    pub(super) fn quote_function(&mut self, clause: &Clause) -> TmId {
    pub(super) fn rest(&self) -> &[Frame] {
    pub(super) fn same_frame(&self, a: &Frame, b: &Frame) -> bool {
    pub(super) fn stuck(&mut self, w: Whnf) -> Option<(Head, Spine)> {
    pub(super) fn stuck_as_calls(
    pub(super) fn the_call_alone_waits(&mut self, link: &Link, waiting: usize) -> bool {
    pub(super) fn through_written_calls(
    pub(super) fn whnf(&self) -> Whnf {
    pub(super) lv: Lenv,
    pub(super) motive: Val,
    pub(super) of: EliminatorOf,
    pub(super) own: Set<Val>,
    pub(super) own_met: Cell<bool>,
    pub(super) patterns: Cell<usize>,
    pub(super) room: Cell<u32>,
    pub(super) shapes: Option<&'a WrittenCalls<'a>>,
    pub(super) spine: Spine,
    pub(super) v: Val,
    pub(super) weighed: RefCell<Map<(Val, Stands, bool), Whnf>>,
    Sealed(DefId, new::Levels),
    Some(match (frame, ts.get(t)) {
    stuck: &'a Spine,
    Unstable(Val),
    Var(u32),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy, PartialEq)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The calls that a value's stuck eliminators are, or by which its constructors came.
/// A comparison of two values part by part. Its yes is sufficient for the two to convert. No variable is made and no type is asked for, which a variable under a λ may not have.
/// A reference under frames, as it stands.
/// An eliminator of a function by cases, with its motive, which holds what was in scope.
/// function, which has no name. The call is the same value, so it can be shown instead.
/// How many calls of patterns one reading keeps, since each is compared with every printed part; and among how many parts of a value it looks for a call's arguments.
/// How many pairs of values [`OneValue`] may look at for one proposed call, and how many nodes of terms it may go over to see what they mention.
/// How many steps it may take to read, from a closure, the arguments of a call that has an [`EliminatorOf::unsure`] list.
/// The part of `t`, a term that was read for a value whose last frame is `frame`, that stands beneath it.
/// Two closures are one if they have one text and agree on what it mentions, its marks aside: an eliminator that a hypothesis has come back to keeps what was in scope at the first call.
/// Types a proposed call by its values. Each argument that is marked unsure is found to have its domain before the codomain is taken at it. A no says only that it was not found.
/// What `simplified.rs` may ask of a reading in place of its term.
/// What a reading asks of the place, and what it tells of calls. A call such as `le (suc n) m` can fire on one argument and then wait on another: what is left is an eliminator from inside the
/// What a stuck value is stuck on.
/// Whether a definition heads `t`, a definition's body, and one of its arguments there is an eliminator: `let f.@elim = Y.rec_below ps P (elim …) in λ x̄. f.@elim x̄`.
const ARGUMENT_STEPS: u64 = 10_000;
const HELD_NODES: u32 = 200_000;
const HELD_PAIRS: u32 = 10_000;
const PATTERNS_KEPT: usize = 256;
fn below(ts: &Terms, frame: &Frame, t: TmId) -> Option<TmId> {
impl Link {
impl OneValue {
impl<'a> WrittenCalls<'a> {
impl<'h> Reader<'_, 'h> {
impl<'h> Typing<'_> {
pub(crate) struct Asked<'a> {
pub(crate) struct WrittenCalls<'a> {
pub(super) enum Head {
pub(super) fn arguments(frames: &[Frame]) -> impl Iterator<Item = Val> {
pub(super) fn hands_its_eliminator_on(ts: &Terms, mut t: TmId) -> bool {
pub(super) fn is_app(f: &Frame) -> bool {
pub(super) fn is_elim(f: &Frame) -> bool {
pub(super) struct Clause {
pub(super) struct Link {
struct OneValue {
struct Typing<'a> {
use antt_terms::globals::DefBody;
use antt_terms::syntax::{ConRef, DefId, Ix, Name, RecordId, Terms, Tm, TmId};
use antt_text::readback::{ArgumentFrom, ByCases, EliminatorOf, Stands, WrittenCall};
use antt_values::{self as new, Kind, Lenv, Scope, Tag, Val, View};
use crate::elab::seen::Seen;
use crate::elab::shown_calls::Eliminator;
use crate::hash::{Map, Set};
use std::cell::{Cell, RefCell};
use std::rc::Rc;
use super::lets::{Lets, LetsShown};
use super::read::{At, Frame, How, METAS, Q, Reader, Spine, Unfolding, Whnf};
use super::simplified::{Heads, headed_by_an_elimination};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
