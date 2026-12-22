






























































































                                way.into_iter().map(|k| read[k]).collect();
                            let way: Vec<&(&Call, Graph)> =
                            let why = members.iter().filter_map(not_read).min();
                            place: *place,
                            place: *place,
                            place: *place,
                            rel: Rel::AtMost,
                            rel: Rel::Below,
                            rel: Rel::Below,
                            return false;
                            Verdict::Loops(self.in_words(functions, &way))
                            Verdict::Undecided(why.expect("some graph was left out"))
                        && !matches!(entered[*place].shape, Shape::Any)
                        && typing_may_decide(call.to.of(functions), slot, call)
                        *arc = (*arc).max(first.max(second));
                        .collect();
                        .filter(|m| not_read(m).is_none())
                        _ => Sym::Arbitrary,
                        args,
                        bounds.contains_key(&field)
                        call: k,
                        Closed::Descends => {
                        Closed::Loops(way) => {
                        Closed::TooMany => Verdict::Undecided(Why::TooManyGraphs),
                        continue;
                        kind: MutantKind::Exchanged,
                        let (Some(bounds), Some(field)) = (bounds, form.field(slot)) else {
                        let arc = &mut arcs[a * next.columns + c];
                        out.insert(slot, *e);
                        Rel::Below => Sym::Var {
                        Rel::Is if !counts => Sym::Arbitrary,
                        Rel::Is | Rel::AtMost => Sym::Var {
                        self.not_read = Some(Why::ImplicitNotToldApart);
                        Sym::Var { place, .. } if counts => Sym::Var {
                        why = Some(Why::ImplicitNotToldApart);
                        |f: &Rc<Fields>| slot.as_ref().is_some_and(|s| f.recursive.contains(s));
                        |f: &Rc<Fields>| slot.as_ref().is_some_and(|s| f.recursive.contains(s));
                        }
                        }
                        },
                        },
                        },
                        };
                     apart: &BTreeSet<Slot>,
                     places: &[Written],
                     written: &BTreeMap<Slot, PlaceId>| {
                    !call.args.contains_key(slot)
                    && given.len() == names.len() =>
                    && let (given, None) = self.slots(&spine, &BTreeSet::new())
                    && let Some((names, body)) = def.under_its_binders()
                    && let Some(def) = self.prog.defs.get(g)
                    && of_fields.iter().all(|(slot, bounds)| {
                    *field,
                    .any(|b| graph.arcs[a.0 * graph.columns + b.0] == Arc::Below)
                    .chain(cases.iter().map(|c| c.body))
                    .collect()
                    .collect(),
                    .collect();
                    .collect();
                    .collect();
                    .filter(|(_, form)| at_most(form))
                    .filter(|_| same == sort && has.len() == wanted.len())?;
                    .flat_map(|(class, _)| from(class, Arc::AtMost)),
                    .get(k)
                    .map(|(slot, field)| (slot.clone(), self.as_term(*field)))
                    .map(|p| self.lay(prog, home, p, Some((here, false)), hypotheses))
                    .map(|p| self.lay(prog, home, p, Some((here, false)), hypotheses))
                    .or(left_out(call, &self[g.to]))
                    .or(self[g.from].indices_not_read())
                    .or(self[g.from].not_read)
                    .or(self[g.to].not_read)
                    .then_some(Why::ImplicitLeftOut)
                    .zip(given.into_values().map(|e| self.read(e)))
                    // (exchanging two arguments in which nothing gets smaller changes nothing)
                    _ => None,
                    all.push(Mutant {
                    all.push(Verdict::Undecided(Why::NamesAHypothesis));
                    args,
                    args.insert((*a).clone(), call.args[*b].clone());
                    args.insert((*b).clone(), call.args[*a].clone());
                    args: every,
                    At::Within(whole, so_far && counts),
                    break;
                    break;
                    call: k,
                    call: k,
                    callee,
                    caller,
                    continue;
                    continue;
                    continue;
                    env.insert(binder(home, name), point.as_term(pattern));
                    explicit += 1;
                    fields,
                    format!("by the call in line {line}")
                    found = place.ty;
                    graph,
                    if !bears || call.args[*a] == call.args[*b] {
                    if apart.contains(&slot) {
                    if second != Arc::Nothing {
                    if slot.is_none() && fields.is_some() {
                    kind: MutantKind::OwnPattern,
                    kind: MutantKind::OwnPatterns,
                    LamBinder::Typed { ty, .. } | LamBinder::Annotated { ty, .. } => Some(*ty),
                    lay(caller, callee, At::Term(arg), *field, graph)
                    let arg = args.get(slot).unwrap_or(&Sym::Arbitrary);
                    let bears = self.gets_smaller_at(call, a) || self.gets_smaller_at(call, b);
                    let counts =
                    let counts =
                    let counts = fields.as_ref().is_some_and(counts);
                    let counts = fields.as_ref().is_some_and(counts);
                    let counts = self.point.refined.counts(*place);
                    let field = match &whole {
                    let line = text.src[..at.start as usize].lines().count().max(1);
                    let mut args = call.args.clone();
                    let place = self.lay(prog, home, p, Some((here, counts)), hypotheses);
                    let read: Vec<&(&Call, Graph)> = (members.iter().copied())
                    let second = next.arcs[b * next.columns + c];
                    let slot = Slot::Named(explicit, self.home.text.spelled(n.tok).to_string());
                    match close(&pick(&read)) {
                    match rel {
                    named,
                    one.doubtful.insert(slot);
                    out.insert(Slot::Explicit(explicit), *e);
                    out.insert(Slot::Explicit(explicit), *e);
                    place,
                    point.args.insert(slot, place);
                    point.not_read = Some(Why::ImplicitNotToldApart);
                    rel: Rel::Is,
                    s.low[v] = s.low[v].min(s.low[w]);
                    self.bind_case(&case.pattern(), whole.clone());
                    self.bind_case(p, field);
                    self.bind_tuple(inner, Sym::Unread(Why::OtherTerm));
                    self.constructor(vec![*g], &spine)
                    self.env.insert(binder(self.home, *x), component(k));
                    self.not_read = Some(Why::ConstructorNotRead);
                    self.not_read = Some(Why::FieldsLeftOut);
                    visit(s, w);
                    written,
                    written.extend(slot.map(|slot| (slot, place)));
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
                "a call leaves out an implicit argument that the called clause matches on; antt works it out by type checking the call, which this check does not do"
                "a case of a body elim [ … ] names a hypothesis at an indexed data type: at which earlier arguments it stands is not read"
                "a clause matches on an indexed data type, and this reading does not read all that the match makes equal (for instance a type or term that it would have to evaluate, a variable of the clause around a where block, a path constructor, a constructor's name that stands for several, or more than 128 values): antt may know more"
                "a constructor's name stands for several whose fields differ, or its declaration was not found"
                "a record's pattern ends in .., and this reading does not look up the fields that it leaves out"
                "an argument of a call holds a path constructor applied, which may compute at an end of its dimension"
                "an argument of a call holds some other term (λ, projection, section, update of a record, composition)"
                "an argument of a call is a definition applied: what it is takes conversion to say"
                "clause {} of {}",
                "one argument in which something gets smaller replaced by the clause's own pattern"
                "{x = …} is written where the signature, or the constructor's declaration, has two implicits of that name with no explicit argument between them, or shows none"
                && !apart.contains(&Slot::Explicit(k))
                && at.end <= within.end
                && matches!(ast.get(node), Tm::Head(Head::Local(id)) | Tm::OpApp { op: Head::Local(id), .. } if *id == its)
                && written.iter().all(|(slot, field)| {
                &mut (refined.forms())
                &prog.cons[con],
                (!point.args.contains_key(&slot)).then_some((slot, *name))
                (call.unread)
                (call.written.is_some() && entered.args.iter().any(matched))
                (callee.place_ids().filter(|b| under(callee, b)))
                (explicit, after_a_proof) = (explicit + 1, false);
                (None, _) => self.free.clone(),
                (None, Slot::Named(..)) => {}
                (scrut.iter().chain(motives).copied())
                (Some(_), true) => Sym::Unread(Why::OtherTerm),
                (Some(e), _) if blank(e) => {}
                (Some(Sym::Arbitrary), true) => Sym::Arbitrary,
                (Some(Sym::Unread(why)), true) => Sym::Unread(*why),
                (Some(Sym::Var { place, rel }), true) => {
                (Some(value), false) => value.clone(),
                )
                *met.entry(Slot::Named(explicit, name.clone())).or_insert(0) += 1;
                ..
                ..
                .all(|(part, term)| lay(caller, callee, At::Term(term), *part, graph))
                .all(|(slot, _)| told.clone().filter(|(s, _)| s == slot).count() == 1)
                .any(|(slot, counts)| b.get(slot).is_some_and(|c| c != counts))
                .args
                .chain(fields.iter().map(|(_, e)| *e))
                .chain(members.iter().copied())
                .collect(),
                .collect(),
                .collect();
                .collect();
                .collect();
                .collect();
                .eq(other.recursive.iter().filter(explicit));
                .filter(explicit)
                .filter(|s| matches!(s, Slot::Explicit(_)))
                .into_iter()
                .iter()
                .keys()
                .map(|(slot, e)| (slot, self.read(e)))
                .map(|(slot, place)| (slot.clone(), point.as_term(*place)))
                .map(|slot| (slot, args.get(slot).map(|arg| bounds(caller, arg))))
                .recursive
                // A field that counts, or what the index equations make equal to one, and is a
                // function: its size is the least bound of its values' sizes.
                // Is it for want of reading? The same without the calls not read whole.
                _ => continue,
                _ => Sym::Unread(Why::Conversion),
                all.extend(found.get(&component(p)).cloned());
                all.push(Mutant {
                all.push(Mutant {
                Arc::AtMost
                Arc::Below
                Arg::Explicit(_) if section => return (BTreeMap::new(), Some(Why::OtherTerm)),
                Arg::Explicit(e) => {
                Arg::Explicit(e) if doubtful(*e, explicit) => return (out, Some(Why::Blank)),
                Arg::Explicit(e) | Arg::Named(_, e) => self.visit(*e),
                Arg::Levels(_) => {}
                Arg::Levels(_) => {}
                Arg::Named(n, e) => {
                args,
                args,
                args.insert(slot.clone(), whole.clone());
                args: (written.iter())
                cap,
                cap,
                cases,
                Closed::Descends => Verdict::Descends,
                Closed::Loops(_) => {
                Closed::TooMany => Verdict::Undecided(Why::TooManyGraphs),
                contents: Some(e), ..
                continue;
                continue;
                continue;
                env.insert(binder(home, name), self.read(e));
                every.insert(slot.clone(), whole);
                false => point.refined = indices::as_they_are(point),
                fields, written, ..
                fields: Rc::clone(fields),
                fields: Some(fields),
                fields_of(prog, &[*con]).filter(|f| !f.path)?,
                for (slot, p) in by_slot(home, pats, apart) {
                for (slot, p) in by_slot(self.home, pats, apart) {
                for b in &explicit[i + 1..] {
                for c in 0..next.columns {
                for case in cases {
                form.is(named)
                from,
                from: self.from,
                hypotheses.push(here);
                if !apart.contains(&slot) {
                if apart.contains(&slot) {
                if fields.is_none() {
                if first == Arc::Nothing {
                if labels.rest {
                if let Some(name) = place.name {
                if pattern == at {
                if self.prog.table.patterns.contains(g)
                if self[p].names_a_hypothesis || (unfollowed && !calls_none) {
                if w == v {
                inside.entry(from).or_default().push(graph);
                lay(
                let (mut written, none) = (BTreeMap::new(), BTreeSet::new());
                let (same, has) = self.visible_type(e, sort)?;
                let (sort, wanted) = applied_data_type(self.prog, &g.home, declared.ty?)?;
                let apart = fields.as_ref().map_or(&none, |f| &f.named);
                let apart = fields.as_ref().map_or(&none, |f| &f.named);
                let counts = fields.as_ref().is_some_and(|f| f.recursive.contains(slot));
                let declared = home.text.declared.get(tok);
                let e = *given.get(other.as_ref()?)?;
                let env = names
                let fields = fields_of(prog, &named);
                let fields = fields_of(self.prog, &constructors(self.home, con));
                let first = self.arcs[a * self.columns + b];
                let is_here = Sym::Var {
                let k = wanted.iter().position(is_it)?;
                let matched = |(slot, place): (&Slot, &PlaceId)| {
                let mut args = call.args.clone();
                let mut path = met[&g].clone();
                let named = constructors(home, con);
                let names = names.into_iter().map(|x| binder(&def.home, x));
                let none = BTreeSet::new();
                let parts = (by_label(home, labels.iter().copied().zip(parts)).into_iter())
                let parts = (parts.iter())
                let parts = by_label(self.home, fields.iter().copied());
                let place = point.new_place(None);
                let slot = Slot::Named(one.explicit, name.clone());
                let slot = Slot::Named(point.explicit, f.home.text.spelled(field.tok).to_string());
                let Some(pattern) = slot.and_then(|slot| written.get(&slot)).copied() else {
                let typed = binders.iter().filter_map(|b| match b {
                let value = has
                let whole = caller.as_term(*place);
                let whole = scrut.map_or(Sym::Arbitrary, |s| self.read(s));
                line,
                met.insert(longer.clone(), path);
                met.insert(Slot::Explicit(explicit), if after_a_proof { 2 } else { 1 });
                motives,
                named,
                named: named.clone(),
                named: other, args, ..
                None => "by a hypothesis of its elim [ … ]".to_string(),
                None => {
                None => {}
                of_a_helper: false,
                of_a_helper: matches!(head, Some(Head::Where(_))),
                one.explicit += 1;
                one.implicit.insert(slot.clone(), counts);
                one.path = true;
                one.path |= field.ty.is_none();
                op: Head::Sibling(tok),
                parts.iter().for_each(|p| self.bind_case(p, Sym::Arbitrary));
                path.push(k);
                place,
                place: h.field,
                point.clause,
                point.env.insert(binder(&f.home, name), is_here);
                point.function.of(functions).spelled()
                point.not_read = Some(Why::ImplicitNotToldApart);
                r,
                r,
                r, s, line, body, ..
                rel: Rel::Is,
                rel: Rel::Is,
                return declared.is_some_and(|g| prog.table.get(*g).kind == GlobalKind::Sort);
                return false;
                return None;
                return None;
                return None;
                return None;
                return self.read(*body);
                return Sym::Tuple(parts.into_iter().map(|p| self.read(p)).collect());
                s,
                s,
                s.component[w] = s.found;
                s.on_stack[w] = false;
                scrut,
                self.bind_let(pat, *val);
                self.bind_let(pat, *val);
                self.constructor(vec![*g], &spine)
                self.env.insert(binder(home, *x), is_here);
                self.env.insert(binder(home, *x), is_here);
                self.env.insert(binder(self.home, *x), value);
                self.env.insert(binder(self.home, *x), whole);
                self.equations.equations.clear();
                self.equations.not_whole |= matches!(given_up, indices::Solved::TooMany);
                self.equations.not_whole |= passed_over;
                self.places[here.0].shape = Shape::Con {
                self.places[here.0].shape = Shape::Tuple(parts);
                self.places[here.0].shape = Shape::Tuple(parts);
                self.read_in(&def.home, env, body)
                self.refined = indices::as_they_are(self);
                self.refined = refined;
                slot
                Slot::Explicit(one.explicit - 1)
                Some(_) => {}
                Some(at) => {
                Some(e) => {
                Some(e) if doubtful(*e, explicit) => return (out, Some(Why::Blank)),
                Some(g) if matches!(kind(g), GlobalKind::Con { .. }) => {
                Some(index) if s.on_stack[w] => s.low[v] = s.low[v].min(index),
                Sym::Unread(Why::Conversion)
                to,
                to: point.function,
                top(point, *place) == point.args.get(slot).copied()
                true => point.refine(prog, f, apart),
                tubes: ts,
                tubes: ts,
                TuplePat::Anon(_) => {}
                TuplePat::Name(x) => {
                TuplePat::Record(_, inner) => {
                TuplePat::Tuple(inner) => self.bind_tuple(inner, component(k)),
                ty.iter().chain([val, body]).copied().collect()
                typed.chain([*body]).collect()
                unread: h.kept.is_none().then_some(Why::HypothesisAtAnIndexedType),
                unread: why.or_else(|| args.values().find_map(Sym::unread)),
                value.unread().is_none().then(|| value.clone())
                Vec::new()
                Verdict::Descends
                Verdict::NoCalls
                work.push(longer);
                written,
                written: None,
                written: Some(self.home.ast.span(t)),
                |of: &[&(&Call, Graph)]| of.iter().map(|(_, g)| g.clone()).collect::<Vec<_>>();
                |t: &TmRef| matches!(g.home.ast.get(*t), Tm::Head(Head::Local(x)) if *x == its);
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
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
                });
                };
                };
                };
                };
            && !(0..self.columns).any(|a| self.arcs[a * self.columns + a] == Arc::Below)
            && let Some(&to) = self.functions.get(tok)
            && merged
            && merged.path == other.path
            && self.then(self) == *self
            (_, Some(g)) if is_a_constructor(&g) => vec![g],
            (Head::Con(named), _) => named.clone(),
            (None, [one]) => one,
            (None, _) => return None,
            (parts.iter()).all(|part| lay(caller, callee, At::Within(whole, false), *part, graph))
            (parts.iter().zip(terms))
            (Slot::Explicit(explicit - 1), p)
            (Some(con), _) => con,
            (Takes::ByName, None) => continue,
            (Takes::ByName, None) => {}
            (Takes::ByName, Some(name)) => {
            (Takes::ByName, Some(name)) => {
            (Takes::Nothing, _) => after_a_proof = true,
            (Takes::Nothing, _) => {
            (Takes::Positional, _) => {
            (Takes::Positional, _) => {
            )
            )
            );
            *arc = (*arc).max(strength);
            *so_far = arc.max(*so_far);
            ..*self
            .any(|b| b.start <= at.start && at.end <= b.end)
            .calls
            .chain((0..merged.explicit).map(Slot::Explicit))
            .collect(),
            .collect(),
            .collect();
            .expect("entered above")
            .get_mut(&leader)
            .into_iter()
            .into_iter()
            .map(|(slot, e)| (slot, self.read(e)))
            .map(|class| (class, Arc::Below))
            .map(|t| self.read_in(home, env.clone(), t));
            .push(call);
            // (a projection by a label, which is not read)
            // (a proof among the fields: it is not read as a constructor in a call, like one that computes)
            // (An argument left out stands for any value at all. But antt decides an implicit one by typing the call as an ordinary
            // (each field's bounds are worked out once, not once for each pattern: under a tower of
            // (left in the arena by the scope checker's reading of left-hand sides; in no body)
            // (left out, or written `_`; an explicit argument that is not there is not left out: the call is of fewer arguments)
            // (the hypothesis's own name is bound to nothing: a value of which nothing is known)
            // a `pattern abbrev`, applied to all its arguments, is what its clause writes
            // antt knows more.)
            // application, matches §11.2, §11.8. So where the point entered matches on it, and typing can decide it,
            // constructors that would be as many times as the patterns to the power of its height)
            // no value satisfies them, or there are too many values: nothing is made of them
            _ => &[],
            _ => global.and_then(|g| self.by_global.get(&g).copied()),
            _ => None,
            _ => None,
            _ => None,
            _ => return false,
            _ => return None,
            _ => return Sym::Unread(Why::OtherTerm),
            _ => return Sym::Unread(Why::OtherTerm),
            _ => Sym::Unread(Why::OtherTerm),
            _ => Sym::Var {
            _ => Vec::new(),
            after.push(*e);
            apart: &apart,
            arcs,
            arcs: vec![Arc::Nothing; rows * columns],
            args,
            args,
            args,
            args.extend(left_out);
            args.insert(h.slot.clone(), at_the_field);
            args.push(a);
            args: BTreeMap::new(),
            at = *f;
            At::Term(Sym::Con {
            At::Term(whole) | At::Within(whole, _),
            by_global: &by_global,
            Call {
            caller.place_ids().filter(|a| under(caller, a)).any(|a| {
            calls: Vec::new(),
            calls: Vec::new(),
            calls: Vec::new(),
            clause: k + 1,
            ClauseLhs::Alias => &[],
            ClauseLhs::Patterns { pats, .. } => pats.as_slice(),
            columns,
            columns: next.columns,
            env,
            env: BTreeMap::new(),
            env: point.env.clone(),
            equations: indices::Equations::default(),
            explicit += 1;
            explicit += 1;
            explicit += 1;
            explicit: 0,
            field,
            fields,
            fields,
            for (i, a) in explicit.iter().enumerate() {
            for (slot, name) in answered {
            for (slot, place) in indices::slotted(places, apart) {
            for (slot, place) in own.filter(|(slot, _)| self.gets_smaller_at(call, slot)) {
            for b in 0..self.columns {
            for p in self.points_of(f) {
            format!(
            found.extend(shown.map(|value| (slot.clone(), value)));
            found.insert(c, verdict);
            free: Sym::Arbitrary,
            free: Sym::Unread(Why::ImplicitLeftOut),
            from,
            from: call.from,
            from: self.from,
            function,
            functions: &by_name,
            functions: Vec::new(),
            given_up => {
            graphs.extend(entered.filter_map(|q| Some((call, self.graph(call, q)?))));
            group.overlooked.push(f);
            head,
            Head::Con(named) => self.constructor(named.clone(), &spine),
            Head::Global(..) | Head::FromOutside(_) | Head::Where(_) | Head::Derived(_) => {
            Head::Global(g, _)
            Head::Global(g, _) => Some(*g),
            Head::Global(g, _) if matches!(kind(g), GlobalKind::Con { .. }) => {
            Head::Hole { .. } | Head::Placeholder => Sym::Unread(Why::Blank),
            Head::Local(x) => match (self.env.get(x), applied) {
            Head::Opened { .. } | Head::ProjOf { .. } => Sym::Unread(Why::OtherTerm),
            Head::Sibling(tok) => match self.home.text.declared.get(tok) {
            Head::Sibling(tok) | Head::Where(tok) => self.functions.get(tok).copied(),
            Head::Sibling(tok) | Head::Where(tok) => self.home.text.declared.get(tok).copied(),
            head_node: at,
            heads: BTreeSet::new(),
            heads: BTreeSet::new(),
            holes,
            home,
            home: &point.function.of(functions).home,
            if !met.contains_key(&longer) {
            if call.written.is_none() || call.of_a_helper {
            if every != call.args {
            if explicit(&slots) != fields.explicit {
            if explicit(&slots) != takes.count() {
            if from == to {
            if let (Some(name), Some(e)) = (place.name, written) {
            if slot.is_none() {
            indices::Solved::Refined(refined, passed_over) => {
            kept: plain.then(|| before.clone()),
            LamBinder::Implicit { field, name } => {
            lay(caller, callee, At::Term(arg), *place, &mut graph)
            leader[f.0] = find(leader, leader[f.0]);
            let (apart, f) = (&self.apart[f.0], f.of(self.list));
            let (decl, fields) = (
            let (from, to) = (component(graph.1.from), component(graph.1.to));
            let (k, caller) = (CallId(k), &self[call.from]);
            let (mut env, mut found) = (BTreeMap::new(), None);
            let (places, result) = telescope(&f.home, f.ty);
            let (slots, None) = self.slots(&spine, &fields.named) else {
            let (slots, None) = self.slots(&spine, apart) else {
            let (slots, why) = self.slots(&spine, &self.apart[to.0]);
            let (Some(graph), callee) = (self.graph(call, q), &self[q]) else {
            let (Some(slot), Some(name)) = (slot, place.name) else {
            let arc = &mut graph.arcs[above.0 * graph.columns + place.0];
            let arg = call.args.get(slot).unwrap_or(&Sym::Arbitrary);
            let at = ast.span(node);
            let at_most = |form: &indices::Form| {
            let at_the_field = Sym::Var {
            let blank = |e: &TmRef| matches!(self.home.ast.get(*e), Tm::Head(Head::Placeholder));
            let calls_none = !calls.iter().any(makes);
            let counting = fields.recursive.iter();
            let entered = self.points_of(call.to);
            let env = self.bound_to(&f.home, &places, apart, &slots);
            let env = self.bound_to(&home, &decl.fields, &fields.named, &slots);
            let explicit: Vec<&Slot> = call
            let f = point.function.of(self.list);
            let first = if *rel == Rel::Below {
            let home = Rc::clone(&prog.sorts[&decl.sort].home);
            let how = match &call.written {
            let is_it =
            let its = binder(&g.home, name);
            let kept = h.kept.iter().flatten();
            let left_out = self.left_out(to, &slots);
            let left_out = |call: &Call, entered: &Point| {
            let longer = g.then(&given[k]);
            let makes = |c: &Call| self[c.from].function == f && !c.of_a_helper;
            let mut all = vec![if calls_none {
            let mut args: BTreeMap<Slot, Sym> = (slots.into_iter())
            let mut args: BTreeMap<Slot, Sym> = kept
            let mut every = call.args.clone();
            let not_read = |(call, g): &&(&Call, Graph)| {
            let of_fields: Vec<_> = counting
            let own = (caller.args.iter()).filter(|_| call.to == caller.function);
            let pick =
            let place = point.lay(prog, &f.home, p, None, &mut hypotheses);
            let places = telescope(&f.home, f.ty).0;
            let point = &self[p];
            let shown = slotted.iter().find_map(|(other, declared)| {
            let so_far = !matches!(at, At::Within(_, false));
            let so_far = bounds.entry(class).or_insert(arc);
            let takes = places.iter().filter(|p| p.takes == Takes::Positional);
            let text = &self[g.from].function.of(functions).home.text;
            let told = all.iter().filter(|(slot, _)| apart.contains(slot));
            let under = |point: &Point, place: &PlaceId| {
            let verdict = match close(&pick(&members)) {
            let written = slot.and_then(|slot| given.get(&slot)).copied();
            let written = slots.keys().filter(|s| matches!(s, Slot::Explicit(_)));
            LetPat::Name(x) | LetPat::Instance(x) | LetPat::Arguments(x) => {
            LetPat::Record(_, parts) => self.bind_tuple(parts, Sym::Unread(Why::OtherTerm)),
            LetPat::Tuple(parts) => self.bind_tuple(parts, value),
            list: functions,
            match (given.get(slot), slot) {
            match arg {
            match arg {
            match hole {
            match part {
            match refined {
            match s.index[w] {
            matches!(self.home.ast.get(e), Tm::Head(Head::Placeholder))
            MutantKind::Exchanged => "such an argument exchanged with another",
            MutantKind::OwnPattern => {
            MutantKind::OwnPatterns => "every such argument replaced",
            named,
            named,
            named.iter().any(|c| other.contains(c))
            names_a_hypothesis: false,
            None
            None => self.visit(spine.head_node),
            not_read: None,
            one.recursive.insert(slot);
            overlooked: Vec::new(),
            p,
            parent,
            passed += 1;
            Pat::Anon(_) => {}
            Pat::Anon(_) => {}
            Pat::Con { con, pats, .. } => {
            Pat::Con { con, pats, .. } => {
            Pat::Hyp(x, _) => {
            Pat::Record(_, labels, parts) => {
            Pat::Tuple(parts) => {
            Pat::Tuple(parts) | Pat::Record(.., parts) => {
            Pat::Var(x) => {
            Pat::Var(x) | Pat::Hyp(x, _) => {
            place,
            place: here,
            places: Vec::new(),
            point,
            point.args.extend(slot.map(|slot| (slot, place)));
            point.explicit += usize::from(matches!(slot, Some(Slot::Explicit(_))));
            points: Vec::new(),
            prog,
            refined: indices::Refined::default(),
            rel: Rel::Is,
            rel: Rel::Is,
            return Closed::Loops(met.remove(&g).expect("entered when it was put to work"));
            return Closed::TooMany;
            return false;
            return false;
            return None;
            return None;
            return None;
            return None;
            return self.data_type_in(&f.home, &env, result);
            return self.data_type_in(&home, &env, decl.target);
            return Sym::Unread(why);
            return Sym::Unread(Why::ConstructorNotRead);
            return Sym::Unread(Why::OtherTerm);
            return Sym::Unread(Why::PathConstructor);
            return typed(&f.home, &places, &self.apart[point.function.0], &point.args);
            return unfold(prog, f, apart, point, *inner, out);
            return;
            roots: Vec::new(),
            rows,
            rows: self.rows,
            s.found += 1;
            self.calls.push(Call {
            self.data_type_in(home, &env, found?)
            self.heads.insert(spine.head_node.0);
            self.refined = indices::as_they_are(self);
            self.visit(*e);
            shape: Shape::Any,
            Shape::Con {
            Shape::Con {
            Shape::Con { named, written, .. },
            Shape::Tuple(parts) => Sym::Tuple(parts.iter().map(|p| self.as_term(*p)).collect()),
            slot: slot.clone(),
            Slot::Named(explicit, home.text.spelled(n.tok).to_string()),
            Some(_) => {}
            Some(Head::Hole {
            Some(Head::ProjOf { of, .. }) => self.visit(*of),
            std::iter::successors(Some(place), |p| point[*p].parent.map(|(above, _)| above)).last()
            strongest(
            strongest(&mut from(refined.class(*place), first))
            Sym::Con { args, .. } => args.values().find_map(Sym::unread),
            Sym::Tuple(parts) => parts.iter().find_map(Sym::unread),
            Sym::Tuple(values) if values.len() == parts.len() => values[k].clone(),
            Sym::Unread(why) => Some(*why),
            Sym::Unread(why) => Sym::Unread(*why),
            Sym::Var { .. } | Sym::Arbitrary => None,
            Tm::App(f, _) => t = *f,
            Tm::Back(a) => vec![*a],
            Tm::Brought { by, members } => std::iter::once(*by)
            Tm::Coe {
            Tm::Com {
            Tm::Dim(_) | Tm::Numeral(_) => return Sym::Unread(Why::Numeral),
            Tm::Dim(Dim::Var(i)) => return self.env.get(i).cloned().unwrap_or(self.free.clone()),
            Tm::Elim {
            Tm::Ext(_, a, fs) | Tm::Sub(a, fs) => [vec![*a], faces(fs)].concat(),
            Tm::Hcom {
            Tm::Head(_) | Tm::App(..) | Tm::OpApp { .. } => return self.visit_spine(t),
            Tm::Head(_) | Tm::App(..) | Tm::OpApp { .. } => {}
            Tm::Head(h) | Tm::OpApp { op: h, .. } => h,
            Tm::Head(h) | Tm::OpApp { op: h, .. } => h,
            Tm::Head(h) | Tm::OpApp { op: h, .. } => Some(h),
            Tm::Head(Head::Sibling(tok))
            Tm::Lam(binders, body) => {
            Tm::Let { pat, ty, val, body } => {
            Tm::Let { pat, val, body, .. } => {
            Tm::OpApp { args, .. } => args.as_slice(),
            Tm::PatVar(_) | Tm::PatAnon(_) | Tm::PatHyp(..) | Tm::PatTuple(_) | Tm::PatNest(_) => {
            Tm::Pi(binders, after) => binders.iter().map(|b| b.ty).chain([*after]).collect(),
            Tm::Proj(a, _) | Tm::ProjN(a, ..) | Tm::InS(a) | Tm::OutS(a) => vec![*a],
            Tm::RecordLit(fields) => fields.iter().map(|(_, e)| *e).collect(),
            Tm::RecordLit(fields) => {
            Tm::RecordUpdate(of, fields) => [*of]
            Tm::Sub(inner, _) => t = *inner,
            Tm::Sys(fs) => faces(fs),
            Tm::Tactic { args, .. } => args.clone(),
            Tm::Times(binders) | Tm::RecTy(binders, _) => binders.iter().map(|b| b.ty).collect(),
            Tm::Tuple(parts) => parts.clone(),
            Tm::Tuple(parts) => return Sym::Tuple(parts.iter().map(|p| self.read(*p)).collect()),
            Tm::Type(_)
            Tm::Unfold(_, body) => vec![*body],
            Tm::V(a) => a.to_vec(),
            Tm::Vin(a) | Tm::Vproj(a) => a.to_vec(),
            to,
            to: next.to,
            told.clone()
            true
            unreachable!("the reader has written it out")
            unwritten: Vec::new(),
            Verdict::Descends => 2,
            Verdict::Loops(_) => 0,
            Verdict::NoCalls => 3,
            Verdict::Undecided(_) => 1,
            verdicts.insert(f, all.into_iter().min_by_key(rank).expect("it has one"));
            visit(&mut s, v);
            while let Some(w) = s.stack.pop() {
            Why::Blank => "an argument of a call holds a blank or a hole",
            Why::ConstructorNotRead => {
            Why::Conversion => {
            Why::FieldsLeftOut => {
            Why::HypothesisAtAnIndexedType => {
            Why::ImplicitLeftOut => {
            Why::ImplicitNotToldApart => {
            Why::IndicesNotRead => {
            Why::NamesAHypothesis => "a clause's pattern names an induction hypothesis, (x → h)",
            Why::Numeral => "an argument of a call holds a numeral",
            Why::OtherTerm => {
            Why::PathConstructor => {
            Why::TooManyGraphs => "the closure gave up after 100,000 graphs",
            within.start <= at.start
            words.push_str(&format!(" enters {} {how};", clause(g.to)));
            work.push(g.clone());
            written.count()
            written.iter().all(|(slot, field)| {
            {
            | Tm::Cof(_)
            | Tm::Dim(_)
            | Tm::F
            | Tm::I
            | Tm::Numeral(_)
            | Tm::OpApp {
            | Tm::Prf(_)
            | Tm::Refused(_) => Vec::new(),
            | Tm::Text(_)
            |g: &GlobalId| matches!(prog.table.get(*g).kind, GlobalKind::Con { .. });
            || a.iter()
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => [vec![*r, *s, *cap], tubes(ts)].concat(),
            } => [vec![*r, *s, *line, *cap], tubes(ts)].concat(),
            } => vec![*r, *s, *line, *body],
            } => {
            } => {
            } else {
            } else {
            } if !fields.path => Sym::Con {
            })
            })
            }) => self.visit(*e),
            }),
            });
            });
            },
            },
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
            }];
        &functions[self.0]
        &mut self,
        &mut self,
        &self,
        &self,
        &self.places[place.0]
        &self.points[point.0]
        (
        (
        (0..ast.len() as u32).map(TmRef).any(|node| {
        (0..self.places.len()).map(PlaceId)
        (antt_text::atoms::as_a_place(spelled).ok_or(()), spelled)
        (out, why)
        (Shape::Any, _) => true,
        (Shape::Tuple(parts), At::Term(Sym::Tuple(terms))) if parts.len() == terms.len() => {
        (Shape::Tuple(parts), At::Term(whole) | At::Within(whole, _)) => {
        (Takes::ByName, Some(x)) => call.args.contains_key(&Slot::Named(explicit, x.clone())),
        (Takes::ByName, Some(x)) if x == spelled && passed == *before => p.name,
        (Takes::Positional, _) => {
        (Takes::Positional, _) => {
        ) => {
        ) => {
        ),
        .collect()
        .collect();
        .collect();
        .filter_map(|(k, f)| Some((*f.home.text.declared.get(&f.name)?, FunctionId(k))))
        .map(|(k, f)| (f.name, FunctionId(k)))
        .map(|(slot, p)| (Some(slot).filter(known), p))
        // (a component of something that is no written tuple: a projection, which is not read)
        // (a name that is told apart, twice in one λ: like one already answered, it ends the rule)
        // (an implicit field that only one of them has can be written only where that one is meant;
        // (applied to fewer it is a function, and to more it is ill-typed)
        // (of the arguments after the one matched, an unwritten call says nothing)
        // (what a hypothesis named deeper than the case's own fields would stand for is not read)
        // a function's verdict is the worst of its points'
        // A hypothesis named in a clause stands for a call that this reading does not follow, and a way
        // a way round stays inside one component, so each is closed on its own
        // one graph per call and point that the call may enter
        // one that both have must count alike)
        // round may lead through it: then nothing in the group is said to descend.
        // that counts; the other fields do not bear on the size
        // the same constructor as a refined pattern's, with at most the pattern's own at every field
        /// the constructors that the written name may stand for, sorted
        /// the places of the fields that the pattern writes
        _ => false,
        _ => None,
        _ => return None,
        _ => return None,
        above.map(move |(class, arc)| (*class, first.max(*arc)))
        all
        all.filter(move |p| self[*p].function == f)
        all_calls.extend(point.unwritten.iter().map(|h| {
        all_calls.extend(walk.calls);
        apart: &BTreeSet<Slot>,
        apart: &BTreeSet<Slot>,
        ArgPat::Explicit(p) => {
        ArgPat::Named(n, p) => (
        args.reverse();
        args: BTreeMap<Slot, Sym>,
        at = *f;
        At::Term(term) => bounds(caller, term),
        At::Within(_, false) => BTreeMap::new(),
        At::Within(term, true) => (bounds(caller, term).into_keys())
        bodies
        bounds
        by_name.contains_key(tok) && in_a_body(ast.span(TmRef(n))) && !heads.contains(&n)
        call.from = from;
        calls
        calls[mutant.call.0].args = mutant.args.clone();
        calls[mutant.call.0].unread = mutant.args.values().find_map(Sym::unread);
        cases,
        component: vec![0; nodes],
        component: Vec<usize>,
        debug_assert_eq!(self.to, next.from);
        doubtful: BTreeSet::new(),
        edges,
        edges: &'e BTreeSet<(usize, usize)>,
        else {
        env
        env: &BTreeMap<BinderId, Sym>,
        explicit: 0,
        explicit: merged.explicit,
        fields: Option<Rc<Fields>>,
        fields: Rc<Fields>,
        for &(_, w) in edges.range((v, 0)..=(v, usize::MAX)) {
        for &f in &self.functions {
        for &k in leaving.get(&g.to).into_iter().flatten() {
        for (c, members) in inside {
        for (call, g) in way {
        for (class, arc) in all {
        for (k, call) in self.calls.iter().enumerate() {
        for (k, part) in parts.iter().enumerate() {
        for (slot, p) in by_slot(&f.home, pats, apart) {
        for (slot, place) in &slotted {
        for (slot, place) in indices::slotted(places, apart) {
        for a in 0..self.rows {
        for above in caller.refined.members(class) {
        for arg in &spine.args {
        for arg in &spine.args {
        for call in calls {
        for e in spine.holes.iter().flatten() {
        for graph in &graphs {
        for hole in spine.holes {
        for point in &mut out[first..] {
        found
        found: 0,
        found: usize,
        given: &BTreeMap<Slot, TmRef>,
        Graph {
        group.functions.push(f);
        group.points.push(point);
        groups
        Head::Global(g, _) => *g,
        Head::Sibling(tok) => *home.text.declared.get(tok)?,
        heads[point.function.0].extend(walk.heads);
        here
        home: &Home,
        home: &Home,
        home: &Home,
        hypotheses: &mut Vec<PlaceId>,
        if !same
        if counts {
        if fields.path {
        if g.is_a_loop_without_descent() {
        if leader[f.0] != f {
        if let Arg::Explicit(e) = a {
        if let Some(answered) = answered.filter(once) {
        if let Some(con) = (named.iter()).find(|c| prog.cons.get(c).is_some_and(|k| k.sort == want))
        if let Some(f) = function {
        if let Some(Head::Sibling(tok) | Head::Where(tok)) = head
        if let Some(why) = why {
        if met.insert(g.clone(), vec![k]).is_none() {
        if met.len() > 100_000 {
        if overlooked(f.of(functions), &by_name, &heads[f.0]) {
        if s.index[v].is_none() {
        if self.equations.equations.is_empty() {
        if slots.keys().filter(explicit).count() != fields.explicit {
        if Some(s.low[v]) == s.index[v] {
        implicit: BTreeMap::new(),
        index: vec![None; nodes],
        index: Vec<Option<usize>>,
        indexed: !sort.indices.is_empty(),
        indexed: merged.indexed,
        inside.into_iter().for_each(|t| self.visit(t));
        leader[a.max(b).0] = a.min(b);
        leader[f.0]
        leaving.entry(g.from).or_default().push(k);
        let (a, b) = (&merged.implicit, &other.implicit);
        let (caller, callee) = (&self[call.from], &self[to]);
        let (decl, fields) = (self.prog.cons.get(con)?, fields_of(self.prog, &[*con])?);
        let (g, apart) = (to.of(self.list), &self.apart[to.0]);
        let (Head::Local(x), true) = (head, spine.args.is_empty() && spine.holes.is_empty()) else {
        let (Head::Sibling(tok) | Head::Where(tok)) = head else {
        let (leader, from) = moved[call.from.0];
        let (mut at, mut args) = (t, Vec::new());
        let (mut out, mut explicit, mut why) = (BTreeMap::new(), 0, None);
        let (mut point, mut hypotheses) = (point.clone(), Vec::new());
        let (prog, spine) = (self.prog, self.spine(e));
        let (rows, columns) = (caller.places.len(), callee.places.len());
        let (slots, why) = self.slots(spine, &fields.named);
        let (sort, written) = applied_data_type(self.prog, home, ty)?;
        let (Tm::Head(head) | Tm::OpApp { op: head, .. }) = ast.get(TmRef(n)) else {
        let a = find(&mut leader, all_points[call.from.0].function);
        let above = refined.above(class).iter();
        let all = (0..self.points.len()).map(PointId);
        let answered = binders.iter().map(named).collect::<Option<Vec<_>>>();
        let applied = !spine.args.is_empty() || !spine.holes.is_empty();
        let args = (slots.into_iter())
        let ast = &self.home.ast;
        let at = self.calls[call.0].written.map_or(0, |at| at.start as usize);
        let at_this_argument = hypotheses.into_iter().map(|field| Unwritten {
        let b = find(&mut leader, call.to);
        let before = point.args.clone();
        let bodies = f.clauses.iter().map(|c| ast.span(c.body));
        let caller = &self[call.from];
        let clause = |p: PointId| {
        let component = |k: usize| match &value {
        let component = |p: PointId| Component(numbered[p.0]);
        let con = match (point.equations.chosen.get(&parent), &named[..]) {
        let counts = field.ty.is_some_and(|ty| own_sort(telescope(home, ty).1));
        let direct = |field: &PlaceId| point[*field].parent.map(|(above, _)| above) == Some(place);
        let doubtful = |e: TmRef, k: usize| {
        let edges = graphs.iter().map(|(_, g)| (g.from.0, g.to.0)).collect();
        let edges = s.edges;
        let explicit = |s: &&Slot| matches!(s, Slot::Explicit(_));
        let explicit = |s: &&Slot| matches!(s, Slot::Explicit(_));
        let explicit = |slots: &BTreeMap<Slot, TmRef>| {
        let faces = |fs: &[antt_elab::ast::Face]| fs.iter().map(|f| f.body).collect::<Vec<_>>();
        let first = out.len();
        let from = PointId(from);
        let function = match head {
        let global = match head {
        let group = groups.entry(find(&mut leader, f)).or_insert_with(|| Group {
        let group = groups.get_mut(&leader).expect("entered above");
        let head = match spine.head {
        let head = match spine.head {
        let head = match spine.head {
        let head = self.home.ast.get(at);
        let here = self.new_place(parent);
        let holes = match head {
        let home = &self.prog.sorts[&decl.sort].home;
        let inside: Vec<TmRef> = match ast.get(t) {
        let is_a_constructor =
        let is_here = Sym::Var {
        let kind = |g: &GlobalId| self.prog.table.get(*g).kind;
        let leader = find(&mut leader, point.function);
        let matches = callee.args.iter().all(|(slot, place)| {
        let mut all = Vec::new();
        let mut arcs = vec![Arc::Nothing; self.rows * next.columns];
        let mut bounds = BTreeMap::new();
        let mut calls = self.calls.clone();
        let mut env = BTreeMap::new();
        let mut found = BTreeMap::new();
        let mut found: BTreeMap<Component, Verdict> = BTreeMap::new();
        let mut graph = Graph {
        let mut graphs: Vec<(&Call, Graph)> = Vec::new();
        let mut hypotheses = Vec::new();
        let mut inside: BTreeMap<Component, Vec<&(&Call, Graph)>> = BTreeMap::new();
        let mut point = Point {
        let mut there = Walk {
        let mut verdicts = BTreeMap::new();
        let mut walk = Walk {
        let mut words = clause(way[0].1.from);
        let named = match (head, global) {
        let named = |b: &LamBinder| match b {
        let numbered = components(self.points.len(), &edges);
        let once = |all: &Vec<(Slot, TokIx)>| {
        let other = other?;
        let pat = case.pattern();
        let pats = match &clause.lhs {
        let place = point.lay(prog, &f.home, &pat, None, &mut hypotheses);
        let places = telescope(&g.home, g.ty).0;
        let plain = matches!(&point[place].shape, Shape::Con { fields: Some(f), .. } if !f.indexed);
        let point = self.point;
        let rank = |v: &Verdict| match v {
        let same = merged.explicit == other.explicit
        let section = spine.holes.iter().any(Option::is_none);
        let Shape::Con { named, written, .. } = &point[parent].shape else {
        let slot = match (field.takes, &field.spelled) {
        let slot = Slot::Explicit(point.explicit);
        let slotted = indices::slotted(&places, apart);
        let Some((parent, _)) = point[at].parent else {
        let Some(fields) = fields_of(self.prog, &named) else {
        let Some(Sym::Var {
        let spelled = home.text.spelled(*label);
        let spine = self.spine(t);
        let spine = self.spine(t);
        let text = &self.caller_of(call).of(functions).home.text;
        let top = |point: &Point, place: PlaceId| {
        let tubes = |ts: &[antt_elab::ast::Tube]| ts.iter().map(|t| t.body).collect::<Vec<_>>();
        let typed = |home: &Home,
        let unfollowed = self.points.iter().any(|p| p.names_a_hypothesis);
        let value = self.read(val);
        let values = written
        let within = ast.span(ty);
        low: vec![0; nodes],
        low: Vec<usize>,
        match &self[place].shape {
        match (place.takes, &place.spelled) {
        match head {
        match head {
        match home.ast.get(t) {
        match indices::solve(self, &self.equations) {
        match pat {
        match pat {
        match pat {
        match self {
        match self {
        match self {
        match self.home.ast.get(t) {
        matches.then_some(graph)
        merged.doubtful.extend(other.doubtful);
        merged.implicit.extend(other.implicit);
        merged.indexed |= other.indexed;
        merged.recursive.extend(other.recursive);
        motives,
        moved.push((leader, PointId(group.points.len())));
        named.sort();
        named: (merged.implicit.into_keys())
        named: Vec<GlobalId>,
        named: Vec<GlobalId>,
        next: 0,
        next: usize,
        on_stack: vec![false; nodes],
        on_stack: Vec<bool>,
        out.push(point);
        out.push(point);
        parent: Option<(PlaceId, bool)>,
        pat: &Pat,
        path: !own_sort(con.target),
        path: merged.path,
        PatHead::Con(named) => named.clone(),
        PatHead::Def(_) | PatHead::As(..) | PatHead::Rest => {
        PatHead::Sibling(tok) => home.text.declared.get(tok).copied().into_iter().collect(),
        place: PlaceId,
        PlaceId(self.places.len() - 1)
        places: &[Written],
        point.args.insert(slot.clone(), place);
        point.explicit += 1;
        point.names_a_hypothesis = !hypotheses.is_empty();
        point.names_a_hypothesis |= !hypotheses.iter().all(direct);
        point.roots.iter().for_each(|t| walk.visit(*t));
        point.roots.push(body);
        point.unwritten.extend(at_this_argument);
        points(prog, FunctionId(k), f, &apart[k], refined, &mut all_points);
        prog: &Program,
        recursive: BTreeSet::new(),
        recursive: merged.recursive,
        rel: Rel,
        return false;
        return false;
        return None;
        return;
        return;
        s.index[v] = Some(s.next);
        s.low[v] = s.next;
        s.next += 1;
        s.on_stack[v] = true;
        s.stack.push(v);
        scrut: None,
        self.declared_type(*place)
        self.equations = indices::read(prog, f, apart, self);
        self.equations.not_whole.then_some(Why::IndicesNotRead)
        self.from == self.to
        self.places.push(Place {
        self.points_of(call.to).any(|q| {
        self[self.calls[call.0].from].function
        Some((sort, values.collect()))
        Spine {
        spine: &Spine<'a>,
        stack: Vec::new(),
        stack: Vec<usize>,
        Sym::Con {
        Sym::Con {
        Sym::Tuple(_) | Sym::Arbitrary | Sym::Unread(_) => BTreeMap::new(),
        Sym::Var { place, rel } => {
        text.src[..at].lines().count().max(1)
        there.read(t)
        Tm::Head(head) => (head, Vec::new()),
        Tm::OpApp { op, args, .. } => (op, args.iter().copied().collect::<Option<Vec<_>>>()?),
        ty: TmRef,
        typed(home, &decl.fields, &fields.named, written)
        unfold(prog, f, apart, point, case.body, out);
        unfold(prog, f, apart, point, clause.body, out);
        verdicts
        while let Tm::App(f, a) = self.home.ast.get(at) {
        words
        words.push_str(" and no place of the patterns is strictly smaller all the way round");
        written: BTreeMap<Slot, PlaceId>,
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
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } => {
        })
        })
        }) = self.env.get(x)
        }));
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
        };
        };
        };
        };
        };
    (0..ast.len() as u32).any(|n| {
    (pats.iter().map(slot))
    ) -> (BTreeMap<Slot, TmRef>, Option<Why>) {
    ) -> BTreeMap<BinderId, Sym> {
    ) -> Option<(GlobalId, Vec<Sym>)> {
    ) -> PlaceId {
    // (as [`overlooked`] looks: through the declaration's whole arena, for a node inside the type's text)
    // (told apart in one and not in another: the field would count here and not there)
    // (until the groups are made, a call's `from` is an index into all the text's points)
    // every composite met, with one way of composing it
    // Inside a data declaration the scope checker marks the data types being declared apart from
    // those admitted before: they are the "siblings".
    // what is at most a value is at most, or below, whatever that value is
    // where each point has gone: the group's leader, and the point's number there
    // which group each function is in: the least function it is joined to by calls
    ///   the constructor's declaration.
    /// (the header of main.rs, "An implicit argument that a call leaves out", says why that is sound). The declared type of an argument that
    /// - of a constructor that is no path constructor, on all its explicit fields: its declared result;
    /// - of a function of this text, on all its explicit arguments: the result type of its written signature;
    /// - of a variable that a pattern of the point binds: the type of its argument in the function's signature, or of its field in
    /// [`Group::calls`] with `mutant` in the place of its call.
    /// [`Sym::Unread`] in a declaration's text that is read by [`Walk::read_in`].
    /// `_` where `apart` has no explicit place: after a `[φ]`, or past the written telescope. It and the
    /// `self` and then `next`: an arc wherever two arcs meet, strict if either is.
    /// a constructor that is no path constructor, on all its explicit fields
    /// A fault of this reading, if there is one: the functions in whose bodies a call stands that
    /// a library's name): applied, it may compute to something else at an end of the dimension.
    /// A new place, of which nothing is asked yet.
    /// a pattern names a hypothesis that is not followed: in the clause's own patterns, or deeper in a
    /// a row per place of `from`, a column per place of `to`
    /// a variable or `_`
    /// A way round, for a person to follow in the text.
    /// An application, or a head alone: a call if its head is a function of the group; and the
    /// an argument in which something gets smaller is replaced by the calling clause's own pattern
    /// an operator's holes, `None` where a section leaves one open
    /// are added to `hypotheses`.
    /// Bind the variables of a pattern of a case of an `elim` expression. `whole` is what is known of the
    /// binders of a declaration share an id, so nothing is ever taken out again.
    /// calls in its arguments.
    /// case than the case's own fields
    /// declared with it, so this is no recursion; it is followed all the same.
    /// earlier places. (A data type's parameters, and a place for which no pattern is written, are not read.)
    /// every loop in it has a place that gets strictly smaller
    /// every such argument is
    /// every way round through its clauses makes something strictly smaller
    /// explicit arguments.
    /// Find the calls in `t`.
    /// how many fields are written without braces
    /// how many of `args` are explicit
    /// is written is a data type applied, with the blank argument's bare name as one of its explicit arguments; and the term written
    /// it calls neither itself nor a function declared together with it
    /// It goes round (from a point to the same point), going round twice says no more than going
    /// It is a call of a function of a `where` block, from the block's clause or from a later function
    /// it is that value
    /// It takes a dimension, or its type ends in something other than its data type (a path type by
    /// its data type has indices (or, of several that share the name, one of them has)
    /// its patterns as those equations refine them
    /// its size is at most that value's
    /// its size is strictly smaller
    /// its slots. A place at which nothing is written is not bound: antt has filled it in, and it is not read.
    /// left out, a field that does not count of something taken apart by an `elim`, a variable of
    /// name is meant. It is read off a declaration, at what is written:
    /// not read: antt, which evaluates, may know more of it than this reading does
    /// nothing is known.
    /// Number the places of `pat`, which stands beneath `parent`; the fields whose hypothesis it names
    /// of the block. Such a function sees neither the function that its block belongs to nor those
    /// of them ([`Point::refine`]).
    /// of those: such a field is below whatever the scrutinee is bounded by, and of any other field
    /// out is [`Sym::Arbitrary`]
    /// patterns.
    /// per function, the places that what is written is sure to stand at ([`told_apart`])
    /// reached through fields that count only, and so is strictly smaller than the whole.
    /// Read its index equations and refine its patterns by them; `f` and `apart` as for [`points`].
    /// Read, and any value at all for what the text says: a variable bound by a λ, an argument
    /// rest are left out, so that the reading holds however antt counts a `_` there.
    /// round once, and no place is strictly smaller than itself: the sign of a possible loop.
    /// Some part of this term's value, which the text of the call does not show; `true` if it is
    /// strictly smaller than something at or beneath the caller's same argument.
    /// that ends in, a data type of the constructor's own declaration.
    /// that is applied further, so that it is not read which hole an argument fills (none is given
    /// the argument that the `elim` matches, and the place of `x`
    /// the arguments applied after those, in order
    /// The arguments before that one, which the hypothesis keeps; `None` at an indexed data type,
    /// The arguments of `spine` by slot, each with its node, and why some were not read: it is a section
    /// The arguments of the function `to` that a call with the arguments `given` leaves out (implicit ones) or writes as `_`, as far as the written types show them
    /// the arguments written, and what the written types show for one left out or written `_` ([`Walk::left_out`]); any other one left
    /// the calling point, as an index into [`Group::points`]
    /// the calls it makes without writing them
    /// the clause around a `where` block.
    /// The declared type of the place `at` of the point, if it is visibly a data type applied. Its variables stand for the patterns at the
    /// The fields that count toward a value's size: those whose type is, or is a function type
    /// the fields that what is written is sure to stand at ([`told_apart`])
    /// The first part of it that was not read.
    /// the function called
    /// The function that makes `call`.
    /// the functions that a call may be of, by the token that declares each
    /// the functions, as indices into the text's list
    /// The graph of `call` entering the point `to`; `None` if its arguments cannot match that point's
    /// The line in which `call` is written.
    /// The mutants of the group's written calls.
    /// the nodes at the heads of `calls`
    /// The pattern at `place` as the term of the same spelling.
    /// the place it stands directly beneath, and whether as a field that counts toward its size
    /// The points of function `f`.
    /// the terms in which its calls stand: its body, and the motives of the `elim`s taken apart
    /// the text's functions, and which of them a global name is
    /// The type that the written term `e` visibly has, if that is a data type applied; `want` says which of several constructors of one
    /// the value at the second is at most as large as the value at the first
    /// The verdict on each function of the group, were its calls `calls` ([`Group::calls`], or those
    /// the walk did not come by ([`overlooked`]).
    /// The written term `t` of another text, `home`, whose variables stand for `env`.
    /// The written term `t`.
    /// The written type `ty` of `home`, whose variables stand for `env`, if it is visibly a data type applied: the data type, and its
    /// then); or a name is not among `apart`, as in [`by_slot`] (that one is left out); or an argument is
    /// there visibly has that data type, applied ([`Walk::visible_type`]): the blank argument is what stands there.
    /// this one has none: the graphs composed, as indices into the set
    /// this term of the call
    /// This way round, in words, makes nothing smaller, and every call on it was read whole.
    /// told apart
    /// two explicit arguments change places, in one of which something gets smaller
    /// value reached from the scrutinee through fields that count, so what is said here holds of all
    /// value that the pattern matches. An `elim` whose cases name hypotheses runs its cases on every
    /// What a variable that is not in `env` stands for: [`Sym::Arbitrary`] in the point's own text, where a λ or the like binds it;
    /// What its matches on indexed data types make equal, as the text gives it; none where nothing is made
    /// what the pattern variables stand for
    /// What the places of the telescope `places` of `home` stand for, where `given` are the terms of this walk's text that are written at
    /// What the variables in scope stand for; one that is not here is `free`. No two
    /// where it is written; `None` for a hypothesis of an `elim [ … ]` taken apart
    /// where one of them may be an index, at which the hypothesis has `x`'s own.
    /// Whether `call`, of the calling function itself, makes something at or beneath argument `slot`
    /// which function of the group's text
    /// which of its clauses, from 1
    /// Why antt may know of more that its matches make equal than this reading does, if it may.
    /// why some argument was not read, if one was not
    /// why some of its patterns are not read: a constructor's fields are not known, or a name is not
    /// with one of them altered). `functions` is the text's list, for the words of a loop.
    /// … is strictly smaller
    after.reverse();
    Any,
    apart: &'a [BTreeSet<Slot>],
    apart: &BTreeSet<Slot>,
    apart: &BTreeSet<Slot>,
    apart: &BTreeSet<Slot>,
    Arbitrary,
    arcs: Vec<Arc>,
    Arg, ArgPat, BinderId, Dim, GlobalId, Head, LamBinder, LetPat, Pat, PatHead, Tm, TmRef,
    args: BTreeMap<Slot, PlaceId>,
    args: Vec<&'a Arg>,
    AtMost,
    AtMost,
    Below,
    Below,
    BinderId::at(home.text.toks.span(name))
    Blank,
    body: TmRef,
    by_global: &'a BTreeMap<GlobalId, FunctionId>,
    calls: Vec<Call>,
    Closed::Descends
    columns: usize,
    Con {
    Con {
    ConstructorNotRead,
    Conversion,
    Descends,
    Descends,
    doubtful: BTreeSet<Slot>,
    else {
    env: BTreeMap<BinderId, Sym>,
    env: BTreeMap<BinderId, Sym>,
    equations: indices::Equations,
    Exchanged,
    Explicit(usize),
    explicit: usize,
    explicit: usize,
    explicit: usize,
    f: &Function,
    f: &Function,
    field: PlaceId,
    FieldsLeftOut,
    fn as_term(&self, place: PlaceId) -> Sym {
    fn bind_case(&mut self, pat: &Pat, whole: Sym) {
    fn bind_let(&mut self, pat: &LetPat, val: TmRef) {
    fn bind_tuple(&mut self, parts: &[TuplePat], value: Sym) {
    fn bound_to(
    fn constructor(&mut self, mut named: Vec<GlobalId>, spine: &Spine<'a>) -> Sym {
    fn data_type_in(
    fn declared_type(&self, at: PlaceId) -> Option<(GlobalId, Vec<Sym>)> {
    fn find(leader: &mut [FunctionId], f: FunctionId) -> FunctionId {
    fn gets_smaller_at(&self, call: &Call, slot: &Slot) -> bool {
    fn graph(&self, call: &Call, to: PointId) -> Option<Graph> {
    fn in_words(&self, functions: &[Function], way: &[&(&Call, Graph)]) -> String {
    fn index(&self, place: PlaceId) -> &Place {
    fn index(&self, point: PointId) -> &Point {
    fn indices_not_read(&self) -> Option<Why> {
    fn is_a_loop_without_descent(&self) -> bool {
    fn lay(
    fn left_out(&mut self, to: FunctionId, given: &BTreeMap<Slot, TmRef>) -> BTreeMap<Slot, Sym> {
    fn new_place(&mut self, parent: Option<(PlaceId, bool)>) -> PlaceId {
    fn place_ids(&self) -> impl Iterator<Item = PlaceId> + use<> {
    fn points_of(&self, f: FunctionId) -> impl Iterator<Item = PointId> + '_ {
    fn read(&mut self, t: TmRef) -> Sym {
    fn read_in(&self, home: &Home, env: BTreeMap<BinderId, Sym>, t: TmRef) -> Sym {
    fn refine(&mut self, prog: &Program, f: &Function, apart: &BTreeSet<Slot>) {
    fn slots(
    fn spine(&self, t: TmRef) -> Spine<'a> {
    fn then(&self, next: &Graph) -> Graph {
    fn unread(&self) -> Option<Why> {
    fn visible_type(&mut self, e: TmRef, want: GlobalId) -> Option<(GlobalId, Vec<Sym>)> {
    fn visit(&mut self, t: TmRef) {
    fn visit(s: &mut State<'_>, v: usize) {
    fn visit_spine(&mut self, t: TmRef) {
    for (class, strength) in bounded {
    for (from, point) in all_points.iter().enumerate() {
    for (k, clause) in f.clauses.iter().enumerate() {
    for (k, f) in functions.iter().enumerate() {
    for (k, g) in given.iter().enumerate() {
    for (k, g) in given.iter().enumerate() {
    for call in &all_calls {
    for case in cases {
    for f in (0..functions.len()).map(FunctionId) {
    for field in &con.fields {
    for mut call in all_calls {
    for other in all {
    for place in places {
    for point in all_points {
    for v in 0..nodes {
    free: Sym,
    from: PointId,
    from: PointId,
    function: FunctionId,
    functions: &'a BTreeMap<TokIx, FunctionId>,
    groups.into_values().collect()
    groups_read(prog, functions, false)
    groups_read(prog, functions, true)
    head: &'a Tm,
    head_node: TmRef,
    heads: BTreeSet<u32>,
    holes: &'a [Option<TmRef>],
    home: &'a Home,
    home: &Home,
    HypothesisAtAnIndexedType,
    if (merged.implicit.keys()).any(|slot| merged.doubtful.contains(slot)) {
    if cases.is_empty() {
    if let Tm::Lam(binders, inner) = f.home.ast.get(body) {
    implicit: BTreeMap<Slot, bool>,
    ImplicitLeftOut,
    ImplicitNotToldApart,
    indexed: bool,
    indexed: bool,
    IndicesNotRead,
    Is,
    is_one.then(|| (sort, holes.into_iter().chain(after).collect()))
    kept: Option<BTreeMap<Slot, PlaceId>>,
    let (head, holes) = match home.ast.get(at) {
    let (mut all_points, mut all_calls) = (Vec::new(), Vec::new());
    let (mut at, mut after) = (t, Vec::new());
    let (mut explicit, mut after_a_proof, mut met) = (0, false, BTreeMap::new());
    let (places, result) = telescope(&f.home, f.ty);
    let apart = told_apart(&con.fields);
    let apart: Vec<BTreeSet<Slot>> = functions.iter().map(signature).collect();
    let ast = &f.home.ast;
    let ast = &f.home.ast;
    let bounded = match at {
    let by_global: BTreeMap<GlobalId, FunctionId> = (functions.iter().enumerate())
    let by_name: BTreeMap<TokIx, FunctionId> = (functions.iter().enumerate())
    let con = prog.cons.get(&c)?;
    let from = |class: indices::Class, first: Arc| {
    let home = &sort.home;
    let in_a_body = |at: Span| {
    let is_one = prog.table.get(sort).kind == GlobalKind::Sort;
    let its = binder(&f.home, its);
    let its = places.iter().find_map(|p| match (p.takes, &p.spelled) {
    let known = |slot: &Slot| matches!(slot, Slot::Explicit(_)) || apart.contains(slot);
    let mut all = named.iter().map(|c| fields_of_one(prog, *c));
    let mut explicit = 0;
    let mut explicit = 0;
    let mut groups: BTreeMap<FunctionId, Group> = BTreeMap::new();
    let mut heads: Vec<BTreeSet<u32>> = vec![BTreeSet::new(); functions.len()];
    let mut leader: Vec<FunctionId> = (0..functions.len()).map(FunctionId).collect();
    let mut leaving: BTreeMap<PointId, Vec<usize>> = BTreeMap::new();
    let mut merged = all.next()??;
    let mut met: BTreeMap<Graph, Vec<usize>> = BTreeMap::new();
    let mut moved = Vec::with_capacity(all_points.len());
    let mut named = match head {
    let mut one = OneConstructor {
    let mut parts: Vec<(TokIx, X)> = parts.collect();
    let mut passed = 0;
    let mut s = State {
    let mut work: Vec<Graph> = Vec::new();
    let names_it = |ty: TmRef| {
    let once = met.into_iter().filter(|(_, times)| *times == 1);
    let own_sort = |mut t: TmRef| loop {
    let refined = &caller.refined;
    let signature = |f: &Function| told_apart(&telescope(&f.home, f.ty).0);
    let slot = |p: &'p ArgPat| match p {
    let Slot::Named(before, spelled) = slot else {
    let Some(its) = its else {
    let sort = match head {
    let sort = prog.sorts.get(&con.sort)?;
    let strongest = |all: &mut dyn Iterator<Item = (indices::Class, Arc)>| {
    let Tm::Elim {
    let written = places.iter().filter(|p| match (p.takes, &p.spelled) {
    list: &'a [Function],
    Loops(String),
    Loops(Vec<usize>),
    match (&callee[place].shape, at) {
    match term {
    mut point: Point,
    named
    Named(usize, String),
    named.sort();
    named: BTreeSet<Slot>,
    names_a_hypothesis: bool,
    NamesAHypothesis,
    NoCalls,
    not_read: Option<Why>,
    Nothing,
    Numeral,
    once.map(|(slot, _)| slot).collect()
    OtherTerm,
    out: &mut Vec<Point>,
    out: &mut Vec<Point>,
    OwnPattern,
    OwnPatterns,
    parent: Option<(PlaceId, bool)>,
    parts.into_iter().map(|(_, part)| part).collect()
    parts.sort_by_key(|(label, _)| {
    path: bool,
    path: bool,
    PathConstructor,
    pats: &'p [ArgPat],
    places: Vec<Place>,
    point.roots.extend(motives);
    point: &'a Point,
    prog: &'a Program,
    prog: &Program,
    prog: &Program,
    pub args: BTreeMap<Slot, Sym>,
    pub args: BTreeMap<Slot, Sym>,
    pub call: CallId,
    pub calls: Vec<Call>,
    pub clause: usize,
    pub fn caller_of(&self, call: CallId) -> FunctionId {
    pub fn calls_with(&self, mutant: &Mutant) -> Vec<Call> {
    pub fn decide(&self, functions: &[Function], calls: &[Call]) -> BTreeMap<FunctionId, Verdict> {
    pub fn line_of(&self, functions: &[Function], call: CallId) -> usize {
    pub fn mutants(&self) -> Vec<Mutant> {
    pub fn of(self, functions: &[Function]) -> &Function {
    pub fn words(self) -> &'static str {
    pub fn words(self) -> &'static str {
    pub from: PointId,
    pub function: FunctionId,
    pub functions: Vec<FunctionId>,
    pub kind: MutantKind,
    pub of_a_helper: bool,
    pub overlooked: Vec<FunctionId>,
    pub points: Vec<Point>,
    pub to: FunctionId,
    pub unread: Option<Why>,
    pub written: Option<Span>,
    recursive: BTreeSet<Slot>,
    recursive: BTreeSet<Slot>,
    refined: bool,
    refined: indices::Refined,
    roots: Vec<TmRef>,
    rows: usize,
    s.component
    shape: Shape,
    slot: Slot,
    Some(one)
    Some(Rc::new(Fields {
    struct State<'e> {
    Term(&'s Sym),
    to: PointId,
    TooMany,
    TooManyGraphs,
    Tuple(Vec<PlaceId>),
    Tuple(Vec<Sym>),
    TuplePat,
    type Output = Place;
    type Output = Point;
    Undecided(Why),
    Unread(Why),
    unwritten: Vec<Unwritten>,
    Var {
    while let Some(g) = work.pop() {
    while let Tm::App(f, a) = home.ast.get(at) {
    Within(&'s Sym, bool),
    written.filter_map(|p| p.ty).any(names_it) || names_it(result)
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } = f.home.ast.get(body)
    })
    }))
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
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[derive(Clone, PartialEq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[derive(PartialEq, Eq, PartialOrd, Ord, Debug)]
) -> Vec<(Option<Slot>, &'p Pat)> {
) {
) {
// ------------------------------------------------------------------------------ calls
// ------------------------------------------------------------------------------ constructors
// ------------------------------------------------------------------------------ graphs
// ------------------------------------------------------------------------------ mutants
// ------------------------------------------------------------------------------ points and places
// ------------------------------------------------------------------------------ verdicts
// ------------------------------------------------------------------------------ why not
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! calls ([`Group::mutants`]).
//! clauses as written and the data declarations alone. The header of main.rs states the property,
//! numbered places ([`Point`]); a call's arguments as far as they can be seen ([`Sym`], [`Walk`]);
//! one call against one clause as a size-change graph ([`Group::graph`]); the closure and the
//! test of its idempotent graphs ([`close`]); the verdicts ([`Group::decide`]); mutants of a group's
//! The deciding part: whether the recursive calls of a group of functions descend, from their
//! The order of the file: what a constructor's fields are ([`Fields`]); a clause's patterns as
//! the reading and why it is sound; the words used here are defined there.
///   implicit that the written telescope does not show.
///   looks for the name forward from where it stands, as far as the next explicit place, so which of
///   two is meant hangs on what is written before it. Nothing is laid against either, nor against an
/// ([`told_apart`] has what that leaves open.)
/// - An explicit place, unless a `[φ]` stands just before it. ([`Walk::slots`] has what that is for.)
/// - An implicit place, unless another of its name stands with no explicit place between them. antt
/// [`Arc::AtMost`] or [`Arc::Below`].
/// [`Fields`] of one constructor, of each implicit field that is told apart whether it counts, and
/// `apart` ([`told_apart`]); `refined`: by their index equations.
/// `apart`, the places that what is written is sure to stand at ([`told_apart`]).
/// `point` with the body `body`: itself, or a point for each case if the body is `elim [ … ]`. A
/// `λ {x}.` at the head of a body answers an implicit argument of the signature, as a pattern `{x}`
/// A call of a function of the group, from a point.
/// A call of a group with its arguments altered, to see whether the reading notices.
/// A call of a group: an index into [`Group::calls`].
/// A case `c (x → h) ↦ e` of an `elim [ … ]` taken apart has in `h` what the function gives at `x`.
/// A function of the text being read: an index into its list of functions.
/// A point of a group: an index into [`Group::points`].
/// A position in the patterns of one point: an index into [`Point::places`].
/// A program point: a clause, or one case of a clause whose whole body is `elim [ … ]` (which
/// A record's parts as a tuple: numerals first, by their value, then the other labels by their spelling. All patterns and values of one type have the same labels.
/// A size-change graph from one point to another: what holds of the sizes at their places whenever
/// A strongly connected component of a group's points.
/// A written term, as far as it can be seen without evaluating anything.
/// argument that the call writes names it, or the type of the call itself does. That is the written result type, and before it the type of
/// declaration, for any node inside a body's text that names a function of the text.
/// each explicit argument that the call does not write.
/// Functions of one text that call one another, with nothing outside that calls in or is called.
/// How a value stands to the value at a place of the calling point.
/// implicit one of that name that stands after k of those. antt takes `{x = …}` only where the
/// implicit stands among the explicit arguments in the signature, in patterns and in calls alike.
/// Lay what stands at `place` of `callee` against the pattern there, entering the arcs. `false` if the
/// Lee, Jones and Ben-Amram's test on the closure of the graphs `given` under composition.
/// matches the function's next argument, so that each case is a clause with one more pattern).
/// node the number of its component.
/// of several data types; which one is meant takes a type to say, so the answer is given only
/// over. This looks from another side: not down from the bodies but through the whole arena of the
/// that is not told apart gets a place that stands at no argument, as in [`by_slot`].
/// The constructors that a pattern's head may stand for, sorted.
/// The data type that the written type `t` of `home` is visibly an application of, with its explicit arguments. Nothing is unfolded.
/// The fields of the constructor that `named` stands for. One written name may stand for constructors
/// the first, entered with some arguments, comes to enter the second.
/// The functions of one text in groups.
/// The head of an application and what it is applied to.
/// the implicit fields that are not.
/// The patterns `pats`, each with the argument that it stands at; `None` for a name that is not among
/// The places of a written telescope that what is written is sure to stand at.
/// The points of function number `function`, whose written patterns are sure to stand at the places
/// The same with nothing made of the index equations, to see what rests on them.
/// The strongly connected components of the graph on `0..nodes` with these edges (Tarjan): for each
/// The values of `caller`'s refined patterns that bound the size of `term`'s value, each with
/// The walk over one point's terms that finds its calls.
/// two cannot match: a constructor stands against another.
/// What a size-change graph says of a place of the calling point and a place of the point called.
/// What came of closing a set of graphs under composition.
/// What stands at a place of the point called.
/// What the pattern at a place asks of the value there.
/// What the reading knows of a constructor's fields.
/// What the reading says of one function.
/// where it is the same for all of them.
/// Whether antt may decide the implicit argument of `f` at `slot`, which `call` leaves out, by typing the call: the written type of an
/// Whether the walk over the bodies of `f`, which came by the calls headed at `heads`, passed one
/// Which argument of a function or constructor: the k-th one written without braces, or the
/// Why the reading cannot decide. Each is counted on its own.
/// would: unless the λ has a binder of another kind, or a name that is answered already. A name
enum At<'s> {
enum Closed {
fn applied_data_type(prog: &Program, home: &Home, t: TmRef) -> Option<(GlobalId, Vec<TmRef>)> {
fn binder(home: &Home, name: TokIx) -> BinderId {
fn bounds(caller: &Point, term: &Sym) -> BTreeMap<indices::Class, Arc> {
fn by_label<X>(home: &Home, parts: impl Iterator<Item = (TokIx, X)>) -> Vec<X> {
fn by_slot<'p>(
fn close(given: &[Graph]) -> Closed {
fn components(nodes: usize, edges: &BTreeSet<(usize, usize)>) -> Vec<usize> {
fn constructors(home: &Home, head: &PatHead) -> Vec<GlobalId> {
fn fields_of(prog: &Program, named: &[GlobalId]) -> Option<Rc<Fields>> {
fn fields_of_one(prog: &Program, c: GlobalId) -> Option<OneConstructor> {
fn groups_read(prog: &Program, functions: &[Function], refined: bool) -> Vec<Group> {
fn lay(caller: &Point, callee: &Point, at: At<'_>, place: PlaceId, graph: &mut Graph) -> bool {
fn overlooked(f: &Function, by_name: &BTreeMap<TokIx, FunctionId>, heads: &BTreeSet<u32>) -> bool {
fn points(
fn told_apart(places: &[Written]) -> BTreeSet<Slot> {
fn typing_may_decide(f: &Function, slot: &Slot, call: &Call) -> bool {
fn unfold(
impl FunctionId {
impl Graph {
impl Group {
impl Group {
impl MutantKind {
impl Point {
impl std::ops::Index<PlaceId> for Point {
impl std::ops::Index<PointId> for Group {
impl Sym {
impl Why {
impl<'a> Walk<'a> {
pub enum Arc {
pub enum MutantKind {
pub enum Rel {
pub enum Shape {
pub enum Slot {
pub enum Sym {
pub enum Verdict {
pub enum Why {
pub fn groups(prog: &Program, functions: &[Function]) -> Vec<Group> {
pub fn groups_as_written(prog: &Program, functions: &[Function]) -> Vec<Group> {
pub mod indices;
pub mod search;
pub struct Call {
pub struct CallId(usize);
pub struct Fields {
pub struct FunctionId(pub usize);
pub struct Group {
pub struct Mutant {
pub struct Place {
pub struct PlaceId(usize);
pub struct Point {
pub struct PointId(usize);
struct Component(usize);
struct Graph {
struct OneConstructor {
struct Spine<'a> {
struct Unwritten {
struct Walk<'a> {
use antt_elab::ast::{
use antt_elab::scope::{ClauseLhs, GlobalKind};
use antt_elab::span::Span;
use antt_elab::token::TokIx;
use crate::decide::{Home, Place as Written, Program, Takes, telescope};
use crate::read::Function;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
