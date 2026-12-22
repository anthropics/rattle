
























































































                                read_at.max(Some(first.map_or(cx.depth(), |it| it.cx.depth())));
                            && self.shows_one_element(it, &mut c, p)
                            (itself, self.m.push_on(Scope::empty(Lenv::NONE), ty))
                            .contains(&level) =>
                            candidate.map_or_else(|it| self.thing_named(it), Thing::Position);
                            first,
                            found: el.show_at(cx, found.val, ty),
                            goal,
                            is = At::Instance(place.name);
                            let (x, f) = (self.m.subst(x, s), self.m.open(want));
                            let first = self.helper(cx, d).filter(|_| !self.ambient(cx).second);
                            let itself = self.m.out().var(0);
                            let one = self.eval(cx, one);
                            let x = self.m.value_at(cx.k, level);
                            level += 1;
                            read_at =
                            second,
                            self.know(&mut c, p, one);
                            self.m.app(f, x)
                        !refuted(self.horizon(mark, Ends::ATry))?
                        && (self.looked.sights[self.looked.sight as usize].subjects)
                        (it.premises.iter()).position(|p| self.m.open_in(p.1) == Open::Nothing)?;
                        *fits = free.then(|| self.show_at(cx, fit, whole));
                        // (its type may change with the place)
                        _ => {
                        binder,
                        by_head.entry(head).or_default().push(k);
                        continue;
                        continue;
                        el.not_filled(cx, ty, at, (head, binder), why, None)
                        el.waits_to_look_up(cx, (new, ty), at, (head, binder), speaks)?;
                        Err(_) => self.m.out_s(want),
                        found = Answer::Undecided(NotFilled::ArgumentLeftOpen { goal, instance });
                        head,
                        if !self.is_said(it, it.places.len() - 1) {
                        if let Some(one) = self.m.only_element(cx.depth(), dom)
                        if self.places(it.2).flatten().any(|it| it.instance) {
                        instance,
                        it.places.push(c.base + c.len);
                        lacks = premise;
                        let (goal, instance) = (self.show(cx, it.goal), it.prefix.thing);
                        let (goal, instance) = (self.show(cx, whole), Thing::Position(level));
                        let [first, second] = [one, fit].map(|it| self.show_at(inner, it, end));
                        let fit = self.wrapped(cx, inner, &steps, fit);
                        let free = self.barred_in(cx, (fit, whole), true).is_none();
                        let goal = self.show(cx, whole);
                        let goal = self.show(cx, whole);
                        let head = keys.map_or(0, |it| self.head_of_row(it));
                        let instance =
                        let keys = all.0[k].1.get().copied().flatten().flatten();
                        let mark = self.in_a_trial(it);
                        let speaks = Speaks::WhenAllHasEnded;
                        let val = self.m.out_s(out.val);
                        let why = NotFilled::ArgumentLeftOpen { goal, instance };
                        let why = NotFilled::DiffersFromTheTypes {
                        let why = NotFilled::IsTakenApart { goal, instance };
                        None
                        Ok(_) => {
                        Ok(Some(self.keys_of_type(it.1)))
                        prefix.head = Head::Term(Out { val, ..out }, base);
                        return Ok(Answer::Undecided(NotFilled::TwoFit {
                        return Ok(Answer::Undecided(why));
                        return Ok(Err(Answer::Undecided(why)));
                        self.know(&mut c, p, fit);
                        self.m.solve(b, fit, None);
                        true
                        true
                        View::Pi(..) => (self.m.text_in(ty), self.m.scope_of(ty)),
                        waits = Some(it);
                        work.extend(crate::seal::item_named(m, t));
                        {
                        || refuted(compared.map(drop))?
                        || refuted(self.horizon(mark, Ends::ATry))?
                        }
                        }
                        }
                        }
                        }
                        }));
                        };
                    && !asked.has(p)
                    && !matches!(others, Some((Leads::Down, ..)))
                    && let Some(on) = self.first_open(ty)
                    && self.barred_in(cx, (fit, goal), true).is_none()
                    (_, Err(b)) => {
                    (_, Ok(p)) => {
                    (own, lv, args)
                    (place, prefix.skeleton) = self.place(prefix.skeleton);
                    (self.call(&prefix, text, LevelArgs::NONE, scope, None), None)
                    (self.call(&prefix, ty, levels, scope, None), Some(leading))
                    (self.face(cx, s), self.m.subst(end, s), self.m.subst(val, s));
                    (Some(said), _) => self.convert(cx, Some(dom), said, fit),
                    ..
                    .then(|| it.map_or_else(|name| self.thing_named(name), Thing::Position));
                    .then(|| self.over_its_premise(cx, (*ty, brackets, *levels), premise));
                    // (a face that waits for a hole is owed by what fills the hole)
                    // (it read the block's header otherwise, which does not make it apart)
                    // (so a goal behind it is met again as the same node)
                    _ => no,
                    _ => None,
                    Answer::Apart(_)
                    Answer::Apart(Some((self.show(cx, ty), leads != Leads::Level)))
                    applied: false,
                    asked => asked != Some(Asked::No),
                    asked.add(p);
                    Asked::No => found = Answer::Apart(None),
                    Asked::Waits(_) => {
                    Asked::Yes => {}
                    at,
                    at,
                    base
                    binder,
                    break;
                    by_head
                    by_name,
                    by_result,
                    c.is_known(p).then(|| self.value_at(&c, p))
                    continue;
                    dom,
                    dom,
                    for &k in of(None) {
                    found: el.show_at(cx, found, ty),
                    goal,
                    head,
                    head,
                    if !first.is_some_and(|one| self.convert(inner, Some(end), one, fit)) {
                    if !self.convert(cx, None, ty, dom) {
                    if !self.convert(inner, Some(end), one, fit) {
                    if el.ending() != Ending::Dropped {
                    if lacks.is_none_or(|(_, other)| !other && premise.is_some_and(|it| it.1)) {
                    if let At::Stated = self.slot(&c, p).is {
                    if let NotFilled::PremiseNotFollowed { fits, .. } = &mut why {
                    if let Ok(level) = candidate
                    if let Some(place) = place.filter(|p| p.instance && it.follows.is_some()) {
                    if let View::Sub(base, ..) = self.m.view(ty) {
                    inner = bound.0;
                    instance,
                    instance,
                    is,
                    is: At::Have(x, ty),
                    it.calls.push(call.clone());
                    lacks: None,
                    let (b, dom, place) = it.premises.remove(k);
                    let (dom, x) = (self.m.pi_dom(end), self.m.terms.binder(self.m.text_in(end)));
                    let (new, out) = el.blank(cx, ty, at, el.origin(b).what, Role::Instance);
                    let (text, scope) = match self.m.view(ty) {
                    let bound = self.bind_again(inner, Called::Hint(x), dom);
                    let call = ([&[*wire], &calls[..]].concat(), root);
                    let compared = self.compare(Site::new(cx, at, late), None, ty, goal, false);
                    let d = self.m.def_id(d);
                    let dom = self.m.pi_dom(pi);
                    let dom = self.with_blanks(it, &mut c, p, dom)?;
                    let f = self.m.out().app(f, rest);
                    let fill = move |el: &mut El<'_, '_>, _| fill(el, el.m.solution(b)).map(Some);
                    let goal = self.show(cx, it.goal);
                    let item = self.thing_named(name);
                    let k =
                    let mut by_head = Map::<_, Vec<_>>::default();
                    let place;
                    let scope = Scope::empty(Lenv::new(levels.all, cx.k.held()));
                    let ty = self.m.former(ty);
                    let value = self.m.value_at(cx.k, level);
                    matches!(compared, Ok(Compared::Differs(_)))
                    None
                    None => continue,
                    None => continue,
                    None => false,
                    On::Blank(b) if last != on => Some(crate::told::blank(b)),
                    open = self.open_but_holes(cx, value, ty);
                    open: meta(last),
                    own.push(bound.1);
                    premise,
                    Refused::TypeMismatch if another => {
                    return (el.wait_to_fill(cx, b, (until(), Speaks::Never), fill)).map(|()| None);
                    return Err(DependsOnUnadmitted::NotAdmitted { item }.at(at));
                    return None;
                    return Ok(Answer::Undecided(why));
                    return Ok(Err(Answer::Undecided(NotFilled::BindsADimension { goal })));
                    return Ok(None);
                    return Ok(Some(out));
                    return Some((on, None));
                    return Some((on, Some(level)));
                    return Some(it);
                    self.drop_trial(it.0).does_not_count(Because::ItsNoAlone);
                    self.know(&mut c, p, x.val);
                    self.m.body_text(d, cx.k.held())
                    self.m.moved_by(f, [depth + 1, depth, depth], &|_, _| None)
                    self.m.open(base)
                    self.m.pi_cod(end, bound.1)
                    self.m.rewrite(body, &mut |m, t, _| {
                    self.m.variable(k as u32, dom).1
                    self.slot_is(&c, p, At::Found);
                    self.tried((cx, around), which, goal, None, at)?,
                    skeleton,
                    Some((Err(b), dom, place))
                    Some(Asked::Waits(On::Blank(b))) if self.role(b) == Role::Hole => true,
                    Some(found) => return Ok(found),
                    Some(it @ Asked::Waits(_)) => {
                    Some(it) => {
                    Some(keys) => Ok(keys),
                    stands |= m.terms.def(t).is_some_and(|it| it.0 == d);
                    steps.push(Err((end, inner.depth())));
                    steps.push(Ok(x));
                    thing,
                    through,
                    todo.push_back((call, goal));
                    true
                    undecided = undecided.or(Some(found));
                    want = match later {
                    was: None,
                    what: ForTheKernel::InstanceArgument {
                    }
                    }
                    }
                    }
                    }
                    }
                    }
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
                    };
                    };
                && (!body || !root.sealing.opaque || root.sealing.unfoldable)
                && matches!(
                && matches!(self.looks.row(g).kind, antt_tree::rows::Kind::Set)
                && self.places(prefix.skeleton).flatten().any(|it| it.instance)
                (*keys.get_or_init(|| self.keys_of_name(cx, it.err()?)))?,
                (_, (ring, [true, _])) => self.names_in_the_ring(cx, ring, at),
                (Answer::Apart(premise), _) => {
                (Answer::Fits(fit), _)
                (Answer::Fits(fit), None) => first = Some(fit),
                (Answer::Fits(fit), Some(one)) => {
                (Answer::Later, _) => all.push_back((candidate, true)),
                (Answer::Undecided(mut why), Some(fit)) if speaks == 0 && self.wording => {
                (before == Val::NONE || self.written_alike(cx, before, v)).then_some(())?;
                (c.len, c.cod) = (c.len + 1, cod);
                (el.m.open_in(dom) == Open::Nothing).then_some((Ok(p), dom, c.base + p))
                (Node::Data(d, s, own), View::Data(e, t, lv, args)) if (d, s) == (e, t) => {
                (Node::Record(r, own), View::Record(s, lv, args)) if r == s => (own, lv, args),
                (of, _) => self.names_on_the_way(cx, premise, of, at),
                (self.m.closed(lv, ty), leading)
                (true, Ok(Answer::Undecided(why)))
                (undecided, _) => return Ok(undecided),
                (Vec::new(), Vec::new()),
                );
                *it,
                *numbers.entry((names, cx.k.held(), given)).or_insert(next)
                ..Sight::default()
                .at(at));
                .collect::<Option<Vec<_>>>();
                .find_map(|p| ready(self, &mut c, p))
                .iter()
                .map(|&x| terms.var(x))
                .map(|()| None)
                .map_err(|no| match no.kind() {
                .or_else(|| {
                .some()
                .unwrap_or_else(|| self.constant(cx, &mut c, it.prefix.head));
                .unwrap_or_else(|| self.shared_here(cx, g, all.unwrap_or_default()).1);
                // (its call goes on with a new blank, for which the look-up outlives the call)
                // (of a ladder of classes over the same terms the first step is told)
                // (the constant of a form has no name to keep private)
                // (the name stands in no text)
                [with(0), with(head), class.map_or(&[], |_| of(class))].concat()
                _ => break,
                _ => match self.keys_of_name(cx, name) {
                _ => None,
                _ => None,
                _ => None,
                _ => return None,
                _ => return None,
                _ => self.block_parameter(cx, k, prefix.at)?.0.val,
                _ => self.constant(cx, &mut c, prefix.head),
                _ if ends => Val::NONE,
                _ if let Some(class) = class => Err(class),
                _ if self.calls.heads.of_no_known_type.get(k) == Some(&true) => {
                Answer::Apart(_) if said.is_some() => false,
                Answer::Apart(None | Some((_, false))) => {
                Answer::Fits(fit) => match (said, which) {
                break;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                cx,
                el.not_filled(cx, ty, at, (head, binder), why, said)
                elsewhere.extend(self.found_elsewhere(its, found));
                Err(b) => self.m.solution(b),
                Err(found) => Ok(found),
                fill,
                fits: None,
                for later in &steps[k + 1..] {
                found = (ends? || waits)
                found => found,
                found => {
                found @ (Answer::Apart(_) | Answer::Later) => return Ok(found),
                found.0.push(class);
                found.1.extend((!named).then_some(name));
                found[p as usize] = Some(l);
                goal,
                goal,
                Head::Const(_, ty, levels, leading) => {
                Head::Term(out, _) => out.val,
                Head::Term(out, ty) => {
                if c.len >= silent && !self.is_a_term(dom) {
                if c.len >= silent {
                if el.ending() == Ending::Dropped {
                if el.is_open(b) && el.ending() != Ending::Text {
                if el.sketch && el.is_left_to_a_hole(on) {
                if let Ok(Answer::Fits(fit)) = self.looked_up(cx, goal, Place::default())
                if let Slot {
                if let Some(&name) = self.tree[self.marked(cx).not_admitted].first() {
                if let Some((_, ty, _)) = self.helper_in_sight(cx, d, self.tree.at(name))
                if let Some(it) = trial {
                if let Some(on) = open {
                if open.is_none() && self.m.entry_at(cx.k, level) == Entry::Let {
                in_a_subtype: steps.iter().any(Result::is_err),
                instance,
                instance,
                instance,
                it.levels.push(l);
                it.premises.extend(premise.then_some((b, dom, c.base + p)));
                Kernel::Def(d) => {
                Kernel::Def(d) if row.axiom => (d, None),
                Kernel::Def(d) if row.private && inside => (d, Some(self.shows_private(cx, d)?)),
                Kernel::Def(d) if self.looks.stands_by_its_signature(d) => continue,
                Kernel::Sealed(d) => (d, None),
                Leading::Passed(all) => self.m.part(all, k),
                left = less;
                let (at, by_name) = (prefix.at, false);
                let (b, out) = self.blank(cx, dom, slot.at, origin, role);
                let (class, named) = its.unwrap_or((None, true));
                let (goal, instance) = (self.show(cx, goal), prefix.thing);
                let (goal, instance) = (self.show(it.cx, it.goal), it.prefix.thing);
                let (head, binder, by_result) = (c.head, Thing::None, false);
                let (head, skeleton, thing) = (Head::Term(out, ty), 0, Thing::Position(level));
                let (instance, last) = (level.map(|l| el.named_at(cx, l)), el.cause_of(on));
                let (mut want, mut level) = (self.on(u, s), first);
                let (out, ty) = self.at_level(cx, level);
                let (p, 0) = terms.atom(own)? else {
                let (there, ty, got) =
                let before = std::mem::replace(&mut values[k - 1 - x as usize], v);
                let by_head = all.2.get_or_init(|| {
                let dom = (open(el, c, p) && !el.lacks(c, p, dom)).then(|| el.read(c, p, dom))?;
                let dom = el.slot(c, p).dom;
                let dom = self.slot(c, p).dom;
                let dom = self.with_blanks(it, c, p, dom)?;
                let ends = ty.map(|ty| self.ends_in_an_argument(ty));
                let item = self.thing_named(name);
                let its = global(name).and_then(|_| all.next());
                let lv = Lenv::new(levels.all, cx.k.held());
                let mut is = At::Stated;
                let mut open = self.open_but_holes(cx, ty, Val::NONE);
                let mut stands = false;
                let next = numbers.len() as u32;
                let origin = BlankOrigin::Implicit {
                let prefix = prefix.map_err(|no| no.moved_to(at))?;
                let prefix = self.head(cx, name, &mut { List::EMPTY }, true);
                let premise = matches!(slot.is, At::Instance(_));
                let premise = premise.map(|it| it.0);
                let premise = self.show(cx, dom);
                let result = (!calls.contains(wire))
                let role = if premise { Role::Instance } else { Role::Free };
                let Some(goal) = result.flatten() else {
                let Some(less) = left.checked_sub(1) else {
                let through = match on {
                let tm = self.quote_at(cx, fit, ty);
                let tm = self.quote_at(cx, val, goal);
                let trial = self.begin_trial();
                let ty = (self.candidate(cx, it, at)).and_then(|prefix| self.type_here(cx, prefix));
                let ty = self.m.closed(cx.k.env.lv, ty);
                let ty = self.m.former(ty);
                let ty = self.m.type_at(cx.k, level);
                let waits = !self.drop_trial(trial).is_nothing();
                let why = NotFilled::ArgumentLeftOpen { goal, instance };
                let why = NotFilled::DiffersFromTheTypes {
                let with = |head| by_head.get(&head).map_or(&[][..], |it| &it[..]);
                match (got != want).then(|| self.ask(there, Some(ty), got, want)) {
                match self.meets_faces(inner, &steps, end, fit) {
                matches!(el.slot(c, p).is, At::Stated | At::Instance(_) | At::Said(_))
                names: [names, names, number((u32::MAX, (0, 0)), Val::NONE)],
                None => Answer::Later,
                None => match self.unless_the_same(it, ty, goal) {
                None => return Ok(fit),
                None => return row,
                None if row.is_none() => {}
                NotFilled::NoneFits { premise }
                of,
                Ok((c, f, held)) => self.met_by(&mut it, c, f, held),
                Ok(level),
                Ok(p) => {
                Ok(Prefix {
                Ok(Prefix { at, ..prefix })
                Ok(Some(self.keys_of_type(self.m.type_at(cx.k, level)))),
                out.val
                parents.push((wire, ty, brackets, row.level_names.len()));
                premise,
                return Err(CannotInfer::TermForTheKernelMentionsSomethingOpen {
                return Err(DependsOnUnadmitted::NotAdmitted { item }.at(at));
                return Err(no);
                return None;
                return None;
                return Ok(Answer::Apart(None));
                return Ok(Err(Answer::Apart(None)));
                return Ok(Ok((c, f, held)));
                return Ok(Some(found));
                return Some((on, None));
                return Some(t);
                return true;
                ring: Vec::new(),
                self.all_blanks(it, &mut c)?;
                self.blank_at(it, c, p, dom);
                self.calls.slots.push(Slot {
                self.ends = Default::default();
                self.eval(cx, tm)
                self.looked.sight_of.clear();
                self.looks.at_a_glance(&all).into_iter(),
                self.m.hold_always(Held::Read(cx.k, tm, [fit, ty]));
                self.m.rewrite(shown, &mut |m, t, _| {
                self.note_a_look_up(cx, tm);
                shape,
                Some((_, mark)) => {
                Some((f, [rest @ .., last])) if self.m.terms.var(*last) == Some(0) => {
                Some(Answer::Undecided(NotFilled::ArgumentLeftOpen {
                Some(body) => {
                Some(None) => Answer::Apart(Some((self.show(cx, ty), false))),
                Some(Some(it)) => Answer::Fits(it[k]),
                Some(Some(tm))
                Some(why) => why,
                speaks,
                Text::Global(g, _) => Some(g),
                Text::Where(d) => match self.helper_in_sight(cx, d, at) {
                ties.insert(self.leads(levels, others, true)).0 != Leads::Down
                tm = self.mk(Node::InS(tm));
                todo.extend(stands.then_some(((Vec::new(), Err(wire)), ty)));
                todo.push_back(((Vec::new(), Ok(l)), ty));
                true
                ty = if open == base {
                undecided = Some(Answer::Undecided(NotFilled::GoalNamesAnother {
                View::Pi(dom, _) if self.is_a_term(dom) => {
                View::Sub(base, ..) => {
                whole,
                {
                {
                {
                {
                || !(1..goal.paths).contains(&its.paths)
                || !el.still_waiting(mark).is_empty()
                || (mark.levels..now.levels).any(|k| el.m.level_is_open(FIRST_BLANK + k))
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } = self.slot(&c, p)
                } else {
                })
                })
                }))
                }));
                });
                });
                });
                });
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
            !level
            !self.premises_of(cx, name, at).is_empty() && !self.is_filled_by(cx, shape, name, at)
            && (here.in_where || !here.declared_type);
            && (rest.iter()).all(|x| self.m.reach(x, &mut self.looked.reach) <= cx.depth());
            && last.all(|(x, l)| matches!(self.m.view(x), View::Var(at) if at == l))
            && let Some(&(cx, Some(bar), premise)) = self.looked.barred.get(premise)
            && let Some(instance) = self.a_blanket(cx, at)?
            && let Some(one) = self.m.only_element(inner.depth(), end)
            && let Thing::Position(level) = *instance
            && no.kind() == Refused::ImplicitRequired
            &mut self.looked.sights,
            (all.get(k)).is_some_and(|its| self.the_end_says((it.around.cx, its, it.prefix.at)))
            (goal.cx, goal.whole, goal.inner, goal.end, goal.steps);
            (mark.blanks..now.blanks).map(BlankId).any(left)
            (PLAIN || !keys.is_some_and(|k| self.apart(k, seen))).then_some(it)
            (private && !self.looks.stands_by_its_signature(d)).then_some((called, g, holds))
            (self.looked.barred).extend(how.map(|(bar, it)| (premise, (outer, Some(bar), it))));
            (shared..row.block_params()).any(|k| row.telescope[k as usize].is_none())
            (values, cx.k.env.lv, here.instances, names),
            ))
            ));
            );
            *instance = self.named_at(cx, level);
            .1
            .answers
            .checked_sub((inner.depth() - cx.depth()) as usize)?);
            .collect()
            .filter(|_| steps.iter().all(Result::is_ok))
            .filter_map(|it| Some((it.0.err()?, it.1)))
            .find(|it| matches!(it.1, Named::Level(l) if l == level));
            .get(&(whole, sight, None, ring, found.clone())))
            .get_or_insert_with(|| (self.begin_trial(), self.mark()))
            .len()
            .looked
            .names_of(cx)
            .position(|goal| self.convert(cx, None, ty, goal));
            .short_of(cx, inner, fit)
            .then(|| ties.unwrap_or_else(|| self.leads(levels, others, true)));
            // (a name is undecided until they are known)
            // (a solution may not read all of the place at which it stands)
            // (whatever else were found would be equal to it)
            // one that has no blank, or one whose blank's type is known
            // what waited for it has to hold of it
            0 => cx,
            0 => Vec::from_iter(0..all.0.len()),
            1 => of(None).to_vec(),
            [found, val],
            _ => 0,
            _ => false,
            _ => None,
            _ => self.leads(levels, both, bar.is_some()),
            _ => self.where_it_was_read(cx)?.0,
            _ => Some(None),
            _ => Some(None),
            _ => Thing::Written(self.tree.at(name)),
            _ => {
            all.for_each(|l| self.open_in_value(self.m.type_at(cx.k, l), &mut open));
            all.len() as u32 - 1
            all.push((
            all.push((at, binder));
            all.push((Err(name), keys));
            all.push((Ok(level), Ok(Some(keys))));
            all.push(Sight {
            Answer::Apart(premise) => {
            Answer::Fits(fit) => match self.barred_in(cx, (fit, ty), true) {
            Answer::Later => unreachable!("no goal's answer"),
            Answer::Undecided(why) => why,
            around,
            Asked::No
            Asked::No => Some(Answer::Apart(None)),
            Asked::Waits(_) => {
            Asked::Yes => None,
            binder,
            binder,
            by_class.entry(it.1.err()).or_default().push(k);
            by_result,
            cx,
            cx,
            depth -= 1;
            el.blank_at(it, c, p, dom);
            el.fill(b, found);
            el.run_woken()?;
            el.woken_hold()
            elsewhere.extend((!elsewhere.is_empty()).then_some(Val::NONE));
            end = self.m.former(next);
            end,
            Err(name) => {
            Err(no) => {
            Err(no) if !crate::drive::blames_the_text(&no) => return Err(Err(no)),
            Err(Text::Global(_, it)) if !it.steps.is_empty() || self.calls.heads.left_open);
            false => (self.above_candidates(here.instances)).max(self.tree[self.tree.root()].slots),
            false => Vec::new(),
            false,
            first = (first..c.len).find(|&p| open(self, &c, p)).unwrap_or(c.len);
            follows,
            for &name in names {
            for (&own, &l) in terms.levels(own).iter().zip(terms.levels(lv.levels())) {
            for (name, d) in unread::helpers(self.tree, self.ambient(cx).header) {
            for (wire, ty, brackets, levels) in &parents {
            for (x, v) in variables.into_iter().zip(args.iter()) {
            for level in Vec::from_iter(self.with_marks(cx).map(|l| l & !TAKEN_APART)) {
            for p in 0..c.len {
            forced_to: said.map(|v| self.show_at(cx, v, ty)),
            found
            found = found.or(named.and_then(|d| barred.iter().find(|it| it.0.contains(&d))));
            found = self.leads(levels, both, true);
            found => (whole.is_some(), found),
            found.0 = Leads::Level;
            found.into()
            goal,
            goal.unwrap_or_else(|| self.statement_behind(Vec::new(), it.goal, levels).into());
            head,
            head,
            Head::Const(_, ty, ..) => self.m.closed(cx.k.env.lv, ty),
            Head::Const(_, ty, levels, leading) => {
            Head::Term(_, ty) => return Ok(ty),
            Head::Term(_, ty) => ty,
            holds: holds.map(Thing::Item),
            if !agrees && undecided.is_none() {
            if !c.is_known(p) {
            if !ends {
            if !is_it {
            if !it.places.is_empty() && self.is_not_led_to(it) {
            if !met.insert(it) || row.is_some_and(|g| !self.looks.row(g).private) {
            if !open || el.first_open(found.val).is_some() {
            if !passes.steps.is_empty() || shared.is_some_and(|it| it != (0, 0)) {
            if brackets.is_empty() && row.level_names.is_empty() {
            if differs {
            if ends {
            if found.is_none() && (PLAIN || keys.is_none_or(|keys| self.shows_nothing(keys))) {
            if let (When::Last, Some((on, level))) = (when, el.look_up_waits(cx, ty)) {
            if let Answer::Fits(fit) = found {
            if let Ok(Answer::Fits(_)) = self.looked_up(cx, ty, Place::default()) {
            if let Some(found @ (Leads::Down | Leads::Level, ..)) = found {
            if let Some(on) = self.first_open(ty) {
            if let Text::Global(g, _) = self.tree[name]
            if said.is_some() && Conv::new(self.m).is_read(cx.depth(), dom) == Reads::AtMostOne {
            if std::mem::replace(&mut self.looked.open, open) != self.looked.open {
            if written.contains(&t) && (under == 0 || m.terms.loose(t) == 0) {
            inner,
            instance: Thing::Item(g),
            it.0.map_or(Thing::Bare(sym(it.2)), Thing::Var)
            it.cx.depth(),
            it.sought = c.unknown.clone();
            it.sought.and(&c.named).down(c.len - p).turned(p),
            leads => !level || leads != Leads::Down,
            Leads::Level if level && kept => {
            let (d, holds) = match row.kernel {
            let (f, args) = terms.app(t).unwrap_or((t, &[]));
            let (f, variables) = at_variables(dom)?;
            let (found, open) = (fill(el, el.m.solution(b))?, el.is_open(b));
            let (goal, instance) = (self.show(cx, goal), prefix.thing);
            let (instance, premise) = (it.prefix.thing, self.show(cx, ty));
            let (it, ..) = self.helper_in_sight(cx, d, self.tree.at(name))?;
            let (it, keys) = &all.0[k];
            let (Kernel::Def(wire) | Kernel::Sealed(wire)) = row.kernel else {
            let (len, cod) = (c.len, c.cod);
            let (len, cod, late) = (c.len, c.cod, Late::Types);
            let (mut all, mut found) = (
            let (mut c, leading) = match prefix.head {
            let (own, lv, args) = match (terms.node(f), self.m.view(premise)) {
            let (phi, u) = (self.m.part(sub, 1), self.m.part(sub, 2));
            let (ty, places) = (self.m.type_text(d), &row.telescope);
            let (val, ty) = (self.at_places(&c, f), self.read(&mut c, len, cod));
            let (value, ty) = (self.m.value_at(cx.k, level), self.m.type_at(cx.k, level));
            let (values, looked) = (self.m.cut(cx.k.env.list, depth), &mut self.looked);
            let agrees = match self.premise(it, place, dom)? {
            let all = 0..self.tree[self.tree.root()].slots.min(cx.depth());
            let all = args
            let all = row.shared_with(&self.looks.around().blocks);
            let all = self.premises_of(it.around.cx, name, it.prefix.at);
            let all = Vec::from_iter(names.iter().copied().filter_map(global));
            let another = el.wording && el.another_is_spoken_of(b, cx, found.tm, ty);
            let around = Around {
            let body = match it {
            let both = |it| [it, self.wrapped(cx, inner, &steps, it)];
            let brackets = places.iter().map_while(|it| Some(it.as_ref()?.instance));
            let brackets = Vec::from_iter(brackets);
            let called = [d, twin.map_or(d, |it| self.m.outer_id(it.0.0).1)];
            let d = self.m.def_id(wire);
            let differs = match it.trial {
            let dom = self.read(c, q, dom);
            let dom = self.slot(c, q).dom;
            let ends = c.len == 0 && leading.is_none() || self.ends_as_written(cx, c.cod);
            let Err((sub, first)) = *step else {
            let f = f
            let f = match prefix.head {
            let fill = again.then(|| first.map(both));
            let found = self.show_tm(cx, tm);
            let global = |name| match self.tree[name] {
            let goal = self.show(cx, goal);
            let goal = self.show(cx, whole);
            let goal = self.show(cx, whole);
            let held = ends && !PLAIN && self.fit(cx, &mut c, len, cod, it.goal);
            let how = barred.filter(|_| self.wording).zip(premise);
            let keys = match self.tree[name] {
            let keys = self.keys_of_type(self.m.type_at(cx.k, level));
            let left = |b| el.is_open(b) && matches!(el.role(b), Role::Free | Role::Instance);
            let mut found = self.tried((inner, around), candidate, end, Some(follows), at)?;
            let mut number = |names, given| {
            let mut open = Vec::new();
            let mut ty = self.m.type_at(cx.k, l);
            let named = m.terms.def(t).map(|it| m.outer_id(it.0.0).1);
            let names = &mut looked.sights[sight as usize].names;
            let names = match bar {
            let names = number((here.header, if local { helpers } else { (0, 0) }), given);
            let next = (first..c.len)
            let next = match self.m.view(end) {
            let Node::Pi(dom, cod) = terms.node(ty) else {
            let now = el.mark();
            let of = barred.map_or(instance, |it| self.thing_named(it.0));
            let Ok(x) = *step else {
            let one = self.eval(inner, one);
            let open = |el: &Self, c: &Call, p| {
            let pi = self.m.former(ty);
            let private = row.private || Made::Generated.above(&row.name).is_some();
            let ready = |el: &mut Self, c: &mut Call, p| {
            let row = self.looks.row(g);
            let row = self.looks.row(g);
            let row = self.looks.row_of(it);
            let said = match which {
            let shared = (self.terms_given(g, passes))
            let shared = row.shared_with(&self.looks.around().blocks);
            let shorter = match self.m.terms.app(tm) {
            let silent = self.how_many(leading);
            let Some((which, dom, place)) = next else {
            let Text::Global(g, _) = self.tree[name] else {
            let Text::Global(g, passes) = self.tree[name] else {
            let tm = self.quote_at(cx, val, ty);
            let twin = (self.twin_here(name)).map(|it| spine(self.m.terms, it.2).0);
            let twin = twin.and_then(|f| self.m.terms.def(f));
            let ty = self.read_anew(cx, ty);
            let ty = self.with_blanks(it, &mut c, len, cod)?;
            let why = NotFilled::ArgumentLeftOpen { goal, instance };
            let why = NotFilled::PremiseNotFollowed {
            let x = match leading {
            match (found, first) {
            match body {
            match self.answer(asked, (Some(shape), follows), (Some(its), elsewhere), at)? {
            matches!(terms.node(f), Node::Data(..) | Node::Record(..)).then_some((f, all?))
            move |el: &mut El<'_, '_>, said| el.fill_by_a_look_up(cx, ty, at, (head, binder), said);
            names[1] = *(looked.with_helpers.entry((names[0], values))).or_insert(!sight);
            Node::Data(..) | Node::Record(..) | Node::RecTy(..) | Node::Ext(..) | Node::Type(_) => {
            Node::Def(d, _) => !self.m.unfolds(d, cx.k.held()),
            Node::Interval | Node::CofSort | Node::PrfSort(_)
            None
            None => all.here,
            None => Answer::Apart(lacks),
            None => {
            Ok(())
            Ok(Answer::Apart(_)) => None,
            Ok(Answer::Apart(None))
            Ok(Answer::Fits(_)) if whole == Some(false) => {
            Ok(Answer::Fits(fit)) if self.barred_in(cx, (fit, ty), false).is_none() => {
            Ok(Answer::Undecided(why))
            Ok(level) => {
            Ok(prefix) => prefix,
            Ok(true)
            own,
            passes.then(|| (self.begin_trial(), self.mark())),
            places: Vec::new(),
            prefix,
            prefix.head = Head::Term(Out { val, tm: Tm(0) }, ty);
            premises,
            return all.clone();
            return cx;
            return cx;
            return cx;
            return Err(ImplicitRequired::InstanceOfAnOpenedName { binder, head }.at(at));
            return Err(Ok(on));
            return fit;
            return found;
            return None;
            return None;
            return None;
            return None;
            return Ok(Answer::Fits(self.eval(cx, one)));
            return Ok(Answer::Fits(self.eval(cx, one)));
            return Ok(Answer::Fits(self.wrapped(cx, inner, &steps, one)));
            return Ok(Answer::Undecided(NotFilled::ArgumentLeftOpen {
            return Ok(Answer::Undecided(NotFilled::BindsADimension { goal }));
            return Ok(Answer::Undecided(NotFilled::EndsInAnArgument {
            return Ok(Answer::Undecided(why));
            return Ok(found);
            return Ok(known);
            return Ok(known.clone());
            return Ok(match it.around.fill {
            return Ok(self.blank(cx, ty, at, BlankOrigin::Written, Role::Free).1);
            return self.fill_by_a_look_up(cx, ty, at, (head, binder), said);
            return self.m.open(ty);
            return self.with_ambient(cx, |it| it.instances = known);
            return val;
            ring.extend(names.into_iter().map(|it| self.thing_named(it)));
            self.applied_for(&mut it).and_then(|laid| match laid {
            self.branches(phi).into_iter().all(|s| {
            self.calls.values[c.base + q] = self.m.fresh_variable(depth + q as u32, dom).1;
            self.fill(b, Out { tm, val });
            self.in_a_trial(it);
            self.lay_leading(cx, &mut c, leading)?;
            self.looked.read.push(header);
            self.looked.sight_of.clear();
            self.looked.sights[sight as usize].subjects.push(level);
            self.looked.sights[sight].closed = true;
            self.looks.instances_are_read(header.checked_sub(1));
            self.m.levels_at(v),
            self.m.node(dom),
            self.marked(cx).names,
            self.told.looked_up.push((found, at, [head, binder]));
            Site::new(cx, at, late),
            Some((
            Some((_, (_, [false, _]))) => (Leads::Level, Vec::new(), Vec::new()),
            Some(fit) => Answer::Fits(self.wrapped(cx, inner, &steps, fit)),
            Some(k) => tree[all.above_blocks][k as usize],
            Some(one) => self.eval(cx, one),
            Some(self.m.zonk(cx.k, it.tm)).filter(|&t| self.m.terms.hole(t))
            Some(ty),
            sought: BitSet::NONE,
            steps,
            Text::Global(g, _) | Text::FromOutside(g) => Some(self.keys_of_item(g, cx.k.held())),
            Text::Global(g, _) | Text::FromOutside(g) => Thing::Item(g),
            Text::Global(g, it) if it.steps.is_empty() && self.looks.row(g).blocks.is_empty() => 2,
            Text::Global(g, passes) if self.wants_its_block(cx, g, passes) => None,
            Text::Where(_) => 1,
            Text::Where(d) | Text::Sibling(d) => Thing::Decl(d),
            tm = shorter.unwrap_or_else(|| self.m.out().lam(x, Binder::Term, tm));
            Tm::Where(d) => Some((name, d)),
            trial,
            true => cx.depth(),
            true => self.tree[self.marked(cx).names].to_vec(),
            ty = cod;
            ty = self.m.pi_cod(pi, x);
            unreachable!("a marked definition")
            val = self.at_places(&c, f);
            val = self.solved_call(val).unwrap_or_else(|| {
            values[k] = Val::DEAD;
            Vec::from_iter(args.iter().map(|x| self.m.peek(x))),
            Vec::from_iter(self.candidate_levels(cx)),
            Vec::new(),
            waits.unwrap_or(Asked::Yes)
            wanted: self.show(cx, ty),
            which,
            while let (open, View::Sub(base, ..)) = (ty, self.m.view(ty)) {
            while let Node::Pi(dom, cod) = self.m.node(c.cod) {
            whole,
            why: Box::new(why),
            written.push(self.m.quote_at(cx.k, value, ty));
            {
            |el, _| {
            || compared
            || first.is_some_and(|ty| self.look_up_waits(cx, ty).is_some())
            || self.tree.instances.is_some_and(|it| it.public)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if brackets.iter().filter(|it| **it).count() == 1 {
            })
            })
            }));
            }));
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
            };
            };
            };
            };
            };
            };
        !matches!(
        !row.blocks.is_empty() && {
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (!barred.is_empty()).then_some(())?;
        (!values.contains(&Val::NONE) && named.iter().all(told)).then_some(())?;
        (b, ty): (BlankId, Val),
        (cx, around): (Cx, Around),
        (head, binder): (Thing, Thing),
        (head, binder): (Thing, Thing),
        (head, binder): (Thing, Thing),
        (head, name): (Thing, Name),
        (innermost.checked_sub(1)).map_or(0, |k| self.looked.vars[k as usize].2)
        (it.which.err().zip(it.around.shape)).is_some_and(|(name, shape)| {
        (mut ty, brackets, levels): (Tm, &[bool], usize),
        (self.looked.for_tactics).insert(listed, self.ambient(cx).instances);
        (self.looked.sight, self.looked.depth) = (self.sight(cx), cx.depth());
        (self.m).apps(f, self.calls.values[c.base..][..c.len].iter().copied())
        (shape, follows): (Option<u32>, Barred),
        (speaks, found): (Option<Statement>, Vec<Val>),
        (told.iter().zip(values)).for_each(|(q, v)| self.calls.values[c.base + q] = v);
        )
        )
        );
        );
        );
        );
        );
        )?;
        *self.looked.sight_of.entry(key).or_insert_with(|| {
        .at(at)
        .filter(|it| matches!(it, Answer::Fits(_)));
        // (a goal is met again as the same node, also much later)
        // (a value may not read all of the place at which it stands)
        // (after a level step one that goes down may follow, by what is handed down)
        // (it shows no head)
        // (nobody knows what a set that was refused would bring)
        // (the way down is measured in a ring alone)
        // (what a `let instance` stands for is written)
        // (what fits where each name was tried fits where fewer are)
        // one that names none of the goal's binders is looked up outside them, so that the context does not grow
        // what a use of the name passes is read in the trial, so that it decides nothing outside
        a == b || self.ask(cx, ty, a, b) == Asked::Yes
        all.filter_map(|l| l.checked_sub(TAKEN_APART))
        all.into_iter().find(|&on| !self.hangs_on_a_hole(on))
        all.iter()
        all.map(|it| it.1).filter(move |l| lives(l & !TAKEN_APART))
        all.rev().fold(none, |cx, l| self.a_candidate(cx, l))
        assert!(!inside, "a look-up begins inside another");
        at: Place,
        at: Place,
        at: Place,
        at: Place,
        at: Place,
        at: Place,
        at: Place,
        at: Place,
        bare.lets = Val::NONE;
        const CALLS_TRIED: u32 = 32;
        cx
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        done => done.map(|()| false),
        elsewhere.retain(|_| !off);
        end: Val,
        Entered {
        Err(no) if matches!(no.kind(), Refused::TypeMismatch | Refused::BoundaryMismatch) => {
        Err(self.not_filled(cx, ty, at, of, why, said))
        follows: Option<Barred>,
        for &name in &self.tree[names] {
        for &name in &self.tree[self.marked(cx).not_admitted] {
        for (&name, &class) in self.tree[marked.names].iter().zip(&self.glanced(cx).0) {
        for (it, keys) in self.in_sight(cx, u64::from(!PLAIN), at) {
        for (its, found) in [(&its, Some(&found)), (&its.others(), others.as_ref())] {
        for (k, &is_it) in brackets.iter().enumerate() {
        for (k, it) in all.iter().enumerate() {
        for k in 0..self.how_many(Some(leading)) {
        for l in levels {
        for level in Vec::from_iter(self.candidate_levels(cx)) {
        for level in Vec::from_iter(self.candidate_levels(cx)) {
        for level in Vec::from_iter(self.subjects(cx)) {
        for p in 0..c.len {
        for q in told.iter() {
        for step in steps.iter().rev() {
        found
        found
        found.clone()
        found.map(|&(_, g, holds)| NotFilled::IsPrivate {
        found.map_or(Thing::None, |it| {
        goal: Entered,
        goal: Entered,
        goal: Val,
        here.listing
        if !all.contains(&level) {
        if !all.contains(&level) {
        if !held {
        if !self.looked.read.contains(&header) {
        if !self.looked.sights[sight].closed {
        if !steps.is_empty()
        if !ty.meta() {
        if apart {
        if barred.is_some() {
        if c.unknown.is_empty() && c.open.is_empty() {
        if first.is_none() && names.is_empty()
        if found.0 == Leads::Aside && ring(self, false).is_some() {
        if let (Err(no), Some(all)) = (&found, &mut self.looked.not_filled)
        if let (Some(k), false) = (itself, it.around.in_a_subtype) {
        if let ArgumentLeftOpen { instance, .. }
        if let PremiseNotFollowed { premise, ring, .. } = &mut why
        if let Some(&known) = self.looked.for_tactics.get(&listed) {
        if let Some((on, _)) = self.look_up_waits(cx, ty) {
        if let Some(all) = &self.looked.sights[sight as usize].all {
        if let Some(depth) = read_at {
        if let Some(found) = undecided {
        if let Some(known) = of_all.or(self.looked.answers.get(&question)) {
        if let Some(known) = self.looked.sights[sight as usize].blanket {
        if let Some(one) = self.m.only_element(cx.depth(), ty) {
        if let Some(one) = self.m.only_element(cx.depth(), ty) {
        if let Some(val) = said {
        if let Some(val) = self
        if let View::Pi(..) = self.m.view(end) {
        if met {
        if PLAIN {
        if self.ambient(cx).opens_a_name {
        if self.calls.heads.left_open {
        if self.first_open(ty).is_some() {
        if self.lacks(c, k, t) {
        if self.look_up_waits(cx, ty).is_none() {
        if self.nothing_open() {
        if self.so_far(listed) < TAKEN_APART {
        if self.wording {
        if steps.is_empty() {
        if steps.iter().any(Result::is_ok)
        if val == Val::NONE || matches!(it.trial, Some((_, mark)) if open(self, mark)) {
        if val.meta() {
        ImplicitRequired::InstanceIsNotFilled {
        it.trial
        it.which.is_err_and(|name| {
        led: (Option<u32>, Barred),
        let (all, class) = (self.all_in_sight(cx, at), self.class_of(head));
        let (b, out) = self.blank(cx, ty, at, origin, Role::Instance);
        let (both, premise) = ([&*goal, &its], it.which.err().zip(k));
        let (compared, found) = match found {
        let (cx, at) = (it.around.cx, it.prefix.at);
        let (cx, goal, at, instance) = (it.cx, it.goal, it.prefix.at, it.prefix.thing);
        let (cx, its) = (asked.cx, its.found_as(found));
        let (cx, mut prefix) = (it.cx, it.prefix);
        let (cx, outer, at) = (it.cx, it.around.cx, it.prefix.at);
        let (cx, whole, inner, end, steps) =
        let (depth, told) = (
        let (here, root) = (self.ambient(cx), self.tree[self.tree.root()]);
        let (key, all) = (
        let (levels, args) = (
        let (levels, names) = (
        let (mut all, marked, mut read_at) = (Vec::new(), self.marked(cx), None);
        let (mut bare, mut all) = (cx.k, Vec::new());
        let (mut first, mut lacks) = (None::<Val>, None::<(_, bool)>);
        let (mut inner, mut end) = (cx, self.m.former(whole));
        let (mut it, mut todo) = (FoundAgain::default(), std::collections::VecDeque::new());
        let (mut parents, shown) = (Vec::new(), self.quote(cx, goal));
        let (mut steps, mut own) = (Vec::new(), Vec::new());
        let (mut tm, mut depth) = (self.quote(inner, fit), inner.depth());
        let (mut ty, leading) = match prefix.head {
        let (mut undecided, mut asked, mut first) = (None, BitSet::NONE, 0);
        let (mut values, mut found) = (vec![Val::NONE; brackets.len()], vec![None; levels]);
        let (mut work, mut met) = (vec![Kernel::Def(d)], Set::default());
        let (names, header) = (&self.tree[self.marked(cx).names], self.ambient(cx).header);
        let (Ok(Answer::Undecided(_)), Some(_)) = (&found, follows) else {
        let (slot, cx) = (self.slot(c, p), it.cx);
        let (Some(premise), None, None) = (premise, barred, itself) else {
        let (t, mut found) = (self.m.quote_at(cx.k, fit, ty), None);
        let (trial, premises) = (
        let (val, late) = (said.unwrap_or(found), Late::Types);
        let (values, names) = (self.m.cut(cx.k.env.list, upto), (here.header, helpers));
        let (View::Call(d, lv, args) | View::Rigid(d, lv, args)) = self.m.view(v) else {
        let (View::Call(d, lv, args) | View::Rigid(d, lv, args)) = self.m.view(v) else {
        let (whole, sight, ring) = (goal.whole, self.looked.sight, led.1.map(|it| it.1));
        let _until_it_ends = UnderWay(self.looked.under_way.clone());
        let above = (self.above_candidates(outer)).max((level & !TAKEN_APART) + 1);
        let all = (all.into_iter()).map(|(it, keys)| (it, keys.map_or(OnceCell::new(), known)));
        let all = Rc::new((all.collect(), by_class, OnceCell::new()));
        let all = self.in_sight(cx, head, at);
        let all = self.in_sight(cx, head, at);
        let all = self.premises_of(outer, premise.0, at);
        let all = some.then(|| self.with_marks(cx)).into_iter().flatten();
        let all = std::iter::successors(row(self.ambient(cx).instances), move |it| row(it.0));
        let all = Vec::from_iter(self.candidate_levels(cx));
        let all = Vec::from_iter(self.candidate_levels(cx));
        let all = Vec::from_iter(self.with_marks(cx));
        let apart = self.refutes(cx.depth(), goal, ty)
        let at = self.looked.vars.len() as u32;
        let at_variables = |t: Tm| {
        let bar = (it.follows.flatten()).filter(|&(_, (it, how))| ring(self, how[0]) == Some(it));
        let barred = bar.filter(|&(_, (_, [level, kept]))| match found.0 {
        let barred = Vec::from_iter(names.1.iter().filter_map(barred));
        let barred = |&name: &TmId| {
        let binder = Thing::Instance(sym(name));
        let body = matches!(root.kind, DeclKind::Function { .. } | DeclKind::Mutual(_))
        let by_result = false;
        let calls = &self.calls;
        let cx = self.for_a_tactic(cx);
        let cx = self.for_a_tactic(cx);
        let cx = self.with_candidates(cx, all.into_iter());
        let dom = self.read(c, p, dom);
        let dom = self.slot(c, p).dom;
        let each = |(name, d)| {
        let each = |k: usize| {
        let f = self.m.open(f);
        let f = self.m.reference(Node::Def(d, ls));
        let fill =
        let first = levels.first().map(|&l| self.m.type_at(cx.k, l));
        let follows = (leads != Leads::Down).then(|| ring(self, level)).flatten();
        let follows = follows.filter(|_| {
        let follows = follows.map(|it| (premise.0, (it, [level, kept])));
        let found = [Some(found), others].map(|it| it.filter(|_| !off));
        let found = found?;
        let found = if waits {
        let found = self
        let found = self.answer(goal, (None, None), (None, Vec::new()), at);
        let found = self.entered_goal(goal, led, at);
        let found = self.filled(cx, ty, at, (head, binder), said);
        let found = self.looked.glanced.entry(header).or_insert_with(|| {
        let given = self.m.cut(values, self.tree[self.tree.root()].slots);
        let goal =
        let goal = self.enter(cx, ty);
        let goal = self.looked.spoken[it.around.speaks].clone();
        let goals = [it.goal, it.around.whole].into_iter();
        let head = if PLAIN { 0 } else { self.head_seen(seen) };
        let Head::Const(Const::Def(d), ..) = head else {
        let header = self.ambient(cx).header;
        let helpers = (here.members, here.leaf * u32::from(here.second));
        let here = self.ambient(cx);
        let inside = self.looked.under_way.replace(true);
        let its = self.statement_behind(std::mem::take(&mut asked.own), asked.end, levels);
        let itself = (goals.take(2 * usize::from(leads == Leads::Level)))
        let k = it.places.iter().position(|&it| it == place);
        let kept = matches!(others, Some((Leads::Level, ..)));
        let known = |keys| OnceCell::from(Some(keys));
        let leads = found.0;
        let level = leads == Leads::Level && self.may_be_level(outer, premise, at);
        let levels = found.into_iter().collect::<Option<Vec<_>>>()?;
        let levels = self.looked.depth;
        let listed = self.ambient(cx).instances;
        let lives = move |l| l < cx.depth() && self.m.entry_at(cx.k, l) != Entry::Dead;
        let local = unread::helpers(self.tree, here.header).next().is_some();
        let ls = self.instance(c).levels();
        let lv = Lenv::new(self.m.levels(&levels), cx.k.held());
        let mark = (level | self.so_far(outer)) & TAKEN_APART;
        let marked = |l| if l == level { l | TAKEN_APART } else { l };
        let marks = (calls.values.len(), calls.slots.len(), calls.levels.len());
        let met = steps.iter().enumerate().all(|(k, step)| {
        let mut all = VecDeque::from_iter(all.iter().filter_map(near).map(|it| (it, false)));
        let mut asked = self.enter(if outside { outer } else { cx }, ty);
        let mut by_class = Map::<_, Vec<_>>::default();
        let mut elsewhere = Vec::new();
        let mut found = match bar {
        let mut found = None;
        let mut it = Try {
        let mut last = args.from(rest.len()).iter().zip(cx.depth()..);
        let mut left = CALLS_TRIED;
        let mut near = match head {
        let mut ties = None;
        let mut val = Val::NONE;
        let mut waits = None;
        let mut written = Vec::new();
        let named = at_variables(ty)?.1;
        let names = self.glanced(cx);
        let names = unread::helpers(self.tree, self.ambient(cx).header);
        let near = |&(it, keys): &(_, Option<u32>)| {
        let none = self.with_ambient(cx, |it| it.instances = 0);
        let numbers = &mut self.looked.names;
        let of = |all: antt_tree::syntax::Instances| match header.checked_sub(1) {
        let of = |class| all.1.get(&class).map_or(&[][..], |it| &it[..]);
        let of_all = (self
        let off = !elsewhere.is_empty() && ring(self, false).is_none();
        let open = |el: &mut Self, mark: Mark| {
        let origin = BlankOrigin::Implicit {
        let others = (level && follows.is_some())
        let others = [&goal.others(), &its.others()];
        let outer = self.ambient(cx).instances;
        let outside = !ty.meta() && self.m.reach(ty, &mut self.looked.reach) <= outer.depth();
        let own = |&name: &TmId| match tree[name] {
        let passes = matches!(which.map_err(|name| self.tree[name]),
        let prefix = match self.candidate(cx, which, at) {
        let prefix = self.candidate(cx, Err(name), at)?;
        let premise = premise.filter(|&(name, k)| k < self.premises_of(outer, name, at).len());
        let premise = premise.map(|(name, k)| (name, k as u32));
        let premise = self.m.former(premise);
        let question = (whole, sight, led.0, ring, found);
        let read = match self.ambient(cx).there {
        let rest = args.to(args
        let ring = |el: &mut Self, level| el.ring_of(outer, premise?, level, at);
        let row = self.looks.row(g);
        let row = |at: u32| Some(self.looked.vars[at.checked_sub(1)? as usize]);
        let seen = self.see(inner.depth(), end, true);
        let shape = self.shape_of_premise((outer, &all[premise.1 as usize], at));
        let short = !v.meta()
        let sight = self.looked.sight;
        let sight = self.looked.sight;
        let sight = self.sight(cx) as usize;
        let sketch = self.sketch;
        let some = self.so_far(self.ambient(cx).instances) >= TAKEN_APART;
        let speaks = self.looked.spoken.len() - 1;
        let t = self.m.quote_at(bare, v, ty);
        let t = self.quote(cx, ty);
        let terms = self.m.terms;
        let tm = self.quote_at(cx, val, ty);
        let told = |x: &u32| values[brackets.len() - 1 - *x as usize] != Val::DEAD;
        let ty = match prefix.head {
        let ty = self.read_anew(cx, ty);
        let ty = self.read_anew(cx, ty);
        let until = move || Until::Asked(Box::new(move |el| Some(el.look_up_waits(cx, ty)?.0)));
        let upto = match local {
        let v = self.m.open(v);
        let values = Vec::from_iter(told.iter().map(|q| self.value_at(c, q)));
        let waits = matches!(trial, Some((_, mark)) if !self.still_waiting(mark).is_empty());
        let which = match self.tree[name] {
        let whole = it.trial.map(|it| self.drop_trial(it.0).is_nothing());
        let why = match self.looked_up(cx, ty, at)? {
        let x = match self.m.only_element(cx.depth(), dom) {
        loop {
        loop {
        loop {
        match (a != b).then(|| self.ask(it.cx, None, a, b))? {
        match self.looked.read.contains(&self.ambient(cx).header) {
        match self.m.node(self.m.terms.head_of(t)) {
        match self.tree[name] {
        match self.tree[name] {
        match which {
        mut why: NotFilled,
        names.filter(|_| sketch).filter_map(each).collect()
        near.into_iter().filter_map(each).collect()
        near.sort();
        None
        None
        of: (Thing, Thing),
        Ok(
        Ok(())
        Ok((self.type_here(cx, prefix)?, prefix.skeleton))
        Ok(*self.looked.sights[sight as usize].blanket.insert(found))
        Ok(Answer::Fits(self.with_helpers_written_out(cx, val)))
        Ok(match first {
        Ok(match self.looked_up(cx, ty, Place::default()) {
        Ok(Out { tm, val })
        Ok(out)
        Ok(ty)
        premise: Val,
        said: Option<Val>,
        said: Option<Val>,
        said: Option<Val>,
        said: Option<Val>,
        self.0.set(false);
        self.all_open(t, &mut all);
        self.calls.levels.truncate(marks.2);
        self.calls.slots.truncate(marks.1);
        self.calls.values.truncate(marks.0);
        self.candidate_waits(cx)
        self.eval(cx, f)
        self.eval(cx, t)
        self.eval(cx, tm)
        self.first_open(v)?;
        self.helper(read, d)?;
        self.in_a_trial(it);
        self.is_seen_outside(cx).then_some(())?;
        self.know(c, p, x);
        self.looked.answers.insert(question, found.clone()?);
        self.looked.sights[self.looked.sight as usize].names[1]
        self.looked.sights[self.looked.sight as usize].names[which]
        self.looked.sights[sight as usize].all.insert(all).clone()
        self.looked.spoken.clear();
        self.looked.spoken.pop();
        self.looked.spoken.push(speaks.map(Rc::new));
        self.looked.spoken[it.around.speaks] = Some(goal.clone());
        self.looked.vars.push((outer, level, above | mark));
        self.m.binds_anew();
        self.m.deeper();
        self.m.forgets_late = false;
        self.m.forgets_late = true;
        self.m.hold_always(Held::Read(cx.k, tm, [val, ty]));
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.only_element(depth + p as u32, dom).is_some()
        self.m.rewrite(t, &mut |m, t, under| {
        self.make_all_levels(c);
        self.note_a_look_up(cx, tm);
        self.same(
        self.slot_is(c, p, At::Found);
        self.so_far(innermost) & !TAKEN_APART
        self.supplied(c, k, t, &mut |el, c, p, dom| {
        self.wait_to_fill(cx, b, (until(), speaks), move |el, when| {
        self.waits_to_look_up(cx, (b, ty), at, (head, binder), Speaks::RefusesLast)?;
        self.where_head(cx, d, at).ok()
        self.with_ambient(cx, |it| it.instances = at)
        self.with_candidates(cx, all.into_iter().filter(|&l| l != level))
        self.with_candidates(cx, all.into_iter().map(marked))
        self.with_marks(cx).filter(|&l| l < TAKEN_APART)
        short.then(|| self.m.call_value(d, lv, &rest.to_vec()))
        Some(it)
        Some(self.candidate_waits(cx)?.0)
        Some(self.m.call_value(d, Lenv::new(levels, lv.held()), &args)).filter(|it| !it.meta())
        Some(self.m.eval_with(Scope::empty(lv), &values, ty))
        speaks: Speaks,
        steps: &[Result<Name, (Val, u32)>],
        tree.instances.map(of).unwrap_or_default()
        tree[marked(tree, header).names].iter().filter_map(own)
        ty: Val,
        ty: Val,
        ty: Val,
        ty: Val,
        unread::marked(self.tree, header)
        use NotFilled::*;
        val: Val,
        which: Candidate,
        while let Some(((calls, root), premise)) = todo.pop_front() {
        while let Some((candidate, again)) = all.pop_front() {
        while let Some(it) = work.pop().filter(|_| !self.ambient(cx).listing) {
        {
        {
        {
        {
        {
        {
        {
        | EndsInAnArgument { instance, .. }
        | GoalNamesAnother { instance, .. }
        | IsTakenApart { instance, .. }
        | PremiseNotFollowed { instance, .. } = &mut why
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        })
        })
        })
        })
        })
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
    #[cold]
    ) -> Asked {
    ) -> Finding {
    ) -> Option<Val> {
    ) -> Res {
    ) -> Res<Answer> {
    ) -> Res<Answer> {
    ) -> Res<Answer> {
    ) -> Res<Out> {
    ) -> Res<Out> {
    ) -> Res<Val> {
    /// [`TAKEN_APART`] if one of them has
    /// `Err`: what it waits for, or what has stopped it short of an answer.
    /// `follows`: none, if the premises are arguments like any other and only the types are compared.
    /// `said`: what the types say, with which the instance that is found is compared.
    /// a binder, by its name, or else a subtype with the depth at which it was met
    /// A call whose last arguments are the variables that `inner` adds, and whose others do not reach them: the call short of those.
    /// A candidate's type, at what a use of its name passes here.
    /// A marked `where` function whose block stands around the text, and which stands above it.
    /// a number for the marked names in scope, the symbols that hold and the values of the blocks' parameters
    /// A parameter that it may have read at another type is taken at that type.
    /// A private instance in scope that is shut or (`inside`) unfolds to what is private, if the fit names it and other modules read the text.
    /// A tactic goes on where a look-up is refused, so what is taken apart does not count for it.
    /// begun before the first blank is made
    /// by a place in `vars` that leads to a [`TAKEN_APART`]: the place of the same list without those
    /// by such a number, and the values at which the `where` functions among them are read
    /// by the goal, the sight, the shape of the premise that it is, the ring whose premises are not looked up, and what its terms were found as
    /// by the header: the class of each marked name, and the names that not all modules may write
    /// by the values up to the innermost candidate, the symbols, the variables and the names in scope
    /// For a tactic: what the look-up finds, if it is not refused; `None`: nothing fits. Nothing is solved.
    /// From here on the candidate of this level is tried, but not taken.
    /// in [`State::spoken`]
    /// no variable among them holds anything open
    /// None: it is no candidate here.
    /// None: there are no instances, or a type of theirs is open.
    /// nothing fits; a candidate would, but for this premise, and whether that speaks of other terms than its goal
    /// numbers for the marked names: without `where` functions, with them, and one for names that take nothing from a block
    /// of a candidate: it asks what the others give
    /// of each premise that was not followed in a run for words: where, why, and whose it is
    /// Of its premise with this number.
    /// of the look-up under way, and how many variables there were when it began
    /// of the premise that it is
    /// once a goal has been looked up here
    /// Other modules read what is written here.
    /// The arguments before the candidate's end, what takes them, and whether its end has been matched with the goal.
    /// The call with the solutions of the blanks that are its levels and arguments, if that leaves none.
    /// the candidate variables: the one further out, the level, and the first level above all so far, which has the mark
    /// The candidate's premise at this place.
    /// The candidates in scope, in the order in which they are taken, with their keys. Those of another class or head than `head` are left out (0: none; 1: all that have a class).
    /// The end meets the goal, and the premises are looked up.
    /// The entry of this level is a candidate from here on.
    /// The entry of this level is no candidate from here on. If it was one, those that are taken apart go with it.
    /// The first candidate whose type ends in one of its own arguments.
    /// The fit as an element of the whole goal.
    /// The goal is a premise whose text shows another head than its end. The match may wait, and not come so far.
    /// The group's own `where` functions among them, which its text tells.
    /// the headers, or 0, for which the marked names have been read
    /// The levels of the candidate variables that may be taken, the innermost first.
    /// The levels of the candidate variables with their marks, the innermost first.
    /// the levels of those that an `elim` around takes apart
    /// The levels of those that an `elim` around takes apart.
    /// The marked `where` functions in scope that could not be lifted for a hole.
    /// The marked names among them.
    /// The marked names in scope, which is a read.
    /// The number of the marked names in the sight of the look-up under way.
    /// the places before its end that the goal is to tell
    /// the places of its premises so far
    /// The result type, if it and the one premise are declared types at variables, all of which `premise` tells.
    /// The same, or one that serves more places if the name is read alike at all of them.
    /// The text computes to no function type and no subtype.
    /// The type of this place has one element whatever the goal tells of those before it.
    /// The value of a text under the first `k` places, with blanks for what it lacks.
    /// The variable of this level, as a finding names it.
    /// Those that a look-up may have taken so far.
    /// those that have blanks, with their types
    /// What fills the omitted `⦃name⦄` of `head`, or a blank that waits for it. `said`: what the types say it is.
    /// What fits the end of the goal is what the faces of the subtypes on the way state.
    /// What holds up each look-up here.
    /// What is open in `v`, but for what hangs on a hole: a candidate that only a hole can move is tried as it stands.
    /// what is open in the types of the blocks' parameters
    /// What the body of a definition that unfolds everywhere names that is private and has no body here.
    /// what the goals under way speak of, once that is asked
    /// What the look-up waits for, and the level of the candidate that holds it. A hole comes last.
    /// what the other candidates give, behind the binders and for the whole, once they have been tried
    /// What two types that have to be the same make of the candidate. Where that waits, it is not apart.
    /// Where a print is read again: what is not filled is noted here and left blank.
    /// where it stands, before its binders
    /// Whether the item was declared in a block with an explicit parameter, outside which this place stands.
    /// With what has been solved put in, so that equal goals are one value.
    /// With what tells its implicit places.
    all: Option<Rc<InSight>>,
    answers: Map<(Val, u32, Option<u32>, Option<(u32, [bool; 2])>, Vec<Val>), Answer>,
    Apart(Option<(Shown, bool)>),
    around: Around,
    barred: Map<Shown, (Cx, Barred, (TmId, u32))>,
    blanket: Option<Option<Thing>>,
    BlankOrigin, CannotInfer, DependsOnUnadmitted, ImplicitRequired, Kind as Refused, Shown, Thing,
    closed: bool,
    cx: Cx,
    cx: Cx,
    cx: Cx,
    depth: u32,
    end: Val,
    fill: Option<Option<[Val; 2]>>,
    Fits(Val),
    fn a_blanket(&mut self, cx: Cx, at: Place) -> Res<Option<Thing>> {
    fn above_candidates(&self, innermost: u32) -> u32 {
    fn all_blanks(&mut self, it: &mut Try, c: &mut Call) -> Res {
    fn all_in_sight(&mut self, cx: Cx, at: Place) -> Rc<InSight> {
    fn answer(
    fn applied_for(&mut self, it: &mut Try) -> Res<Result<(Call, Val, bool), Answer>> {
    fn at_places(&mut self, c: &Call, f: Val) -> Val {
    fn barred_in(&mut self, cx: Cx, (fit, ty): (Val, Val), inside: bool) -> Option<NotFilled> {
    fn blank_at(&mut self, it: &mut Try, c: &mut Call, p: usize, dom: Val) {
    fn candidate(&mut self, cx: Cx, which: Candidate, at: Place) -> Res<Prefix> {
    fn candidate_waits(&mut self, cx: Cx) -> Option<(On, Option<u32>)> {
    fn constant(&mut self, cx: Cx, c: &mut Call, head: Head) -> Val {
    fn convert(&mut self, cx: Cx, ty: Option<Val>, a: Val, b: Val) -> bool {
    fn drop(&mut self) {
    fn ends_as_written(&mut self, cx: Cx, t: Tm) -> bool {
    fn enter(&mut self, cx: Cx, whole: Val) -> Entered {
    fn entered_goal(
    fn fill_by_a_look_up(
    fn filled(
    fn for_a_tactic(&mut self, cx: Cx) -> Cx {
    fn glanced(&mut self, cx: Cx) -> Rc<(Vec<Option<Kernel>>, Vec<TmId>)> {
    fn helper_in_sight(&mut self, cx: Cx, d: DeclId, at: Place) -> Option<(Out, Val, u32)> {
    fn in_a_trial(&mut self, it: &mut Try) -> Mark {
    fn in_sight(&mut self, cx: Cx, head: u64, at: Place) -> Vec<(Candidate, Option<u32>)> {
    fn is_not_led_to(&mut self, it: &Try) -> bool {
    fn is_said(&mut self, it: &Try, k: usize) -> bool {
    fn is_seen_outside(&self, cx: Cx) -> bool {
    fn keys_of_name(&mut self, cx: Cx, name: TmId) -> Option<Option<u32>> {
    fn look_up_waits(&mut self, cx: Cx, ty: Val) -> Option<(On, Option<u32>)> {
    fn looked_up(&mut self, cx: Cx, ty: Val, at: Place) -> Res<Answer> {
    fn marked(&mut self, cx: Cx) -> InScope {
    fn meets_faces(
    fn met_by(&mut self, it: &mut Try, mut c: Call, f: Val, held: bool) -> Res<Answer> {
    fn not_filled(
    fn open_but_holes(&mut self, cx: Cx, v: Val, ty: Val) -> Option<On> {
    fn over_its_premise(
    fn premise(&mut self, it: &Try, place: usize, ty: Val) -> Res<Answer> {
    fn short_of(&mut self, cx: Cx, inner: Cx, v: Val) -> Option<Val> {
    fn shows_one_element(&mut self, it: &Try, c: &mut Call, p: usize) -> bool {
    fn shows_private(&mut self, cx: Cx, d: u32) -> Option<Item> {
    fn sight(&mut self, cx: Cx) -> u32 {
    fn so_far(&self, innermost: u32) -> u32 {
    fn solved_call(&mut self, v: Val) -> Option<Val> {
    fn subjects(&self, cx: Cx) -> impl Iterator<Item = u32> {
    fn thing_named(&self, name: TmId) -> Thing {
    fn tried(
    fn type_here(&mut self, cx: Cx, prefix: Prefix) -> Res<Val> {
    fn unless_the_same(&mut self, it: &Try, a: Val, b: Val) -> Option<Answer> {
    fn waits_to_look_up(
    fn wants_its_block(&mut self, cx: Cx, g: Item, passes: Passes) -> bool {
    fn with_blanks(&mut self, it: &mut Try, c: &mut Call, k: usize, t: Tm) -> Res<Val> {
    fn with_candidates(&mut self, cx: Cx, all: impl DoubleEndedIterator<Item = u32>) -> Cx {
    fn with_marks(&self, cx: Cx) -> impl Iterator<Item = u32> {
    fn wrapped(&mut self, cx: Cx, inner: Cx, steps: &[Result<Name, (Val, u32)>], fit: Val) -> Val {
    follows: Option<Barred>,
    for_tactics: Map<u32, u32>,
    glanced: Map<u32, Rc<(Vec<Option<Kernel>>, Vec<TmId>)>>,
    goal: Val,
    in_a_subtype: bool,
    inner: Cx,
    Later,
    Map<Option<Kernel>, Vec<usize>>,
    match done {
    names: [u32; 3],
    names: Map<((u32, (u32, u32)), antt_values::Held, Val), u32>,
    OnceCell<Map<u64, Vec<usize>>>,
    open: Vec<On>,
    own: Vec<Val>,
    places: Vec<usize>,
    prefix: Prefix,
    premises: Vec<(BlankId, Val, usize)>,
    pub fn a_candidate(&mut self, cx: Cx, level: u32) -> Cx {
    pub fn an_open_candidate(&mut self, cx: Cx) -> Option<On> {
    pub fn candidate_levels(&self, cx: Cx) -> impl Iterator<Item = u32> {
    pub fn filled_by_a_look_up(&mut self, cx: Cx, ty: Val) -> Result<Option<Option<Tm>>, Res<On>> {
    pub fn found_again(&mut self, cx: Cx, goal: Val) -> Option<FoundAgain> {
    pub fn helpers(tree: &Tree, header: u32) -> impl Iterator<Item = (TmId, DeclId)> {
    pub fn instances_by_name(&mut self, cx: Cx) -> Vec<TmId> {
    pub fn is_a_term(&self, dom: Tm) -> bool {
    pub fn is_taken_apart(&mut self, cx: Cx, level: u32) -> Cx {
    pub fn look_up(
    pub fn marked(tree: &Tree, header: u32) -> InScope {
    pub fn marked_with_holes(&mut self, cx: Cx) -> Vec<Tm> {
    pub fn named_at(&self, cx: Cx, level: u32) -> Thing {
    pub fn names_for(&mut self, name: TmId) -> u32 {
    pub fn names_here(&self) -> u32 {
    pub fn names_in_sight(&mut self, cx: Cx, head: u64, at: Place) -> Vec<(TmId, Option<u32>)> {
    pub fn no_candidate(&mut self, cx: Cx, level: u32) -> Cx {
    pub fn read_anew(&mut self, cx: Cx, ty: Val) -> Val {
    pub fn type_of_a_candidate(&mut self, cx: Cx, name: TmId, at: Place) -> Res<(Val, u32)> {
    pub not_filled: Option<Vec<(Place, Thing)>>,
    reach: antt_values::Reach,
    read: Vec<u32>,
    shape: Option<u32>,
    sight: u32,
    sight_of: Map<(Val, Lenv, u32, (u32, (u32, u32))), u32>,
    sights: Vec<Sight>,
    sought: BitSet,
    speaks: usize,
    spoken: Vec<Option<Rc<Statement>>>,
    steps: Vec<Result<Name, (Val, u32)>>,
    subjects: Vec<u32>,
    trial: Option<(Trial, Mark)>,
    Undecided(NotFilled),
    under_way: Rc<Cell<bool>>,
    use antt_tree::syntax::{DeclId, InScope, Tm, TmId};
    use antt_tree::Tree;
    vars: Vec<(u32, u32, u32)>,
    Vec<(Candidate, OnceCell<Option<Option<u32>>>)>,
    which: Candidate,
    whole: Val,
    whole: Val,
    with_helpers: Map<(u32, Val), u32>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
#[derive(Default)]
#[derive(Default)]
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The look-up of an instance argument (s4 §4.11a).
/// A candidate that is being tried.
/// A comparison of the try has failed.
/// A goal behind its binders and subtypes.
/// A variable by its level, or else a marked name.
/// class by head.
/// It says so until it is dropped, also by a limit.
/// kept beyond one look-up.
/// Marks the level of a candidate variable that an `elim` with no motive takes apart.
/// Of a goal that has been entered.
/// The candidates at a place.
/// The candidates, each with [`El::keys_of_name`]'s answer once that is known; by class their places in that list, and those of no
/// The goal is a premise that is not followed: of which instance, and in which ring; whether that is one of level steps, and whether
/// The rule alone: each candidate is applied to blanks and unified in a trial, no try is spared by the goal's heads, and no answer is
/// this step has kept what stands in `⦃ ⦄`.
const TAKEN_APART: u32 = 1 << 31;
enum Answer {
fn refuted(done: Res) -> Res<bool> {
impl Drop for UnderWay {
impl El<'_, '_> {
mod unread {
pub const PLAIN: bool = cfg!(antt_plain_way);
pub struct State {
struct Around {
struct Entered {
struct Sight {
struct Try {
struct UnderWay(Rc<Cell<bool>>);
type Barred = Option<(TmId, (u32, [bool; 2]))>;
type Candidate = Result<u32, TmId>;
type InSight = (
use antt_tree::finding::parts::{ForTheKernel, NotFilled};
use antt_tree::finding::{
use antt_tree::made::FoundAgain;
use antt_tree::names::Made;
use antt_tree::rows::Kernel;
use antt_tree::syntax::{DeclId, DeclKind, InScope, List, Passes, Tm as Text, TmId};
use antt_tree::{Finding, Item, Place};
use antt_values::conv::{Conv, Reads};
use antt_values::data::spine;
use antt_values::hash::{Map, Set};
use antt_values::hold::Held;
use antt_values::level::FIRST_BLANK;
use antt_values::{Binder, BitSet, BlankId, Entry, Lenv, Name, Node, Open, Scope, Tm, Val, View};
use crate::call::{Const, Head, Leading, Prefix};
use crate::fit::{At, Call, LevelArgs, Slot};
use crate::lead::{Leads, Statement};
use crate::told::{meta, sym};
use crate::unify::{Asked, Compared};
use crate::wait::{Because, Ending, Ends, Late, Mark, On, Role, Site, Speaks, Trial, Until, When};
use crate::{Called, Cx, El, Named, Out, Res};
use std::cell::{Cell, OnceCell};
use std::collections::VecDeque;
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
};
