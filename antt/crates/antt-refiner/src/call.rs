












































































                                && p < self.how_many(leading);
                                let fault = self.read_argument(s, c, k).err();
                                let found = self.m.shortened(found);
                                self.fails_too(fault.filter(|it| it.open.is_none()));
                                self.m.as_found(cx.k, found, ty)
                                self.read_argument(s, c, k)?;
                            _ => self.what_was_found(cx, &c, p, [v, ty], s.at),
                            At::Done(tm)
                            false => Val::NONE,
                            false => {
                            false if given => found,
                            if let At::Text(_) = self.slot(c, k).is {
                            if let At::Text(_) = self.slot(c, k).is {
                            let stated = self.read(&mut c, p, dom);
                            let tm = self.quote_or_name(cx, v, Val::NONE, c.head_at);
                            let x = self.m.out().var(x);
                            matches!(leading, Some(Leading::Passed(_) | Leading::ParamsOf(_)))
                            None => continue,
                            self.calls.terms.push(x);
                            self.m.con_value(con, fields)
                            self.m.hold_always(Held::Read(cx.k, tm, [v, Val::NONE]));
                            self.told.found_at.push([v, stated]);
                            Some(done) => return Ok(done),
                            Some(Some(labels)) => self.mk(Node::Rec(labels, &[])),
                            true => self.m.as_found(cx.k, found, ty),
                            true => self.read(&mut c, p, dom),
                            true if v.neutral() => self.m.applied_all_the_way(found, dom),
                            Val::NONE
                            }
                            }
                            }
                        && s.more.is_empty()
                        && self.ambient(s.cx).compared == 0 =>
                        && self.is_plain(dom)
                        .as_ref()
                        .is_err_and(|no| self.may_be_given_up(s.cx, no))
                        .map(|()| it.out)
                        // (what a line, a block or the expected type passes stays as it is)
                        _ => At::Found,
                        _ => self.m.params(of).get(p),
                        argument: self.tree.at(e),
                        at: self.show(cx, f),
                        At::Text(e)
                        binds,
                        break;
                        break;
                        call: s.at,
                        face,
                        for k in 0..q {
                        for k in 0..q {
                        for x in (0..left as u32).rev() {
                        head,
                        if self.sketch && v.stale() {
                        implicit: binder(it.name, it.instance),
                        it.0 = BitSet::NONE;
                        last = true;
                        Leading::Passed(_) => self.m.part(of, p),
                        Leading::Passed(_) => {
                        let (_, data, _, info) = self.m.con_of(con);
                        let (params, all) = (data.params.len(), info.fields.len());
                        let (v, dom) = (self.value_at(&c, p), self.slot(&c, p).dom);
                        let fields = &self.calls.terms[args.start + params..];
                        let fields = &self.calls.values[values.start + params..values.end];
                        let found = match (!given).then(|| self.no_field(&mut c, p, v)) {
                        let given =
                        let left = (params + all - args.len()) * usize::from(c.short);
                        let out = Out { tm, ..out };
                        let tm = self.m.out().app(out.tm, &self.calls.terms[s.terms..]);
                        let tm = self.m.out().mk(Node::Con(con, fields));
                        let ty = match self.m.is_introduction(v) || v.tag() == Tag::Con {
                        let v = self.m.open(v);
                        let val = if s.want {
                        match self.no_function(s, &mut prefix, &mut gives, out, f)? {
                        match self.slot(&c, p).applied {
                        None
                        of,
                        omitted(it.name, it.instance)
                        prefix.head = Head::Term(out, ty);
                        return Err(self.names_no_place(c, (*skeleton, None), label));
                        return Out { tm, val };
                        return self.ended(s, out, ty, prefix.skeleton);
                        self.calls.terms.truncate(s.terms);
                        self.hover(cx, || Noted::Broken(s.head));
                        self.hover(cx, || Noted::Used(s.head));
                        self.know(c, p, out.val);
                        self.mark_read_as(s.e, tm);
                        self.slot_is(c, p, At::Done(out.tm));
                        self.slot_is(c, p, At::Have(out, ty));
                        solved: false,
                        Some(c)
                        ty: self.show(cx, f),
                        || (self.m.variables_below(dom, p).iter()).any(|x| sees.has(p - 1 - x))
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        } else {
                        };
                        };
                        };
                    && !self.may_choose(e)
                    && self.infers(e) == Infers::Yes
                    && self.later_binders(s, e).is_empty() =>
                    .any(|(it, lacks)| it.0.has(q) && it.1 == now(self, c, lacks))
                    // (from the first field on that is missing, which is past a section's places)
                    // (the fault may lie in what has given way)
                    // (what is written before a call that is given up has been read)
                    1 => no.within(InACall {
                    _ => no,
                    _ => {
                    ArgKind::Explicit(e) => Give::Text(e),
                    ArgKind::Levels(_) => Give::Levels,
                    ArgKind::Named(label, e) => Give::Named(label, e),
                    around && self.m.terms.loose(dom) as usize > p
                    At::Blank(e)
                    At::Done(tm) => tm,
                    At::Found if self.is_param(&c, p) => Tm(0),
                    At::Have(out, ty)
                    At::Proof(self.places(*skeleton).flatten().next().filter(|_| ends))
                    break;
                    break;
                    Call { states, ..it }
                    Const::Con(con) | Const::Short(con) => {
                    Const::Data(d, sort) => self.m.reference(Node::Data(d, sort, ls)),
                    Const::Def(d) => self.m.reference(Node::Def(d, ls)),
                    Const::PathCon(con) => self.m.reference(Node::PathCon(con, ls)),
                    Const::Record(r) => self.m.reference(Node::Record(r, ls)),
                    el.note_kept_late(cx, e, it.skeleton);
                    el.same_types(cx, at, [it.ty, ty], false, crate::rules::of_a_term)
                    Err(ExpectedFunctionType::AppliedAtAnOpenType { undetermined }.at(at))
                    false => gives.text = gives.text.skip(1),
                    false => self.meet(cx, e, out, ty, goal),
                    filling = c.con.is_some() && s.more.len() - gives.more.len() >= places;
                    gave_way.add(q);
                    gave_way.add(q);
                    given,
                    if !self.calls.heads.left_open {
                    if (name, label.instance) == (it.name, it.instance) {
                    if ends && !self.behind_proofs(c.cod, *skeleton) {
                    if matches!(self.tree[e], Text::Blank)
                    if next.is_none() && !more && !self.owes_a_place(s, ty, prefix.skeleton) {
                    if read
                    if self.wording && read.as_ref().is_err_and(blames_the_text) {
                    if std::mem::replace(&mut it.1, now) != now {
                    it.0.add(q);
                    known,
                    last = true;
                    last = true;
                    let (constructor, call) = (c.head, s.at);
                    let (it, now) = (&mut gave[usize::from(lacks)], now(self, c, lacks));
                    let (len, cod) = (c.len, c.cod);
                    let (of, binds) = (Some(head), self.show(cx, ty));
                    let (out, ty) = self.block_parameter(cx, p, c.head_at)?;
                    let (text, scope) = (self.m.text_in(f), self.m.scope_of(f));
                    let con = if let Const::Con(c) | Const::Short(c) = what {
                    let ends = next.is_none() && !matches!(s.end, End::More);
                    let f = self.m.former(ty);
                    let found = NoDimension::NoArgument { nth, arity };
                    let is = match it {
                    let it = el.past_what_is_given(cx, at, it)?;
                    let it = rest(el, end, when)?;
                    let it = self.call(&prefix, text, LevelArgs::NONE, scope, None);
                    let it = TypeMismatch::SectionTakesADimension {
                    let it = TypeMismatch::TooManyArgumentsForThisConstructor { constructor, call };
                    let lv = Lenv::new(levels.all, cx.k.held());
                    let more = matches!(s.end, End::More);
                    let name = self.name(label.label.name);
                    let next = self.next_given(gives);
                    let read = self.read_argument(s, c, q);
                    let skeleton = prefix.skeleton;
                    let states = !self.each_part_is_read() && self.states_its_type(cx, out.tm);
                    let undetermined = blank(b);
                    let v = match it {
                    let View::Pi(..) = self.m.view(f) else {
                    LevelArgs::NONE,
                    None => self.meet_goal(s, c, goal, met, true)?,
                    None => TypeMismatch::PartialElementOffItsFace { defined_on: face },
                    None,
                    prefix,
                    read?;
                    return Err(it.at(at));
                    return Err(it.at(at));
                    return Err(self.names_no_place(&c, (prefix.skeleton, None), label));
                    return Err(self.names_no_place(c, (*skeleton, None), label));
                    return Err(TypeMismatch::DimensionExpected { found }.at(at));
                    return Err(TypeMismatch::LevelArgumentsNotAfterTheName.at(at));
                    return Ok(Applied { out, ty, skeleton });
                    Scope::empty(Lenv::NONE),
                    self.call(&prefix, ty, levels, Scope::empty(lv), con)
                    self.hover(cx, || Noted::Used(s.head));
                    self.hover_node(s.cx, s.e, Shows::Synthesized, out.tm, ty);
                    self.know(c, p, self.m.part(all, p));
                    self.know(c, p, v);
                    self.left_unsaid(cx, On::Blank(b), (con, c.head_at));
                    self.look_up_what_is_known(s, c, p + 1, &late)?;
                    self.mark_read_as(s.e, f.tm);
                    self.meets_goal(cx, s.at, &c, ty, goal.ty)?;
                    self.note_the_goal(s.cx, e, dom);
                    self.read(&mut c, len, cod)
                    self.slot_is(c, p, At::Found);
                    self.slot_is(c, p, is);
                    Some(_) if asks == Needs::Early => least = Needs::Yes,
                    Some(it) => TypeMismatch::ImplicitBehindAFaceThatDoesNotHold {
                    Some(stop) => free_from = stop + 1,
                    Tm(0),
                    true => gives.more = &gives.more[1..],
                    true => self.guarded(cx, dom, at, |el| el.meet(cx, e, out, ty, goal)),
                    written,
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
                    } else if c.len > silent {
                    } else if self.in_the_run(after, name, label.instance) {
                    } else {
                    } else {
                    } else {
                    }),
                    },
                    };
                    };
                    };
                    };
                    };
                && !slot.by_name
                && asks >= least
                && k < self.of_its_blocks(c.head).0 as usize
                && let asks = self.asks(s.cx, c, p, e)
                && p >= free_from
                (_, at) => {
                (_, Some(Err(e))) => At::Blank(e),
                (_, Some(Ok(name))) => At::Omitted(name),
                (At::Said(name), _) => At::Instance(name),
                (Give::Have(_, ty), at) => {
                (Give::Have(r, Val::INTERVAL), _) => r,
                (Give::Text(e), _) => self.dim(cx, e).map_err(|no| match nth {
                (None, None) => {
                (None, Some((Give::Have(out, ty), _))) => {
                (None, Some((Give::Levels, at))) => {
                (None, Some((Give::Named(label, _), _))) => {
                (None, Some((Give::Text(e), _))) => At::Text(e),
                (None, Some(_)) if c.len > silent => break,
                (out, ty)
                (self.told.given_by_name).push((self.calls.slots.len(), it, e));
                (Some(_), None) if matches!(s.end, End::Keep) => {
                (Some(_), Some((_, at))) if !matches!(s.end, End::Keep) => {
                (Some(_), Some((Give::Have(out, ty), _))) if filling => At::Have(out, ty),
                (Some(_), Some((Give::Named(label, _), _))) => {
                (Some(it), _) => omitted(it.name, it.instance),
                (Some(it), Some((Give::Named(label, e), _))) => {
                );
                *skeleton = after;
                .at(slot.at));
                .filter(|it| it.fields.is_empty())
                .map(|it| it.labels),
                .map_err(|no| self.as_if_checked(cx, e, goal, no))
                .map_err(|no| self.within_the_call(s, c, p, (e, moves), no))?
                .out()
                .pi(Name(0), self.calls.slots[c.first + q].dom, ty)
                // (a recursive call has the pattern for its name)
                _ => 0,
                _ => 0,
                _ => At::Stated,
                _ => None,
                _ => None,
                _ => self.is_implicit(skeleton),
                _ => true,
                _ => {
                _ => {}
                _ => {}
                _ => {}
                _ if c.len < silent => At::Stated,
                _ if matches!(terms.node(dom), Node::PrfSort(_)) => {
                actual: self.show(cx, stated),
                actual: self.show(cx, stated),
                applied: false,
                arg.upto,
                arity,
                around |= !c.sees.is_empty();
                at,
                At::Have(..) | At::Done(_) | At::Proof(_) => false,
                At::Instance(_) => c.instances.add(p),
                At::Proof(_) => self.settle_place(s, c, p)?,
                At::Text(_) | At::Instance(_) => {
                At::Text(e)
                binder,
                binds,
                binds,
                by_name,
                by_result: self.by_result(head, name),
                c.instances.remove(p);
                c.sees = self.see_later_binders(&c, around);
                c.unknown.remove(c.index(q));
                con: head,
                constructor,
                constructor: head,
                dom,
                el.apply(cx, e, prefix, Gives { text, more: &[] }, end, want)
                el.hover_head(cx, e, prefix);
                End::Check(goal) if last && self.is_plain(c.cod) => Some(goal),
                End::Check(goal) if met => goal.ty,
                Err(e) => (self.tree.at(e), BlankOrigin::Written),
                f
                false => gives.text = gives.text.skip(1),
                false => self.m.ext_app(e, run, f),
                false => Vec::new(),
                field,
                field: binder,
                given,
                head => self.level_left_out(head, k, c.head_at),
                head,
                head: prefix.thing,
                Head::Const(..) => true,
                Head::Const(.., leading) => Some(leading),
                Head::Const(.., Leading::Blocks(n) | Leading::Stated(n, _)) => n,
                Head::Const(Const::Con(_), .., leading) => matches!(leading, Leading::ParamsOf(_)),
                Head::Const(Const::Short(_), ..) => false,
                Head::Const(what, ty, levels, _) => {
                Head::Term(..) => false,
                Head::Term(out, ty) => {
                if !matches!(c.head, Thing::Item(g) if self.looks.row(g).pattern) {
                if !matches!(self.slot(c, q).is, At::Text(_) | At::Have(..)) {
                if !self.is_implicit(prefix.skeleton) && !self.is_partial_or_sub(f) {
                if let (End::Check(goal), false) = (s.end, met) {
                if met.is_err() {
                if p < self.of_its_blocks(con).1 as usize {
                if self.is_plain(slot.dom)
                if self.mode.asked.goals {
                implicit: binder(it.name, it.instance),
                is => is,
                is,
                l = self.joined(g, &earlier, l, true);
                lacks: None,
                late.add(p);
                Leading::Blocks(n) => n as usize,
                Leading::Passed(all) => self.m.parts(all).len(),
                let (at, moves) = (self.tree.at(e), self.m.moves());
                let (b, out) = self.blank(cx, dom, c.head_at, origin, Role::Free);
                let (binder, head) = (binder(name, matches!(slot.is, At::Instance(_))), c.head);
                let (con, part) = (c.head, Thing::Position(p as u32));
                let (moves, out) = (self.m.moves(), self.check(cx, e, goal));
                let (out, ty) = (met?, goal.ty);
                let (out, ty) = found.inspect_err(|_| self.note_the_domain(s, c, p))?;
                let (out, ty) = self.unwrapped(s.cx, self.tree.at(e), out, ty)?;
                let [written, known] = [values[p], found[p]].map(|v| self.show_at(s.cx, v, ty));
                let applied = (self.show_tm(cx, out.tm), self.show(cx, stated));
                let applied = true;
                let c = self.call(
                let dom = self.m.pi_dom(f);
                let dom = self.slot(c, p).dom;
                let dom = self.supplied(c, p, dom, make)?;
                let earlier = self.calls.levels[c.found.start..][..k].to_vec();
                let f = Out::term(match what {
                let f = self.m.former(ty);
                let face = self.show(cx, self.m.part(dom, 0));
                let found = found.map_err(|no| self.as_if_checked_at(s, c, p, e, no));
                let found = self.synth_to_check(s.cx, e, want);
                let given = binder(it.name, it.instance);
                let go = move |el: &mut El<'_, '_>, when| {
                let it = ImplicitRequired::ImplicitArgumentOfABinderSort { binder, head, is };
                let ls = self.instance(c).levels();
                let met = self.meet(s.cx, s.e, out, ty, goal);
                let no = TypeMismatch::NamedImplicitAlreadyDetermined {
                let origin = BlankOrigin::StatedByCon { con, part, applied };
                let out = self.as_checked(e, out);
                let out = self.wait(cx, ty, at, Until::Head(f), Speaks::Refuses, go)?;
                let prefix = el.projected(cx, h, out, ty)?;
                let said = Some(self.value_at(c, p));
                let skeleton = 0;
                let skeleton = prefix.skeleton;
                let terms = self.calls.terms[round..].to_vec();
                let tm = match self.slot(&c, p).is {
                let ty = self.type_that_waits(cx, at, on);
                let want = s.reads || c.is_named(p);
                make(self, c, p, dom)?;
                match arg.kind {
                match gives.text.is_empty() {
                match self.stop_of_walk(c, p) {
                match want || self.each_part_is_read() {
                no.at(tree.at(e))
                None => rest(self, end, want),
                of: Some(head),
                Ok(Applied { out, ty, skeleton })
                Ok(name) => (self.slot(c, p).at, self.of_an_omitted(c, name)),
                out
                out.map_err(|no| self.within_the_call(s, c, p, (e, moves), no))?
                return Err(it.at(slot.at));
                return Err(match behind {
                return Err(self.names_no_place(&c, (0, Some(applied)), label));
                return Ok(Applied { out, ty, skeleton });
                return Ok(Applied { out, ty, skeleton });
                return true;
                sees.add(p);
                self.calls.slots[c.first + p].lacks = Some((p - 1 - x) as u32);
                self.calls.terms.push(tm);
                self.calls.terms.truncate(s.terms);
                self.calls.values[c.base + p] = self.m.peek(self.value_at(c, p));
                self.calls.values[c.base + q] = self.m.take_up_blank(b, Val::NONE);
                self.for_arguments(cx, e, prefix.head)
                self.hover_refused((cx, s.e, s.head), &mut c, &laid);
                self.hover_round((cx, s.e, s.head), (&c, laid, terms), begun);
                self.in_a_recursive_call(cx)
                self.left_unsaid(cx, On::Level(p), (c.head, c.head_at));
                self.look_up(cx, dom, slot.at, (c.head, name), said)?
                self.m.give_up_blank(b);
                self.m.give_up_level(p, zero);
                self.m.kind_of(dom) == Some(Kind::ProofSort)
                self.m.take_up_blank(b, self.value_at(c, q));
                self.m.terms.flags(dom) & antt_values::term::DIM == 0
                self.not_by_a_type_that_differs(s.cx, c, p, ty, before);
                self.settle_place(s, c, p)?;
                self.slot_is(c, p, At::Owed(e, out, ty));
                Some(_) => self.rest_waits(cx, e, end, f, move |el, end, _| rest(el, end, true)),
                Some(it @ (Leading::ParamsOf(of) | Leading::Passed(of))) => {
                Some(Leading::Blocks(n) | Leading::Stated(n, _)) if p < n as usize => {
                Some(Leading::Shown(all)) if self.m.part(all, p) != Val::STAR => {
                Thing::Item(g) if c.levels.derived => self.derived_level_left_out(g, k, c.head_at),
                tm: self.mk(Node::Star),
                true => gives.more = &gives.more[1..],
                true => self.calls.slots[c.first..][..c.len].to_vec(),
                true => self.later(cx, applied.tm),
                val: Val::STAR,
                View::Pi(..) => self.behind_proofs(self.m.text_in(ty), skeleton),
                wants,
                wants,
                was: None,
                When::Last => {
                When::Ready => el.apply(cx, e, prefix, Gives { text, more: &more }, end, true),
                written,
                {
                {
                || lacks.is_some_and(|q| !c.is_known(q as usize))
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } else if !in_turn && let Some(lacks) = self.gives_way(c, q) {
                } else if (gave.iter().zip([false, true]))
                } else {
                });
                })?,
                },
                };
                };
                };
            && (0..p).all(|q| c.is_known(q) || read(q))
            && (named.is_some() || steps >= antt_values::LARGE_SOLUTION)
            && (self.m.is_put_off(found) || self.m.solved_by(found).is_some());
            && let At::Text(e) | At::Owed(e, ..) = is
            && let Node::PrfSort(_) = terms.node(dom)
            && let Ok(dom) = self.supplied(c, p, dom, &mut |el, c, q, ty| el.settle_at(s, c, q, ty))
            && let Some(prefix) = self.compiled_head(cx, h, d, &mut text)
            && self.is_printed_blank(e)
            && self.m.blocker(f).is_none()
            && self.m.tele(dom, FIELDS).is_empty()
            (*met, before) = (if held { Met::Yes } else { Met::Tried }, c.known);
            (_, true) => TypeMismatch::PlaceOfASectionAgainstItsBinder {
            (At::Found | At::Done(_), _) => unreachable!(),
            (At::Have(out, ty), _) => self.have(s, c, p, (out, ty), goal)?,
            (At::Instance(name), _) => self.look_up(cx, dom, slot.at, (c.head, name), None)?,
            (At::Omitted(name) | At::Instance(name), Some(is)) => {
            (At::Omitted(name), _) => self.omitted(cx, c, dom, slot.at, name),
            (At::Owed(e, out, ty), _) => {
            (At::Proof(_), _) if self.m.part(dom, 0) == Val::TOP => Out {
            (At::Proof(behind), _) => {
            (At::Said(name), _) => {
            (At::Stated, _) => {
            (At::Text(e) | At::Blank(e), _) => {
            (At::Text(e), Some(BinderSort::Cofibrations)) => self.cof_argument(cx, e)?,
            (At::Text(e), Some(BinderSort::Interval)) => self.dim(cx, e)?,
            (c.is_known(p) && !still.has(c.index(p))).then_some(())?;
            (c.len, c.cod) = (c.len + 1, cod);
            (c.stale, c.left_out.1, c.tells) = (true, true, c.tells + 1);
            (self.calls.levels[c.found.start + k], c.stale) = (self.m.level_nat(0), true);
            (slot.applied, self.calls.values[c.base + q]) = (false, Val::STAR);
            (true, _) => TypeMismatch::ConstructorUsedAsAFunction {
            (ty, skeleton) = (cod, self.place(skeleton).1);
            )),
            *met = Met::Tried;
            *met = Met::Yes;
            ..
            ..State::default()
            .at(at));
            .at(at));
            .at(at);
            .map(drop)
            // (while arguments follow, the term stays the head's and those so far are kept)
            _ => (e, List::EMPTY),
            _ => 0,
            _ => f,
            _ => false,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => of_a_term(wants, binds, reason),
            _ => Ok(()),
            _ => Ok(Applied { out, ty, skeleton }),
            _ => return self.settle_place(s, c, p),
            _ => s.cx,
            _ => true,
            _ => Val::INTERVAL,
            _ => {}
            _ if self.wording => self.supplied(c, p, ty, unknown).unwrap_or(Val::INTERVAL),
            actual: self.show(cx, stated),
            all.push((q, b));
            applied,
            applied.val = match e.tag() == Tag::Cell && self.m.is_put_off(e) {
            argument: self.tree.at(e),
            at,
            At::Have(out, ty) if !self.is_partial_or_sub(ty) => (out, ty),
            At::Text(e)
            At::Text(e) => Some((self.tree.at(e), s.e)),
            At::Text(e) if !c.sees.has(p) => self.outside_binders(s, e, dom),
            base: self.calls.values.len(),
            blocks: match p.head {
            born: self.m.blanks_made(),
            c.left_out.1 = false;
            c.left_out.1 = left_out || !made.is_empty();
            c.open.remove(k);
            c.unknown = since;
            c.unknown.add(c.index(k - c.first));
            c.unknown.clone(),
            c.unknown.clone(),
            c.unknown.remove(c.index(q));
            call: s.at,
            cod,
            con,
            cons: self.cons.again(),
            cx: if recursive {
            dead.retain(|&l| !terms.mentions(dom, 0, cx.index(l) + 1));
            dims.push(match self.next_given(*gives).expect("an argument") {
            dom,
            e,
            el.calls.values[c.base + q] = own;
            el.know(c, q, it.val);
            el.m.blocker(ty).is_none()
            el.meet_as_written(cx, e, it, goal, &mut meet)
            end,
            End::Check(goal) => goal.ty,
            End::Check(goal) => {
            End::Keep if self.in_an_entry(cx) => {
            End::More | End::Keep => return rest(self, end, When::Last),
            End::Synth => self.type_that_waits(cx, at, on),
            Err(_) => no,
            expected,
            expected.push(binder(it.name, it.instance));
            false => self.m.out().app(f.tm, &self.calls.terms[args]),
            false => self.read(c, p, ty),
            first: self.calls.slots.len(),
            for p in 0..c.len {
            for q in std::iter::once(p).chain(again.iter()) {
            found: before..self.calls.levels.len(),
            Give::Have(x, _) => Some(cx.depth() - 1 - terms.var(x.tm)?),
            Give::Levels => return Err(TypeMismatch::LevelArgumentsNotAfterTheName.at(at)),
            Give::Named(label, _) if self.m.blocker(f).is_none() => {
            given,
            Goal::part(dom)
            Goal::wanted(dom)
            head: c.head,
            head: p.thing,
            head: prefix.thing,
            head: self.told.head.take().unwrap_or(hover::NONE),
            Head::Const(what, ..) => {
            Head::Term(_, ty) => ty,
            Head::Term(out, _) => out,
            head_at: p.at,
            heads: self.heads.again(),
            if !c.is_known(p) {
            if !follows {
            if !matches!(is, At::Instance(_) | At::Said(_)) {
            if !s.more.is_empty() {
            if (it.name, it.instance) == (name, instance) {
            if c.is_known(p) {
            if c.is_known(q) {
            if c.is_known(q) || self.is_open(b) {
            if c.len >= silent {
            if filled.is_err() && self.mode.hovers {
            if hears && matches!(slot.is, At::Instance(_)) && self.lacks(c, p, slot.dom) {
            if its {
            if let (Some(cx), Some((p, _))) = (self.lifts.stating_in, self.m.terms.atom(l))
            if let (Some(goal), At::Text(e), Met::No) = (early, slot.is, *met)
            if let (Some(it), At::Text(e), true) = (implicit, is, self.wording) {
            if let (Thing::Item(g), true) = (c.head, c.levels.bounded) {
            if let At::Text(_) | At::Blank(_) | At::Have(..) = is {
            if let Some(before) = before {
            if matches!(s.end, End::More) && self.next_given(gives).is_none() {
            if met || c.con.is_some() {
            if self.m.level_is_open(p) {
            if self.mode.hovers {
            instances: BitSet::NONE,
            is: At::Text(e),
            known: 1,
            lacks.remove(first);
            last = self.next_given(*gives).is_none() && !self.is_implicit(*skeleton);
            left: (written + gives.more.len()) as u32,
            left_out: (open.clone(), false),
            len: 0,
            let (at, what) = match was {
            let (b, own) = el.m.new_blank(cx.k, ty, u32::MAX);
            let (binder, binds) = (binder(name, !label.instance), false);
            let (e, prefix, text, more) = (s.e, *prefix, gives.text, gives.more.to_vec());
            let (implicit, after) = self.place(*skeleton);
            let (out, ty) = self.synth(cx, r, true)?;
            let (out, ty) = self.unwrapped(cx, at, out, f)?;
            let (out, ty) = self.unwrapped(cx, self.tree.at(h), out, ty)?;
            let (written, constructor) = (given, c.head);
            let again = std::mem::take(&mut gave_way);
            let all = (c.left_out.0.iter()).map(|k| self.calls.levels[c.found.start + k]);
            let all = self.m.terms.levels(levels.all);
            let at = if c.con.is_some() { at } else { c.head_at };
            let at = next.map_or(s.at, |it| it.1);
            let at = self.next_given(*gives).expect("an argument").1;
            let at = tree.at(it.2);
            let begun = (leading, prefix.skeleton);
            let by_name = implicit.is_some();
            let dom = self.quote(cx, dom);
            let e = self.valued(cx, out).val;
            let f = self.m.former(ty);
            let filled = self.fill_places(s, &mut c, goal);
            let follows = c.con.is_none() && self.next_given(gives).is_some();
            let goal = match s.end {
            let held = self.fit(s.cx, c, c.len, c.cod, goal.ty);
            let is = match (implicit, next) {
            let is = match is {
            let is = self.slot(c, c.index(x)).is;
            let it = el.blank(s.cx, ty, s.at, what, Role::Unknown).1;
            let it = self.apply(cx, e, prefix, Gives { text, more }, end, false)?;
            let its = match is {
            let keeps = matches!(end, End::Keep);
            let labels = self.m.labels(dom);
            let laid = match self.mode.hovers {
            let last = self.lay(s, &mut c, &mut prefix.skeleton, &mut gives, leading)?;
            let leading = match prefix.head {
            let levels = self.open_levels(c, t);
            let met = filled?;
            let mut c = match prefix.head {
            let mut l = match c.head {
            let next = self.next_given(*gives);
            let out = self.built(s, &mut c, prefix.head, follows);
            let out = self.served(cx, e, it, matches!(end, End::Check(_)))?;
            let own = self.m.data(d).params.len() - silent;
            let p = it.0.checked_sub(c.first).filter(|&p| p < c.len);
            let p = k - 1 - first;
            let p = k - c.first;
            let pair = Pair::at(s.cx, Some(ty), values[p], found[p]);
            let places = Vec::from_iter(self.places(prefix.skeleton).take(own));
            let rest = move |el: &mut El<'_, '_>, end, want| {
            let rest = move |el: &mut El<'_, '_>, end, when| match when {
            let round = self.calls.terms.len() - c.len;
            let silent = match leading {
            let slot = &mut self.calls.slots[c.first + q];
            let slot = self.slot(c, p);
            let Slot { dom, is, .. } = self.slot(c, p);
            let Slot { is, dom, lacks, .. } = self.slot(c, p);
            let ty = el.m.open(ty);
            let ty = match s.end {
            let ty = self.m.open(ty);
            let ty = self.quote(s.cx, ty);
            let ty = self.read(c, p, slots[p].dom);
            let what = BlankOrigin::StandIn;
            levels,
            levels.add(k);
            levels: self.levels,
            levels_in: emptied(self.levels_in),
            match (c.con, self.next_given(gives)) {
            match gives.text.is_empty() {
            match leading {
            match self.m.view(ty) {
            match self.slot(c, p).is {
            matches!(is, At::Omitted(_) | At::Stated | At::Blank(_))
            matches!(prefix.thing, Thing::Decl(d) if self.being_compiled(cx, d).is_some());
            misses: 0,
            more: gives.more,
            named: BitSet::NONE,
            Node::CofSort => Some(BinderSort::Cofibrations),
            Node::Interval => Some(BinderSort::Interval),
            Node::Interval | Node::CofSort | Node::PrfSort(_) | Node::Sub(..) => false,
            Node::Let(..) | Node::Sys(_) | Node::The(..) | Node::Moved(..) => {
            Node::Pi(a, _) => !matches!(self.m.node(a), Node::PrfSort(_)),
            Node::PrfSort(_) => Some(BinderSort::Proofs),
            None => 0,
            None => BlankOrigin::Implicit {
            None => gives.more.first().copied(),
            None => of_a_term(el.show(cx, goal), el.show(cx, ty), reason).at(at),
            Ok(())
            Ok(())
            Ok(dom) => self.as_if_checked(s.cx, e, Goal::part(dom), no),
            open = BitSet::first(levels.left_out as usize).up(all.len() - levels.left_out as usize);
            open,
            prefix.head = Head::Term(out, ty);
            prefix.head = Head::Term(out, ty);
            prefix.head = self.at_dimensions(s, gives, (out, prefix.thing), [f, stated])?;
            prefix.skeleton = self.skeleton(&places);
            reads: want || recursive || !states,
            return (told.iter().zip(values)).for_each(|(q, v)| self.calls.values[c.base + q] = v);
            return cx;
            return Err(ExpectedFunctionType::CubeAppliedToTooFewDimensions {
            return Err(ExpectedFunctionType::DeclaredImplicitAtNoFunctionType {
            return Err(ExpectedFunctionType::DimensionAppliedToAnArgument.at(at));
            return false;
            return match self.m.blocker(f) {
            return no;
            return no;
            return no;
            return None;
            return Ok(());
            return Ok(());
            return Ok(Applied { out, ..it });
            return Ok(it.0);
            return Ok(None);
            return Ok(None);
            return Ok(self.synth(cx, e, true)?.0);
            return Out::term(self.mk(Node::Rec(labels, &[])));
            return Out::term(tm);
            return self.as_block_parameter(s.cx, p, it, goal.ty, at);
            return self.check_con(cx, e, h, Gives { text, more: &[] }, goal);
            return self.check_printed_blank(cx, e, goal);
            return self.ended(s, out, f, prefix.skeleton).map(Some);
            return self.rest_waits(cx, e, s.end, f, rest).map(Some);
            return self.settle_place(s, c, p);
            return self.settle_place(s, c, p);
            return self.synth_con(cx, e, h, Gives { text, more: &[] }, (keeps, want));
            return Some(true);
            return TypeMismatch::InOtherBrackets { binder, binds }.at(at);
            return TypeMismatch::NamesNoImplicitField {
            s.at.start <= at.start && at.end <= s.at.end && p.is_some_and(|p| named.has(c.index(p)))
            scope,
            sees: BitSet::NONE,
            self.at_its_own_levels(cx, d, e)?;
            self.calls.levels.extend(all);
            self.calls.levels[c.found.start + k] = l;
            self.calls.slots.push(Slot {
            self.calls.slots.truncate(c.first);
            self.calls.slots[c.first..][..c.len].to_vec(),
            self.calls.values.truncate(c.base);
            self.calls.values[c.base + c.index(x)] = Val::STAR;
            self.differ_for_words(pair).then(|| {
            self.hover_head(cx, e, prefix);
            self.look_up_what_is_known(s, c, c.len, &BitSet::NONE)?;
            self.look_up_what_is_known(s, c, p + 1, &late)?;
            self.m
            self.m.blanks_made()[0],
            self.m.terms.mentions(ty, 0, s.cx.index(first) + 1)
            self.make_levels(c, levels);
            self.matches.heads_a_check(self.tree, h);
            self.meet_goal(s, c, goal, met, true)?;
            self.meet_result(s, c, goal)?;
            self.note_places([p, c.len], self.slot(c, p).dom, &mut c.named);
            self.note_the_domain(s, c, p);
            self.note_the_goal(s.cx, e, dom);
            self.slot_is(c, k - c.first, At::Omitted(it.name));
            self.told.found.len(),
            self.told.level_lists.push((c.head_at, all.collect()));
            self.told.level_lists.truncate(lists);
            self.told.met = None;
            self.told.met = Some(s.at);
            self.told.written.push((named, cx, at, what, steps));
            short: matches!(p.head, Head::Const(Const::Short(_), ..)),
            skeleton = after;
            skeleton = after;
            slot.is = match (slot.is, slot.was.take()) {
            slots: self.slots,
            solved,
            Some(_) => BlankOrigin::Field {
            Some(_) => el.lands_elsewhere((cx, at), head, [ty, goal], reason),
            Some(arg) => Some((
            Some(goal) if *met != Met::Yes => self.meet_goal(s, c, goal, met, false),
            Some(Kind::Pi) => {
            Some(Kind::Sub) => true,
            Some(Leading::Blocks(n) | Leading::Stated(_, n)) => n as usize,
            Some(Leading::ParamsOf(ty)) => self.m.params(ty).len(),
            Some(Leading::Passed(all) | Leading::Shown(all)) => self.m.parts(all).len(),
            stale: false,
            stand_ins: (Vec::new(), BitSet::NONE),
            states: match p.head {
            tells: 0,
            terms,
            terms: self.terms,
            Text::App(h, args) => (h, args),
            Text::Section(_, places) => places.len(),
            true => f.tm,
            ty: self.show(s.cx, ty),
            unknown: BitSet::NONE,
            unreachable!()
            values: self.values,
            View::Record(r, ..) => Some(self.m.record(r))
            View::RecTy(labels, []) => Some(labels),
            walked: None,
            want,
            which = c.open.clone();
            {
            {
            {
            {
            |el: &mut El<'_, '_>, cx, it, goal: Goal| el.meet_or(cx, at, it, goal.ty, refuse);
            || !matches!(prefix.head, Head::Term(it, _) if !self.states_its_type(cx, it.tm));
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if late.has(p) && !matches!(is, At::Said(_))
            } else if let Some(x) = self.unknown_in(c, p, dom).last() {
            } else if self.open_levels(c, dom).is_empty() {
            } else {
            } else {
            })
            });
            });
            },
            },
            },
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
            };
            };
            };
            };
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
        &mut self,
        &mut self,
        &mut self,
        (
        (!c.is_named(p) && self.holds_a_call(e)).then_some(())?;
        (!self.lacks(c, p, dom)).then_some(())?;
        (0..c.len).try_for_each(|p| self.settle_place(s, c, p))?;
        (c.con).is_some_and(|con| p < self.m.con_of(con).1.params.len())
        (c.unknown, c.open) = known;
        (e, moves): (TmId, u32),
        (mut skeleton, applied): (u32, Option<(Shown, Shown)>),
        (out, head): (Out, Thing),
        (self.calls.reads_anew, self.calls.told_anew) = (false, Some(no.at));
        (self.m.open_in(dom) == Open::Terms).then_some(false)
        (unknown, found, blanks): BeforeAMatch,
        (v.neutral() && !matches!(self.m.node(dom), Node::Type(_) | Node::Pi(..))).then_some(())?;
        )
        );
        .at(at)
        .at(at))
        // (a head that states no type may come to compute, and then the kernel does not check the arguments where they stand;
        // (a large function that was found stays applied, in whichever order its kin are found)
        // (no form turns on a level: one that has had its unknown gets no other, and is not told of again)
        // (text is read again once on the way out, and not while it is read again)
        // (this question may solve them)
        // (what the question has solved stays so)
        // a constructor's fields and a section's operands are all read before an instance whose type they tell is looked up
        // and at its data type it reads them in turn, as `chain` does
        // arguments that gave way, for a blank and for a place, with the counts at which they did
        // nothing behind a face is read before it holds
        // where each part is read nothing is left to the kernel anyway)
        [f, stated]: [Val; 2],
        all: Levels::NONE,
        ask: impl FnOnce(&mut Self, Val) -> T,
        At::Instance(name)
        At::Omitted(name)
        bounded: false,
        c.open = c.open.less(&levels);
        c.stand_ins = (all, levels);
        c.stand_ins = kept;
        c.unknown = BitSet::first(c.len);
        c: &Call,
        c: &mut Call,
        c: &mut Call,
        c: &mut Call,
        c: &mut Call,
        c: &mut Call,
        c: &mut Call,
        c: &mut Call,
        Call {
        cod: Tm,
        con: Option<ConId>,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        dead
        dead.retain(|&l| self.m.entry_at(cx.k, l) == Entry::Var);
        dead.sort_unstable();
        derived: false,
        done.inspect(|_| self.hover(cx, || Noted::Used(spine.head)))
        e: TmId,
        e: TmId,
        e: TmId,
        else {
        end: End,
        end: End,
        Err(ExpectedFunctionType::AppliedAtNoFunctionType {
        f: Val,
        f: Val,
        false
        for &(k, it, _) in given.iter().filter(|it| !it.1.instance) {
        for &(q, b) in &all {
        for &(q, b) in &all {
        for k in made.iter() {
        for k in which.iter() {
        for nth in 1..=arity {
        for p in 0..c.len {
        for p in 0..c.len {
        for p in 0..c.len {
        for p in 0..c.len {
        for p in 0..self.how_many(leading).min(c.len) {
        for p in 1..c.len {
        for p in c.instances.clone().iter().take_while(|&p| p < upto) {
        for p in FIRST_BLANK + from..FIRST_BLANK + to {
        for q in told {
        for x in known.0.less(&c.unknown).iter() {
        found
        given.first()?;
        given.into_iter().find_map(|(k, it, e)| {
        gives: &mut Gives,
        gives: &mut Gives,
        gives: &mut Gives,
        gives: Gives,
        goal: Option<Goal>,
        if !c.open.is_empty() || c.left_out.1 {
        if !dead.is_empty() {
        if !differs {
        if !fits {
        if !matches!(self.tree[h], Text::Global(..) | Text::FromOutside(_)) {
        if !matches!(terms.node(c.cod), Node::Pi(..)) {
        if !s.want {
        if !self.lacks(c, p, slot.dom) {
        if !self.wording || !matches!(self.tree[self.head_and_args(e).0], Text::Con(_)) {
        if !self.wording || !matches!(self.tree[self.head_and_args(e).0], Text::Con(_)) {
        if *met == Met::No {
        if c.instances.is_empty() {
        if c.left_out.1 && c.open.is_empty() && self.tells() {
        if c.levels.bounded && !which.is_empty() {
        if dead.is_empty() {
        if f == Val::INTERVAL {
        if given < arity {
        if it.1 == goal.ty {
        if let (Some(it), _) = self.place(prefix.skeleton)
        if let At::Done(_) | At::Found = is {
        if let End::Check(_) = end {
        if let Head::Const(Const::Data(d, _), .., leading) = prefix.head {
        if let Some((lists, left_out)) = told {
        if let Some(b) = self.m.blocker(f) {
        if let Some(goal) = early.filter(|_| left && *met != Met::Yes) {
        if let Some(Kind::Record | Kind::RecTy) = self.m.kind_of(dom)
        if let Some(was) = self.slot(c, p).was
        if let Text::Blank | Text::Proj(..) | Text::ProjN(..) = self.tree[h]
        if let Text::Con(_) | Text::OwnCon(..) = self.tree[h] {
        if let Text::Con(_) | Text::OwnCon(..) = self.tree[h] {
        if let Text::Proj(r, _) | Text::ProjN(r, ..) = self.tree[h] {
        if let Text::Sibling(d) = self.tree[h]
        if levels.left_out != 0 {
        if now && *met != Met::Yes {
        if p < c.blocks as usize {
        if s.want {
        if self.calls.reads_anew || self.calls.told_anew == Some(no.at) {
        if self.in_the_run(skeleton, name, !label.instance) {
        if self.is_con(c.head) {
        if self.lacks_a_place(c, p, dom) {
        if self.m.kind_of(f) == Some(Kind::Ext) {
        if self.m.kind_of(f) == Some(Kind::Sub) {
        if self.mode.asked.goals
        if self.mode.asked.goals && !self.lacks(c, p, slot.dom) {
        label: ArgLabel,
        late: &BitSet,
        leading: Option<Leading>,
        left_out: 0,
        let (args, values) = (s.terms..self.calls.terms.len(), c.base..c.base + c.len);
        let (at, on) = (self.tree.at(e), self.m.blocker(f));
        let (con, head) = (c.con.filter(|_| !c.short), c.head);
        let (cx, mut around) = (s.cx, self.operator_sees_them(s, prefix.head));
        let (cx, next) = (s.cx, self.next_given(*gives));
        let (cx, terms) = (s.cx, self.m.terms);
        let (cx, terms, mut dead) = (s.cx, self.m.terms, self.later_binders(s, text));
        let (e, at, head) = (s.e, s.at, c.head);
        let (given, cx) = ((gives.text.len() + gives.more.len()) as u32, s.cx);
        let (h, mut text) = self.head_and_args(e);
        let (h, mut text) = self.head_and_args(e);
        let (h, text) = self.head_and_args(e);
        let (head, binder) = (c.head, Thing::Implicit(sym(name)));
        let (Head::Term(_, ty), Some(&(Give::Text(e), _))) = (head, text) else {
        let (known, from) = ((c.unknown.clone(), c.open.clone()), self.m.blanks_made()[1]);
        let (len, cod) = (c.len, c.cod);
        let (mut all, mut levels) = std::mem::take(&mut c.stand_ins);
        let (mut filling, mut last) = (false, false);
        let (mut free_from, mut least, mut gave_way) = (0, Needs::Early, BitSet::NONE);
        let (name, at) = (self.name(label.label.name), label.label.at);
        let (out, ty) = match slot.is {
        let (section, con) = (matches!(self.tree[e], Text::Section(..)), self.is_con(head));
        let (since, next) = (self.m.meter.steps(), self.m.blanks_made()[0]);
        let (terms, at, levels) = (marks.2, self.tree.at(e), calls.levels.len());
        let (tree, named) = (self.tree, self.m.variables_below(c.cod, c.len));
        let (unknown, slots) = (
        let at = next.map_or(s.at, |it| it.1);
        let before = recursive.then(|| self.open_before_a_call(cx, e)).flatten();
        let before = self.calls.levels.len();
        let before = self.wording.then(|| self.before_a_match(c));
        let calls = &self.calls;
        let checked = self.check(cx, e, goal);
        let con = c.con.is_some() && !c.short;
        let cx = match slot.is {
        let cx = s.cx;
        let differs = !told.is_empty() && self.with_unknowns(cx, c, p, differs);
        let differs = |el: &mut Self, dom| el.differ_for_words(Pair::at(cx, None, dom, ty));
        let dom = self.read(c, p, dom);
        let dom = self.slot(c, p).dom;
        let dom = self.slot(c, p).dom;
        let dom = self.slot(c, p).dom;
        let dom = self.supplied(c, p, dom, &mut |el, c, q, ty| el.settle_at(s, c, q, ty))?;
        let dom = self.supplied(c, p, dom, &mut |el, c, q, ty| {
        let done = done.and_then(|it| stays(self).map(|()| it));
        let done = self.applied_to(&spine, prefix, gives);
        let early = goal.filter(|goal| !con && shows(self, goal.ty));
        let end = End::Check(Goal::wanted(ty));
        let explicit = |it: &&Arg| matches!(it.kind, ArgKind::Explicit(_));
        let f = if stays { found } else { self.m.open(f) };
        let f = match head {
        let f = self.valued(s.cx, f).val;
        let field = p.saturating_sub(params) as u32;
        let fits = self.fit(s.cx, c, p, slot.dom, ty);
        let found = ask(self, dom.expect("nothing is refused"));
        let found = self.calls.values[c.base..][..c.len].to_vec();
        let found = self.m.peek(f);
        let found = |x: usize| {
        let given = Thing::Label(label.label.name, label.instance);
        let given = Vec::from_iter(self.told.given_by_name.iter().filter(its).copied());
        let go = move |el: &mut El<'_, '_>, when| Ok(rest(el, end, when)?.out);
        let goal = if want {
        let hears = con || matches!(self.tree[s.e], Text::Section(..));
        let here = |it: &(Give, Place)| matches!(it.0, Give::Text(e) if e == text);
        let in_turn = con && goal.is_some();
        let it = self.apply(cx, e, prefix, Gives { text, more: &[] }, End::Synth, true)?;
        let it = self.whole_call(cx, e, End::Synth, want)?;
        let its = |it: &&(usize, Implicit, TmId)| {
        let keeps = matches!(s.end, End::Keep) && self.is_implicit(skeleton);
        let kept = std::mem::take(&mut c.stand_ins);
        let lacks = self.lacks(c, p, ty);
        let late = con.map_or(Late::Result, |_| Late::Types);
        let later = s.more.iter().position(here).map_or(0, |k| k + 1);
        let left = (0..c.len).any(|p| matches!(self.slot(c, p).is, At::Text(_)));
        let level = |it: &(Give, Place)| match it.0 {
        let live = self.m.restate(cx.k, &dead);
        let made = open.less(&c.open);
        let marks = (calls.values.len(), calls.slots.len(), calls.terms.len());
        let met = self.meets_goal(s.cx, s.at, c, ty, goal.ty);
        let more = &[][..];
        let mut applied = Out::term(self.mk(Node::ExtApp(out.tm, &tms)));
        let mut before = 0;
        let mut dead = Vec::from_iter(s.more[later..].iter().filter_map(level));
        let mut dims = Vec::new();
        let mut expected = Vec::new();
        let mut gave = [const { (BitSet::NONE, [0; 2]) }; 2];
        let mut lacks = self.unknown_in(c, k, t);
        let mut late = BitSet::NONE;
        let mut meet =
        let mut met = Met::No;
        let mut open = BitSet::NONE;
        let mut prefix = self.head(cx, h, &mut text, true)?;
        let mut sees = BitSet::NONE;
        let named = (self.m.blanks_made()[0] > next).then_some(next);
        let named = self.unknown_in(c, c.len, c.cod);
        let no = self.refusal_of(trial, checked.err().filter(blames_the_text), no);
        let Node::Ext(arity, ..) = self.m.terms.node(self.m.text_in(f)) else {
        let now = |el: &Self, c: &Call, lacks| [c.tells, if lacks { 0 } else { el.m.moves() }];
        let open = c.open.clone();
        let origin = self.of_an_omitted(c, name);
        let out = if want { self.valued(cx, out) } else { out };
        let out = match (slot.is, sort) {
        let out = self.wait(cx, ty, at, Until::Head(f), Speaks::Refuses, go)?;
        let params = c.con.map_or(0, |con| self.m.con_of(con).1.params.len());
        let pi = |ty, q: usize| {
        let places = match self.tree[s.e] {
        let prefix = self.head(cx, h, &mut text, want)?;
        let read = |q| matches!(self.slot(c, q).is, At::Omitted(_) | At::Done(_) | At::Found);
        let recursive =
        let refuse = |el: &mut Self, reason| match con {
        let refuse = |wants, binds, reason| match (con, section) {
        let run = self.m.run_of(&Vec::from_iter(dims.iter().map(|r| r.val)));
        let s = &Spine { cx, ..*s };
        let shows = |el: &mut Self, ty| {
        let silent = self.how_many(leading);
        let since = std::mem::replace(&mut c.unknown, unknown);
        let skeleton = 0;
        let slot = self.slot(c, p);
        let slot = self.slot(c, p);
        let Slot {
        let Slot { is, dom, .. } = self.slot(c, p);
        let Slot { is, dom, .. } = self.slot(c, p);
        let solved = self.m.moves() != moves;
        let Some((give, _)) = next else {
        let sort = match self.m.terms.node(slot.dom) {
        let spine = Spine {
        let stated = match prefix.head {
        let states = self.each_part_is_read()
        let stays = found.tag() == Tag::Cell
        let stays = |el: &mut Self| before.map_or(Ok(()), |it| el.no_subject_has_left(cx, e, it));
        let steps = self.m.meter.steps() - since;
        let still = std::mem::replace(&mut c.unknown, unknown);
        let t = self.quote_or_name(cx, v, ty, at);
        let terms = self.m.terms;
        let terms = self.m.terms;
        let text = s.more.iter().find(|it| matches!(it.0, Give::Text(_)));
        let tm = match follows {
        let tms = Vec::from_iter(dims.iter().map(|r| r.tm));
        let to = self.m.blanks_made()[1];
        let told = (!levels.is_empty()).then_some((self.told.level_lists.len(), c.left_out.1));
        let told = Vec::from_iter(unknown.less(&c.unknown).iter().map(|x| c.index(x)));
        let trial = self.begin_trial();
        let ty = (p..c.len).rev().fold(c.cod, pi);
        let ty = match end {
        let ty = match lacks {
        let ty = self.m.open(ty);
        let ty = self.read(c, p, dom);
        let ty = self.supplied(c, len, cod, &mut |el, c, q, ty| el.settle_at(s, c, q, ty))?;
        let unknown: Make = &mut |el, c, q, ty| {
        let val = self.m.apps(f, self.calls.values[values].iter().copied());
        let values = self.calls.values[c.base..][..c.len].to_vec();
        let values = Vec::from_iter(told.iter().map(|&q| self.value_at(c, q)));
        let want = s.reads || c.is_named(p);
        let written = self.tree[gives.text].iter().filter(explicit).count();
        let zero = self.m.level_nat(0);
        levels: LevelArgs,
        loop {
        match c.con {
        match give {
        match goal {
        match leading {
        match s.end {
        match self.m.kind_of(f) {
        match self.m.node(dom) {
        match self.m.view(ty) {
        match self.supplied(c, p, dom, &mut |el, c, q, ty| el.settle_at(s, c, q, ty)) {
        match self.tree[e] {
        match self.tree[gives.text].first() {
        matches!(head, Thing::Item(g) if matches!(self.looks.row(g).kernel, Kernel::Con(_)))
        met.map_err(|no| self.given_otherwise(s, c, goal.ty).unwrap_or(no))?;
        met: &mut Met,
        named.iter().any(found) || !self.open_levels(c, c.cod).is_empty()
        no
        no.within(InACall {
        no: Finding,
        no: Finding,
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok((it.out, it.ty))
        Ok(Applied { out, ty, skeleton })
        Ok(Head::Term(applied, self.m.family(f, run)))
        Ok(last && !matches!(s.end, End::More))
        Ok(met == Met::Yes)
        Ok(self.read(c, k, t))
        Ok(self.valued(cx, it.out))
        Ok(self.whole_call(cx, e, End::Check(goal), goal.want)?.out)
        Out { tm, val }
        out: Out,
        p: &Prefix,
        p: usize,
        p: usize,
        p: usize,
        p: usize,
        prefix: &mut Prefix,
        prefix: Prefix,
        rest: impl FnOnce(&mut El<'_, '_>, End, When) -> Res<Applied> + 'static,
        s: &Spine,
        s: &Spine,
        s: &Spine,
        s: &Spine,
        s: &Spine,
        s: &Spine,
        s: &Spine,
        scope: Scope,
        sees
        self.apply(cx, e, prefix, Gives { text, more }, end, want)
        self.blank(cx, dom, at, origin, Role::Free).1
        self.calls.levels.truncate(levels);
        self.calls.reads_anew = true;
        self.calls.slots.truncate(marks.1);
        self.calls.slots[c.first..][..c.len].copy_from_slice(&slots);
        self.calls.terms.truncate(marks.2);
        self.calls.values.resize(c.base + c.len, Val::STAR);
        self.calls.values.truncate(c.base);
        self.calls.values.truncate(marks.0);
        self.calls.values[c.base..][..c.len].copy_from_slice(&values);
        self.fit(s.cx, c, c.len, c.cod, goal);
        self.guarded(cx, goal.ty, at, |el| {
        self.hover_head(cx, e, prefix);
        self.hover_head(cx, e, prefix);
        self.in_written_order(s, c, goal, &mut met)?;
        self.is_implicit(skeleton)
        self.know(c, p, out.val);
        self.know(c, p, out.val);
        self.later_binders(s, e).first().is_some_and(|&first| {
        self.lay_leading(s.cx, c, leading)?;
        self.levels.clear();
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.meter.walk(all.len() as u64);
        self.m.meter.walk(c.instances.words() as u64 / 8);
        self.make_all_levels(c);
        self.make_levels(c, c.open.clone());
        self.mark_read(e);
        self.note_places([c.len; 2], c.cod, &mut c.named);
        self.now.around += 1;
        self.now.around -= 1;
        self.place(skeleton).0.is_some()
        self.same(Site::new(cx, at, late), None, [ty, goal], c.states, refuse)
        self.settle_at(s, c, p, dom)
        self.slot_is(c, p, At::Done(out.tm));
        self.slot_is(c, p, At::Done(out.tm));
        self.slots.clear();
        self.terms.clear();
        self.told.found.truncate(found);
        self.told.matched = match slot.is {
        self.told.matched = None;
        self.told.solved_at.retain(|&b, _| b < blanks);
        self.values.clear();
        self.with_values(cx, live)
        skeleton != 0 && !keeps && {
        skeleton: &mut u32,
        State {
        t
        Thing::Implicit(sym(name))
        Thing::Instance(sym(name))
        ty: Val,
        TypeMismatch::NoImplicitArgumentOfThatName {
        upto: usize,
        want: bool,
        while all.pop_if(|it| c.is_known(it.0)).is_some() {}
        while before != c.known && *met != Met::Yes && self.seeks(c) {
        while let (Some(it), after) = self.place(skeleton) {
        while let (Some(it), after) = self.place(skeleton) {
        while let Node::Pi(dom, cod) = terms.node(c.cod) {
        while let Node::Pi(dom, cod) = terms.node(ty)
        while let Some(first) = lacks.last() {
        {
        {
        {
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
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = self.slot(c, p)
        } else {
        })
        })
        })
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
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    ) -> Call {
    ) -> Finding {
    ) -> Finding {
    ) -> Finding {
    ) -> Res {
    ) -> Res {
    ) -> Res<Applied> {
    ) -> Res<Applied> {
    ) -> Res<bool> {
    ) -> Res<Head> {
    ) -> Res<Option<Applied>> {
    ) -> T {
    ) {
    /// `as_if_checked` for a constructor that is refused before its type meets the domain at place `p`.
    /// `late`: those that wait for what the types say.
    /// `which`: some of those that are open.
    /// A call in the argument would have to wait for what its domain leaves open. `true`: for a place.
    /// a constant with its closed type
    /// A constructor that has stated another type than its place has is refused as its check refuses it.
    /// A name, an application or a projection, synthesized.
    /// A name, an application or a projection.
    /// a point constructor that is short of fields, for which the last variables stand in its term
    /// a point constructor, as the function of its type's parameters and its fields
    /// A question about the domain at place `p`, with unknowns for what it lacks. They are made once for the call, and given up
    /// a term and its type
    /// a term in hand and its type
    /// A term in hand meets the domain as a written variable does.
    /// A text that is no binder sort, subtype or partial type.
    /// An argument that states its type, and chooses nothing, is inferred and matched, so that no blank is made for what its domain lacks.
    /// An element of a cube at all its dimensions.
    /// an explicit argument follows: what stands before its place is put in
    /// An implicit place stands right behind the proofs with which the type begins.
    /// between questions; one whose place has become known stands for its value in the types of the others. A question that may
    /// By the head's type as it is written: what is left out sees them, and so does an argument whose domain names what does. `around`: what
    /// Every place gets its term, and its value if that is wanted. `true`: the result has met the goal.
    /// For words: nothing is read off a type that differs from the domain whatever its unknown places hold.
    /// for words: text is being read again
    /// For words: the first argument given by name for which the goal shows another term.
    /// From left to right. The goal is met before the first argument that needs it, or last.
    /// Gives the written arguments their places, as far as the text shows its binders. `true`: the spine ends here.
    /// How many places lead.
    /// it states its type
    /// it states its type, but for what the expected type is to tell
    /// it was matched, and the match could not tell
    /// of each call, whether it will ask for its expected type
    /// so many parameters of the blocks around
    /// solve them, or that is asked in a trial of its own, takes the call's away first.
    /// Something is to be applied whose type `f` is no Π. None: the prefix has moved on.
    /// the arguments' values are wanted
    /// The goal of an argument that is inferred, for a host that asks; no other text is read for it.
    /// The head at the arguments so far. `follows`: the term stays the bare head, and the arguments wait in `calls.terms`.
    /// the implicit places at the end stay
    /// the implicit places from here on
    /// The levels of the binders that a section or a short constructor takes after this text.
    /// The line of a `tcoe`: synthesized, with no implicit index put in at its end.
    /// The neutral value at this place is of a record type that has no field, as it stands.
    /// the note of its head, for hovers
    /// the parameters in this tuple; `Val::STAR` stands for one that is to be found
    /// the parameters of the type that a constructor states: so many of the blocks around, of so many in all
    /// the parameters of this data type
    /// the parts of texts that did not fit, and how much was known then
    /// the parts of this tuple, which a `use` line passes
    /// The place gets its term now, with blanks for what its domain lacks.
    /// the place of the refusal that last came of such a reading
    /// The places are laid out: which are named, and what leads.
    /// The prefix at these arguments. `e`: the whole application. `want`: its value is wanted; the prefix's own is at hand or can be had.
    /// The refusal of the argument `e`, with the call that it stands in.
    /// The rest of the spine waits for the type `f` of what it applies or projects.
    /// The result is matched with the goal. `now`: what the match leaves is compared at once.
    /// The result names a place or a level that a match may find.
    /// The result's one comparison with the expected type.
    /// The result, with blanks for what it lacks, against the goal.
    /// The state for another run, which keeps what has been allocated.
    /// the type names beside its own places does.
    /// The type of a section's operator names the binders that the section takes: reading it has left something out.
    /// The value of a text under the first `k` places, after `make` has had each place that it lacks, with its domain.
    /// the whole application
    /// what is given beside the text: of a section, its operands and the variables for its open places
    /// where the terms of the arguments begin
    /// Where written text is read: outside the later binders, but for those that its domain needs.
    /// With no argument left: an implicit place is next, perhaps behind proofs.
    at: Place,
    BitSet, ConId, DataId, DefId, Entry, Kind, Labels, Lenv, Level, Levels, Name, Node, Open,
    BlankOrigin, ExpectedFunctionType, ImplicitRequired, Shown, Thing, TypeMismatch,
    Blocks(u32),
    ByItsGoal,
    Check(Goal),
    Con(ConId),
    Const(Const, Tm, LevelArgs, Leading),
    cx: Cx,
    Data(DataId, u32),
    Def(DefId),
    e: TmId,
    end: End,
    fn applied_to(&mut self, s: &Spine, mut prefix: Prefix, mut gives: Gives) -> Res<Applied> {
    fn as_if_checked(&mut self, cx: Cx, e: TmId, goal: Goal, no: Finding) -> Finding {
    fn as_if_checked_at(
    fn at_dimensions(
    fn before_a_match(&self, c: &Call) -> BeforeAMatch {
    fn built(&mut self, s: &Spine, c: &mut Call, head: Head, follows: bool) -> Out {
    fn ended(&mut self, s: &Spine, out: Out, ty: Val, skeleton: u32) -> Res<Applied> {
    fn fill_places(&mut self, s: &Spine, c: &mut Call, goal: Option<Goal>) -> Res<bool> {
    fn given_otherwise(&mut self, s: &Spine, c: &mut Call, goal: Val) -> Option<Finding> {
    fn gives_way(&mut self, c: &mut Call, p: usize) -> Option<bool> {
    fn have(&mut self, s: &Spine, c: &Call, p: usize, it: (Out, Val), goal: Goal) -> Res<Out> {
    fn in_the_run(&self, mut skeleton: u32, name: Name, instance: bool) -> bool {
    fn in_written_order(
    fn is_con(&self, head: Thing) -> bool {
    fn is_implicit(&self, skeleton: u32) -> bool {
    fn is_param(&mut self, c: &Call, p: usize) -> bool {
    fn is_partial_or_sub(&mut self, f: Val) -> bool {
    fn later_binders(&mut self, s: &Spine, text: TmId) -> Vec<u32> {
    fn lay(
    fn look_up_what_is_known(
    fn make_levels(&mut self, c: &mut Call, mut which: BitSet) {
    fn meet_goal(&mut self, s: &Spine, c: &mut Call, goal: Goal, met: &mut Met, now: bool) -> Res {
    fn meet_result(&mut self, s: &Spine, c: &mut Call, goal: Goal) -> Res {
    fn meets_goal(&mut self, cx: Cx, at: Place, c: &Call, ty: Val, goal: Val) -> Res {
    fn names_no_place(
    fn next_given(&self, gives: Gives) -> Option<(Give, Place)> {
    fn no_field(&mut self, c: &mut Call, p: usize, v: Val) -> Option<Labels> {
    fn no_function(
    fn not_by_a_type_that_differs(
    fn note_the_domain(&mut self, s: &Spine, c: &mut Call, p: usize) {
    fn omitted(&mut self, cx: Cx, c: &Call, dom: Val, at: Place, name: Name) -> Out {
    fn operator_sees_them(&mut self, s: &Spine, head: Head) -> bool {
    fn outside_binders(&mut self, s: &Spine, text: TmId, dom: Val) -> Cx {
    fn owes_a_place(&mut self, s: &Spine, ty: Val, skeleton: u32) -> bool {
    fn read_argument(&mut self, s: &Spine, c: &mut Call, p: usize) -> Res {
    fn rest_waits(
    fn see_later_binders(&mut self, c: &Call, around: bool) -> BitSet {
    fn seeks(&mut self, c: &Call) -> bool {
    fn settle_at(&mut self, s: &Spine, c: &mut Call, p: usize, dom: Val) -> Res {
    fn settle_place(&mut self, s: &Spine, c: &mut Call, p: usize) -> Res {
    fn what_was_found(&mut self, cx: Cx, c: &Call, p: usize, [v, ty]: [Val; 2], at: Place) -> Tm {
    fn within_the_call(
    Have(Out, Val),
    head: u32,
    if instance {
    if instance {
    Keep,
    Levels,
    More,
    more: &'g [(Give, Place)],
    Named(ArgLabel, TmId),
    No,
    No,
    ParamsOf(Val),
    Passed(Val),
    PathCon(ConId),
    pub ahead: Vec<Option<bool>>,
    pub at: Place,
    pub cons: crate::con::State,
    pub const NONE: LevelArgs = LevelArgs {
    pub fn again(mut self) -> State {
    pub fn apply(
    pub fn behind_proofs(&self, mut ty: Tm, mut skeleton: u32) -> bool {
    pub fn call(
    pub fn check_spine(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
    pub fn head_and_args(&self, e: TmId) -> (TmId, List<Arg>) {
    pub fn how_many(&self, leading: Option<Leading>) -> usize {
    pub fn is_plain(&self, dom: Tm) -> bool {
    pub fn lay_leading(&mut self, cx: Cx, c: &mut Call, leading: Option<Leading>) -> Res {
    pub fn line_of_a_tcoe(&mut self, cx: Cx, e: TmId) -> Res<Out> {
    pub fn make_all_levels(&mut self, c: &mut Call) {
    pub fn of_an_omitted(&mut self, c: &Call, name: Name) -> BlankOrigin {
    pub fn supplied(&mut self, c: &mut Call, k: usize, t: Tm, make: Make) -> Res<Val> {
    pub fn synth_spine(&mut self, cx: Cx, e: TmId, want: bool) -> Res<(Out, Val)> {
    pub fn whole_call(&mut self, cx: Cx, e: TmId, end: End, want: bool) -> Res<Applied> {
    pub fn with_unknowns<T>(
    pub head: Head,
    pub heads: crate::head::State,
    pub holds_a_call: Vec<Option<bool>>,
    pub levels: Vec<Level>,
    pub levels_in: Map<Tm, BitSet>,
    pub met_again: usize,
    pub missed: Map<([usize; 2], u32, Tm, Val, bool), [u32; 4]>,
    pub more: &'g [(Give, Place)],
    pub most_missed: usize,
    pub out: Out,
    pub skeleton: u32,
    pub skeleton: u32,
    pub slots: Vec<Slot>,
    pub text: List<Arg>,
    pub thing: Thing,
    pub ty: Val,
    pub values: Vec<Val>,
    reads: bool,
    reads_anew: bool,
    RecId, Scope, Tag, Tm, Val, View,
    Record(RecId),
    Short(ConId),
    Shown(Val),
    Stated(u32, u32),
    Synth,
    Term(Out, Val),
    terms: usize,
    terms: Vec<Tm>,
    Text(TmId),
    told_anew: Option<Place>,
    Tried,
    want: bool,
    Yes,
    Yes,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Names and applications; implicit and level arguments (s4 §4.2, §4.5, §4.11).
/// How a spine ends.
/// How far an argument can do without its domain.
/// The arguments that are left: those of the text, then others. Each has the place of the application up to it.
/// The places that were unknown, and how much had been noted for words.
/// What a spine has come to.
/// What gives a place its value.
/// What is applied so far.
/// What the first places of a constant's telescope hold, which no text writes.
/// Whether the result has met the goal.
enum Met {
fn omitted(name: Name, instance: bool) -> At {
impl El<'_, '_> {
impl LevelArgs {
impl State {
pub enum Const {
pub enum End {
pub enum Give {
pub enum Head {
pub enum Infers {
pub enum Leading {
pub fn binder(name: Name, instance: bool) -> Thing {
pub struct Applied {
pub struct Gives<'g> {
pub struct Prefix {
pub struct State {
pub type Make<'a> = &'a mut dyn FnMut(&mut El<'_, '_>, &mut Call, usize, Val) -> Res;
struct Spine<'g> {
type BeforeAMatch = (BitSet, usize, u32);
use antt_tree::finding::parts::{BinderSort, InACall, NoDimension};
use antt_tree::finding::{
use antt_tree::made::Shows;
use antt_tree::rows::Kernel;
use antt_tree::syntax::{Arg, ArgKind, ArgLabel, List, Tm as Text, TmId};
use antt_tree::{Finding, Place};
use antt_values::cube::FIELDS;
use antt_values::hash::Map;
use antt_values::hold::Held;
use antt_values::level::FIRST_BLANK;
use antt_values::{
use crate::ahead::Needs;
use crate::drive::{blames_the_text, emptied};
use crate::fit::{At, Call, LevelArgs, Slot};
use crate::hover::{self, Noted};
use crate::rules::of_a_term;
use crate::skeleton::Implicit;
use crate::told::{blank, sym};
use crate::unify::Pair;
use crate::wait::{Late, On, Role, Site, Speaks, Until, When};
use crate::{Cx, El, Goal, Out, Res};
}
}
}
}
}
}
}
}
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
