























































































                                    st.m.out_s(v)
                                    v
                                if let Form::Sub(..) = st.m.view(ty) {
                                let ty = cx.local(st, *x)?.1;
                                let ty = st.head_form(ty);
                                let ty = st.m.type_of(it);
                                matches!(view(st, ty), View::IType | View::Flex(..))
                                }
                                } else {
                            (may, _) => may != Some(false),
                            (None, Tm::Dim(crate::ast::Dim::Var(x)) | Tm::Head(Head::Local(x))) => {
                            _ => v,
                            a_cube_and_lines,
                            actual: ShownTerm::of(&act),
                            expected: ShownTerm::of(&exp),
                            it if it.neutral() => {
                            it if matches!(st.m.view(it), Form::InS(_)) => st.m.out_s(it),
                            quoted_so_far: !so_far.is_empty(),
                            reason,
                            }
                            }
                        " — a `use` line gives the levels of its module; to give them yourself, write `{} {}`",
                        " — to give `{name}` a list here, put the call in parentheses, `({name} …)`"
                        && !matches!(view_unless_defined(st, dom), View::PrfType(_)) =>
                        (expected_name.as_deref()).map(|data| self.named_in(outer_cx, data));
                        (st.quote_clause(cx.k.q(), &it.0), cx.with_kernel(k))
                        .count();
                        .filter(|p| p.is_none())
                        .finds(span, |reason| type_mismatch::Finding::OfATerm {
                        .iter()
                        .name
                        .name
                        .row(*c)
                        .seen
                        .telescope
                        .to_string()
                        .to_string()
                        all.push(self.terms().name(name));
                        arguments,
                        break;
                        crate::names::braces("…")
                        cx = cx.bind_id(st, name, self.binder_id(tok), Val::INTERVAL);
                        data_type,
                        FaceIs::Itself => v,
                        FaceIs::OfASubtype => match st.head_in_a_share(v) {
                        FaceIs::Partial => st.m.app(v, Val::STAR),
                        false => (self.name(tok), self.name(tok)),
                        false => written.next().expect("counted"),
                        head: self.named_bare(hname, None),
                        is.push(self.last_entry(&cx, st));
                        let (tok, anon) = token(b)?;
                        let Arg::Explicit(e) = argument else { continue };
                        let family = st.dims(node, &[end]);
                        let family = view(st, family);
                        let name = if anon { self.anon() } else { self.name(tok) };
                        n += 1;
                        over &= !match (self.may_be_a_dimension(*e), self.ast.get(*e)) {
                        refl_at_a_path,
                        refusal.with_sides_as_data(Some(exp.clone()), Some(act.clone()))
                        refusal.with_sides_that_part_further_on(exp.clone(), act.clone(), further)
                        return false;
                        return None;
                        return None;
                        self.whole_name_said(whole),
                        takes_no_argument(st, &family)
                        true => "◌",
                        true => (self.anon(), pi_name),
                        View::IType | View::CofType | View::PrfType(_)
                        view_unless_defined(st, dom),
                        });
                        },
                        };
                    && (whole.start..whole.end).contains(&at.start));
                    && cs.len() == 1
                    && matches!(self.ast.get(a), Tm::Lam(..))
                    && self.con_function_formable(cs[0]))
                    (elims.iter()).find_map(|&it| self.given_to_a_hypothesis(e, it, refusal))
                    (k, at) = (k + 1, at + 1);
                    (None, Some(b)) => ast.span(b).start < parts.last()?.start,
                    (SideIs::OfTheConstructor, &m),
                    (SideIs::OfTheExpectedType, &t),
                    (Some(a), _) => ast.span(a).start < parts.first()?.start,
                    (ty, given) = (st.inst(cod, x), given + 1);
                    ) || st.names_its_variable(cod)
                    ));
                    ));
                    ..
                    ..
                    .collect();
                    .filter(|l| !variables.contains(l))?;
                    .flat_map(|word| antt_text::atoms::atoms(word))
                    .flatten()
                    .iter()
                    .map(|how| how.or(How::UNKNOWN)),
                    .take(nparams)
                    .then(|| self.opened_field(cx, st, of, k, span))
                    .var_lvl(frame.argument()?)
                    // (or a section's word, if it begins with an open place)
                    _ => return None,
                    _ if h != p => return None,
                    _ if h + 1 == p => false,
                    _ if h == p + 1 => true,
                    _ if levels.is_some() || universes => {
                    _ if words.first()?.starts_with(antt_text::atoms::HOLE) => true,
                    a_list = Some(format!(
                    actual: ShownTerm::of(&shown),
                    all.into_iter().map(named).collect()
                    all.push(label);
                    app: its,
                    applied = true;
                    args,
                    args,
                    args.first().copied().flatten(),
                    args.last().copied().flatten(),
                    beneath_binders: whole.is_some(),
                    Box::new(constructor_of_wrong_type::EndsIn {
                    break Tele::of(app.whole).labels(st);
                    break;
                    cod,
                    constructor: Box::new(self.named_so(&name, None)),
                    continue;
                    continue;
                    cur = *f;
                    cur = *f;
                    cx = cx.bind_unwritten(st, name, dom);
                    cx = cx.bind_written(st, name, self.binder_id(tok), shown, dom, None);
                    d.sorts[d.cons[cr.con as usize].sort as usize]
                    d.sorts[d.cons[cr.con as usize].sort as usize]
                    det[skip.min(det.len())..].to_vec(),
                    differs = Some(k);
                    dom,
                    e = *f;
                    e = *f;
                    expected: ShownTerm::of(&shown),
                    false => self.named_bare(gl.name, None),
                    false => self.parameters_passed(&sgl, &it.passes) as usize,
                    for (_, argument) in &more[at..] {
                    for b in dims {
                    further = &further[1..];
                    further = &further[arity..];
                    hint.then(shut.clone())
                    if args.iter().any(Option::is_none) || !self.con_function_formable(*c) {
                    if given < most
                    if let View::PrfType(_) = view_unless_defined(st, dom) {
                    if matches!(
                    if matches!(a, Arg::Explicit(_)) {
                    if self.may_project(cx, st, next, way, span) {
                    if self.toks.span(*tok) == refusal.span
                    if st.names_its_variable(cod) {
                    labels.push(terms.name_str(label).to_string());
                    left_over: over.map(|arguments| expected_function_type::LeftOver {
                    let (name, shown) = match anon {
                    let (tok, anon) = token(first)?;
                    let [c] = cs.as_slice() else { return false };
                    let arity = st.m.binds(node);
                    let data_type =
                    let dims = further.get(..arity)?;
                    let is = st.m.run_of(&is);
                    let mut is = Vec::with_capacity(arity);
                    let mut over = [Val::ZERO, Val::ONE].into_iter().all(|end| {
                    let name = self.written_at(whole);
                    let named = |(it, k): (Clause, _)| {
                    let nexp = self
                    let v = there.k.here(st, v);
                    let x = self.last_entry(&cx, st);
                    let x = self.last_entry(&cx, st);
                    match face.is {
                    met.push((to, Some((next, label))));
                    name.push_str(match (k % 2 == 0) == place_first {
                    name: pi_name,
                    None => refusal.with_sides(Some(exp.clone()), Some(act.clone())),
                    None => return true,
                    of
                    of = holder;
                    of: owners,
                    op: Head::Con(_),
                    op: Head::Con(cs),
                    op: Head::Con(cs), ..
                    op: Head::Con(cs), ..
                    open = open.or(Some(k));
                    reason,
                    reason,
                    record = Some(id);
                    refl_at_a_path,
                    return (Vec::new(), Vec::new());
                    return false;
                    return false;
                    return over.then(|| more.len() - at);
                    return self.at_a_missing_field(refusal, (c, part), k..=fields.len());
                    return Some((self.opened_field(cx, st, of, k, span)?, Err(&listed.way)));
                    return written < nexp;
                    self.con_candidates(part)[0],
                    self.con_written_explicit(part),
                    sides = sides.map(|side| st.m.app(side, x));
                    sides = sides.map(|side| st.m.ext_app(side, is, node));
                    Some(further) => {
                    Some(next) => of = next,
                    sort: built,
                    tele[skip.min(tele.len())..].to_vec(),
                    todo.extend(further.iter().rev());
                    todo.extend(self.opened_field(cx, st, of, k, span));
                    true => 0,
                    true => self.named_so(word, None),
                    ty = st.dims(node, &is);
                    ty = st.inst(cod, Val::STAR);
                    ty = st.inst(cod, x);
                    vec![(self.face_name(cx, st, face.cof), cx.clone())]
                    written += args.len();
                    written += matches!(a, Arg::Explicit(_)) as usize;
                    written += matches!(a, Arg::Explicit(_)) as usize;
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
                    })
                    }),
                    });
                    });
                    };
                    };
                !data.con(c).kinds.iter().any(a_function)
                " — `{h}` is a variable: give it `{shown}` as an explicit argument (bind `{shown}` in this case's λ, and pass that name)"
                " — `{h}` is a variable: give it `{shown}` as an explicit argument, as in `{h}{earlier} _ …`"
                " — a projection takes the name right before it: to project from the call, write `({before}{name}).{label}`"
                " — if another type's constructor is meant, write {others}"
                " — the call{of} is already a path here (a proof of an equation is one), and a path takes a dimension next: this argument may be one too many, or a dimension may be missing before it"
                " — to project from its result, put the call in brackets: `({name} …).{label}`"
                ": an argument after an extra one stands at the wrong place, so an extra one may be this argument or one before it",
                "write `{data}.{}` for the one that `{data}` has",
                && !before.trim_end().ends_with('(')
                && args.is_empty()
                && evidence.is_none_or(|head| crate::report::a_print_shows(text, head))
                && let crate::scope::GlobalKind::Tactic(shapes, _) = self.seen.row(*tactic).kind
                && let Some(before) = self.src.get(..whole.start as usize)
                && self.span(e) != whole
                && shapes.len() > 1
                (
                (d.cons.iter()).any(|c| c.sort == sort.sort && bare(&c.name) == bare(&name))
                (self.data_read(con.data)).is_some_and(|d| &*d.sorts[0].name == "Prim.Id")
                (Some(*g), written.rsplit('.').next().unwrap_or(written))
                (tele, det)
                (tele, det)
                (ty, carried.chain([PFace { cof, val, is, call }]).collect())
                )
                ) {
                );
                ..
                .and_then(|it| super::read_back_to_show_at(&there.k, st, ty, it, lets.as_ref()));
                .data_read(cref.data)
                .filter(|b| b.ends_with('.') && !in_a_comment(b))
                .in_a_share(|st| st.through_the_numbered(face.val))
                .is_some_and(|decl| super::has_a_constructor_named(decl, s.sort, name)),
                .is_some_and(|d| d.con(cref).dims == 0)
                .is_some_and(|line| line.contains("--"))
                .is_some_and(|printed| printed.glued.len() > crate::report::BY_SHAPE.width);
                .next()
                .or(hint);
                .or_else(|| self.a_call_is_applied(e, refusal))
                .or_else(|| {
                .then(|| self.terms().name_str(name).to_string())
                .then_some(a);
                .unwrap_or(face.val);
                // (a path whose family takes no argument at either end takes a dimension alone)
                // (a record's `open` line gives that name to a field further down)
                // (a section is one word, `⊗◌`, which holds its parts and its open places: it is cut into its parts)
                // (a statement of a `do` block, whose operator is not written)
                // (beneath peeled binders: the data type is the one that the expected type ends in, named when it is known)
                // (the module before the first part stands before the whole name)
                // parts and places alternate. With as many of the one as of the other, an operand that is written says which comes first
                [
                ],
                _ => (label, None),
                _ => break,
                _ => None,
                _ => None,
                _ => None,
                _ => None,
                _ => return ("?".to_string(), self.span(e)),
                _ => return false,
                _ => return false,
                _ => return false,
                _ => return n,
                _ => return None,
                _ => return None,
                _ => return None,
                _ => return Vec::new(),
                _ => {}
                all.push((clause, there, PFace { val, call, ..face }));
                as_data: (!says_nothing).then(|| ShownTerm::of(&as_data)),
                asked: None,
                asked: None,
                asked: None,
                binders.first(),
                break;
                break;
                Compared::Indices,
                constructor: Box::new(constructor.clone()),
                constructor: Box::new(self.named_so(&name, None)),
                constructor_of_wrong_type::Finding::AtNoDataType {
                crate::ast::Pat::Hyp(_, h) if self.binder_id(*h) == *x => Some((case, *h)),
                crate::names::shown(&bare(&name))
                cx.show_goal(st, el, Some(shown_ty), faces, span)
                cx2 = cx2.bind_hidden(st, name, dom);
                else {
                ends_in: whole.map(|_| {
                expected: ShownTerm::of(&shown),
                expected: ShownTerm::of(&x),
                expected_function_type::Finding::AppliedAtNoFunctionType {
                false => "… ",
                false => format!(" of `{}`", crate::names::shown(&hname)),
                false => refusal.hint(hint),
                fields,
                fields: Vec::new(),
                fields: Vec::new(),
                for k in 0..p + h {
                for super::Listed { name, way, .. } in listed {
                found = next.map(|next| (whole, next)).or(found);
                from = k;
                from = labels.len();
                further_in.insert(0, label);
                given,
                goal: self.goals.len(),
                goal: self.goals.len(),
                goal: self.goals.len(),
                hides,
                if !matches!(view_unless_defined(st, dom), View::IType) {
                if !self.field_is_hidden(id, k) && met.insert(label) {
                if args.iter().any(Option::is_none)
                if its_own && at == whole {
                if let Some(k) = Self::missing_before_an_implicit_field(fields, written) {
                if let Some(to) = to.filter(|to| met.iter().all(|(had, _)| had != to)) {
                if matches!(&**found, type_mismatch::Finding::DimensionExpected { found: AnotherForm | VariableOfAnotherType { .. } })
                if matches!(**found, PositionAtNoProduct { .. } | ProjectionAtNoRecord { .. })
                if self.seen.field_is_opened(id, k) != Some(true) {
                if self.seen.looks_through(id, k, Some(label)) {
                K::OutS(of) => of,
                K::Proj(of, label) => {
                K::RecordTy(id, _) => (label, Some(id)),
                KernelRef::Con(cr) => self.data_read(cr.data).map(|d| {
                KernelRef::Con(cr) => self.data_read(cr.data).map(|d| {
                lands_at: ShownTerm::of(&m),
                last_first.push(*a);
                let (c, written) = (
                let (is, call) = (FaceIs::Partial, None);
                let (module, first) = written.first()?.rsplit_once('.').unzip();
                let (p, h) = (written.len(), args.len());
                let (tele, det) = self.derived_skeleton(&sgl, sref);
                let (tele, det, _) = self.where_skeleton(*tok);
                let (val, call) = (put(face.val), face.call.map(put));
                let a_function = |it: &_| matches!(it, FieldKind::Rec { arity: 1.., .. });
                let carried = bd.iter().map(|it| PFace { is, ..*it });
                let det = vec![How::UNKNOWN; tele.len()];
                let fields = self.seen.row(c).telescope;
                let is = FaceIs::OfASubtype;
                let KernelRef::Sort(sref) = sgl.kernel else {
                let l = st
                let label = self.terms().field(fields, k).0;
                let listed = self.seen.lends(id, k).iter().find(|l| l.name == label);
                let listed = self.seen.lends(id, k);
                let mut name = module.map_or(String::new(), |it| format!("{it}."));
                let mut put = |v| {
                let mut written = first.into_iter().chain(rest);
                let place_first = match (
                let refusal =
                let rest = written.iter().skip(usize::from(first.is_some())).copied();
                let seen = self.seen.field_is_opened(id, k) == Some(true);
                let sgl = self.seen.row(it.sort);
                let skip = match it.from_outside {
                let Some(next) = seen
                let tele = self.opaque_fn(*tok).expect("found").2.clone();
                let View::Pi { name, dom, cod } = view(st, ty) else {
                let words = (parts.iter().map(|p| word(*p))).collect::<Option<Vec<_>>>()?;
                let written: Vec<&str> = (words.iter())
                let x = self.last_entry(&cx2, st);
                lines,
                lines: Vec::new(),
                lines: Vec::new(),
                match &further {
                named |= row.telescope.get(l as usize).is_none_or(Option::is_none)
                next = before;
                None => from = labels.len(),
                None => return false,
                of: match a_module {
                of: self.owners_of(cx, candidates),
                of_the_same_spelling: same_spelling,
                op: Head::Global(g, _),
                parts,
                parts.first().map_or(written, |it| self.written_at(*it)),
                paths: false,
                paths: false,
                paths: true,
                position: k + 1,
                reached if takes_no_argument(st, &reached) => return Some(more.len() - at),
                reason,
                reason,
                record: None,
                record: None,
                record: r.terms,
                reprint: None,
                reprint: None,
                reprint: None,
                return None;
                return None;
                return None;
                return None;
                return Some((of, Ok(k)));
                return;
                scrut: None, cases, ..
                self.ast.get(a),
                self.text(*tok).to_string()
                sgl.determined
                side: None,
                side: None,
                side: None,
                Some((*tok, matches!(b, LamBinder::Anon(_))))
                Some((holder, Err(further))) => {
                Some((holder, Ok(k))) => match self.opened_field(cx, st, holder, k, span) {
                Some((holder, Ok(k))) if self.field_is_hidden(holder.1, k) => return false,
                Some(*g),
                Some(before) => text = before,
                Some(LamBinder::Name(tok) | LamBinder::Anon(tok) | LamBinder::Typed { name: tok, .. })
                Some(name)
                spec,
                spec: cx.job_of_a_goal(st, self, types, r.names.clone(), false, &r.lets),
                spec: cx.job_of_a_goal(st, self, variables, r.names.clone(), true, &r.lets),
                st.step();
                super::cubical::Branches::Here => {
                super::cubical::Branches::Split(all) => {
                super::unify::AsTheyStand::Differ => {
                super::unify::AsTheyStand::Equal => {}
                super::unify::AsTheyStand::Open => {
                takes,
                Tm::App(..) | Tm::Head(Head::Local(_) | Head::Global(..) | Head::Where(_))
                Tm::App(f, _) => e = *f,
                Tm::App(f, _) => e = *f,
                Tm::App(f, _) => todo.push((*f, true)),
                Tm::App(f, _) => {
                Tm::App(f, a) => {
                Tm::App(f, a) => {
                Tm::App(f, a) => {
                Tm::App(f, Arg::Explicit(a)) => todo.extend([(*f, true), (*a, false)]),
                Tm::Head(Head::Con(_)) => return true,
                Tm::Head(Head::Con(cs))
                Tm::Head(Head::Con(cs))
                Tm::Head(Head::Con(cs)) => break cs,
                Tm::OpApp {
                Tm::OpApp {
                Tm::OpApp { args, .. } => return n + args.iter().filter(|a| a.is_some()).count(),
                Tm::OpApp { args, .. } => todo.extend(args.iter().flatten().map(|a| (*a, false))),
                todo.extend(listed.is_empty().then_some(next));
                true => &*before,
                true => refusal.message.advise(hint[" — ".len()..].to_string()),
                true => String::new(),
                ty = head;
                ty = st.inst(cod, x);
                variables.push(l);
                View::Data {
                View::Data { sort, app },
                View::Ext(node) => {
                View::Ext(node) if st.m.binds(node) == 1 => {
                View::Pi {
                View::Pi { dom, cod, .. } => {
                View::Pi { name, dom, cod }
                View::Record { id, .. } => Some(id),
                View::Record { id, app } => {
                View::RecTy(tele) | View::Labeled(tele) => break tele.labels(st),
                View::SubTy(sub) => ty = sub[0],
                View::SubTy(sub) => ty = sub[0],
                wanted: ShownTerm::of(&t),
                word(ast.span(node)).map(str::to_string)
                {
                | Tm::OpApp {
                | Tm::OpApp {
                || (refusal.kind == EK::ExpectedFunctionType
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } => return !applied || args.iter().all(Option::is_some),
                } => return (self.constructor_as_written(cs, e), self.span(e)),
                } => return cs.clone(),
                } => {
                } => {
                } else if let Some(listed) = listed {
                })
                }),
                }),
                }),
                },
                },
                },
                };
                };
                };
                };
                };
                };
            !matches!(view(st, ty), View::Ext(m) if st.m.binds(m) == n)
            !self.toks.minted || from().flatten().is_some()
            && !after.trim_start().starts_with(')'))
            && !name.contains(['(', ')'])
            && !refusal.words().contains(&hint[" — ".len()..])
            && !written.contains(|c: char| "()".contains(c) || c.is_whitespace())
            && !written.is_empty())
            && (refusal.span.start == at.start || refusal.span == next)
            && (sink.point.borrow().as_ref()).is_some_and(|(at, its)| *at == span && its == types)
            && code.ends_with("-what-it-rewrites-is-not-determined")
            && let Some(over) = self.left_over_after(cx, st, cod, (tele, from), more)
            && matches!(
            && matches!(code, "applied-at-no-function-type" | "dimension-expected")
            && matches!(refusal.kind, EK::ExpectedType)
            && matches!(self.ast.get(*of), Tm::Head(_))
            && n_lines(st, a, n)
            && n_lines(st, b, n)
            && no_fields
            && refusal.kind == EK::TypeMismatch
            && refusal.related.is_empty()
            && refusal.span.start == self.span(call).start
            && self
            && self.gives_the_field(cx, st, ty, &label, 1)
            && self.gives_the_field(cx, st, ty, label, usize::MAX)
            && self.is_of_the_argument_itself(refusal, argument)
            && self.seeks
            && self.seeks
            && whole.is_some_and(|(_, ty)| matches!(view(st, *ty), View::Ext(_)))
            &Tm::App(mut head, Arg::Explicit(argument)),
            (
            (!sort.is_a_mark()).then(|| format!("{sort}.{own}"))
            (!w.is_empty() && !w.contains(char::is_whitespace)).then_some(w)
            (_, kind) => refusal.span == whole && *kind != EK::ExpectedFunctionType,
            (applied_to(st, its).as_ref() == Some(&wanted))
            (false, false) => self.shut_here((cx, cx.k.theory()), &shown, suggested.of_numbers),
            (false, true) => self.shut_among_all_mentioned(cx),
            (head, before) = (*f, before + 1);
            (refusal.message).advise_perhaps(crate::matter::scope::A_SYSTEM_AS_AN_ARGUMENT);
            (refused.is_none() && item.is_none_or(|g| self.gives_evidence(g))).then_some(word);
            (self.goals.iter()).filter(|g| g.span.start >= at.end && whole.covers(g.span));
            (Tm::Lam(binders, _), EK::ExpectedFunctionType) => matches!(
            (true, _) => super::error::Legend::default(),
            (variables.iter()).any(|v| crate::report::a_print_names(text, v))
            )
            )
            ) if sort == built => (sort, app, its),
            )),
            ));
            ));
            ));
            ));
            ),
            ),
            ),
            ),
            ),
            ..
            .all(|side| matches!(side, crate::message::Part::Term(_)));
            .and_then(|both| self.levels_apart(both));
            .as_deref()
            .beginning_with_where_they_differ(
            .chain(in_cases.filter_map(|g| Some(g.goal.as_ref()?.glued.clone())))
            .collect();
            .collect();
            .collect();
            .collect::<std::collections::BTreeSet<_>>()
            .collect::<Vec<_>>();
            .data_read(sort.data)
            .filter(|data| !same_spelling && !data.is_a_mark());
            .filter(|k| skeleton[*k..].iter().any(Option::is_some))
            .filter_map(|c| match self.seen.row(*c).kernel {
            .filter_map(|c| match self.seen.row(*c).kernel {
            .finds(span, |reason| {
            .finds(span, |reason| {
            .into_iter()
            .into_iter())
            .is_some_and(|by| by.class() != crate::matter::Class::NotDeterminedYet);
            .is_some_and(|d| {
            .is_some_and(|e| owners.iter().any(|o| o != e && bare(o) == bare(e)));
            .is_some_and(|sink| sink.point.borrow().as_ref().is_some_and(|it| it.0 == span))
            .iter()
            .iter()
            .iter()
            .map(|d| d.sorts[sort.sort as usize].name.to_string());
            .map(|ty| format!("`{}.{}`", self.said(ty), crate::names::shown(name)))
            .reach()
            .then(stuck)
            .then(stuck)
            .then(|| Box::new(self.named_so(&self.whole_name_said(&preludes), Some(&preludes))));
            .then(|| self.said_in(outer_cx, expected_name.as_deref().unwrap_or_default()))
            .with_sides(None, Some(shown))
            .with_sides(Some(shown), None)
            .with_sides(Some(x.clone()), None)
            .writable_in(self.terms(), cx.k.lvl().0)
            // (a λ that is checked against a type that is no function type is refused at its binder)
            // (an opened field: the text has its name)
            // (antt may have put this one in, as an opened field: then the text does not tell what to leave out)
            // (its own arguments may determine what the type's do not)
            // (the hint `(name …)` corrects the tactic's advice on how to call it, so it goes after that advice)
            // (the list of jobs is cut back where a text is read again, so the number may have been another goal's)
            // (what stands at its place is another's text: a set's name at a member's, a statement at a `do` block's operator's)
            // (where the two are types of different kinds, computing `a ≡ b` to `Path A a b` tells nothing)
            // (without the token's `?`)
            // a derived definition (§6.7) met from where it stands: the data type's parameter
            // is meant as other modules see it
            // skeleton after the shared blocks' parameters, as for the type ([`Elab::head`]); all of it where it
            // the finding's own hint comes first, in the solver's reason's place; then whose each shown `?N` is
            // the solver's reason comes first, then whose each shown `?N` is that the reason has not named
            1 => "1 explicit argument".to_string(),
            _ => (*expected, bd.to_vec()),
            _ => (None, written),
            _ => (Vec::new(), Vec::new()),
            _ => false,
            _ => false,
            _ => false,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => return self.mismatch(cx, st, &target, &expected, e, span),
            _ => Some(false),
            _ => String::new(),
            _ => super::Rendered::not_shown(),
            _ => Vec::new(),
            _ if ast.stands_in_no_text(node) => None,
            antt_values::limit::limit(antt_values::Limit::Steps);
            args,
            at: span,
            at_an_argument |= at == whole
            b.rsplit('\n')
            boundary: r.boundary,
            by_shape: None,
            case.pats.iter().find_map(|p| match p.pattern() {
            cofibration: r.cofibration,
            computed: None,
            constructor_of_wrong_type::Finding::OfAnotherDataType {
            context: r.context,
            counted: false,
            crate::names::written(self.seen.row(candidates[0]).name).into_owned()
            crate::scope::GlobalKind::Field { record, .. } => Some(self.seen.row(record)),
            decides: Vec::new(),
            e = *f;
            e = part;
            elims.extend(ahead.map(|ahead| (e, &**ahead)));
            false => "",
            false => "",
            false => crate::message::Parts::default(),
            false => format!(
            false => item,
            for (clause, there) in branches {
            for (label, to) in self.fields_and_their_records(met[next].0) {
            for _ in 0..n {
            for frame in st.spine(call).frames {
            for k in (0..fields.len()).rev() {
            for k in (0..fields.len()).rev() {
            for k in 0..fields.len() {
            format!(" — `{name}` is an argument here, so it takes nothing after it: if `{item}` was meant for it, write `({name} {item})`")
            fty = st.inst(cod, theirs);
            further_in: self.fields_as_data(&further_in),
            further_out: self.fields_as_data(&labels[from..]),
            given <= places.filter(|p| p.is_none()).count()
            gl.determined.get(skip..).unwrap_or(&[]).to_vec(),
            gl.determined[skip_d..].to_vec(),
            gl.name.clone(),
            gl.telescope.get(skip..).unwrap_or(&[]).to_vec(),
            gl.telescope[skip_t..].to_vec(),
            goal,
            head = *f;
            hint = (is_whole.then(|| self.left_by_a_call(e, refusal)).flatten())
            id: String::new(),
            if !applied && self.con_states_own_type(part) && !self.open_con_section(part) {
            if ahead && !matches!(heard, Some(Some(_))) {
            if has_it(id) {
            if let Arg::Explicit(a) = arg {
            if let Some(k) = decl.place_of(n) {
            if let Tm::Tactic { tactic, args, .. } = self.ast.get(a)
            if n != m {
            if opened && labels.get(k + 1).is_some_and(lacks) {
            if tele.get(k).is_some_and(Option::is_some) {
            in_text_order.extend(as_data_metas);
            instead = instead.or_else(|| self.cut_off_by_a_call(e, refusal));
            is_whole = !matches!(self.ast.get(e), Tm::App(f, _) if *f == part);
            K::Var(_) | K::Def(..) => labels,
            K::Var(ix) => cx.k.lookup(st, ix.0).and_then(|b| match view(st, b.ty) {
            KernelRef::Con(c) => self.data_read(c.data).is_some_and(|data| {
            KernelRef::Con(con) => {
            KernelRef::Sort(s) => (self.data_read(s.data))
            labels.insert(0, label);
            LamBinder::Name(tok) | LamBinder::Anon(tok) | LamBinder::Typed { name: tok, .. } => {
            last_first.extend(args.iter().rev());
            left_blank: false,
            let (binders, result) = super::termmap::peel_telescope(ts, ty);
            let (c, field) = (self.con_head(name_at).0, field.shown());
            let (label, mut ty) = ts.field(all, k);
            let (mut cx2, mut ty) = (cx.clone(), *v);
            let ahead = self.ahead_of_an_elim.get(&self.node_key(e));
            let all = self.record_read(id).expect("admitted").fields;
            let at = (0..all.len()).position(|j| ts.field(all, j).0 == *label);
            let before = match short && whole('(', ')') && whole('{', '}') && whole('⦃', '⦄') {
            let before = text.trim_end_matches('.').trim_end();
            let branches = match self.branches(cx, st, face.cof) {
            let call = (face.call)
            let data = self.data_read(con.data)?;
            let decl = self.record_read(id).expect("admitted");
            let fields = decl.fields;
            let fields = self.record_read(id).expect("admitted").fields;
            let from = || self.ast.read_by_antt().get(node.0 as usize).copied();
            let g = super::read_back_to_show_at(&there.k, st, ty, val, lets.as_ref())?;
            let g = there.legible_at_a_face(self, st, g, ty);
            let heard = Some(self.point_at_the_refusal(cx, st, *actual, *expected, types));
            let its = cx.k.lookup(st, (names.len() - 1 - level) as u32)?.ty;
            let kept = (cx.place_in_a_leaf(), written);
            let KernelRef::Con(con) = row.kernel else {
            let label = ts.name_str(*label);
            let lacks = |next: &Name| fields(id).all(|(l, _)| l != *next);
            let mut variables = Vec::new();
            let mut written = super::WrittenHere::of_a_goal(cx.k.env());
            let name = names[level]?;
            let of = match hname.is_empty() {
            let of_the_blocks = self.parameters_passed(&row, passes) as usize;
            let opened = at.is_some_and(|j| self.seen.field_is_opened(id, j) == Some(true));
            let others = others.join(" or ");
            let own = crate::names::written(antt_text::names::bare(row.name));
            let places = row.telescope.iter().skip(of_the_blocks);
            let row = self.seen.row(*c);
            let row = self.seen.row(g);
            let short = before.len() <= 60 && !before.contains('\n');
            let Some(&part) = parts.iter().find(holds) else {
            let Some(id) = record else { break };
            let sort = self.said_in(cx, &data.sorts[data.con(con).sort as usize].name);
            let spec = cx.job_of_a_goal(st, self, gtm, r.names.clone(), wide, &r.lets);
            let stands = super::unify::as_they_stand(cx, st, Some(dom), m, theirs);
            let theirs = app.args[nparams + k];
            let types = [texts.0.clone(), texts.1.clone()];
            let val = st
            let View::Flex(n, call) = view(st, v) else {
            let View::Pi { dom, cod, .. } = view(st, fty) else {
            let w = self.written_at(at).trim_matches(['(', ')']);
            let whole = self.span(a);
            let whole = |l, r| before.matches(l).count() == before.matches(r).count();
            let wide = (goal.as_ref())
            match (before.strip_suffix(&*crate::names::label(&label)))
            match hint.ends_with(" …)`") && refusal.message.advice().is_some() {
            match self.ast.get(cur) {
            match self.ast.get(cur) {
            match self.ast.get(e) {
            match self.ast.get(e) {
            match self.ast.get(e) {
            match self.ast.get(e) {
            match self.ast.get(part) {
            match self.holder_of(cx, st, of, label, span) {
            match stands {
            match ts.get(ty) {
            match view(st, ty) {
            match view(st, ty) {
            match view(st, ty) {
            member: self.label_named(name),
            met_before_a_stop: false,
            n => format!("{n} explicit arguments"),
            name: crate::names::shown(h).into_owned(),
            name: name.map(|it| it.trim_start_matches('?').to_string()),
            next += 1;
            next = (!matches!(self.ast.get(a), Tm::Tactic { args, .. } if args.is_empty()))
            None => (String::new(), whole.to_string()),
            None => refusal,
            None => self.because_and_whose(why, &shown_metas),
            None => self.show_val_metas(cx, st, expected),
            None => self.shown(cx, st, expected, false),
            normal_note: None,
            opened: r.opened.0,
            opened_left_out: r.opened.1,
            out.push((c, g, call));
            parts.clear();
            parts: Default::default(),
            probe: None,
            projections: None,
            record = fields(id).find(|(l, _)| l == label).and_then(|(_, to)| to);
            records: r.records,
            refusal.hint(format!(
            refusal.hint(format!(
            refusal.hint(format!(
            refusal.hint(format!(
            refusal.hint(format!(
            refusal.hint(format!(" — `{c}` lacks an explicit argument, so it also takes `{field}` as an argument: to leave `{field}` out, write a λ that gives `{c}` all its explicit arguments"));
            refusal.hint(too_many(over, hname, true));
            refusal.hint(too_many(over, name, true));
            refusal.message = refusal.message.without_the_advice();
            refusal.message.advise(advice);
            refusal.message.matter(),
            refusal.message.matter(),
            refusal.message.matter()?.code(),
            return a_list;
            return false;
            return false;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return self.mismatch(cx, st, &target, expected, e, span);
            return Some(n);
            return Some(n);
            return;
            return;
            return;
            return;
            self.ast.children(e, &mut parts);
            self.compute_sides_later(cx, st, span, compared.words(), sides, printed, values);
            self.leave_as_quoted(suggested.an_equation);
            self.nf_jobs.push(super::NfJob {
            self.nf_jobs.push(super::NfJob {
            self.nf_jobs.push(super::NfJob {
            self.note_once(Note::new(at, NoteKind::ElimOnATerm, note));
            self.noting_what_has_holes(cx, st, &shown_metas, (None, values), hint, |hint| {
            self.places_of_goals.insert(self.nf_jobs.len(), kept);
            self.places_of_goals.remove(&self.nf_jobs.len());
            self.places_of_goals.remove(&self.nf_jobs.len());
            self.point(cx, st, (actual, expected), (span, &types), false);
            self.show_two_vals_metas_capped(cx, st, None, &mine, &theirs);
            self.span(call),
            self.span(next),
            self.the_sides_are(compared, are);
            self.the_sides_were_not_found_to_differ();
            sgl.telescope[..nparams.min(sgl.telescope.len())].to_vec(),
            shape,
            shown.is_empty(),
            shows: Vec::new(),
            sink.pointed.replace(heard.flatten().flatten());
            Some((home, own)) => (home.trim_end_matches('.').to_string(), own.to_string()),
            Some((outer, whole)) => self.show_val_metas(outer, st, whole),
            Some((outer, whole)) => self.shown(outer, st, whole, false),
            Some(_) => self.whose(&shown_metas).into(),
            Some(crate::matter::Matter::ExpectedRecord(found))
            Some(crate::matter::Matter::TypeMismatch(found))
            Some(data) => refusal.advise(format!(
            Some(faces) if showable => self.showing_what_is_not_found_again(cx, st, |el, st| {
            Some(variables)
            span,
            span,
            st.m.apps(at_the_parameters, app.args[nparams..].iter().copied());
            st.step();
            stated_from: Vec::new(),
            stated_lines: None,
            steps: st.steps(),
            suggested.apart || levels.is_some() || universes,
            super::derived::free_levels(ts, result, binders.len() as u32, &mut |l| {
            t = f;
            t = match terms.get(t) {
            t = of;
            tactic,
            Tm::Dim(_) | Tm::Cof(_) | Tm::Head(Head::Placeholder | Head::Hole { .. }) => Some(true),
            Tm::Dim(crate::ast::Dim::Var(_)) | Tm::Head(Head::Local(_)) => None,
            Tm::Elim {
            Tm::Head(_) => word(ast.span(node)).map(str::to_string),
            Tm::Head(Head::Derived(it)) => self.derived_name(it.sort, &it.which),
            Tm::Head(Head::Derived(it)) => {
            Tm::Head(Head::FromOutside(g)) => self.whole_skeleton(*g),
            Tm::Head(Head::Global(g, _) | Head::FromOutside(g)) => self.seen.row(*g).name.clone(),
            Tm::Head(Head::Global(g, _)) => {
            Tm::Head(Head::Global(g, passes)) => self.global_skeleton(*g, passes),
            Tm::Head(Head::Global(g, passes)) => Some(has_room(*g, passes)),
            Tm::Head(Head::Sibling(tok)) if self.opaque_fn(*tok).is_some() => {
            Tm::Head(Head::Sibling(tok)) if self.opaque_fn(*tok).is_some() => {
            Tm::Head(Head::Where(tok)) => self.where_skeleton(*tok).2,
            Tm::Head(Head::Where(tok)) => {
            Tm::Numeral(digits) => Some(matches!(&**digits, "0" | "1")),
            Tm::OpApp {
            Tm::OpApp { parts, args, .. } => {
            Tm::Proj(..) if ast.is_an_opened_field(node) => {
            true =>
            true => "also ",
            true => crate::m![super::quoted_so_far()],
            true => format!(
            true => format!("({item})"),
            type_mismatch::Finding::WrongNumberOfLevelArguments {
            types.push(dom);
            unfolded_lines: None,
            unfolding: r.unfolding,
            unreachable: None,
            uses: Vec::new(),
            Vec::from_iter(
            View::Ext(node) => Some(st.m.binds(node)),
            View::SubTy([ty, cof, val]) => {
            waiting: Vec::new(),
            while let K::App(head, _) = ts.get(ty) {
            while let Some((before, label)) = met[next].1 {
            why.finds(span, |reason| type_mismatch::Finding::IndexOfAConstructor {
            written.keep_the_place(cx);
            {
            {
            |whole: &&str| passed && !a_module && self.seen.out_of_reach(whole).is_none();
            || !self.is_of_the_argument_itself(refusal, argument)
            || (at == call && fits != Some(true))
            || (at_an_argument && at.start >= call.end && fits == Some(false)))
            || at == self.span(next)
            || hname.is_empty()
            || matches!(self.ast.get(e), Tm::OpApp { op: Head::Con(cs), args, .. }
            || self.con_op_short(e)
            || super::solutions(self) != solved
            || text.len() > crate::report::UNLIKE_CAP
            || text.starts_with(super::NOT_SHOWN);
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => (
            })
            })
            })
            })
            })
            })
            })
            }),
            }),
            }),
            });
            });
            });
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
        !gl.telescope.is_empty()
        " — this call {}writes {} more than `{}` takes{}",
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
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        (
        (
        ((0..fields.len()).find(named)).is_some_and(|k| !self.field_is_hidden(id, k))
        (0..names.len()).rev().find_map(|level| {
        (actual, expected): (&Val, &Val),
        (app, at_the_parameters, mine): (App, Val, &[Val]),
        (argument, call): (TmRef, Span),
        (argument, solved): (TmRef, u64),
        (at.start == begins
        (c, name_at): (crate::ast::GlobalId, TmRef),
        (expected, sort): (&Val, SortRef),
        (explicit.map(|(k, _)| k).nth(places))
        (form, ahead): (TmRef, Positions<'_>),
        (gl.telescope.to_vec(), gl.determined.clone())
        (head, span): (TmRef, Span),
        (hname, tele, from): (&str, &[Option<ImplicitBinder>], usize),
        (matches!(self.ast.get(call), Tm::Tactic { .. })
        (matches!(self.ast.get(last), Tm::Head(_))
        (mut t, id): (TmId, antt_terms::syntax::RecordId),
        (name_at, head_span): (TmRef, Span),
        (outer_cx, cx): (&Cx, &Cx),
        (refusal.related).extend(names.iter().map(|h| super::error::Related::NotInScope {
        (self.comparing.as_ref())
        (self.con_prefix_shape(e)).is_some_and(|(.., dims)| dims == 0)
        (self.field_skeleton(id, k)).map_or(Vec::new(), |skeleton| skeleton.0)
        (span, node): (Span, Option<TmRef>),
        (span, types): (Span, &[String; 2]),
        (std::ptr::from_ref(self.ast) as usize, e)
        (t, id, app): OfARecord,
        (takes, given): (usize, usize),
        (target, expected): (Val, &Val),
        (tele, from): (&[Option<ImplicitBinder>], usize),
        (ty, span): (Val, Span),
        (wanted, at): (Name, Span),
        )
        )
        ) = (self.ast.get(e), self.ast.get(form))
        ) {
        ))
        );
        );
        );
        );
        .collect();
        .count()
        .filter(|(_, arg)| matches!(arg, Arg::Explicit(_)))
        .filter(|it| it.1.place().is_none_or(outside))
        .flatten()
        .map(|it| self.terms().name_str(it.0))
        .or(a_list)
        .then(|| format!(" — the call `{written}` is a whole term, and takes nothing after it: to see its type, write `let k = {written} in ?`"))
        .then(|| format!("`{word}` takes one item, here `{name}`: if what follows belongs to it, put the term in parentheses, `{word} ({name} …)`"))
        .then(|| {
        .with_sides(Some(shown), None);
        // (`cx` is that of a text in a case: what the `elim` binds itself is no variable of its goal)
        // (`None`: the goal is not shown. A boundary with a face missing would mislead)
        // (a direct field's hypothesis takes the arguments after the matched one)
        // (a type that was written out whole is among `printed`; one that was written out only so far is a term all the same)
        // (an expected type that was open at the constructor may have come to be another type)
        // (by name, not in the order of the imports that brought the candidates in)
        // (either can be of any size: printed to a message's cap, but read back whole. The note lives to the end, since the
        // (false: `e` is the function of the application above it)
        // (no part at all where there is nothing to say: an empty string among a message's parts can take another's plain reading)
        // (not one that was not written out, nor a long one: the two indices are quoted short, and this would print them whole)
        // (one word, without the brackets that a span may take in: more than that is no name)
        // (only if the text has them in front of the label: a name that an `open` brings is a projection too)
        // (the codomain ignores the argument: any value instantiates it)
        // (the expected type as the data type that it is, where it is written otherwise: `Inv n 0` is `Le 1 n`)
        // (the expected type, if it has a constructor of that name too)
        // (the function's signature has a place for each argument)
        // (the index that the message speaks of, at its own type: the loop above went no further than an index that a later one's type mentions)
        // (the search stops here: real chains of records are some dozens long)
        // (the type as the display just read it back: once)
        // (the word that antt has read for it: a host may have lent the item under another name than its own)
        // (what one goal remembers for its case's unwinding is never carried to the next)
        // (what §4.8's introduction rule hands the term that will stand here); the placeholder
        // (where neither type was written out there is nothing to look through; no unfolding changes a level)
        // (where the universes differ, what the two compute to tells nothing)
        // (with each part: whether it is the head of an application)
        // a hole at a cubical subtype `A [φ ↦ u]` is shown as cooltt shows it: its type `A` and,
        // constructors were not imported): name whose constructor the `yes` in scope is, or
        // each record met, with the one before it and the field that leads from there
        // further out: along the projections from the variable
        // hint forces both types again; `two_types` notes the same once more, for its callers that hold no note)
        // in the boundary, the subtype's own faces after the carried ones taken through `out_s`
        // its normal form is computed after the task ([`super::NfJob`]): keep what that needs
        // itself stays at the subtype
        // postponed, would count steps. An argument not yet computed counts as no variable.)
        // that a later index's type mentions.
        // The message names the first index that differs from the expected type's as the two stand, else the first that is not known
        // the message reads "`yes` is not a constructor of Dec"
        // the value as it stands. Reading it back, or computing an argument that is still
        // The variables that `v` applies `m` to, if it is `m` applied to distinct variables. (Read off
        // to be equal, else it compares the two whole types. It looks no further than an index that is not known to be equal and
        // two data types of ONE spelling (the prelude's `Dec` beside an imported `Dec` whose
        // user under-applied a function INTO the cube rather than confusing line and cube)
        // whether `v` starts with n Π-over-𝕀 binders (instantiating each at a fresh dimension)
        // whose body is not itself an n-ary extension type (then the λ-advice would be wrong: the
        [target, expected]: [Val; 2],
        _ => false,
        actual: &Val,
        ahead: bool,
        all
        all
        argument: TmRef,
        argument: TmRef,
        at_it && refusal.is_a_last_word_on_the_text()
        bd: &[PFace],
        bd: &[PFace],
        bd: &[PFace],
        bd: &[PFace],
        candidates.iter().all(of_id)
        candidates: &[crate::ast::GlobalId],
        candidates: &[crate::ast::GlobalId],
        candidates: &[crate::ast::GlobalId],
        candidates: &[crate::ast::GlobalId],
        candidates: &[crate::ast::GlobalId],
        candidates: &[crate::ast::GlobalId],
        cod: &Val,
        cod: &Val,
        const RECORDS: usize = 256;
        constructor: &dyn Fn(&Self) -> crate::matter::NamedItem,
        constructor: crate::matter::NamedItem,
        constructor_of_wrong_type::Owners(owners.iter().map(|o| self.named_in(cx, o)).collect())
        crate::names::shown(&hname),
        cx.k.value(st, 0)
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        e: &super::unify::UnifyError,
        e: &super::unify::UnifyError,
        e: TmRef,
        each.iter().map(|it| self.named_so(it, None)).collect()
        else {
        else {
        expected: &Val,
        expected: &Val,
        expected: &Val,
        fields.iter().map(one).collect()
        finding: impl FnOnce() -> depends_on_unadmitted::Finding,
        for &face in bd {
        for (c, there, face) in self.on_each_clause(cx, st, bd) {
        for (fields, lines, types) in fields.into_iter().chain(lines) {
        for (k, &m) in mine.iter().enumerate() {
        for (k, label) in labels.iter().enumerate() {
        for a in last_first {
        for label in labels[from..].iter().rev() {
        format!("{}.{member}", row.name)
        further_in
        g: crate::ast::GlobalId,
        g: crate::ast::GlobalId,
        given > 0 && at.is_some_and(|k| record.is_none_or(|id| !self.field_is_hidden(id, k)))
        gl: &super::seen::Row<'_>,
        head: TmRef,
        heads.iter().all(all_direct).then_some(())?;
        hname: &str,
        hname: &str,
        id: antt_terms::syntax::RecordId,
        id: antt_terms::syntax::RecordId,
        id: antt_terms::syntax::RecordId,
        id: antt_terms::syntax::RecordId,
        if !others.is_empty() {
        if !says_nothing {
        if !shows_fewer
        if !universes {
        if a_term && self.may_be_a_dimension(argument) != Some(true) {
        if differs.is_none() {
        if dims > 1 {
        if further.is_empty() {
        if let Some((name, label)) = written.rsplit_once('.')
        if let Some(advice) = instead.filter(|it| !refusal.words().contains(it)) {
        if let Some(before) = before
        if let Some(field) = fields.skip(*missing.start()).flatten().next()
        if let Some(gtm) = r.goal_tm {
        if let Some(hint) = hint.filter(|_| refusal.blames_the_text())
        if let Some(n) = arity(st, a)
        if let Some(n) = arity(st, b)
        if let Some(sink) = self.comparing.clone()
        if let Some(ty) = self.declared_type(row.kernel) {
        if let Some(variables) = r.record_variables {
        if let Some(whole) = self.whole_name_of(gl.kernel).filter(in_reach) {
        if let Tm::Tactic { args, .. } = self.ast.get(e) {
        if matches!(self.ast.get(scrut), Tm::Head(Head::Local(_))) {
        if next < met.len().min(RECORDS) {
        if over > 0 && self.is_of_the_argument_itself(&refusal, argument) {
        if printed.iter().any(shows_one) {
        if refusal.kind != EK::TypeMismatch || refusal.span != self.span(argument) {
        if refusal.span == self.span(a)
        if self.is_to_point_at(span) {
        if self.metas.is_hole(m) || self.metas.is_awaited(m) {
        if self.seeks
        if st.names_its_variable(*cod) || explicit(more) != more.len() {
        if suggested.apart {
        in_text_order.extend(expected_metas);
        in_text_order.extend(theirs_metas);
        k: usize,
        k: usize,
        k: usize,
        label: &str,
        label: &str,
        labels.reverse();
        let &Tm::App(call, _) = self.ast.get(e) else {
        let &Tm::App(call, Arg::Explicit(next)) = self.ast.get(e) else {
        let (
        let (as_data, as_data_metas) = self.show_val_metas(cx, st, &as_data);
        let (at, by) = (refusal.span, refusal.message.matter());
        let (at, mut hint, mut parts) = (refusal.span, None, Vec::new());
        let (at, next, code) = (
        let (begins, mut last_first) = (self.span(e).start, Vec::new());
        let (case, h) = cases.iter().find_map(|case| {
        let (compared, are) = (Compared::Types, [SideIs::Expected, SideIs::Found]);
        let (exp, act, shown_metas) = self.two_types(cx, st, expected, actual, span, true);
        let (formation, all) = st.m.function(app.whole);
        let (h, shown) = (crate::names::shown(self.text(h)), implicit.shown());
        let (item, atom) = (self.written_briefly(self.span(next)), self.ast.get(next));
        let (item, word) = match self.ast.get(head) {
        let (last, code) = (*args.last()?, refusal.message.matter()?.code());
        let (lets, mut out) = (lets.flatten(), Vec::new());
        let (mine, theirs) = (mine[k], app.args[nparams + k]);
        let (mut cur, mut written) = (e, 0usize);
        let (mut cur, mut written) = (e, 0usize);
        let (mut cx, mut given, mut record) = (cx.clone(), 0, None);
        let (mut differs, mut open, mut types) = (None, None, Vec::new());
        let (mut elims, mut instead) = (Vec::new(), None);
        let (mut k, mut at) = (from, 0usize);
        let (mut met, mut next, mut further_in) = (vec![(id, None)], 0, Vec::new());
        let (mut next, mut found, mut at_an_argument) = (None, None, false);
        let (mut todo, mut met, mut all) = (vec![of], crate::hash::Set::new(), Vec::new());
        let (mut todo, n) = (vec![of], self.terms().name(label));
        let (name, label) = (name.to_string(), label.to_string());
        let (of, types) = ((app, former, &its.args[nparams..]), (target, &expected));
        let (row, ts, mut named) = (self.seen.row(g), self.terms(), false);
        let (shown, metas) = match whole {
        let (shown, metas) = self.shown(cx, st, ty, false);
        let (shown, shown_metas) = match whole {
        let (shown_ty, bd) = match view_unless_defined(st, *expected) {
        let (sort, app, its) = match (view(st, expected), view(st, target)) {
        let (t, f) = (cx.k.lazy(st, t), st.m.name(&self.terms().name_str(f)));
        let (terms, mut labels) = (self.terms(), Vec::new());
        let (Tm::Proj(of, _) | Tm::ProjN(of, ..)) = self.ast.get(argument) else {
        let (ts, fields) = (self.terms(), self.record_read(id).expect("admitted").fields);
        let (written, call) = (self.written_at(self.span(argument)), self.written_at(call));
        let (x, expected_metas) = self.show_val_metas(cx, st, expected);
        let [(m, mut in_text_order), (t, theirs_metas)] =
        let [.., Place::Word(word), Place::Term] = shapes.get(*shape as usize)?.places else {
        let [c] = cs.as_slice() else { return None };
        let _printing = self.deciding(|| super::FailedTypes {
        let a_cube_and_lines = self.line_vs_cube(cx, st, expected, actual);
        let a_module = antt_text::names::bare(gl.name) == crate::scope::PARAMETERS;
        let a_term = matches!(
        let after = self.src.get(self.span(last).end as usize..)?;
        let all = self.record_read(id).expect("admitted").fields;
        let all_direct = |c: &crate::ast::GlobalId| match self.seen.row(*c).kernel {
        let another = !(self.whole_name_of(gl.kernel)).is_some_and(|it| it.starts_with("Prim."));
        let applied_to = |st: &mut Reader<'_, '_>, v: Val| {
        let are = [SideIs::OfTheConstructor, SideIs::OfTheExpectedType];
        let arity = |st: &mut Reader<'_, '_>, v: &Val| match view(st, *v) {
        let as_data =
        let at = fields.iter().position(|it| *it == label);
        let at = self.ast.span(scrut);
        let at_it = match (self.ast.get(argument), &refusal.kind) {
        let bare = |n: &str| n.rsplit('.').next().unwrap_or(n).to_string();
        let bd = &bd;
        let before = call.strip_suffix(written).map(str::to_string);
        let behind = |c: &crate::ast::GlobalId| {
        let both = <[TmId; 2]>::try_from(&shown[..]).ok();
        let compared = (Some(types[k]), [mine, theirs]);
        let constructor = constructor(self);
        let crate::ast::PatHead::Con(heads) = &case.con else {
        let crate::scope::GlobalKind::Tactic(shapes, _) = self.seen.row(*tactic).kind else {
        let cs = loop {
        let dims = self.data_read(cref.data)?.con(cref).dims as usize;
        let each: std::collections::BTreeSet<String> = several.filter_map(behind).collect();
        let earlier = if before > 0 { " …" } else { "" };
        let evidence =
        let expected_name: Option<String> = self
        let explicit = skeleton.iter().enumerate().filter(|(_, p)| p.is_none());
        let faces = self.face_terms(cx, st, shown_ty, bd);
        let field = K::Proj(t, self.terms().field(fields, k).0);
        let fields = (r.field_types).map(|(fields, types)| (fields, Vec::new(), types));
        let fields = loop {
        let fields = self.record_read(id)?.fields;
        let fields = self.seen.row(c).telescope.iter().take(missing.end() + 1);
        let fields = |id| self.fields_and_their_records(id);
        let finding = unsupported::Finding::RefersToItsOwnDeclarationGroup {
        let fits = match self.ast.get(e) {
        let former = cx.k.eval(st, former);
        let former = self.mk(span, K::DataTy(sort, app.levels));
        let former = st.m.apps(former, app.args[..nparams].iter().copied());
        let further = self.two_types_further_on(cx, st, [&texts.0, &texts.1], &shown_metas);
        let further_in = self.leading_to(id, wanted);
        let given = last_first.len();
        let gl = self.seen.row(*c);
        let gl = self.seen.row(c);
        let gl = self.seen.row(g);
        let gl = self.seen.row(g);
        let gl = self.seen.row(self.seen.field_row(id, k as u32)?);
        let goal = r.goal.clone();
        let has_it = |id| (self.fields_and_their_records(id)).any(|(label, _)| label == wanted);
        let has_it = |id| fields(id).any(|(label, _)| label == wanted);
        let has_room = |g, passes| {
        let hides = (another && self.seen.the_prelude_has(word))
        let hint: super::error::Why = match a_cube_and_lines {
        let holds = |t: &&TmRef| self.span(**t).start <= at.start && at.end <= self.span(**t).end;
        let implicit = ahead.get(1 + before)?.as_ref()?;
        let in_a_comment = |b: &str| {
        let in_cases =
        let in_reach =
        let indices = Compared::Indices.words();
        let item = match item.ends_with('…') || item.contains(' ') && !matches!(atom, Tm::Tuple(_))
        let its_own = (by.and_then(|it| it.by_a_tactic()))
        let its_own = (self.data_read(sort.data))
        let KernelRef::Con(cref) = gl.kernel else {
        let KernelRef::Con(cref) = gl.kernel else {
        let label = self.terms().name(&antt_text::atoms::canonical(label));
        let lets = (!bd.is_empty()).then(|| cx.lets_to_show(st, &cx.writable(self), true));
        let levels = (both.filter(|_| matches!(why, super::unify::UnifyError::Mismatch)))
        let lines = (r.line_types).map(|(lines, types)| (Vec::new(), lines, types));
        let made = ElabError::of(span, finding());
        let member = which.written(own, taken);
        let mut a_list = None;
        let mut all = Vec::new();
        let mut applied = false;
        let mut before = 0;
        let mut cx = cx.clone();
        let mut from = labels.len();
        let mut fty = st.m.along(formation, all.to(nparams), false);
        let mut head = scrut;
        let mut is_whole = true;
        let mut labels = Vec::new();
        let mut n = 0usize;
        let mut owners: Vec<String> = candidates
        let mut record = match ts.get(t) {
        let mut refusal = ElabError::of(
        let mut refusal = ElabError::of(span, finding);
        let mut text = self.written_at(Span::new(0, at.start as usize));
        let mut todo = vec![(e, false)];
        let mut todo = Vec::from_iter(way.iter().rev());
        let mut ty = st.inst(*cod, Val::STAR);
        let n_lines = |st: &mut Reader<'_, '_>, v: &Val, n: usize| {
        let name = self.constructor_as_written(candidates, head);
        let name = self.constructor_as_written(candidates, name_at);
        let name = self.name_as_written(last)?;
        let name = self.written_at(call);
        let named = Vec::from_iter(bd.iter().flat_map(|it| [it.cof, it.val]));
        let named = |k: &usize| *ts.name_str(ts.field(fields, *k).0) == *label;
        let names = cx.writable(self);
        let nexp = gl.telescope.iter().filter(|p| p.is_none()).count();
        let no_fields = matches!(
        let note = "this `elim` is on a term, not a variable, so no pattern takes the term's place in the cases' goals. If a goal depends on it, pass the term and `refl` to a helper written by clauses, `go e refl`, and rewrite by the equation that each clause then has; or state the motive, `elim e as (λ x. …) [ … ]`";
        let nparams = app.args.len() - mine.len();
        let nparams = self.data_read(sort.data).expect("admitted").nparams();
        let nparams = self.data_read(sref.data).map_or(0, |d| d.nparams());
        let of_id = |c: &crate::ast::GlobalId| match self.seen.row(*c).kernel {
        let one = |field: &Name| self.label_named(&self.terms().name_str(*field));
        let others = (self.seen.types_with_the_constructor(name).iter())
        let outside = |at: u32| at < whole.start || whole.end <= at;
        let own = (self.seen.field_row(id, 0)).and_then(|field| match self.seen.row(field).kind {
        let own = |c| antt_text::names::bare(self.seen.row(c).name).to_string();
        let owners = self.owners_of(cx, candidates);
        let owners: Vec<String> = candidates
        let places = |rest: &[Option<ImplicitBinder>]| rest.iter().filter(|p| p.is_none()).count();
        let preludes = format!("Prim.{word}");
        let printed = &in_text_order.printed;
        let printed = &shown_metas.printed;
        let printed: Vec<String> = (refused.map(|e| e.message.finding()).into_iter())
        let r = match &faces {
        let read = |node: &TmRef| {
        let refl_at_a_path = self.refl_at_a_path(st, candidates, whole);
        let refl_at_a_path = self.refl_at_a_path(st, candidates, whole.or(Some((cx, expected))));
        let refusal =
        let refusal = (self.whose(&shown_metas).finds(head_span, |reason| {
        let row = self.seen.row(sort);
        let same_spelling = expected_name
        let says_nothing = text == x.print()
        let seen = (0..all.len()).filter(move |k| !self.field_is_hidden(id, *k));
        let several = candidates.iter().filter(|_| candidates.len() > 1);
        let showable = faces.is_some() && told;
        let shown: Vec<TmId> = shown_metas.printed.iter().map(|(t, _)| *t).collect();
        let shows_fewer = (tele.get(from..)).is_some_and(|rest| places(rest) < explicit(more));
        let shows_one = |text: &String| {
        let shut = match (
        let shut = suggested.hint.then(shut);
        let sides = [(are[0].words(), &*texts.0), (are[1].words(), &*texts.1)];
        let sides = [(are[0].words(), &*texts.0), (are[1].words(), &*texts.1)];
        let skip = self.parameters_passed(&gl, passes) as usize;
        let skip = self.record_read(id)?.params.len() + 1;
        let skip_d = skip.min(gl.determined.len());
        let skip_t = skip.min(gl.telescope.len());
        let so_far = match terms && shown_metas.printed.len() < 2 {
        let Some((call, next)) = found else {
        let Some((name, label)) = written.rsplit_once('.') else {
        let Some(k) = differs.or(open) else {
        let Some(scrut) = scrut else { return };
        let stuck = self.waits_on(cx, st, *expected);
        let stuck = self.waits_on(cx, st, *ty);
        let suggested = self.what_the_two_types_suggest(cx, st, values, both, span);
        let t = (self.metas).hole(cx, st, (*ty, &named), span, &cx.but_unnamed_hypotheses());
        let taken = |name: &str| match row.kernel {
        let terms = [&exp, &act]
        let text = (node.filter(read)).map_or(String::new(), |node| self.source_of(node));
        let text = as_data.print();
        let texts = (exp.print().into_text(), act.print().into_text());
        let texts = (m.print(), t.print());
        let Tm::Head(Head::Local(x)) = self.ast.get(head) else {
        let Tm::Tactic {
        let token = |b: &LamBinder| match b {
        let ts = self.terms();
        let ts = self.terms();
        let ty = self.field_ty(cx, st, app, t, self.terms().field(fields, k).0);
        let universes = matches!(why, super::unify::UnifyError::SolutionUniverse { .. });
        let values = [*expected, *actual];
        let variables: Vec<_> = (cx
        let View::Record { id, .. } = view(st, ty) else {
        let View::Record { id, app } = view(st, ty) else {
        let wanted = applied_to(st, ty)?;
        let whole = &self.record_read(id).expect("admitted").name;
        let whole = self.span(argument);
        let why = levels.as_ref().unwrap_or(why);
        let why = self.because_and_whose(e, &in_text_order);
        let word = antt_text::atoms::atoms(word).next().unwrap_or(word);
        let word = text.split([' ', '{', '⦃']).next().unwrap_or_default();
        let word = |at: Span| {
        let written = self.written_at(self.span(head));
        let written = self.written_at(span).to_string();
        let written = self.written_briefly(at);
        loop {
        loop {
        loop {
        loop {
        loop {
        loop {
        loop {
        m: antt_terms::syntax::MetaId,
        match ast.get(node) {
        match its_own {
        match over {
        match own.and_then(|own| Some((whole.strip_suffix(own.name)?, own.name))) {
        match refused {
        match refused {
        match self.ast.get(e) {
        match self.ast.get(head) {
        match self.ast.get(head) {
        match terms.get(t) {
        matches!(self.ast.get(e), Tm::OpApp { op: Head::Con(_), args, .. } if args.iter().any(Option::is_none))
        missing: std::ops::RangeInclusive<usize>,
        more: &[(Span, Arg)],
        more: &[(Span, Arg)],
        most: usize,
        mut further: &[LamBinder],
        mut of: OfARecord,
        mut refusal: ElabError,
        mut refusal: ElabError,
        mut refusal: ElabError,
        mut sides: [Val; 2],
        mut ty: Val,
        mut ty: Val,
        name: &str,
        name: &str,
        name: Option<&str>,
        name: Option<&str>,
        named
        node: TmRef,
        None
        None
        None
        of: OfARecord,
        of: OfARecord,
        over: Option<usize>,
        over: usize,
        owners.dedup();
        owners.sort();
        passed: bool,
        passes: &crate::ast::Passes,
        places: usize,
        refusal
        refusal
        refusal
        refusal
        refusal
        refusal
        refusal
        refusal
        refusal: &ElabError,
        refusal: &mut ElabError,
        refusal: &mut ElabError,
        refusal: &mut ElabError,
        refused: Option<&ElabError>,
        scrut: Option<TmRef>,
        seen.map(move |k| {
        self.at_another_index(cx, st, &|_| constructor.clone(), of, types, e, span)
        self.binders_at_holes.push((span, cx.reach()));
        self.compute_sides_later(cx, st, span, indices, sides, printed, [mine, theirs]);
        self.goals.push(Goal {
        self.goals_changed_from(self.goals.len() - 1);
        self.name_as_written(node).unwrap_or_else(|| {
        self.name_as_written_in(self.ast, node)
        self.noting_what_has_holes(cx, st, &in_text_order, compared, why, |why| {
        self.record_goal(cx, st, name, ty, told, span, bd);
        self.rests_on(span, name, made.message)
        self.seen.field_is_hidden(id, k)
        self.spans.entry(t).or_insert(span);
        self.the_sides_are(Compared::Indices, are);
        self.whose(&metas)
        self.whose(&metas)
        self.with_what_was_looked_up(cx, st, values, refusal)
        sgl: &super::seen::Row<'_>,
        skeleton: &[Option<ImplicitBinder>],
        Some((
        Some((*c, written, nexp, dims))
        Some((cx, ty, sides))
        Some((self.mk(span, field), id, app.whole))
        Some(match implicit.instance {
        Some(out)
        sort: crate::ast::GlobalId,
        span: Span,
        span: Span,
        span: Span,
        span: Span,
        span: Span,
        span: Span,
        span: Span,
        span: Span,
        span: Span,
        span: Span,
        span: Span,
        sref: antt_terms::syntax::SortRef,
        st.m.field_by_name(ty, t, f).expect("it has that field")
        st.quote_cof(cx.k.q(), face)
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        t
        told: bool,
        told: bool,
        true
        ty: &Val,
        ty: &Val,
        ty: Val,
        ty: Val,
        ty: Val,
        type_mismatch::FieldElsewhere {
        use antt_terms::data::FieldKind;
        use crate::matter::{Compared, SideIs};
        use crate::matter::{Compared, SideIs};
        use crate::tactic::Place;
        use expected_record::Finding::{PositionAtNoProduct, ProjectionAtNoRecord};
        use type_mismatch::NoDimension::{AnotherForm, VariableOfAnotherType};
        View::Other(it) => st.var_lvl(*it).is_some(),
        View::Type
        way: &[String],
        which: &crate::ast::Derived,
        while at < more.len() {
        while let K::App(f, _) = terms.get(t) {
        while let K::Proj(.., of, label) = ts.get(t) {
        while let Some((part, applied)) = todo.pop() {
        while let Some(first) = further.first() {
        while let Some(label) = todo.pop() {
        while let Some(of @ (_, id, _)) = todo.pop() {
        while let Some(of @ (_, id, _)) = todo.pop() {
        while let Tm::App(f, _) = self.ast.get(head) {
        while let Tm::App(f, _) = self.ast.get(head) {
        while let Tm::App(f, arg) = self.ast.get(e) {
        while next < met.len().min(RECORDS) && !has_it(met[next].0) {
        whole: Option<(&Cx, &Val)>,
        whole: Option<(&Cx, &Val)>,
        whole: Option<(&Cx, &Val)>,
        whole: Span,
        why: &super::unify::UnifyError,
        {
        {
        {
        {
        {
        {
        {
        {
        {
        {
        {
        | View::Data { .. }
        | View::Labeled(_)
        | View::Record { .. } => true,
        | View::RecTy(_)
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = self.ast.get(call)
        })
        })
        })
        })
        })
        })
        }))
        }));
        });
        });
        });
        })?;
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
    #[allow(clippy::too_many_arguments)]
    #[allow(clippy::too_many_arguments)]
    #[allow(clippy::too_many_arguments)]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    (written.iter())
    )
    ) -> (String, String) {
    ) -> (Vec<Option<ImplicitBinder>>, Vec<Option<How>>) {
    ) -> (Vec<Option<ImplicitBinder>>, Vec<Option<How>>) {
    ) -> (Vec<Option<ImplicitBinder>>, Vec<Option<How>>) {
    ) -> (Vec<Option<ImplicitBinder>>, Vec<Option<How>>) {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> constructor_of_wrong_type::Owners {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> impl Iterator<Item = (Name, Option<antt_terms::syntax::RecordId>)> {
    ) -> Option<(Cx, Val, [Val; 2])> {
    ) -> Option<(OfARecord, Result<usize, &'a [String]>)> {
    ) -> Option<OfARecord> {
    ) -> Option<String> {
    ) -> Option<String> {
    ) -> Option<super::NamedSkeleton> {
    ) -> Option<usize> {
    ) -> Option<usize> {
    ) -> Option<Vec<super::GoalFace>> {
    ) -> String {
    ) -> String {
    ) -> TmId {
    ) -> type_mismatch::FieldElsewhere {
    ) -> Vec<(TmId, Cx, PFace)> {
    ) -> Vec<crate::matter::NamedItem> {
    ) -> Vec<Name> {
    ) -> Vec<Option<ImplicitBinder>> {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    // ------------------------------------------------------------------ checking
    // ------------------------------------------------------------------ synthesis
    // ------------------------------------------------------------------ types
    ///
    ///
    /// (Never inlined, and the refusal is mended in place.)
    /// (none today: every admitted record is entered with its fields — by the session when it
    /// (Not a path constructor, though one of one dimension synthesizes too: a text in which one
    /// (Of opened fields with one name the nearest is meant.)
    /// (spec §4.11), empty for anything else here — a variable's (an earlier record field's) and
    /// (§4.5)? — a point constructor of one admitted data type in prefix form (applied or
    /// [`Self::at_another_index`] of the two types alone.
    /// [`Self::global_skeleton`] of a global that is meant as other modules see it ([`Head::FromOutside`]): all of it, the blocks' parameters first.
    /// [`Self::name_as_written`] of a node of `ast`, which may be the arena of another member of the `mutual` block.
    /// [`Self::perhaps_with_arguments_too_many`] for a point constructor's call, whose count wants no evaluation: `over` explicit arguments more than it has explicit fields.
    /// `e`, a node of the arena in hand, with that arena.
    /// `fields`, a record's, as data of a message.
    /// `hname` has left over, this one among them, if `ty` takes none whatever comes ([`takes_no_argument`]). What each `?N` is comes last, as ever.
    /// `l ⊕ r`, and for the sections `(l ⊕◌)` and `(◌⊕ r)`. Where there is no text, or the name cannot be put together, it is the first candidate's own name. Either way it comes as a
    /// `name_at`: a text that `c` heads.
    /// `None`: one is too large to show.
    /// `sides` are elements of its family `ty` on a face: returns `cx`, the face's context, extended by `x̄`, `ty` at them, and each side applied to them. So on that face what
    /// `ty`: the type of what the argument is given to.
    /// `Π p̄.` over exactly those, and what follows is explicit.
    /// A declared global's implicit skeleton as a use HERE sees it: its whole leading telescope,
    /// A derived definition's implicit skeleton and determinedness (spec §6.7): the data type's,
    /// A derived definition's surface name, `X.no_confusion` / `X.ap_c` / `X.Below` … (spec §6.7,
    /// A face as it is written: not under a branch that entails it, where `i = 0` would read `⊤`.
    /// A point constructor of ONE admitted data type, or a path constructor of one dimension of
    /// a projection's (the field's) are looked up by the spine where it has the context.
    /// a right one would.
    /// A second run that was asked where the two types of this very refusal differ says so, and ends as a spent budget would. `ahead`: it is not known yet that they differ.
    /// A single formable point constructor in OPERATOR form with every place filled, heading `e`
    /// Adds a hint to `refusal`, which refused `argument` where a call of `hname` had become a path and a dimension was due: a lemma that ends in an equation may have been
    /// Adds advice to `refusal` if it says that `a` in `a [ φ ↦ u ]`, an application or a variable's or definition's name, is no type.
    /// Adds each of `names`, the hypotheses that the message tells of, to `refusal.related` as not in scope: no text names one, so a
    /// Adds the hint of [`Self::at_a_missing_field`] to the refusal of the call `e`, if an argument is a constructor that lacks an explicit field ahead of an implicit one: it may have
    /// Adds to `refusal` the hint that `f x.l` projects from `x`, if `argument` is such an `x.l`, ends the `call`, and is refused since `x` has no fields while the call has `l`.
    /// Adds to `refusal`, of `argument` in a call of the head `hname`, the hint that the call writes more arguments than the head takes, if it does ([`too_many`];
    /// Adds to `refusal`, of the projection at `span` from a term of the type `ty`, the hint that a call goes in brackets, if that is a function whose results have that field.
    /// Adds to `refusal`, which lies in the text or type `e`, the hint of the innermost application that has one. [`Self::cut_off_by_a_call`]'s advice replaces the refusal's own.
    /// against a type not yet determined it takes the mode switch a function application takes.
    /// An `elim` with no written motive was `refused`, or holes were met in it. If its scrutinee is a
    /// Appendix B).
    /// application or of that argument; of the call, unless the function has a place for every argument; of a later argument, if it has too few places.
    /// applied by the spine's operator-application arm.
    /// applied it to the blocks' variables already — the part after their parameters.
    /// aside; an operator application's operands count).
    /// bare), in operator form short of its fields, or a section of one: each synthesizes (its
    /// be put together.
    /// by one assignment of display names.
    /// case's prescribed boundary, the partial element `bd` it must extend and the expected type,
    /// coerces, the η-expansion that passes between them.
    /// cofibration or proof, an extension type (but for a path whose family takes no argument, before terms alone), a named or level argument, a type that is not determined yet, and one that is stuck ([`takes_no_argument`]).
    /// cofibration variable), for instantiating a codomain closure at it.
    /// cut to its PARAMETERS (the blocks' and its own) — every derived definition's type begins
    /// data type, the Π over its missing fields, or the arity error), so where it is checked
    /// decided a part of `e`'s type.
    /// Does the single-constructor form `e` STATE A TYPE OF ITS OWN where none is determined
    /// Each face by its clauses, with what stands there.
    /// elaborates the record, by `artifact.rs` when it loads the record's module).
    /// Else how to give it a list: where the tactic itself refused, unless its goal was undetermined.
    /// explicit arguments written, its explicit fields, its dimensions.
    /// field's own leading telescope and §4.11 verdicts (spec §4.9, §4.11) — the table entry of
    /// find their record by type, so this is asked here and not in the scope checker.
    /// given an argument too many.
    /// gives that name to another field, and the labels that lead there.
    /// Has the constructor `c` a function form as an OPERATOR or in a
    /// How each of `candidates`, if there are several, is written so that it alone is meant: behind its data type. One whose type cannot be named here is left out.
    /// How many EXPLICIT arguments the constructor spine `e` writes (named and level arguments
    /// How many of `more`, the written arguments after one that was refused, are left over once the head's type has taken what it can. `cod`: the type after the
    /// If one of the fields of `c` in `missing` is implicit, adds the hint that binders fill implicit fields too. `missing`: from the first missing field to the one that was refused.
    /// If one of the two types is an n-ary extension type and the other begins with at least n
    /// is solved at once, so it determines `ty` too.
    /// Is this a constructor section with places open (a λ: checked against a determined type by
    /// Is this spine headed by a constructor — for the constructor rule to check? A constructor
    /// it that `more`, the written arguments still to be read, can stand at. The skeleton is only the trigger: the second run walks the type ([`Self::left_over_after`]).
    /// its argument, and through a cubical subtype. It stops, with nothing told, at a dependent `Π`, an implicit place, a dimension,
    /// Its goal, and what stands for it.
    /// its record. It goes by the declarations, and computes nothing but the type of the variable from which `t` is projected: a field leads on if its type is written as a declared record.
    /// mode switch would decide the type at once.)
    /// module being checked is neither the record's nor below it. `r.f` and `record { … }`
    /// Moves a boundary refusal's two sides to the place that it points at. For `e` in `λ ī x̄. e`, where the cube takes `ī` alone and
    /// Of each field of the record `id` that can be named here: its label, and the declared record that its type is written as, if it is one.
    /// of the same spelling, not in scope, sees what the name in scope is.
    /// one, heading `e` in PREFIX form (`c a b`, not an operator application): its global, the
    /// or — met from inside the `module _` blocks it was declared in, where the core has
    /// other, a type and a pretype (docs/kernel/extension-types.md §10 (c)) between which nothing
    /// over, or the argument is a λ at a type that is no function's, which is told at its first binder.
    /// reader did not write. In operator form the name is put together from its written parts, with a hole where an operand stands: `◌⊕◌` for
    /// refused argument. `None`: none is left, or it cannot be told without an argument's value. The walk steps only over an explicit arrow whose codomain does not mention
    /// Said of the call's own argument alone ([`Self::is_of_the_argument_itself`]). Not where the check of the argument has solved anything (`solved`: [`super::solutions`] before it): what a wrong argument determines is not what
    /// SECTION counts standing alone (the rule peels its places off the expected type), not applied
    /// section? — a POINT constructor of an admitted data type with at least one field.
    /// short of its fields — `a ⊞ b` for a constructor of three explicit fields, alone or applied
    /// skeleton, which has none).
    /// solve. A type written for that variable is compared with `ty`, and an equation of that shape
    /// source does not bind.
    /// step. (Out of line: `check` goes as deep as the term.)
    /// term and no variable: a note that no pattern takes the term's place in the cases' goals (spec §4.10), and
    /// term that shows it does not paste back.
    /// text writes it, escapes and all ([`crate::names::written`]), and a message states it as it is.
    /// that they stand in. A `use` line can rename a constructor (`use MA.{a1 as t}`), so a candidate's own name may be one that the
    /// The advice for the application `e`, if its head is a call that ends in a word and a name with no `)` next, `rw e at f`, and `refusal` is that call's: the type of `f` is not determined.
    /// The candidates for the constructor heading `e` (which [`Self::con_headed`] vouched for).
    /// the core; synthesized, where it must be, through the constructor's function form)?
    /// The data types that declare the candidates of a constructor's name, as a datum of a message; none, if none of them is admitted. So that a reader who meant a definition
    /// The entry the innermost binder of `cx` stands for (a fresh variable, dimension or
    /// The field `k` of `t`, if it is of a declared record too.
    /// The fields that lead from the record `id` to the nearest record further in that has the field `wanted`. Empty if none is found.
    /// The first explicit field that `places` arguments do not reach, if an implicit field follows it.
    /// The goal a hole at `span` leaves (spec §7.2): the context, what is assumed there, a path
    /// The head's name, for reporting an omitted implicit of it (empty for a head without a
    /// The hint for a tactic's bare name among the arguments of an application or a call, `suc search lem`. That the next argument may have been meant for it: for a refusal of the
    /// The hint for the application `e`, if `form` is an `elim [ … ]` with no scrutinee, the head of `e` is a hypothesis that a case names at a constructor with no recursive field that is a function, and `refusal` is a mismatch at the argument that stands
    /// The hint for the application `e`, if `refusal` is that its head, a tactic's call, takes no such argument: `rw e at h ?`.
    /// The implicit skeleton of an application's head: a declared global's leading telescope
    /// The implicit skeleton of FIELD `k` of the admitted record `id` as `r.f` meets it: the
    /// The innermost variable that the text here can name whose type is `ty`, where `ty` is the
    /// The labels of the projections that `t` is, in order, if they are from a variable or a definition. Else none.
    /// The labels that this module may write after `of`: the record's own first, then those behind what it opens.
    /// The leading binders of the type of field `k` of `id`, `Some` for an implicit one.
    /// The mode switch's complaint: `actual` where `expected` is wanted, with the solver's reason
    /// The module that declares `id`, a record with a field, and the record's own name.
    /// The name and span of the constructor heading `e` (which [`Self::con_headed`] vouched for).
    /// The name as it is written at `node`, a head or an operator application ([`Self::constructor_as_written`]). `None`: there is no text, or the name cannot
    /// The name by which a refusal speaks of a constructor's candidates: the name as it is written at `node`, the head or the operator application
    /// the name messages use, `R.f`. `None` for a record with no entry in this session's table
    /// the projection function `R.f` past the record's parameters and the record position — with
    /// The refusal of a constructor checked against something that is not a data type. `whole`: when the core peeled binders
    /// The refusal of a constructor whose `target`, at the indices `mine`, is not `expected`.
    /// The refusal of a constructor's name, at `head_span`, none of whose `candidates` builds `expected`.
    /// The refusal of an argument at `span` that is written after a term of the type `ty`, which is no function or extension type. `over`: how many explicit arguments the call of
    /// The refusal of what needs `name`, which was not admitted ([`Elab::rests_on`]), with `finding` as its matter.
    /// the refusal quotes has the type of the place. `None`, and the sides stay as they are, if a binder is a pattern or the binders stop inside a cube's dimensions.
    /// the two ways on. Only where a goal may depend on the term: the refusal's words, or the goal of a hole in a case, show a
    /// The type of the field `f` of `t`, whose type `ty` is in head form.
    /// The value that has the field `label`, and the field's number: `of`, or one behind the fields that its record opens for this module. Or an opened field whose line
    /// this is deliberate). `cod`: the head's type after the refused argument. `tele`: the head's skeleton, or the rest of it; `from`: the first position in
    /// to arguments: that is its λ met by arguments, whose type would have to be inferred.
    /// to fewer further arguments than remain: a function head like the prefix form,
    /// to reach `expected`, the unpeeled type and its context. It is shown instead, since `expected` may mention variables that the
    /// unsolved metavariable `m` applied to distinct variables, and `m` is one that a comparison may
    /// variable that the text can write there; and, at holes alone, the term's head, if that is no definition or gives evidence ([`Self::gives_evidence`]). (A goal that hides the term in a definition is told once it is refused.) That is read off what is printed already, so the note costs the declaration no
    /// waits for such a type to be determined, and then goes by it, is admitted, and the
    /// Where the field `wanted`, written at `at`, which the record `id` of `t` lacks, can be had: by dropping projections that are written on `t`, or by adding projections through the fields of
    /// where the form's type has an implicit position.
    /// Whether `candidates` are `Prim.refl` alone, and `whole` is an extension type, as a path's is.
    /// Whether `e` is written as a dimension, or as an attempt at that: a hole, a blank, `i ∧ j`. `None`: it is a variable, whose type tells.
    /// Whether `refusal` says that `argument` as a whole does not fit its place, as a last word on the text: it stands at the argument and is not that of a call with arguments left
    /// Whether `ty` is a declared record with a field that `label`, in braces, names, and that can be named here.
    /// Whether `ty` is a function type whose results, after at most `most` arguments, have a field or a component `label` of their own.
    /// Whether the declared result of `g` names an explicit argument, as that of `dec_le a b : Dec (a ≤ b)` does, so that an `elim`'s cases get what they need from their patterns.
    /// Whether the text being checked may not name field `k` of the record `id`: the field is not marked `pub`, and the
    /// Whether this module may project the labels `way`, one after the other, from `of`.
    /// Whether this run was asked where the two types of a refusal at `span` differ.
    /// Πs over `𝕀`, that n (for the η-expansion hint of a line/cube mismatch).
    /// — or, for an n-cube's extension type on one side and n nested lines (Π over 𝕀) on the
    expected_record, type_mismatch, unsupported,
    fn a_call_is_applied(&self, e: TmRef, refusal: &ElabError) -> Option<String> {
    fn at_another_index(
    fn con_function_formable(&self, c: crate::ast::GlobalId) -> bool {
    fn con_op_short(&self, e: TmRef) -> bool {
    fn con_prefix_shape(&self, e: TmRef) -> Option<(crate::ast::GlobalId, usize, usize, usize)> {
    fn con_states_own_type(&self, e: TmRef) -> bool {
    fn cut_off_by_a_call(&self, e: TmRef, refusal: &ElabError) -> Option<String> {
    fn derived_skeleton(
    fn face_terms(
    fn field_skeleton(
    fn field_ty(&self, cx: &Cx, st: &mut Reader<'_, '_>, ty: Val, t: TmId, f: Name) -> Val {
    fn fields_and_their_records(
    fn given_to_a_hypothesis(
    fn gives_evidence(&self, g: crate::ast::GlobalId) -> bool {
    fn gives_the_field(
    fn holder_of(
    fn is_of_the_argument_itself(&self, refusal: &ElabError, argument: TmRef) -> bool {
    fn is_to_point_at(&self, span: Span) -> bool {
    fn left_by_a_call(&self, mut e: TmRef, refusal: &ElabError) -> Option<String> {
    fn left_over_after(
    fn line_vs_cube(&self, cx: &Cx, st: &mut Reader<'_, '_>, a: &Val, b: &Val) -> Option<usize> {
    fn may_be_a_dimension(&self, e: TmRef) -> Option<bool> {
    fn may_project(
    fn on_each_clause(
    fn open_con_section(&self, e: TmRef) -> bool {
    fn owners_of(
    fn point(
    fn record_goal(
    fn refl_at_a_path(
    fn whole_skeleton(
    format!(
    match ty {
    pub(crate) fn binders_of_a_field(
    pub(crate) fn field_is_hidden(&self, id: antt_terms::syntax::RecordId, k: usize) -> bool {
    pub(crate) fn fields_as_data(&self, fields: &[Name]) -> Vec<crate::matter::NamedItem> {
    pub(crate) fn node_key(&self, e: TmRef) -> (usize, TmRef) {
    pub(super) fn a_field_elsewhere(
    pub(super) fn applied_to_an_argument_too_many(
    pub(super) fn at_a_missing_field(
    pub(super) fn at_the_further_binders(
    pub(super) fn behind_their_types(
    pub(super) fn beside_a_short_constructor(&self, refusal: ElabError, e: TmRef) -> ElabError {
    pub(super) fn con_candidates(&self, mut e: TmRef) -> Vec<crate::ast::GlobalId> {
    pub(super) fn con_head(&self, mut e: TmRef) -> (String, Span) {
    pub(super) fn con_headed(&self, mut e: TmRef) -> bool {
    pub(super) fn con_written_explicit(&self, mut e: TmRef) -> usize {
    pub(super) fn constructor_as_written(
    pub(super) fn derived_name(
    pub(super) fn face_name(&self, cx: &Cx, st: &mut Reader<'_, '_>, face: Val) -> TmId {
    pub(super) fn finds_to_rest_on(
    pub(super) fn global_skeleton(
    pub(super) fn head_name(&self, head: TmRef) -> String {
    pub(super) fn hole_as_told(
    pub(super) fn index_of_a_constructor(
    pub(super) fn labels_from_a_name(&self, mut t: TmId) -> Vec<String> {
    pub(super) fn last_entry(&self, cx: &Cx, st: &mut Reader<'_, '_>) -> Val {
    pub(super) fn leading_to(&self, id: antt_terms::syntax::RecordId, wanted: Name) -> Vec<Name> {
    pub(super) fn mismatch(
    pub(super) fn missing_before_an_implicit_field(
    pub(super) fn name_as_written(&self, node: TmRef) -> Option<String> {
    pub(super) fn name_as_written_in(&self, ast: &crate::ast::Ast, node: TmRef) -> Option<String> {
    pub(super) fn names_a_field(&self, st: &mut Reader<'_, '_>, ty: Val, label: &str) -> bool {
    pub(super) fn not_a_data_type(
    pub(super) fn note_an_elim_at_a_term(
    pub(super) fn of_a_constructors_argument(
    pub(super) fn of_another_data_type(
    pub(super) fn of_what_is_restricted(&self, a: TmRef, mut refusal: ElabError) -> ElabError {
    pub(super) fn offered(
    pub(super) fn opened_field(
    pub(super) fn perhaps_applied_first(
    pub(super) fn perhaps_left_by_a_call(&self, mut e: TmRef, refusal: &mut ElabError) {
    pub(super) fn perhaps_one_too_many_for_a_path(
    pub(super) fn perhaps_projected_from_the_call(
    pub(super) fn perhaps_with_arguments_too_many(
    pub(super) fn refers_to_its_own_group(&self, name: &str, span: Span) -> ElabError {
    pub(super) fn telescope_of(
    pub(super) fn variable_of_undetermined_type(
    pub(super) fn where_a_record_is_declared(
    pub(super) fn with_unnamed_hyps(mut refusal: ElabError, names: &[String]) -> ElabError {
    pub(super) fn wrong_number_of_levels(
    ShownTerm, constructor_of_wrong_type, depends_on_unadmitted, expected_function_type,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
//! Words on terms (spec §4.2 to §4.8): hints for refusals, and the records of holes.
/// (spec §4.5 "numerals"). The term is that many constructors deep. The bound is near where
/// `antt_terms::STACK_BYTES` of stack ends, for the kernel's check and for read-back.
/// A term, the declared record that its type is, and that record's application.
/// How many of `written` are explicit arguments.
/// only a match on an equation of types, which the text has not made, could turn it into a function type. Not so a type that is stuck, on a definition that does not unfold here or on a variable: `T x` may be a function type once `x` is known.
/// refused at its place; else all fitted, and these are left over.
/// The hint on a call of `hname` that writes `over` explicit arguments more than it takes. `refused`: an argument before them was
/// The largest numeral that may be checked against a data type shaped like the natural numbers
/// Whether a type of this head form takes no argument, whatever is unfolded, solved or matched on later: a universe, a data type, a record type. A variable by itself counts too:
/// Which of a type's leading binders its declaration has in `{ }` or `⦃ ⦄` (spec §4.11). A type does not show that, so whoever checks a part against the same type hands it on.
fn explicit(written: &[(Span, Arg)]) -> usize {
fn too_many(over: usize, hname: &str, refused: bool) -> String {
impl Elab<'_> {
impl Elab<'_> {
impl<'a> Elab<'a> {
pub(crate) type Positions<'p> = &'p [Option<ImplicitBinder>];
pub(super) const UNARY_NUMERAL_MAX: u64 = 700_000;
pub(super) fn takes_no_argument(st: &Reader<'_, '_>, ty: &View) -> bool {
pub(super) type OfARecord = (TmId, antt_terms::syntax::RecordId, Val);
use antt_terms::syntax::{Name, SortRef, Tm as K, TmId};
use crate::ast::{Arg, Head, ImplicitBinder, LamBinder, Tm, TmRef};
use crate::elab::shows::kcx::*;
use crate::matter::{
use crate::report::{Note, NoteKind};
use crate::span::Span;
use super::determined::How;
use super::error::{ElabError, ElabErrorKind as EK};
use super::{Cx, Elab, Goal, KernelRef, View, view, view_unless_defined};
use super::{FaceIs, PFace};
}
}
}
}
}
}
};
