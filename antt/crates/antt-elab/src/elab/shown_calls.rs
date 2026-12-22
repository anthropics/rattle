























































































































































































                                    inner.call.extend(fields.iter().copied().map(Made::Of));
                                    inner.call.push(at_the_fields);
                                (b.as_ref()).is_none_or(|b| self.is_solution(found, way, *a, b))
                                .and_then(|natives| natives.scalar(lit.ext))
                                .filter(|of| of.ext_of_data(split.con.data) == Some(lit.ext))
                                .is_some_and(|of| of.peel(&lit.bytes).con == split.con.con)
                                as_at_first: false,
                                bound_to: None,
                                con: *c,
                                continue;
                                data: sort.data,
                                holders.push(d);
                                listed.extend((!listed.contains(&this)).then_some(this));
                                Made::Of(thing) if thing == matched => {
                                new |= k == sort.sort;
                                other => inner.call.push(other),
                                rest = under;
                                self.beneath(found, way, a.tm, b.tm, Some(name))
                                self.level(found, way, &ts.level_arg(ls, i), &read.levels[i])
                                taken.push(new());
                                thing,
                                true
                                way.at = way.beneath(way.at, Bind::Let(Part { tm: *field, at }));
                                }
                            && (0..ls.len()).all(|i| {
                            && (pa.iter().zip(&read.args)).all(|(a, b)| {
                            && ls.len() == read.levels.len()
                            && pa.len() == read.args.len()
                            && self.alike_where(found, way, typed, pu, gu)
                            (None, None) => both!(a.tm, b.tm, own),
                            (None, None) => self.alike(found, way, a.tm, b.tm),
                            (self.natives)
                            (Some(_), Some(_)) => both!(a.tm, b.tm, own + 1),
                            (Some(_), Some(name)) => {
                            .then(|| ts.add(Tm::Lam(ts.name("x"), ts.add(Tm::Var(Ix(0))))))
                            // (an argument that nothing tells is one that the function never uses: whatever the pattern has there will do)
                            // (met before: cases can share a node)
                            _ => false,
                            _ => false,
                            _ => false,
                            after: after.len() as u32,
                            antt_terms::syntax::ConRef {
                            args,
                            break;
                            break;
                            break;
                            continue;
                            env: depth as u32,
                            fields.len() as u32,
                            fields.push(new());
                            function: shape.shown,
                            given.push(of);
                            given.push(u);
                            here.applied.push(Applied::To(held, None));
                            holds_no_more: false,
                            if holders.last() != Some(&d) || !listed.contains(&this) {
                            if matches!(kind, FieldKind::Rec { .. }) {
                            let fields = split.fields.clone().enumerate();
                            let held = Held {
                            let holders = it.waiting.entry(motive).or_default();
                            let listed = it.listed.entry(motive).or_default();
                            let lit = ts.get_lit(l);
                            let this = eliminator(motive, k, own.iter().copied()).1;
                            let Tm::Lam(_, motive) = ts.get(motive) else {
                            match *made {
                            memo.after,
                            None => false,
                            None => return false,
                            proposed: true,
                            recurses_on: Vec::new(),
                            return false;
                            Some(_) => break,
                            Some(k) => self.applied(found, way, k, &pa, g),
                            taken.extend(fields.last().copied());
                            taken[memo.binders - 1].1,
                            taken[memo.binders - 2].1,
                            Tm::Lam(_, under) => {
                            todo.extend(fields.map(|(i, field)| (field, ts.arg(args, i))).rev());
                            true
                            true
                            true
                            ts.level_arg(levels, i) == Level::param(LevelParam(i as u32), 0)
                            under = f;
                            under = of;
                            unsure: Vec::new(),
                            way.given.push(None);
                            }
                            }
                            }
                            }
                            }
                            })
                            })
                            },
                            };
                            };
                        && !antt_text::print::occurs(ts, f, depth - 1 - level) => {}
                        && (0..levels.len()).all(|i| {
                        && after.len() == here.applied.len()
                        && def.level_params == shape.level_params
                        && let Some(args) = here.found(matched, &after)
                        && let Some(body) = def.body.term()
                        (closed(from) && closed(to) && asking.one_term(from, to))
                        (None, _) => self.applied(found, way, k, &[], g),
                        (None, None) => Then::Is(part),
                        (None, Some(params)) => Then::Memo { memo: part, params },
                        (own[data.nparams() + sort.sort as usize], taken[own.len()].0);
                        (Pending::Arg(_) | Pending::Handed(_), Tm::App(f, u)) => {
                        (Pending::Proj(k), Tm::Proj(of, h)) if *k == h => {
                        (self.abstracted_over(&all[..before.len()], depth, f)).is_some()
                        (Some(k), _) => Then::Binder(k),
                        (Some(split), Tm::Con(c, args)) if c == split.con => {
                        (Some(split), Tm::Lit(l)) if split.fields.is_empty() => {
                        (wrappers.get(&d)).and_then(|given| Memo::of(globals, d, *given))
                        ) else {
                        );
                        .all(|(i, field)| self.is_the_literal(ts.arg(fields, i), ext, field))
                        .all(|(p, g)| self.alike(found, way, *p, *g))
                        .and_modify(|two| *two = None)
                        .and_then(|beyond| binder_at(over, &[], beyond as usize)),
                        .and_then(|l| here.holds[l].bound_to);
                        .checked_sub(1 + i as usize)
                        .collect::<Option<Vec<TmId>>>()
                        .iter()
                        .map(|(known, more)| [known, more].concat());
                        .map(|a| a.1)
                        .map(|level| ArgumentFrom::Env(level as u32)),
                        .or_insert(clause.holds_no_more.then_some(clause));
                        // (`Y.rec_below p̄ P F x` is `F x (Y.below p̄ P F x)`, where `Y` has no index)
                        // (a definition's body stands beneath nothing)
                        // (at the function's own level parameters, so that the levels of a closure over its body are those of the call)
                        // (the argument knows nothing of the `own` binders, which `g` may then not mention either)
                        // the fields, and what the case is applied to: a recursive field is followed by its hypothesis
                        _ => false,
                        _ => false,
                        _ => here.applied.push(Applied::To(held, Some((u, depth)))),
                        _ => named.extend(called(step)),
                        _ => None,
                        _ => None,
                        _ => None,
                        _ => return None,
                        alike
                        alike
                        alike
                        ArgumentFrom::Env((holds.len() - 1 - index) as u32)
                        as_at_first: false,
                        beneath: 0,
                        beneath: 0,
                        body,
                        body: after(k),
                        bound: Vec::new(),
                        bound: Vec::new(),
                        bound_to: Some((u, depth)),
                        break;
                        break;
                        break;
                        break;
                        break;
                        break;
                        break;
                        break;
                        break;
                        break;
                        escapes |= level.is_some();
                        f == h && both!(x, y, own + k as u32)
                        f == h && both!(x, y, own)
                        f == h && self.alike(found, way, a, b)
                        false => (a.iter().zip(&b)).all(|(a, b)| match (a.binder, b.binder) {
                        false => (a.iter().zip(&b)).all(|(a, b)| match (a.binder, b.binder) {
                        for (&motive, k) in own.iter().skip(motives).zip(0..data.nsorts() as u32) {
                        for _ in 0..own {
                        for kind in &con.kinds {
                        for made in &here.call {
                        for thing in [new(), matched] {
                        found.at_a_memo = shape.map(|shape| (memo.below, shape));
                        found.push((eliminator(motive, sort.sort, own.iter().copied()), clause));
                        here.enter(0);
                        if !here.comes_back_well_typed(globals, shape.shown, (motive, matched)) {
                        if con.dims != 0 {
                        if self.fields && !matches!(ts.get(spine(ts, g).0), Tm::The(..)) =>
                        inner.applied.extend(taken.into_iter().rev().map(at_first));
                        inner.call.clear();
                        j >= own + depth && j - own - depth == i - own - solution.beneath
                        labels.insert(0, label);
                        let ((f, a), (h, b)) = (ts.field(fs, k), ts.field(gs, k));
                        let ((f, a), (h, b)) = (ts.field(fs, k), ts.field(gs, k));
                        let ((f, x), (h, y)) = (ts.field(fs, k), ts.field(gs, k));
                        let ((f, x), (h, y)) = (ts.field(fs, k), ts.field(gs, k));
                        let (d, mut new) = (DefId(id as u32), false);
                        let (mark, at) = (way.mark(), way.at);
                        let (mut fields, mut taken) = (Vec::new(), Vec::new());
                        let (mut own, motives) = (spine(ts, t).1, data.nparams());
                        let (Some(motive), Some(step), 1) = (
                        let alike = f == h && self.alike(found, way, a, b);
                        let alike = opened && self.alike(found, way, rest, g);
                        let alike = self.alike_where(found, way, false, args[j], g);
                        let at = (head.at, levels, indices);
                        let at_the_fields = Made::Con(
                        let case = own[data.nparams() + data.nsorts() + con.method_index as usize];
                        let clause = EliminatorOf {
                        let con = &data.cons[*c as usize];
                        let index = holds.iter().position(|held| *held == Some(k))?;
                        let matched = taken[memo.binders].0;
                        let mut inner = here.clone();
                        let opened = pa.iter().all(|field| match ts.get(rest) {
                        let shape = here.shape(&steps, function, &own, at);
                        let Some(read) = self.call_within(g, way.given.len() as u32) else {
                        let Some(taken) = here.take(memo.binders + 1, memo.binders) else {
                        let typed = way.types_its_arguments(ts, Part { tm: ph, at: way.at });
                        match fields {
                        match Self::binder(found, way, i) {
                        None => return Some(head),
                        None if indices == 0 => self.mentioned(ts, params, 0),
                        Ok(Bind::Bound(level)) => return Some((level, labels)),
                        own.truncate(data.elim_shared());
                        part.tm = of;
                        Pending::Arg(part) => self.alike_at(found, way, *part, *u),
                        Pending::Arg(part) if part.at == at => Some(part.tm),
                        Pending::Handed(bind) => self.is_bound(found, way, *bind, *u),
                        Pending::Proj(_) => true,
                        read.shown == d
                        return false;
                        self.alike_where(found, way, false, pf, gf)
                        self.applied(found, way, k, &args, g)
                        self.enter_the_splits(globals, &function);
                        self.is_its_memo(&mut found, &mut way, memo, params, after(k))
                        Some(case) => head = case,
                        Some(None) if fixed() => self.mentioned(ts, &[motive], 0),
                        Some(rest)
                        Some(Some(domain)) => self.mentioned(ts, &[*domain], k as u32),
                        Some(ts.add(Tm::Var(Ix(i + more))))
                        step = of;
                        t = body;
                        t = step;
                        thing: new(),
                        Tm::Lam(_, beneath) => _ = steps.insert(beneath),
                        Tm::Let(..) => here.holds.push(held),
                        Tm::Var(Ix(i)) => depth.checked_sub(1 + i as usize).map(|l| here.holds[l]),
                        todo.extend(own.iter().skip(motives + data.nsorts()).filter(|_| new));
                        todo.push((case, inner));
                        true => x == y || matches!(x, Tm::Sys(_)),
                        true => x == y || matches!(x, Tm::Sys(_)),
                        way.at = at;
                        way.at = way.beneath(way.at, Bind::Bound(*level));
                        way.at = way.beneath(way.at, Bind::Bound(way.given.len() as u32));
                        way.back_to(mark);
                        way.given.push(Some(h));
                        way.given.truncate(depth as usize);
                        way.place = way.place.then(true);
                        || !here.comes_back_well_typed(globals, shape.shown, (motive, matched))
                        }
                        }
                        }
                        }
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
                        }),
                        });
                        };
                        };
                        };
                        };
                    && (0..fs.len()).all(|k| {
                    && (0..fs.len()).all(|k| {
                    && (0..fs.len()).all(|k| {
                    && (0..fs.len()).all(|k| {
                    && (0..short).all(the_last)))
                    && (0..xs.len()).all(|i| both!(ts.arg(xs, i), ts.arg(ys, i), own))
                    && (0..xs.len()).all(|i| self.alike(found, way, ts.arg(xs, i), ts.arg(ys, i)))
                    && (peeled.fields.iter().enumerate())
                    && (pending.iter().zip(&given).skip(free)).all(|(next, u)| match next {
                    && (to_below.iter().zip(&given).skip(params + 1))
                    && component == shape.component.map(taken)
                    && let (all, Some(own)) = (here.pending.clone(), here.own(rest, head.at))
                    && let Some(rest) = here.pending.len().checked_sub(memo.binders)
                    && let Some(step) = wrappers.get(&d).and_then(|given| args.get(given - 1))
                    && matches!(ts.get(spine(ts, body).0), Tm::Elim(..));
                    && peeled.fields.len() == fields.len()
                    && shape.component.is_none()
                    && shape.levels.len() == levels.len()
                    && shape.then[..given].iter().any(is_matched)
                    && xs.len() == ys.len()
                    && xs.len() == ys.len()
                    &clause,
                    &mut found,
                    &ts.level_arg(levels, i),
                    &ts.level_arg(shape.levels, i),
                    &way,
                    (&rebuilt, &hangs),
                    ((over + later).checked_sub(j as usize).filter(|k| *k < over)).map(Ok)
                    (_, Tm::App(gf, gu)) => {
                    (here.head, here.pending) = (head, all);
                    (self.clauses.entry(motive))
                    (Some(function), false, false) if !numbered => {
                    (Some(function), true, _) => _ = self.waiting_too.insert(holder, function),
                    (Some(k), Some(args)) => {
                    (Tm::Def(d, ls), Tm::App(..) | Tm::Proj(..)) if is_an_elimination(ts, g) => {
                    (Tm::The(_, mut rest), _)
                    (Tm::Var(Ix(i)), _) if way.is_looked_for(way.at, i) => {
                    *c,
                    .all(|(a, u)| self.alike_where(found, way, true, *a, *u));
                    .all(|next| match (next, ts.get(under)) {
                    .collect::<Option<Vec<Level>>>()?;
                    .collect::<Option<Vec<TmId>>>();
                    .computed
                    .flat_map(|c| c.through.iter().copied()),
                    .flat_map(|memo| [memo.wrapper, memo.below]),
                    .iter()
                    .iter()
                    .iter()
                    .map(|i| way.level(head.at, &ts.level_arg(levels, i)))
                    .map(|next| match next {
                    .memo
                    .rev()
                    .then(|| (c, (0..fields.len()).map(field).collect()))
                    .unwrap_or_else(|| ts.add(Tm::Con(con, ts.args(&fields)))),
                    // (a binder of the function, applied)
                    // (a field is dropped only if `f` does without it)
                    // (a pattern that opens a record, `the (Π c̄. B) (λ c̄. rest) x.f₁ … x.fₙ`, computes to `rest` with the fields for `c̄`)
                    // (Each argument of the call must be found. No component may be taken of the eliminator.)
                    // (the eliminator of its first split can be bound above its λs)
                    // (what the type mentions at which it is given anew, if that type is the same each time)
                    // the eliminator's own arguments, which are written with it, and what is eliminated
                    _ => false,
                    _ => false,
                    _ => false,
                    _ => None,
                    _ => None,
                    _ => None,
                    _ => None,
                    _ => Ok(j == k),
                    _ => return None,
                    _ => return None,
                    _ => {}
                    _ => {}
                    _ => {}
                    ArgumentFrom::Con(split.con, split.fields.len() as u32)
                    at,
                    at: way.at,
                    at: way.at,
                    beneath: 0,
                    beneath: 0,
                    beneath: arg.beneath + lift,
                    body,
                    body: *a,
                    body: arg.body,
                    bound: bound.collect(),
                    bound: Vec::new(),
                    bound: Vec::new(),
                    break;
                    break;
                    case,
                    component = Some((k, args.len()));
                    component = Some((k, then.len()));
                    con: *c,
                    continue;
                    data: sort.data,
                    domains.push(Part { tm, ..motive });
                    else {
                    env: 0,
                    f
                    field => at_the_place(field),
                    field if field.beneath == 0 => Some(field.body),
                    field,
                    fields.iter().any(|field| field.0),
                    fields.iter().any(|field| field.1),
                    for c in &of_the_sort.cons {
                    found.binders[binder] = Some(Solution {
                    found.levels[alpha.0 as usize] = Some(l);
                    found.told.push(binder);
                    frame: way.frames.len() as u32,
                    globals,
                    head = f;
                    head = of;
                    here.applied.push(Applied::Component(component));
                    here.enter(beneath);
                    here.holds.push(held);
                    here.passes(globals, types, (indices, true), rest);
                    here.through.extend([memo.wrapper, memo.below]);
                    if !(apart && self.alike_where(found, way, true, *a, u)) {
                    if !is {
                    if let Some(memo) =
                    if let Tm::Lam(_, motive) = ts.get(motive)
                    if of_the_sort.nindices != 0
                    if ts.get(u) == Tm::Var(Ix(depth - 1 - level))
                    if untouched {
                    indices: indices.len(),
                    labels.insert(0, label);
                    let (at, held) = (&args[own..own + memo.after], args[own + memo.after]);
                    let (motive, indices) = (memo.binders - 2, memo.after - 1);
                    let (motive, matched) =
                    let after = here.handed_on();
                    let apart = (fields.as_ref()).is_none_or(|all| {
                    let bound_to = depth
                    let fields = self.paths_apart(way, args);
                    let fixed = || fixed_types(globals, (motive.tm, indices + 1), &asked(k));
                    let held = held.unwrap_or_else(|| Held {
                    let held = match ts.get(u) {
                    let here = term.filter(|(_, beneath)| *beneath == depth);
                    let is = match (&way.split[k], ts.get(g)) {
                    let more = match k.checked_sub(indices + 1).map(|j| domains.get(j)) {
                    let mut fields = (0..fields.len()).map(|k| ts.field(fields, k));
                    let mut step = *step;
                    let of_the_sort = &data.sorts[sort.sort as usize];
                    let own = shape.own.len();
                    let Some((_, value)) = fields.find(|(name, _)| *name == component) else {
                    let Some((value, beneath)) = bound_to else {
                    let Some(Applied::Component(component)) = here.applied.pop() else {
                    let Some(Applied::To(held, _)) = here.applied.pop() else {
                    let Some(data) = globals.data(sort.data) else {
                    let Some(def) = globals.def(d) else {
                    let Some(own) = taken[..data.elim_shared()]
                    let Some(taken) = here.take(data.elim_shared() + 1, data.elim_shared()) else {
                    let step = applied_to_the_first(ts, t, args.len(), own);
                    let tm = ts.arg(fields, k);
                    let tm = ts.arg(fields, k);
                    let types = (&own[..motive], own[motive]);
                    let untouched = here.variables.iter().all(|v| !v.moved);
                    let variable = &mut self.variables[variable];
                    levels,
                    match (binder.filter(anew), memo_of(globals, looked, part)) {
                    match a.is_empty() {
                    match a.is_empty() {
                    match hypothesis_fires(steps, way, h, pending) {
                    match ts.get(step) {
                    match ts.get(t) {
                    memo,
                    named.extend(called(value).filter(|_| numbered));
                    names.push(x);
                    None => (self.holds.iter().rposition(|held| held.thing == thing))
                    None => false,
                    None => false,
                    None => None,
                    None => return Some(head),
                    None => {
                    None if head == t => {
                    of
                    Ok(Bind::Let(of)) if !self.anew.contains(&of) => todo.push((of, 0)),
                    Ok(Bind::Variable(k)) => found.push(k),
                    other => other,
                    own: own.clone(),
                    pending.push(Pending::Arg(Part { tm, at }));
                    pending.push(Pending::Proj(component));
                    Pending::Arg(Part { tm, at })
                    Pending::Arg(part) => part.at,
                    Pending::Proj(_) | Pending::Handed(_) => head.at,
                    Pending::Proj(component) => Err(*component),
                    Place::Fixes => Place::Path,
                    rest
                    return false;
                    return false;
                    return false;
                    return false;
                    return None;
                    return None;
                    return None;
                    return self.computed_alike(found, way, p, g);
                    return Some(head);
                    return Some(head);
                    return true;
                    return true;
                    return true;
                    return true;
                    return true;
                    self.built(way, Pending::Arg(Part { tm, at }))
                    self.enter(globals, sort, Shape { shown, ..shape });
                    self.enter_the_splits(globals, &Function { shown, ..function });
                    self.is_the_memo(memo, step, at, held)
                    self.looked.insert(d, body);
                    self.memos.insert(d);
                    Some((held.thing, here.map(|(t, _)| t)))
                    Some(ArgumentFrom::Env(lead + place_of(&shape.kept, k) as u32))
                    Some(case) => head = case,
                    Some(j) => ArgumentFrom::After(j as u32),
                    Some(j) => Some(ts.add(Tm::Var(Ix(more - 1 - j as u32 + under)))),
                    Some(j) => {
                    Some(k) => self.applied(found, way, k, &[], g),
                    Some(k) => Some(ArgumentFrom::After(k as u32)),
                    Some(Solution {
                    sort.data,
                    sort: SortRef { sort: of, ..sort },
                    t = of;
                    t = under;
                    t = under;
                    t = value;
                    t = value;
                    that_computes(globals, looked, holder, level_params, body, called)
                    Then::Again(binder) => self.applied(&mut found, &mut way, binder, &[], after(k)),
                    Then::Binder(_) => true,
                    Then::Handed(bind) => self.is_bound(&mut found, &mut way, bind, after(k)),
                    Then::Is(part) => self.alike_at(&mut found, &mut way, part, after(k)),
                    Then::Memo { memo, params } => {
                    through.push(d);
                    tm: *tm,
                    tm: value,
                    Tm::DataTy(sort, _) => Some(ts.add(Tm::Con(constant(sort)?, ts.args(&[])))),
                    Tm::Def(d, _) if looked.contains_key(&d) => todo.extend(args),
                    Tm::Elim(..) => todo.extend(args),
                    Tm::Elim(sort, _) if let Some(data) = globals.data(sort.data) => {
                    Tm::Lam(_, under) => todo.push(under),
                    Tm::Let(_, _, value, under) => todo.extend([value, under]),
                    Tm::Pi(_, _, rest) if found.paths.contains(&k) => {
                    Tm::Pi(_, from, to) => {
                    Tm::Proj(of, label) if self.fields => {
                    Tm::Var(Ix(i)) => (way.look(part.at, i).err())
                    Tm::Var(Ix(i)) => match way.look(part.at, i) {
                    Tm::Var(Ix(i)) => self.look(part.at, i).ok(),
                    Tm::Var(Ix(j)) => {
                    todo.extend(split.fields.clone().rev().map(|field| (field, false)));
                    todo.push((k, true));
                    todo.push(here);
                    todo.push(value);
                    true
                    under
                    variable.moved = true;
                    variable.rests_on = (variable.rests_on.take().zip(more))
                    way.place = place.then(false);
                    while let Tm::Let(_, _, _, of) = ts.get(step) {
                    {
                    {
                    {
                    {
                    {
                    || !levels.iter().enumerate().all(own)
                    || (0..k).any(|i| !free[i] && !told(i) && mentions(domains[k], k, i)))
                    || (k + 1..n).any(|j| !free[j] && mentions(domains[j], j, k))
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    } else if is_numbered(globals, d)
                    } else {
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
                !bound.contains(&level) && antt_text::print::occurs(ts, g, depth - 1 - level)
                && !(given.is_empty() && (globals.def(its).and_then(|d| d.body.held())).is_some_and(|body| matches!(ts.get(body), Tm::LamP(..))))
                && !is_numbered(globals, d)
                && !lifted_out(&def.name)
                && (0..ls.len()).all(|i| ts.level_arg(ls, i) == ts.level_arg(ms, i))
                && (mentions(rest, n, k)
                && (put_off.iter()).all(|(p, g)| found.level(p).as_ref() == Some(g))
                && (rest.iter().zip(&last))
                && (shape.then.iter().enumerate().take(given)).all(|(k, then)| match *then {
                && antt_text::copy::takes_a_type_at_any_level(ts, def.level_params, def.ty)
                && def.body == DefBody::Sealed
                && let (head, given) = spine(ts, u)
                && let called = Some((d, of, takes))
                && let DefBody::Checked(body) = def.body
                && let Some((_, it)) =
                && let Some((of, takes)) = an_eliminator_alone(ts, *its)
                && let Some((sort, shape)) = of_the_two_shapes(globals, d, def.level_params, body)
                && let Some(inner) = clause_inside(
                && let Some(its) = self.looked.get(&d)
                && let Tm::Def(its, _) = ts.get(head)
                && let Tm::SubTy(_, _, u) = ts.get(def.ty)
                && self.alike(&mut found, &mut way, want, ty)
                && self.choose(found, chosen, binders, context, k)
                && self.is_well_typed(shape, &mut found);
                && shape.memo.as_ref().is_none_or(|memo| {
                (
                (body, binders) = (b, binders + 1);
                (by_def(&self.at_a_memo), by_def(&self.called)),
                (by_sort(&self.by_sort), by_sort(&self.inside)),
                (false, false) => self.enter(globals, sort, shape),
                (false, Tm::Lam(_, under)) => under,
                (false, true) => {}
                (fields.is_empty() || self.opens)
                (free[k] && chosen[k].is_none() && alone()).then_some(())?;
                (held.as_at_first, held.bound_to) = (false, None);
                (it.bound.iter()).try_fold(domain, |ty, (level, _)| match self.ts.get(ty) {
                (None, _) => {}
                (None, Pending::Arg(part)) => self.anew.push(part),
                (None, Pending::Arg(part)) => then.push(Then::Is(part)),
                (None, Pending::Handed(bind)) => then.push(Then::Handed(bind)),
                (None, Pending::Proj(_)) => return None,
                (None, Pending::Proj(k)) if component.is_none() && then.len() == indices + 1 => {
                (self.kinds.sorted().map(|(d, it)| (*d, it.1))).collect::<Vec<_>>(),
                (self.looked.sorted(), self.short_for.sorted()),
                (self.steps.sorted(), self.named_steps.sorted()),
                (self.waiting.len(), self.waiting_too.len()),
                (Some((k, a)), Some((l, b))) if k == l && a.len() == b.len() => {
                (Some((k, a)), Some((l, b))) if k == l && a.len() == b.len() => {
                (Some(k), _) => then.push(Then::Binder(k)),
                (Some(variable), _) => {
                (told(&self.clauses), told(&self.typed_clauses)),
                (true, _) => _ = self.waiting.insert(holder, (sort, shape)),
                (true, Tm::Pi(_, tm, under)) => {
                (ty, own) = (rest, own + 1);
                (ty, own) = (ts.field(fields, k).1, own + k as u32);
                )
                )
                )
                );
                *arg = Some(Solution {
                *written = written.filter(|(_, under)| *under <= beneath);
                ..called
                ..of_this_case
                ..shape
                ..way
                .all(|(p, g)| self.alike(&mut found, &mut way, *p, *g))
                .all(|i| self.level(found, way, &ts.level_arg(p, i), &ts.level_arg(g, i)))
                .and_then(|(_, name)| *name);
                .and_then(|paths| self.abstracted_over(&paths, depth, g));
                .any(Option::is_some)
                .bound
                .collect()
                .collect(),
                .collect(),
                .collect(),
                .collect::<Option<Vec<TmId>>>();
                .expect("F");
                .filter(|_| own.is_none())
                .find(|(l, _)| *l == level)
                .flatten(),
                .get(&motive)
                .into_iter()
                .iter()
                .iter()
                .map(seen_from_the_context)
                .map(|(j, next)| match next {
                .map(|body| {
                .map(|field| match field.as_ref()? {
                .map(|it| (it.ty, it.body.term().expect("a body")))
                .map(|level| (level, way.given[level as usize]))
                .or_else(|| that_computes(globals, looked, holder, level_params, body, None));
                .split_off(shape.binders - short)
                // (a definition's body stands beneath nothing)
                // (a field of another native type, or a proof field, which has no payload: not known again)
                // (a variable of the application's own context)
                // (a variable that a `let` binds stands for its value, which was evaluated where the `let` stands: `let f.@elim = elim … in λ r̄. f.@elim ā`)
                // (every other pair: no call is read)
                // (last, since the memo is the largest of them)
                // (not the arguments of a user's own definition: there stands a clause's right-hand side, and no match)
                // (Not where the proof that the body takes first is the constant's own argument, `f : [ φ ] → A`: a shape does not count it.)
                // (of a call at constructors it is not said what it matches on)
                // (one of the binders that the body stands beneath: one that the solution binds)
                // (one that was split is its constructor, at its fields)
                // (whether this one fits too is not known)
                // What `g` is applied to, or which components of it are taken: as many as the head form has pending, in order from the first.
                [(wrapper, whole), (memo.below, below.body.term()?)],
                _ => 0,
                _ => break,
                _ => break,
                _ => break,
                _ => false,
                _ => false,
                _ => None,
                _ => None,
                _ => None,
                _ => None,
                _ => None,
                _ => return false,
                _ => return next,
                _ => return None,
                _ => return Some(head),
                a == b && self.levels_alike(found, way, ls, ms)
                a == b && self.levels_alike(found, way, ls, ms)
                after: all - given,
                alike
                alike
                alike
                Applied::Component(_) => None,
                Applied::Component(_) => None,
                Applied::Component(component) => Err(component),
                Applied::To(held, _) => Ok(of_the_call(&self.call, held.thing)),
                Applied::To(held, _) => Some(held.thing),
                Applied::To(held, term) => {
                args.extend(fields.iter().map(|level| at_its_place(*level)));
                args.push(ArgumentFrom::Con(con, fields.len() as u32));
                args: call,
                arity: 0,
                at = inner.way.beneath(at, Bind::Variable(first + k));
                at,
                at: Scope { env, frame },
                at: Scope::default(),
                below,
                beneath: 0,
                beneath: 0,
                bind => self.way.variable(ts, Pending::Handed(bind)),
                Bind::Let(part) => self.way.variable(ts, Pending::Arg(part)),
                binder.is_some() && shape.then[given + j].binder() == binder
                binders,
                binders: vec![None; shape.variables()],
                binds: self.way.binds.clone(),
                body = under;
                body: (self.natives.and_then(|it| literal_of(ts, it, con, &fields)))
                body: ts.add(Tm::Var(Ix(context.over.checked_sub(1 + k as u32)?))),
                both!(a1, a2, own) && both!(b1, b2, own)
                bound: Vec::new(),
                bound: Vec::new(),
                break;
                c == d
                c == d
                c == d && self.levels_alike(found, way, ls, ms)
                call.truncate(shape.binders);
                chosen[k] = Some((level, field));
                clause,
                clauses_of(globals, sort, &shape),
                component = Some((k, then.len()));
                con: ConRef {
                context.over.checked_sub(1 + i)
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                data: antt_terms::syntax::DataId(x),
                eliminator(motive, sort.sort, own.iter().map(|it| it.tm)),
                else {
                else {
                Err(_) => match Self::binder(found, way, i) {
                false
                false => ByCases::Plainly,
                family,
                field.map_or(variable, |label| ts.add(Tm::Proj(variable, label)))
                fields: first..first + con.kinds.len(),
                for (d, body) in [wrapper, below] {
                for (motive, clause) in clauses_of(globals, sort, &shape) {
                found.put_off.push((p.clone(), g.clone()));
                frames: self.way.frames.clone(),
                fs.len() == gs.len()
                fs.len() == gs.len()
                fs.len() == gs.len()
                g = f;
                given(shape).is_some()
                given.reverse();
                head = Part { tm: *body, at };
                head = Part { tm: body, at };
                head = Part { tm: body, at };
                head = Part { tm: body, at };
                head => return head,
                head.tm = f;
                head.tm = of;
                head.tm = of;
                head.tm = value;
                hypotheses: inside.hypotheses.clone(),
                hypotheses: self.way.hypotheses.clone(),
                if !pending.is_empty() {
                if !through.contains(&d) {
                if applies_its_let(ts, of).is_some() {
                if asked && (0..own).any(|binder| antt_text::print::occurs(ts, domain, binder)) {
                if first && self.distinct_bound_variables(way, &ts.ext_app_parts(run).1) =>
                if hangs(&fields, &types) {
                if let Some((sort, shape)) = self.waiting.remove(&its) {
                if let Some(memo) = memo
                if let Then::Binder(binder) = *then {
                if let Tm::Def(d, _) = ts.get(head)
                if mentions(&fields, &types) {
                if self.computes(way, ph, g) {
                if self.cut && inside.is_some() {
                if self.left == 0 {
                indices,
                indices,
                inner.declare(ts, Part { tm, at });
                inner.head = case;
                inner.way.split.push(None);
                kept: shape.kept.clone(),
                last.push(u);
                let (head, args) = spine(ts, t);
                let (mut head, mut labels) = (t, Vec::new());
                let (mut under, mut given) = (g, Vec::with_capacity(pending.len()));
                let (ph, pa) = spine(ts, p);
                let (place, typed) = (way.place, way.types_its_arguments(ts, head));
                let alike = as_much && self.alike_at(found, way, head, under);
                let alike = fs.len() == gs.len()
                let alike = self.alike(found, way, body, g);
                let alone = || !(k + 1..n).any(|j| mentions(domains[j], j, k));
                let anew = |k: &usize| !then.iter().any(|t: &Then| t.binder() == Some(*k));
                let args = (pending.iter())
                let as_much = pending
                let at = pending.first().map_or(head.at, |first| match first {
                let at = Scope {
                let at = way.beneath(head.at, Bind::Let(argument));
                let at = way.beneath(head.at, Bind::Let(Part { tm: value, ..head }));
                let at = way.beneath(head.at, handed);
                let binder = match ts.get(part.tm) {
                let binder = shape.binders.checked_sub(short).map(|first| first + j);
                let bound = arg.bound.iter().map(|(level, name)| (level + lift, *name));
                let declared = data.cons[c.con as usize].fields;
                let declared = data.cons[c.con as usize].fields;
                let family = family.map_or(&[][..], |holders| holders);
                let family = shape.family.as_ref().and_then(|f| index.families.get(f));
                let field = (0..fields.len()).map(|k| ts.field(fields, k));
                let field = |field| Pending::Handed(Bind::Variable(field));
                let field = |k| {
                let field = |k| {
                let fields = stack.split_off(stack.len() - n as usize);
                let fields = stack.split_off(stack.len() - n as usize);
                let fields: Option<Vec<TmId>> = (0..fields.len()).map(field).collect();
                let frame = (0..levels.len())
                let function = Function::with_no_shape(ts, holder, level_params, body);
                let hypothesis = Bind::Hypothesis(way.hypotheses.len());
                let its = all.find(|(level, _)| level + 1 + i == context.depth + beneath)?;
                let its = |(l, path): &(u32, Vec<Name>)| Some(*l) == level && *path == labels;
                let level = depth.checked_sub(1 + i.checked_sub(under)?);
                let lit = ts.get_lit(l);
                let lit = ts.get_lit(l);
                let looked = steps.looked.get(&d);
                let mark = way.mark();
                let mark = way.mark();
                let memo = (wrappers.get(&d)).and_then(|given| Memo::of(globals, d, *given));
                let mut all = context.variables.iter().chain(context.unnameable);
                let mut head = t;
                let mut todo = vec![(k, g)];
                let part = self.resolved(ts, part);
                let part = way.resolved(ts, part);
                let Part { tm, at } = self.resolved(ts, part);
                let peeled = scalar.peel(bytes);
                let shown = holder;
                let Some((_, value)) = field.into_iter().find(|(name, _)| *name == component)
                let Some(body) = looked.filter(|_| steps.keeps != Some(d) && !stops) else {
                let Some(data) = globals.data(c.data) else {
                let Some(data) = globals.data(c.data) else {
                let Some(k) = (0..fields.len()).find(|k| ts.field(fields, *k).0 == component)
                let Some(scalar) = natives.scalar(ext) else {
                let split = self.split[k].as_ref()?;
                let steps = (&mut self.steps, &mut self.named_steps);
                let stops = head.tm != start && steps.stops_at.is_some_and(|at| at.contains(&d));
                let taken = |(k, after)| (k, shape.own.len() + after + memo(shape));
                let tm = ts.field(con.fields, k).1;
                let Tm::App(f, u) = ts.get(g) else {
                let Tm::Con(c, fields) = ts.get(tm) else {
                let Tm::Var(Ix(i)) = ts.get(head) else {
                let types: Vec<TmId> = (0..n as usize).map(|k| ts.field(declared, k).1).collect();
                let types: Vec<TmId> = (0..n as usize).map(|k| ts.field(declared, k).1).collect();
                let value = Part {
                let variable = ts.add(Tm::Var(Ix(context.depth - 1 - level)));
                level,
                level_params: globals.def(below)?.level_params,
                levels,
                levels.len() != function.level_params as usize
                levels: at,
                levels: vec![None; shape.level_params as usize],
                lit.ext == ext && *lit.bytes == *bytes
                made = under;
                Made::Con(c, fields) => Some(ArgumentFrom::Con(c, fields)),
                Made::Of(thing) => match after.iter().position(|a| *a == thing) {
                Made::Of(thing) if thing == matched => Some(ArgumentFrom::StuckOn),
                match (function, lifted_out(&def.name), takes_a_proof) {
                match (Self::binder(found, way, i), args) {
                match (ts.get(ph), other) {
                match case_that_fires(steps, way, (sort, levels, head.at), pending) {
                match paths.iter().position(its) {
                match self.ts.get(part.tm) {
                match self.way.look(part.at, i.checked_sub(under)?) {
                match ts.get(head) {
                match ts.get(head) {
                match ts.get(part.tm) {
                match ts.get(spine(ts, domains[k]).0) {
                match way.place {
                matched: inside.map_or(shape.matched, |_| usize::MAX),
                matches!(way.look(way.at, i), Ok(Bind::Let(_) | Bind::Hypothesis(_)))
                memo.binders,
                name,
                name: name(shown),
                named(*level) || recurses_on.iter().any(|it| it.1 == *level)
                next => args.push(self.built(&way, next)?),
                None => _ = in_part.get_or_insert((read, by)),
                None => ArgumentFrom::After(then.len() as u32 - 1 + k - taken),
                None => false,
                None => match handed.iter().rev().position(is_it) {
                None => match other {
                None => None,
                None => return Ok(bind),
                None => shift(ts, s, ty, depth - context.over),
                None => {
                None if k < shape.over => {
                None if k == matched => ArgumentFrom::StuckOn,
                of
                Ok(bind) => self.is_bound(found, way, bind, g),
                Ok(Bind::Hypothesis(h)) if steps.stops_at.is_none() => {
                Ok(Bind::Let(of)) => head = of,
                on: field,
                over: shape.over,
                own,
                part = way.resolved(self.ts, part);
                Part {
                paths,
                paths: Vec::new(),
                peeled.con == c.con
                pending.pop();
                pending.pop();
                pending.pop();
                pending.push(Pending::Arg(Part { tm: u, ..head }));
                pending.push(Pending::Handed(hypothesis));
                pending.push(Pending::Proj(component));
                Pending::Arg(field) => self.alike_at(found, way, field, args[args.len() - 1]),
                Pending::Arg(part) if part.at == at => Some(part),
                Pending::Handed(field) => self.is_bound(found, way, field, args[args.len() - 1]),
                Pending::Proj(_) => false,
                Pending::Proj(k) if component.is_none() && args.len() == own + indices + 1 => {
                proposed_for(globals, &self.wrappers, &shape),
                put_off: Vec::new(),
                return false;
                return false;
                return false;
                return false;
                return false;
                return found.cut_short();
                return found;
                return None;
                return Some(read);
                return true;
                self.alike(found, way, a1, a2) && self.alike_where(found, way, true, b1, b2)
                self.alike(found, way, a1, a2) && self.beneath(found, way, b1, b2, Some(x))
                self.build_the_constructors(inside, &mut call, place);
                self.index.looked.contains_key(&d) && !matches!(head(g), Tm::Def(e, _) if e == d)
                self.instance(found, way, solution, args, $a, $g, $own)
                self.is_the_literal(p, lit.ext, &lit.bytes)
                self.kinds.insert(d, (kind, shape.holder));
                self.level(
                self.level(found, way, &ts.get_level(l), &ts.get_level(m))
                self.looked.insert(holder, body);
                self.paths.push(holder);
                self.short_for.insert(holder, body);
                self.to_be_called.insert(holder, (d, it));
                self.went_by.truncate(mark);
                self.went_by.truncate(mark);
                self.went_by.truncate(mark);
                self.went_by.truncate(mark);
                self.went_by.truncate(mark);
                self.without_bodies.insert(holder);
                self.wrappers.insert(wrapper.0, given);
                shape
                shape
                short,
                shown,
                shown: shape.shown,
                Some(((self.may)(shape.shown, shape.holder, family)?, shape))
                Some((its.1, None))
                Some((split.con, split.fields.clone().map(field).collect()))
                Some((unsealed(ts, (declared.ty)(item)?), Some(ls)))
                Some(0) => Some(ArgumentFrom::StuckOn),
                Some(_) => break,
                Some(_) => the_one = Some((read, by)),
                Some(at) => Some(ArgumentFrom::After(at as u32 - 1 + memo)),
                Some(l) => {
                Some(less) => (i, place) = (less, out),
                Some(level)
                Some(level) => at_its_place(*level),
                Some(level) => match solution.bound.iter().position(|(l, _)| *l == level) {
                Some(ls) => at_levels(ts, s, ty, &at(ls)),
                Some(memo) if k >= memo.after => 1,
                Some(Solution {
                Some(Solution {
                Some(split) => {
                Some(split) if fields_done => {
                Some(ts.add(Tm::Con(c, ts.args(&fields?))))
                sort,
                sort: 0,
                sort: of,
                split: inside.split.clone(),
                split: self.way.split.clone(),
                steps_in(globals, looked, (body, numbered), steps, PAIRS);
                then.push(
                through: self.through.clone(),
                tm,
                tm: body,
                Tm::App(f, tm) => {
                Tm::App(of, _) | Tm::Proj(of, _) => head.tm = of,
                Tm::App(of, _) | Tm::Proj(of, _) => t = of,
                Tm::Con(..) if args.len() == 0 => break,
                Tm::Con(_, fields) if fields.is_empty() => Some(Err(*a)),
                Tm::Def(below, levels) => break (below, levels),
                Tm::Def(d, _) => (declared.body)(d)?,
                Tm::Def(d, _) => Some(d),
                Tm::Def(d, levels) => {
                Tm::Elim(sort, _) => {
                Tm::Lam(_, body) | Tm::Let(.., body) => body,
                Tm::Lam(_, under) if let Some(tm) = args.next() => (Part { tm, at }, under),
                Tm::Lam(_, under) | Tm::LamP(_, under) => {
                Tm::Let(_, _, tm, under) => (Part { tm, ..made }, under),
                Tm::Let(_, _, u, under) | Tm::App(under, u) => {
                Tm::Pi(_, _, rest) => Some(subst0(ts, s, rest, a)),
                Tm::Pi(x, _, rest) => {
                Tm::Proj(of, component) => {
                Tm::Proj(of, component) => {
                Tm::Rec(fields) => {
                Tm::The(_, of) => t = of,
                Tm::Var(_) | Tm::Def(..) | Tm::DataTy(..) | Tm::RecordTy(..) | Tm::Elim(..) => {
                Tm::Var(Ix(i)) => {
                Tm::Var(Ix(j)) => binder_at(binders, &kept, j as usize).map(Ok),
                Tm::Var(Ix(j)) => {
                Tm::Var(Ix(j)) if (j as usize) < later => Some(Ok(over + later - 1 - j as usize)),
                to_below.len() == given.len()
                todo.push(body);
                todo.push(inner);
                todo.push(inner);
                todo.push(of);
                todo.push(value);
                told: Vec::new(),
                true
                true
                true => ByCases::ThroughAMemo,
                Vec::new(),
                way.annotated = true;
                way.at = head.at;
                way.at = way.beneath(way.at, Bind::Let(value));
                way.back_to(mark);
                way.back_to(mark);
                way.back_to(mark);
                way.frames.push(frame);
                way.hypotheses.push(Hypothesis {
                way.place = place.then(typed);
                way.written |= matches!(ts.get(body), Tm::App(_, x) if ts.get(x) == Tm::Var(Ix(0)))
                while let Some((k, g)) = todo.pop() {
                while let Tm::App(f, _) = ts.get(head) {
                while let Tm::Proj(of, label) = ts.get(head) {
                wrapper,
                x == y && levels(ls, ms)
                {
                {
                || (shape.memo.is_none()
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } else if let Some(function) = self.waiting_too.remove(&its) {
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
            "antt's own error: choosing a variable for a shown call failed before any choice was made"
            "the functions by cases among {} definition(s)",
            "{:?}",
            && !a_type_mentions_what_has_changed(globals, function, &self.call, &as_at_first)
            && (0..p.len())
            && (args.iter().enumerate()).all(|(k, a)| ts.get(*a) == variable(given + k))
            && (at.iter().zip(&args[memo.own.len()..])).all(|(a, b)| self.one_term(*a, *b))
            && (found.put_off.iter()).all(|(p, g)| found.level(p).as_ref() == Some(g))
            && (h.own.iter().zip(&args)).all(|(p, g)| self.alike_at(found, way, *p, *g));
            && (memo.own.iter().zip(&args)).all(|(p, g)| self.alike(&mut found, way, *p, *g))
            && (to_below.iter().enumerate()).all(|(k, a)| ts.get(*a) == variable(k));
            && among(&faces, &has)
            && among(&has, &faces)
            && args.len() == all - given
            && args.len() == h.own.len() + h.indices + 1
            && binders.len() == args.len() + names.len()
            && fixed_types(globals, (motive, 1), &asked)
            && let Ok(Bind::Let(of)) = self.look(part.at, i)
            && let Some((binders, _, has)) = self.as_a_path(ty)
            && let Some(clause) = here.clause(ts, function, head.at, (matched, rest))
            && let Some(shape) = here.shape(&steps, function, &own, (head.at, levels, indices))
            && let Tm::Let(_, _, _, under) = ts.get(body)
            && match h.field {
            && matches!(ts.get(spine(ts, f).0), Tm::Var(_))
            && self.levels_alike(found, way, h.levels, levels)
            && to_below.len() == all
            (
            ($a:expr, $g:expr, $own:expr) => {
            (&found.binders[k], args.split_last(), ts.get(g))
            (0..all.len()).map(move |k| (all[k].0, Some(all[k].1), all[k].2))
            (0..function.binders).rev().map(|k| (k, false)).collect();
            (0..k).any(|j| !row[j] && antt_text::print::occurs(ts, types[k], (k - 1 - j) as u32))
            (_, false) => Place::Open,
            (_, None) => return None,
            (_, Pending::Arg(part)) => {
            (_, true) => Place::Fixes,
            (args, g) = (before, f);
            (body, all) = (b, all + 1);
            (body, over) = (under, over + 1);
            (body, under) = (b, under + 1);
            (call.iter()).any(|made| matches!(made, Made::Of(of) if *of == thing))
            (constant, &[(alpha, n)]) if constant == n => match less(g, n) {
            (elim, over + later, Some(then), component)
            (Err(component), Tm::RecTy(fields)) => {
            (found.clauses).push((
            (given >= all + memo(shape)
            (handed().skip(indices + 1))
            (head, args, Some((component, before)))
            (head, own) = (step, its_own);
            (Ok(asked), Tm::Pi(_, domain, rest)) => {
            (Place::Blind, _) => self,
            (self.clauses.entry(motive).or_default()).push((clause, shape.holder));
            (self.cut, self.out_of_stack) = (true, true);
            (self.cut, self.out_of_stack) = (true, true);
            (self.cut, self.out_of_stack) = (true, true);
            (self.cut, self.out_of_stack) = (true, true);
            (self.cut, self.out_of_stack) = (true, true);
            (self.cut, self.out_of_stack) = (true, true);
            (self.typed_clauses.entry(motive).or_default()).push((clause, function.holder));
            (self.went_by).extend(
            (self.went_by).extend(
            (Some(Bind::Variable(k)), _) => {
            (Some(own), _) | (None, &[own]) => own,
            (some.iter()).all(|&[r, s]| all.contains(&[r, s]) || all.contains(&[s, r]))
            (Tm::App(a1, b1), Tm::App(a2, b2)) | (Tm::The(a1, b1), Tm::The(a2, b2)) => {
            (Tm::App(f, u), _) => {
            (Tm::App(pf, pu), other) => {
            (Tm::Con(..), Tm::Lit(l)) => {
            (Tm::Con(c, xs), Tm::Con(d, ys)) => {
            (Tm::Con(c, xs), Tm::Con(d, ys)) => {
            (Tm::DataTy(a, ls), Tm::DataTy(b, ms)) | (Tm::Elim(a, ls), Tm::Elim(b, ms)) => {
            (Tm::DataTy(x, ls), Tm::DataTy(y, ms)) | (Tm::Elim(x, ls), Tm::Elim(y, ms)) => {
            (Tm::Def(..), _) if self.computes(way, p, g) => self.computed_alike(found, way, p, g),
            (Tm::Def(a, ls), Tm::Def(b, ms)) if a == b => self.levels_alike(found, way, ls, ms),
            (Tm::Def(d, _), Tm::Def(e, _)) if d == e => {
            (Tm::Def(d, levels), _) => {
            (Tm::Def(d, levels), None) => (index.called.get(&d)?, levels, args, component),
            (Tm::Def(x, ls), Tm::Def(y, ms)) => x == y && levels(ls, ms),
            (Tm::Elim(sort, levels), _) => (index.inside.get(&sort)?, levels, args, component),
            (Tm::Elim(sort, levels), _) => {
            (Tm::Elim(sort, levels), None) => (index.by_sort.get(&sort)?, levels, args, component),
            (Tm::Lam(_, a), Tm::Lam(x, b))
            (Tm::Lam(_, body) | Tm::LamP(_, body), Some(Pending::Arg(argument))) => {
            (Tm::Lam(_, body) | Tm::LamP(_, body), Some(Pending::Handed(handed))) => {
            (Tm::Lam(_, x), Tm::Lam(_, y))
            (Tm::Let(_, _, value, body), _) => {
            (Tm::Let(_, _, value, body), _) => {
            (Tm::Meta(x), Tm::Meta(y)) => x == y,
            (Tm::PathCon(c, ls), Tm::PathCon(d, ms)) => c == d && levels(ls, ms),
            (Tm::PathCon(c, ls), Tm::PathCon(d, ms)) => {
            (Tm::Pi(_, a1, b1), Tm::Pi(_, a2, b2)) => both!(a1, a2, own) && both!(b1, b2, own + 1),
            (Tm::Pi(_, a1, b1), Tm::Pi(x, a2, b2)) => {
            (Tm::Proj(..), _) if self.computes(way, p, g) => self.computed_alike(found, way, p, g),
            (Tm::Proj(a, f), Tm::Proj(b, h)) => f == h && self.alike_where(found, way, false, a, b),
            (Tm::Proj(of, component), _) => {
            (Tm::Proj(x, f), Tm::Proj(y, h)) => f == h && both!(x, y, own),
            (Tm::Rec(fields), Some(Pending::Proj(component))) => {
            (Tm::Rec(fs), Tm::Rec(gs)) => {
            (Tm::Rec(fs), Tm::Rec(gs)) => {
            (Tm::RecordTy(a, ls), Tm::RecordTy(b, ms)) => {
            (Tm::RecordTy(x, ls), Tm::RecordTy(y, ms)) => x == y && levels(ls, ms),
            (Tm::RecTy(fs), Tm::RecTy(gs)) => {
            (Tm::RecTy(fs), Tm::RecTy(gs)) => {
            (Tm::The(_, of), _) => {
            (Tm::The(a1, b1), Tm::The(a2, b2)) => {
            (Tm::Type(l), Tm::Type(m)) => ts.get_level(l) == ts.get_level(m),
            (Tm::Type(l), Tm::Type(m)) => {
            (Tm::Var(Ix(i)), _) => match way.look(head.at, i) {
            (Tm::Var(Ix(i)), _) => match way.look(way.at, i) {
            (Tm::Var(Ix(i)), other) => match solution.beneath.checked_sub(1 + (i - own)) {
            (Tm::Var(Ix(i)), other) if i < own => other == Tm::Var(Ix(i)),
            (way.given, found.over) = (vec![None; it.beneath as usize], k);
            (x, y) => match (ts.shape(a), ts.shape(g)) {
            (x, y) => match (ts.shape(p), ts.shape(g)) {
            )
            ))
            ));
            ),
            );
            );
            );
            ..clause
            ..of_this_case
            ..self
            ..steps
            ..Way::default()
            ..Way::default()
            ..Way::default()
            .all(|(_, t)| t.is_some())
            .all(|j| (0..j).all(|l| !begins(j, l) && !begins(l, j)))
            .any(|t| stale.iter().any(|level| mentions(t, level)))
            .chain(hanging.map(|h| h.level))
            .collect()
            .collect()
            .collect()
            .collect(),
            .collect(),
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect::<Option<Vec<_>>>()?;
            .collect::<Option<Vec<Level>>>();
            .collect::<Option<Vec<TmId>>>()?;
            .collect::<Option<Vec<u32>>>()
            .filter(|&k| !told(k) && (k >= n || !decided(k)))
            .filter(|(holder, _)| self.without_bodies.remove(holder))
            .filter(|shape| {
            .filter_map(|applied| match *applied {
            .filter_map(|of| of.get(&motive))
            .filter_map(|shape| {
            .find(|all| !all.is_empty())
            .flat_map(|(holder, sealed)| [holder, sealed])
            .fold(shifted.ok()?, |f, x| ts.add(Tm::App(f, x)));
            .is_some_and(|on| on.iter().all(|other| !self.variables[*other].moved))
            .iter()
            .iter()
            .map(|all| Vec::from_iter(all.iter().filter(|it| had_come(it.1))))
            .map(|applied| match *applied {
            .map(|applied| match *applied {
            .map(|a| match ts.get(*a) {
            .map(|a| self.bound_variable(way, *a))
            .map(|h| (h.level, h.on))
            .map(|i| here.way.level(head.at, &ts.level_arg(levels, i)))
            .map(|k| Pending::Handed(Bind::Variable(k)))
            .map(|k| {
            .map(|made| match *made {
            .map(|own| match own {
            .map(|own| self.built(&way, *own))
            .map(|t| antt_text::print::free_indices(ts, *t).0)
            .rev()
            .then_some((
            .then_some(())?;
            .then_some(all)
            .then_some(given.min(all))
            .then_some(taken)
            .unwrap_or_default()
            // (`F y h` in a case of `Y.below`, where the step `F` is a definition's call and `g` has that call as it is written)
            // (`Y.rec_below p̄ P F ī x` is `F ī x (Y.below p̄ P F ī x)`, and the memo comes back to `F`)
            // (`ā` can be longer than the binders are many: a memo, an index's copy and a `Prim.refl` are no binders)
            // (`λ*:φ. t` too: a block with an `unfolding` line has numbered definitions that take a proof first, `f.k * x`)
            // (A `let`'s variable at the head of what follows is read as its value: the root's `let f.@elim = elim … in λ r̄. f.@elim ā` holds the function's eliminator, with its cases. No other
            // (a block's own variable)
            // (a component is taken of what the eliminator gives for what it eliminates)
            // (a definition that antt made to hold a body is shown by no name of its own)
            // (a definition that holds a sealed constant's body takes a proof first, which a call of the constant does not write)
            // (a later field's type stands beneath the earlier fields)
            // (a pattern that opens a record is compiled to `the (Π c̄. B) (λ c̄. rest) x.f₁ … x.fₙ`: the matches specification, 8.1)
            // (a sealed constant comes after the definition that it equals where it unfolds)
            // (a value holds a closed constructor form of a native type as a literal: `zero` is read back as `0`)
            // (A written `elim`'s own arguments can mention what the call would lack. Then it is no call that is short of that.)
            // (an eliminator in a type is held as it is)
            // (arguments past those that the solution binds: `g` is an application to them)
            // (as in [`Self::alike_here`])
            // (Each of `ā` one of `r̄` or, past the `let`'s own binder, one of `p̄`: an argument that the function takes before a
            // (it mentions no variable, so it is a part of the pattern wherever it stands)
            // (Not by whether the eliminator is applied to the memo. A step that first matches on another argument, `λ y H b. elim b [ … H … ]`, only mentions it in its cases.)
            // (Only of a function by cases, or of what antt numbered for one. `f x = ℕ.rec_below P (λ y H. plus y y) x` matches on nothing: its λ is no match's step.)
            // (Past the last argument. What is stuck may be no match of this function's own, so it is not said to match on anything.)
            // (The cubical forms, by the kernel's own account of their children and binders. A form with no child is compared whole, by `==`: a symbol, a native
            // (the first that is passed: further in, each function has definitions of its own)
            // (the hand may have read a body that it then withdrew)
            // (the indices are not held: the field's type fixes them)
            // (The parameters and the motive of a memo's wrapper are not held against the application, so a binder may stand in them alone.)
            // (the two share their nodes, so the first is left out)
            // (the type of what is left is not written out)
            // (the variables that a path was applied to have the declared types)
            // (Two more forms tell something of what stands in them, but not in a call at constructors.)
            // (what is copied counts as steps do)
            // (what the eliminator is applied to after its own arguments stands for those binders, whatever the own arguments say of them)
            // (what was put off is held now: by now every parameter has its level, or never will)
            // `let`'s value is walked: there stands a right-hand side, and no match.)
            // `Prim.refl`.)
            // A binder of the function, applied. [`Self::applied`] takes the arguments as parts that stand in one place.
            // differ under `==`.)
            // literal. A system with no face, as in `(i : 𝕀) → ℕ [ ]`, is the exception: its `Args` records where its empty run would start, so two equal systems can
            // parameter of the data type is bound ahead of the `let`. Or a constructor with no field: at an indexed family, compiled after the literature, each index equation has its
            _ => break,
            _ => continue,
            _ => false,
            _ => false,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => Place::Blind,
            _ => return !asked[j..].contains(&Ok(true)),
            _ => return false,
            _ => return None,
            _ => return Some(head),
            _ => self.at_a_field(t)?,
            _ => self.computed_alike_but(found, way, memo.tm, g, params + 1),
            _ => true,
            _ => unreachable!("the spine has that many arguments"),
            _ => {
            _ => {
            _ => {}
            _ => {}
            _ if at == Scope::default() => Some(tm),
            a = under;
            after: after as u32,
            after: then.len() as u32 - 1 + left,
            all.clone().any(|k| untold(call, k).is_some()) && !call.levels.contains(&None)
            antt_text::print::occurs(ts, t, (under - 1 - k) as u32)
            args,
            args,
            args.extend(after);
            args.into_iter(),
            args.into_iter().try_fold(ty, |ty, a| match ts.get(ty) {
            args.push(match &self.way.split[k] {
            args: (args.into_iter())
            ArgumentFrom::After(k) => args.push(match bound.get(k as usize) {
            ArgumentFrom::Con(..) => args.push(*from),
            ArgumentFrom::Con(c, n) => {
            ArgumentFrom::Env(_) => (false, true),
            ArgumentFrom::Env(level) => args.push(at_its_place(level)),
            ArgumentFrom::Env(level) => {
            ArgumentFrom::StuckOn => {
            ArgumentFrom::StuckOn | ArgumentFrom::After(_) => (true, false),
            as_at_first: true,
            assert!(table.clause(g.terms(), g.items(), motive).is_none());
            assert_eq!(told.map(|it| it.function), Some(second));
            at,
            at: c.at,
            at: head.at,
            at: Scope::default(),
            at: self.at,
            beneath: 0,
            beneath: 0,
            beneath: depth + more,
            beneath: depth,
            bind => bind.is_err(),
            Bind::Bound(level) => ts.get(g) == Tm::Var(Ix(way.given.len() as u32 - 1 - level)),
            Bind::Hypothesis(h) => self.is_the_hypothesis(found, way, h, g),
            Bind::Let(value) => self.alike_at(found, way, value, g),
            Bind::Unknown | Bind::Step => false,
            Bind::Variable(k) => {
            Bind::Variable(k) if self.split[k].is_none() => Some(k),
            binders: (read.args[..n].iter().enumerate())
            binders: function.binders,
            binders: over + later,
            binders: shape.binders,
            binders: vec![None; memo.binders],
            binders: Vec::new(),
            binds: c.binds.clone(),
            binds: self.binds.len(),
            binds: way.binds,
            body = under;
            body,
            body: a,
            body: g,
            body: step,
            bound: (bound.into_iter())
            bound: (depth..depth + more).map(|level| (level, name)).collect(),
            bound: Vec::new(),
            bound: Vec::new(),
            bound_to: None,
            call.binders[k] = self.by_its_faces(shape, (k, domain), &it);
            call.extend((more.unwrap_or_default().iter()).map(|a| {
            chosen[..k].fill(None);
            clause,
            clause,
            component,
            computed: Some(Computed {
            context,
            context: None,
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            cube += u32::from(matches!(node, Tm::ExtLam(..)));
            cut: false,
            cut: false,
            deep: 0,
            deep: 0,
            deeper.depth += beneath;
            enter(self.at_a_memo.entry(below).or_default(), shape);
            enter(self.inside.entry(sort).or_default(), shape);
            env,
            env: 0,
            env: holds.len() as u32,
            Err(beyond) => binder_at(found.over, &found.kept, beyond as usize),
            Err(tm) => Then::Is(Part {
            f,
            false => (
            false => Ok(read.map(|read| (read, asking.went_by))),
            family: function.family.clone(),
            family: None,
            family: shape.family.clone(),
            FieldKind::Ext => {}
            FieldKind::Rec {
            FieldKind::Rec { .. } => pending.push(Pending::Handed(Bind::Unknown)),
            fields,
            fields: false,
            for (k, then) in shape.then.iter().enumerate().take(given) {
            for _ in 0..more {
            for d in [shape.holder, shape.shown] {
            for i in free {
            for k in 0..con.kinds.len() {
            found = before;
            found.binders.clone_from(&before);
            found.binders[k] = (self.paths_apart(way, args))
            found.over = k;
            found.shapes.push((sort, shape));
            found[k] = fields.map(|fields| Solution {
            frame: here.way.frames.len() as u32,
            frames: c.frames.clone(),
            frames: self.frames.len(),
            frames: way.frames,
            free[k]
            free[k] = false;
            function: clause.function,
            function: function.shown,
            given: self.given.len(),
            globals: inside.map(|_| globals),
            globals: None,
            globals: self.globals,
            hand.begin_group();
            hangs,
            hangs,
            hangs.push(Hangs {
            head = match ts.get(head) {
            head = self.resolved(ts, head);
            holder,
            holder: function.holder,
            holder: shape.holder,
            holders.push(shape.holder);
            holds.push(match bind {
            holds_no_more,
            holds_no_more: false,
            holds_no_more: false,
            hypotheses: self.hypotheses.len(),
            if !alike {
            if !whole && (shape.memo.is_some() || inside.is_some()) {
            if (the_one.as_ref()).is_some_and(|(read, _)| read.shown != shape.shown) {
            if antt_text::copy::is_the_type_of_paths(ts, body)
            if call
            if call.binders[k].is_none() {
            if con.dims == 0
            if def.is_some_and(|d| d.body == DefBody::Withheld) {
            if is_looked_through(&def.name) {
            if let (Some(place), Some(inside)) = (inside, &shape.inside) {
            if let (Some(want), Some(ty)) = (bound, self.type_of(it.body, it.beneath))
            if let Applied::To(_, written) = applied {
            if let Applied::To(held, _) = applied {
            if let Some(&d) = last.filter(|d| is_numbered(globals, **d))
            if let Some(([wrapper, below], given)) = Memo::wrapped_by(globals, holder) {
            if let Some(body) = in_view.or(closed) {
            if let Some(case) = case_at(&steps, way, eliminator, &own, split, pending) {
            if let Some(def) = def
            if let Some(def) = globals.def(d).filter(|_| self.entered.insert(d))
            if let Some(DefBody::Checked(body)) = items.defs().get(id).map(|def| def.body) {
            if let Tm::Con(..) = ts.get(made) {
            if let Tm::LamP(_, under) = ts.get(body) {
            if self.alike(found, &mut Way::default(), domains[k], ty)
            if shape.is_some() || numbered {
            if the_one.is_some() {
            if then.is_some() && matches!(ts.get(step), Tm::Elim(..)) =>
            if wanted.is_some_and(|wanted| wanted != Some(level)) {
            if whole && inside.is_none() {
            index: self,
            index: self,
            inner.way.split[matched] = Some(Split {
            inside: Some(Inside {
            item @ (Tm::Def(_, ls) | Tm::DataTy(_, ls) | Tm::RecordTy(_, ls)) => {
            keeps: match ts.get(spine_through_a_component(ts, g).0) {
            keeps: None,
            kept.push(over + kept.len());
            kept: Vec::new(),
            kept: Vec::new(),
            kept: Vec::new(),
            kept: Vec::new(),
            last.reverse();
            left = fewer;
            left = fewer;
            left = left.checked_sub(visited)?;
            left: PAIRS,
            left: PAIRS_FOR_A_CALL,
            let (_, then, component) = spine_through_a_component(ts, rest);
            let (all, given) = (shape.then.len(), args.len().checked_sub(shape.own.len())?);
            let (at, name) = (shapes.partition_point(|s| s.name <= own), own.clone());
            let (bind, out) = self.binds[k as usize];
            let (bind, out) = self.way.binds[k as usize];
            let (bound, rest) = args.split_at(solution.bound.len());
            let (bound, tm) = match ts.get(made.tm) {
            let (free, visited) = antt_text::print::free_indices(ts, part.tm);
            let (head, mut args) = spine(ts, of);
            let (later, rest) = applies_its_let(ts, rest)?;
            let (level_params, looked) = (def.level_params, (&self.looked, &self.wrappers));
            let (mut body, mut binders) = (globals.def(d)?.body.term()?, 0);
            let (mut g, mut last) = (g, Vec::new());
            let (mut inner, mut at) = (here.clone(), params);
            let (mut part, mut labels) = (
            let (read, by) = known.clone()?;
            let (shown, family) = (shape.shown, shape.family.clone());
            let (sort, shape) = of_the_two_shapes(&g, first, 0, body).expect("by cases");
            let (ty, body) = (g.def(first))
            let (way, pending) = (&mut inner.way, &mut inner.pending);
            let after = |k: usize| args[shape.own.len() + k + past_the_memo(k)];
            let alike = (0..levels.len()).all(|i| {
            let alike = alike
            let all = all();
            let anew = |k: &usize| !then.iter().any(|t: &Then| t.binder() == Some(*k));
            let at = self.beneath(made.at, Bind::Let(bound));
            let at = shapes.partition_point(|s| s.name < name(shown));
            let at = |ls: LevelArgs| Vec::from_iter((0..ls.len()).map(|i| ts.level_arg(ls, i)));
            let before = args.len();
            let before = found.clone();
            let binder = |a: &TmId| match ts.get(*a) {
            let bound =
            let by = self.went_by.split_off(mark);
            let by = |read: &Read| (read.clone(), self.went_by[mark..].to_vec());
            let called = Shape {
            let came = came.map(|it| it.1).collect();
            let came = self.unseen.extract_if(from.., |it| seen(it.1));
            let case = own[data.nparams() + data.nsorts() + con.method_index as usize];
            let con = &data.cons[*c as usize];
            let con = &data.cons[*c as usize];
            let def = globals.def(holder);
            let depth = here.holds.len();
            let earlier = |j: usize| antt_text::print::occurs(ts, types[k], (k - 1 - j) as u32);
            let eliminator = (sort, levels, head.at);
            let fields = (found[fields].iter())
            let first = DefId(g.defs().len() as u32 - 2);
            let first = inner.variables.len();
            let first = |x| SortRef {
            let from = self.unseen.partition_point(|it| it.0 <= since);
            let given = given(shape).expect("asked above");
            let held = self.holds.iter().rfind(|held| held.thing == thing);
            let holders = self.families.entry(family.clone()).or_default();
            let in_view = chosen.map(|(level, field)| {
            let is = self.comes_to(found, way, (case, pending), g, 0);
            let is_it = |next: &Pending| self.way.variable(ts, *next) == Some(k);
            let is_matched = |then: &Then| then.binder() == Some(shape.matched);
            let kind = match (computed.through.iter()).any(|d| self.wrappers.contains_key(d)) {
            let last = (shape.as_ref()).and_then(|(_, s)| s.computed.as_ref()?.through.last());
            let level = under_a_lambda(&mut body)?;
            let mark = self.went_by.len();
            let memo = Memo::of(globals, wrapper, own.len())?;
            let more = args.get(shape.own.len() + shape.then.len() + memo(shape)..);
            let motive = (clauses_of(&g, sort, &shape)[0].0.0, None);
            let mut call = found.binders;
            let mut found = Found {
            let mut g = crate::session::check_file(text, stack).globals;
            let mut hand = g.hand();
            let mut made = body;
            let mut table = ToBuild::default();
            let mut way = shape.way();
            let mut way = Way::default();
            let name = b
            let new = (self.read..rows).map(|id| DefId(id as u32));
            let numbered = is_numbered(globals, holder);
            let past_the_memo = |k: usize| match &shape.memo {
            let put_off = std::mem::take(&mut found.put_off);
            let read = Read {
            let rows = rows.min(all);
            let second = (hand.add_definition("G", &[], ty, body)).expect("G");
            let shape = of_the_two_shapes(globals, holder, level_params, body)
            let shapes = self.called.entry(d).or_default();
            let shared = through.iter().copied().find(numbered)?;
            let short = all.saturating_sub(given);
            let short = shape.then.len() - given;
            let since = self.asked.insert((motive, own), self.put_off).unwrap_or(0);
            let Some(&(_, domain)) = domains.get(k) else {
            let Some((sort, shape)) = shape else {
            let Some(at) = found.levels.into_iter().collect::<Option<Vec<_>>>() else {
            let Some(def) = def.filter(|d| d.body != DefBody::Withheld) else {
            let Some(fewer) = left.checked_sub(1) else {
            let Some(fewer) = left.checked_sub(here.way.binds.len() as u32) else {
            let Some(it) = untold(&found, k) else {
            let Some(more) = args.len().checked_sub(solution.bound.len()) else {
            let Some(mut body) = def.body.term() else {
            let Some(Split { con, fields }) = inside.split[k].clone() else {
            let split = Pending::Handed(Bind::Variable(matched));
            let takes_a_proof = matches!(ts.get(body), Tm::LamP(..));
            let text = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev F : ℕ → Type 0\nF zero = ℕ\nF (suc k) = F k × F k\n";
            let the_last = |j: usize| {
            let then = (then.iter().map(binder)).collect::<Option<Vec<Result<usize, TmId>>>>()?;
            let Tm::Lam(_, under) = ts.get(a) else {
            let Tm::Lam(_, under) = ts.get(motive) else {
            let told = table.clause(hand.terms(), hand.items(), motive);
            let ty = match levels {
            let whole = call.iter().all(Option::is_some);
            level: memo,
            level_params,
            level_params: function.level_params,
            level_params: shape.level_params,
            levels,
            levels: (0..levels.len()).map(|i| ts.level_arg(levels, i)).collect(),
            levels: read.levels.iter().cloned().map(Some).collect(),
            levels: vec![None; memo.level_params as usize],
            levels: Vec::new(),
            looked: &self.index.looked,
            loop {
            ls.len() == ms.len()
            made = Part { tm, at };
            Made::Con(c, n) => {
            Made::Of(thing) => as_at_first(thing),
            map_nodes(ts, s, g, 0, false, &mut |_, under, t| {
            match (lifted_out(&def.name), takes_a_proof) {
            match (self.way.variable(ts, *next), *next) {
            match (self.way.variable(ts, *next).filter(anew), *next) {
            match i.checked_sub(1) {
            match inside {
            match next {
            match self.bound_variable(way, *a) {
            match ts.get(head.tm) {
            match ts.get(t) {
            match ts.get(t) {
            matched,
            matched: usize::MAX,
            may,
            may: &|_, _, _| None,
            may_be_left_out.get(k) == Some(&true) && wanted == Some(Some(*level))
            memo,
            memo,
            memo: None,
            mentions(rest, n, k) || (k + 1..n).any(|j| told(j) && mentions(domains[j], j, k))
            motive = under;
            moved: false,
            name: None,
            natives: Some(natives),
            natives: Some(natives),
            None => None,
            None => Some(l.clone()),
            None => way,
            None if k < own => Some(Solution {
            Ok(_) => None,
            Ok(Bind::Bound(level)) => Some(level),
            Ok(Bind::Variable(k)) => self.split[k].is_none(),
            Ok(Bind::Variable(k)) => way.split[k].is_none().then_some(k),
            Ok(binder) => Then::Binder(binder),
            Ok(binder) if again(k) => Then::Again(binder),
            on: *field,
            opens: true,
            order.extend(new.filter(|d| !self.apart.contains(d)).chain(late));
            out_of_stack: false,
            out_of_stack: false,
            over: 0,
            over: 0,
            over: 0,
            over: memo.binders,
            own,
            own,
            own: own.iter().map(|part| part.tm).collect(),
            params = here.way.beneath(params, Bind::Let(*param));
            part = of;
            Part {
            paths: Vec::new(),
            paths: Vec::new(),
            paths: Vec::new(),
            paths: Vec::new(),
            Pending::Arg(part) => Some(*part),
            Pending::Arg(part) => {
            Pending::Arg(part) => {
            Pending::Arg(part) if part.at == head.at => Some(part.tm),
            Pending::Handed(bind) => Some(bind),
            Pending::Proj(_) => None,
            Pending::Proj(_) | Pending::Handed(_) => None,
            Pending::Proj(_) | Pending::Handed(_) => return None,
            Pending::Proj(k) if component.is_none() && then.len() == indices + 1 => {
            place = out;
            place: self.place,
            Place::Fixes if self.paths_apart(way, args).is_some() => found.told.push(k),
            Place::Path if self.paths_apart(way, args).is_some() => found.paths.push(k),
            proposed: false,
            proposed: true,
            put_off: Vec::new(),
            put_off: Vec::new(),
            put_off: Vec::new(),
            rebuilt,
            rebuilt.contains(&h.on) || rebuilt[h.before..].iter().any(|level| *level < h.owner)
            rebuilt: rebuilt.iter().chain(&then).copied().collect(),
            recurses_on,
            recurses_on: Vec::new(),
            recurses_on: Vec::new(),
            rest = match (k > indices, ts.get(rest)) {
            rests_on: self.mentioned(ts, &[declared], 0),
            return Err(OutOfStack);
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return false;
            return found.binders[k].is_some();
            return found.cut_short();
            return found;
            return is;
            return l == *g;
            return next;
            return next;
            return next;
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
            return Ok(undecided);
            return Ok(Vec::new());
            return self.choose(found, chosen, binders, context, k);
            return self.instance(found, way, &solution, bound, solution.body, g, 0)
            return Some(it.clone());
            return Some(read);
            return true;
            return true;
            return true;
            return true;
            return true;
            return;
            row[k].1 && (0..k).any(|j| row[j].0 && earlier(j))
            self.apart.insert(*d);
            self.cut = true;
            self.cut = true;
            self.cut = true;
            self.cut = true;
            self.enter(ts, items, motive);
            self.enter_the_splits(globals, &Function::of(&shape));
            self.list(ts, items, came);
            self.listed
            self.put_off += 1;
            self.read
            self.read = self.read.max(rows);
            self.to_be_called.remove(d);
            self.unseen.push((self.put_off, id));
            self.waiting.remove(d);
            self.waiting_too.remove(d);
            self.went_by.extend(by);
            self.went_by.push(shape.holder);
            self.within.insert(at, read.as_ref().map(by));
            Shape {
            shaped: false,
            shaped: true,
            shapes.insert(at, called);
            shapes.insert(at, Shape { name, ..shape });
            shapes: Vec::new(),
            short: 0,
            short_for: None,
            short_for: Some(&self.index.short_for),
            shown,
            shown: function.shown,
            shown: holder,
            shown: shape.shown,
            Some((body, binders))
            Some(arg) => {
            Some(Bind::Variable(_))
            Some(Box::from([shared]))
            Some(inside) => Way {
            Some(k) => at_levels(l, |p| self.frames[k as usize].get(p)),
            Some(memo)
            sort,
            sort,
            split: vec![None; function.binders],
            stack,
            stack,
            stands,
            steps: true,
            stops_at: None,
            table.entered.insert(first);
            then,
            Then::Binder(k) => Some(k),
            Then::Memo { .. } | Then::Is(_) | Then::Again(_) | Then::Handed(_) => None,
            thing != matched && !after.contains(&thing) && held.is_some_and(|h| h.as_at_first)
            thing,
            through,
            tm: body,
            Tm::App(..) => {
            Tm::App(f, _) => (t, more) = (f, more - 1),
            Tm::CofEq(r, s) => Some([ts.get(r), ts.get(s)]),
            Tm::Con(..) | Tm::Rec(_) => way.place,
            Tm::Con(c, fields) => {
            Tm::Con(c, fields) if natives.ext_of_data(c.data) == Some(ext) => {
            Tm::Def(d, _) => Some(d).filter(numbered),
            Tm::Def(d, _) => {
            Tm::Def(d, _) if by_cases && is_numbered(globals, d) => Some(d),
            Tm::Def(d, levels) => {
            Tm::Elim(..) => !way.split.is_empty(),
            Tm::Elim(of, levels) if of == memo.sort => levels,
            Tm::Elim(sort, levels) => (sort, levels),
            Tm::Elim(sort, levels) if as_said && binders == given => Some(Memo {
            Tm::ExtApp(run)
            Tm::ExtApp(run) => todo.push(ts.arg(run, 0)),
            Tm::Lam(..) | Tm::ExtLam(..) if way.place == Place::Fixes => way.place,
            Tm::Lam(..) | Tm::LamP(..) | Tm::Rec(_) | Tm::Let(..) => true,
            Tm::Lam(_, of) if numbered => of,
            Tm::Lam(_, of) | Tm::LamP(_, of) | Tm::ExtLam(_, of) | Tm::The(_, of) => todo.push(of),
            Tm::Let(..) | Tm::Var(_) | Tm::App(..) | Tm::Proj(..) | Tm::Def(..) => way.place,
            Tm::Let(_, _, value, of) => {
            Tm::Let(_, _, value, of) if numbered => {
            Tm::Lit(_) => Some(tm),
            Tm::Lit(l) => Some(ts.get_lit(l)).filter(|lit| lit.ext == ext),
            Tm::Lit(l) => {
            Tm::Pi(..) if first && of_one_variable(ts, p) => way.place,
            Tm::Pi(..) | Tm::RecTy(_) | Tm::The(..) => way.place.then(false),
            Tm::Proj(of, _) => t = of,
            Tm::Proj(of, _) => todo.push(of),
            Tm::Rec(fields) => todo.extend((0..fields.len()).map(|k| ts.field(fields, k).1)),
            Tm::The(..) => !matches!(head(g), Tm::The(..)),
            Tm::Var(Ix(i)) => env.checked_sub(i + 1),
            Tm::Var(Ix(i)) => {
            Tm::Var(Ix(i)) => {
            Tm::Var(Ix(i)) if s.beneath == 0 && s.bound.is_empty() => {
            Tm::Var(Ix(i)) if way.is_looked_for(head.at, i) => {
            told: Vec::new(),
            told: Vec::new(),
            told: Vec::new(),
            true => (Vec::new(), Vec::new()),
            true => Err(OutOfStack),
            ts,
            ts,
            ts: globals.terms(),
            ty = match ts.get(spine(ts, ty).0) {
            unsure,
            unsure.push(!self.is_sure(k));
            unsure: Vec::new(),
            Vec::from_iter((0..99).map(|x| all.get(&first(x)).map(of)))
            Vec::from_iter(all.sorted().map(|(d, all)| (*d, of(all))))
            Vec::from_iter(all.sorted().map(|(t, all)| (t.0, all.len(), all[0].1)))
            way.at = way.beneath(way.at, Bind::Bound(given as u32 + level));
            way.back_to(mark);
            way.back_to(mark);
            way.bind_of(steps.ts, pending[rest]),
            way.bind_of(ts, pending.remove(memo)),
            way.bind_of(ts, Pending::Arg(head)),
            way.given.push(name);
            way.place = Place::Fixes;
            went_by: Vec::new(),
            went_by: Vec::new(),
            while let Some(t) = todo.pop() {
            while let Tm::Lam(_, b) = ts.get(body) {
            while let Tm::Lam(_, under) | Tm::Let(_, _, _, under) = ts.get(made) {
            within: Map::default(),
            within: Map::default(),
            {
            {
            {
            {
            {
            {
            {
            {
            {
            | (Tm::CLam(_, a), Tm::CLam(x, b)) => self.beneath(found, way, a, b, Some(x)),
            | (Tm::CLam(_, x), Tm::CLam(_, y)) => both!(x, y, own + 1),
            | (Tm::ILam(_, a), Tm::ILam(x, b))
            | (Tm::ILam(_, x), Tm::ILam(_, y))
            |k| match shape.then.iter().position(|b| b.binder() == Some(k)) {
            || (0..depth).any(|level| {
            || a_type_hangs_on_what_is_rebuilt(globals, shape.shown, &clause.args)
            || levels.is_some_and(|levels| {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            })
            })
            })
            })
            })
            })
            })
            })
            })
            })
            })
            }) && (shape.own.iter().zip(&args))
            }));
            }),
            }),
            }),
            }),
            }),
            }),
            });
            });
            });
            });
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
        #[cfg(test)]
        #[expect(clippy::disallowed_methods, reason = "a count")]
        && binders == data.nparams() + 2
        && is_numbered(globals, d)
        && let Some(body) = globals.def(d).and_then(|def| def.body.term())
        && let Some(level) = under_a_lambda(&mut body)
        && matches!(
        && to_below.len() == binders + indices + 1)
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
        (*body, env) = (under, env + 1);
        (*sort.name == *of_the_sort && below.name.strip_suffix(".below") == Some(of_the_sort))
        (0..all.len())
        (0..levels.len()).all(|i| self.level(&mut found, way, &level(i).0, &level(i).1))
        (0..row.len()).any(|k| {
        (0..row.len()).any(|k| {
        ([&self.clauses, &self.typed_clauses].into_iter())
        (at, levels, indices): (Scope, LevelArgs, usize),
        (body, binders) = (b, binders + 1);
        (body, over) = (b, over + 1);
        (body, over) = (b, over + 1);
        (body, takes) = (of, takes + 1);
        (body.ok().filter(|_| !escapes)).map(|body| Solution {
        (cube == con.dims && at_its_own && (0..args.len()).all(apart) && naming.count() == 1)
        (domains, rest): (&[TmId], TmId),
        (indices, binds_them): (usize, bool),
        (inside, fields): (Option<&AtThePlace<'_>>, bool),
        (k, domain): (usize, TmId),
        (matched, after): (usize, usize),
        (motive, matched): (TmId, Thing),
        (motive, own): (TmId, Option<u64>),
        (own, may_be_left_out): (usize, &[bool]),
        (params, motive): (&[Part], Part),
        (rest, later) = (b, later + 1);
        (self.applied.iter().rev())
        (self.at, self.place) = (mark.at, mark.place);
        (self.call.iter())
        (self.inside.as_ref()).map_or(self.binders, |inside| inside.split.len())
        (self.pending.drain(rest..).rev())
        (self.variables[k].rests_on.as_ref())
        (Tm::Def(d, levels), Some((kept, sort, _))) if d == kept => (sort, levels),
        (Tm::Def(wrapper, _), Some((step, its_own)))
        (Tm::Elim(sort, _), Tm::Var(Ix(0))) => Some((sort, takes)),
        (Tm::Elim(sort, levels), None) => (sort, levels),
        (way.at, way.place) = (h.at, way.place.then(true));
        (whole, mut pending): (Part, Vec<Pending>),
        )
        )
        )
        )
        ) else {
        );
        );
        );
        );
        *left = left.checked_sub(1)?;
        .and_then(|def| def.body.term())
        .and_then(|indices| then.get(indices))
        .and_then(|then| then.binder())?;
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect::<Option<_>>()?;
        .collect::<Option<_>>()?;
        .collect::<Option<Box<[DefId]>>>()
        .collect::<Option<Vec<_>>>()
        .collect::<Option<Vec<TmId>>>()?;
        .filter(|_| scalar.shape()[con.con as usize].iter().all(own))?;
        .filter(|b| *b < shape.over)
        .filter(|con| c.data == sort.data && con.dims == 0 && con.kinds.len() == fields.len())?;
        .filter(|indices| (memo.as_ref()).is_none_or(|memo| memo.after == indices + 1))
        .filter(|indices| component.is_none_or(|(_, after)| after == indices + 1))
        .fold(k, |place, l| place + usize::from(*l <= place))
        .is_some_and(|body| matches!(ts.get(body), Tm::LamP(..)));
        .map(
        .map(|&(p, k)| Some((p, k.checked_sub(n)?)))
        .map(|a| match ts.get(*a) {
        .map(|a| match ts.get(spine(ts, *a).0) {
        .map(|a| match ts.get(spine(ts, *a).0) {
        .map(|b| lead + place_of(&shape.kept, b) as u32)
        .map(|field| match ts.get(*field) {
        .map(|k| match then[k] {
        .map(|next| match next {
        .map(|own| match own {
        .or_else(|| {
        .then(|| data.nparams())
        // (`λ ȳ. body` against as many λs of the pattern)
        // (a body that has come since its row was read: the row again, and then that of the constant that it is the body of)
        // (a body that passes no definition shows its eliminator as it stands)
        // (a body's `let`s can share a constructor, which is built at each mention)
        // (a call is proposed only for an eliminator of which the argument from the body tells nothing)
        // (a component is taken of what the eliminator gives for what it eliminates, and the memo is handed to that)
        // (A definition that antt numbered has no name to be shown by. Its eliminators are those of the function that calls it.)
        // (a field comes after the variable whose constructor it belongs to)
        // (any definition may stand there, applied to more than it binds)
        // (binder `k`, seen from beneath the first `under` binders)
        // (Here a variable's type plays the part of the application. That type stands over the context alone, and what the match found stands `lift` binders deeper,
        // (inside a case it is the clause's right-hand side: the clause has fired, and what its author wrote is shown)
        // (No admitted body holds such a node. And two threads can give one scratch id to two terms, so none may be a key here.)
        // (not one that may be for want of room)
        // (not through a `let`, whose value other parts may name)
        // (one that no text can name only where a later binder's variable wants that very one, and the argument can be left out)
        // (the clause compiler writes no typed binder)
        // (the domains of a motive that is written out, `λ ī y. (z₁ : C₁) → …`)
        // (the first argument is the last of `pending`)
        // (the largest set of binders that satisfies "WHICH BINDERS": those that nothing tells, less what breaks a condition, until nothing does)
        // (the last first: a type can tell an earlier binder for which nothing was found, and that is then asked about in its turn)
        // (the memo is one argument more, which stands before a component is taken)
        // (the step `F` heads the body, and is the last of `q̄ F`)
        // (the types of the fields stand beneath the data type's parameters, and speak of its level parameters)
        // (the variables of a call at constructors are no binders of the function)
        // (what each entry of the evaluator's environment holds there, the innermost first)
        // (whoever holds the eliminator of a function that may be entered sees the function)
        // (with a level that is not determined no call is shown)
        // (η: `F x` against `h x`, where `h` does not mention `x`, gives `h` and not `λ x. h x`. And `F (λ m. …)` against `h u` gives `h`, if `u` is that argument. Only where `h` is a variable,
        // A hypothesis and a Kan operation go on with the eliminator's closure, so its environment keeps what the call rebuilds as it was at first.
        // applied or not. Of a declared item `x` may stand at an implicit position: `c {a = x}` without it is the text `c`, into which antt puts a blank of its
        // beneath the binders of the shown term. So it counts those as binders that it stands beneath, the outermost, and its own binders move in by as many.)
        // binders in their order. Such a call is short of its last arguments: a recursive call that is handed on so is compiled to the hypothesis.
        // How many of `ā` the application gives: all; or all but the last few, if it gives what is eliminated and those are the function's last
        // If the motive or a case mentions that, as a written `elim`'s can, or what hangs on it, the stuck eliminator is no call of the function.
        // own, and that is another term.)
        // the eliminator's own arguments, which are written with it; what is left are the indices, what it eliminates, and what it is applied to after that
        // the first call at constructors, likewise: it is the answer if no other eliminator of that function fits
        // the first call for which the match left a binder open, with the definitions that it went by: it is the answer if no call is told whole
        // what the type of a later binder's variable has found for this one
        _ => (head, after, None),
        _ => None,
        _ => None,
        _ => None,
        _ => None,
        _ => None,
        _ => return None,
        _ => return None,
        _ => return None,
        _ => ty,
        a: TmId,
        a: TmId,
        a: TmId,
        above = match ts.get(above) {
        after: shape.then.len() as u32 - 1 + memo,
        alike
        alike
        alike
        alike
        alike
        alike
        all.is_some_and(|all| (0..all.len()).all(|j| !all[..j].contains(&all[j])))
        all: usize,
        among(&faces, &its).then_some(())?;
        anew: Vec::new(),
        antt_terms::with_large_stack(|stack| {
        applied,
        applied.push(at_first(binders));
        Applied::To(held, None)
        args,
        args.push(u);
        args: &[TmId],
        args: &[TmId],
        assert!(
        assert!(n <= read.args.len(), "a declared type for no argument");
        at = whole.way.beneath(at, Bind::Variable(k));
        at: Scope,
        at: Scope::default(),
        at_levels(l, |p| self.levels.get(p)?.as_ref())
        at_the_place: &AtThePlace<'_>,
        b: TmId,
        before: rebuilt.len(),
        binders,
        binders: (&[TmId], &[bool], &[bool]),
        binders: over,
        bound.push(level);
        call: (0..binders).map(Made::Of).collect(),
        chosen: &mut [Option<(u32, Option<Name>)>],
        clause: root,
        clippy::disallowed_fields,
        clippy::disallowed_fields,
        clippy::disallowed_fields,
        clippy::disallowed_fields,
        clippy::disallowed_fields,
        clippy::disallowed_fields,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::type_complexity,
        clippy::type_complexity,
        component,
        component,
        computed: None,
        computed: Some(Computed {
        constant: &dyn Fn(SortRef) -> Option<ConRef>,
        context: Context<'_>,
        context: Context<'_>,
        context: None,
        context: Option<(&Declared<'_>, Context<'_>)>,
        cut: false,
        data.cons.iter().filter_map(|con| of(data, con)).collect()
        deep: 0,
        depth: u32,
        else {
        else {
        Entered {
        env: lead + (shape.over + shape.kept.len()) as u32,
        Err(i)
        Err(lets_before) => Some(place - lets_before),
        family,
        family,
        fields.push(field);
        fields: false,
        fixes: bool,
        for &d in waiting.iter().flatten() {
        for ((arg, chosen), closed) in read.args.iter_mut().zip(chosen).zip(closed_terms) {
        for (_, shape) in ranked {
        for (k, next) in handed().skip(if binds_them { 0 } else { indices }) {
        for (level, _) in &b.bound {
        for (level, field, ty) in variables.chain(fields) {
        for (motive, clause) in argued.into_iter().chain(proposed) {
        for (motive, clause) in splits.clauses {
        for (rows, late) in first.into_iter().chain(late).chain([(all, Vec::new())]) {
        for (sort, shape) in splits.shapes {
        for _ in given {
        for applied in &mut self.applied {
        for applied in &mut self.applied {
        for c in &data.sorts[sort.sort as usize].cons {
        for c in of_the_sort.cons.iter().rev() {
        for d in promised {
        for holder in order.into_iter().chain(again).chain(tail) {
        for id in ids {
        for id in unseen {
        for k in (0..found.len()).rev() {
        for k in 0..all {
        for k in all {
        for level in 0..b.beneath {
        for next in pending.into_iter().rev() {
        for next in self.pending.iter().rev() {
        for param in &own[..data.nparams()] {
        format!(
        found.binders[k] = Some(Solution {
        found.binders[memo.binders - 1] = Some(Solution {
        found.kept.clear();
        found.push((eliminator(motive, sort.sort, own.iter().copied()), clause));
        found.put_off.is_empty()
        found: &mut [Option<Solution>],
        found: &mut Found,
        found: &mut Found,
        found: &mut Found,
        found: &mut Found,
        found: &mut Found,
        found: &mut Found,
        found: &mut Found,
        found: &mut Found,
        found: &mut Found,
        free: usize,
        free: usize,
        Function {
        function: &Function,
        function: &Function,
        function: DefId,
        function: shape.shown,
        g: TmId,
        g: TmId,
        g: TmId,
        g: TmId,
        g: TmId,
        g: TmId,
        g: TmId,
        globals: &Globals,
        globals: &Globals,
        globals: &Globals,
        globals: None,
        globals: Some(globals),
        globals: Some(globals),
        had_come: impl Fn(DefId) -> bool,
        hangs.extend(fields.iter().map(|field| Hangs {
        hangs: Vec::new(),
        head: Part {
        here.only_by_values |= indices != 0;
        here.passes(globals, types, (indices, false), here.pending.len());
        here.pending.truncate(rest);
        here.way.frames.push(frame);
        holder,
        holder,
        holds: Vec::new(),
        holds_no_more: false,
        if !(here.only_by_values || (first && function.shaped))
        if !free.contains(&true) {
        if !free[k] {
        if !is_numbered(globals, shape.holder) {
        if !its.any(|own| self.clauses.contains_key(&(motive, *own))) && (own.is_some() || !waited)
        if !self.cut {
        if !way.steps {
        if (0..bound.len()).any(|j| bound[..j].contains(&bound[j]))
        if args.len() != memo.own.len() + at.len() || levels.len() != memo.levels.len() {
        if asking.out_of_stack {
        if given == 0 || given >= all {
        if handed.iter().any(|next| matches!(next, Pending::Proj(_)))
        if let Some((_, deeper)) = &mut self.context {
        if let Some((below, shape)) = splits.at_a_memo {
        if let Some((d, called)) = self.to_be_called.remove(&shape.holder) {
        if let Some((ty, _)) = self.type_as_declared(head, it.beneath)
        if let Some(case) = hypothesis_fires(&self.steps(g), way, h, &mut pending) {
        if let Some(computed) = (shape.computed.as_ref()).filter(|c| !c.through.is_empty()) {
        if let Some(family) = &shape.family {
        if let Some(known) = self.within.get(&at) {
        if let Some(l) = found.level(p) {
        if let Some(solution) = found.binders[k].clone() {
        if let Tm::Lam(_, motive) = ts.get(own[motive].tm)
        if matches!(kind, FieldKind::Rec { .. }) {
        if motive.0.is_scratch() {
        if own
        if self.built(&way, way.hypotheses[h].field)? != self.built(&way, pending[memo])? {
        if self.stack.exhausted() {
        if self.stack.exhausted() {
        if self.stack.exhausted() {
        if self.stack.exhausted() {
        if self.stack.exhausted() {
        if self.stack.exhausted() {
        if solution.bound.is_empty() && solution.beneath == depth && a == g {
        if std::mem::take(&mut here.way.written) && !first {
        if super::termmap::keeps_an_annotation(ts, body)
        index: &Index::default(),
        inside: &Inside,
        inside: None,
        inside: None,
        is
        is
        is
        it: &Solution,
        items: Items<'_>,
        k: usize,
        keeps: called.map(|(d, ..)| d),
        keeps: None,
        kept,
        kept: &antt_text::readback::WrittenCall,
        kept: Vec::new(),
        left = fewer;
        left: 50 * PAIRS,
        let &(_, constructor) = shape.paths.iter().find(|(binder, _)| *binder == k)?;
        let ((below, to_below), (head, given)) = (spine(ts, memo.tm), spine(ts, g));
        let (.., its) = self.as_a_path(constructor)?;
        let (argued, mut proposed) = match is_numbered(globals, shape.holder) {
        let (below, levels) = loop {
        let (below, to_below) = spine(ts, args.pop()?);
        let (body, all) = under_lambdas(wrapper)?;
        let (context, mark) = (self.context, self.went_by.len());
        let (defs, nodes) = (items.defs(), ts.final_lengths()[0]);
        let (depth, (head, args)) = (context.depth + beneath, spine(ts, t));
        let (dims, _, faces) = ts.ext_parts(ty)?;
        let (domains, free, may_be_left_out) = binders;
        let (eliminator, binders) = under_lambdas(below)?;
        let (env, frame) = (0, self.frames.len() as u32);
        let (globals, it, mut todo) = (&(ts, items), self, Vec::new());
        let (globals, waiting) = (&(ts, items), self.waiting.remove(&motive));
        let (h, (head, args)) = (way.hypotheses[h].clone(), spine(ts, g));
        let (head, args) = spine(ts, held);
        let (head, args) = spine(ts, it.body);
        let (head, args) = spine(ts, kept.call);
        let (head, args) = spine(ts, path);
        let (head, args) = spine(ts, tm);
        let (head, args, component) = spine_through_a_component(ts, t);
        let (head, own) = spine(ts, eliminator);
        let (later, _) = applies_its_let(ts, rest)?;
        let (mark, given) = (way.mark(), way.given.len());
        let (mut args, mut made) = (
        let (mut args, mut unsure) = (Vec::new(), Vec::new());
        let (mut body, mut all) = (whole, 0);
        let (mut body, mut over) = (body, 0);
        let (mut body, mut under, mut cube) = (*shape.own.get(case)?, 0, 0);
        let (mut domains, mut rest) = (Vec::new(), motive.tm);
        let (mut found, mut left) = (Vec::new(), u64::from(PAIRS));
        let (mut head, mut pending) = (t, Vec::new());
        let (mut holds, mut place) = (Vec::new(), at.env);
        let (mut then, mut component) = (Vec::new(), None);
        let (n, Some(lift)) = (domains.len(), context.depth.checked_sub(context.over)) else {
        let (names, dims, faces) = self.as_a_path(domain)?;
        let (new, unseen): (Vec<_>, Vec<_>) = new.partition(|id| seen(*id));
        let (own, indices) = (shapes[0].own.len(), shapes[0].inside.as_ref()?.indices);
        let (path, dims) = ts.ext_app_parts(run);
        let (read, by) = the_one.or(in_part)?;
        let (rest, depth) = (self.applied.len().checked_sub(n)?, self.holds.len());
        let (shapes, levels, args, component) = match (ts.get(head), inside) {
        let (Some(&body), Some(frame)) = (short_for.get(&d), frame.collect()) else {
        let (Some(Bind::Step), Some(Bind::Hypothesis(h))) = (
        let (Some(own), Some(matched)) = (own, matched) else {
        let (sort, levels) = match ts.get(head.tm) {
        let (step, mut args) = spine(ts, body);
        let (steps, count) = (self.steps(t), (&mut self.left, &mut Vec::new()));
        let (then, component) = self.applied_to(steps.ts, indices)?;
        let (ts, (_, context)) = (self.ts, self.context?);
        let (ts, (declared, _), mut names) = (self.ts, self.context?, Vec::new());
        let (ts, (declared, context)) = (self.ts, self.context?);
        let (ts, at) = (self.ts, Scope::default());
        let (ts, first) = (self.ts, way.split.is_empty());
        let (ts, mark, mut pending) = (self.ts, way.mark(), Vec::new());
        let (ts, mark, steps) = (self.ts, way.mark(), self.steps(g));
        let (ts, more) = (self.ts, paths.len() as u32);
        let (ts, Pending::Arg(part)) = (self.ts, next) else {
        let (ts, Pending::Arg(part), Some(short_for)) = (steps.ts, next, steps.short_for) else {
        let (ts, Some(natives)) = (self.ts, self.natives) else {
        let (ty, levels) = self.type_as_declared(head, beneath)?;
        let a = way.resolved(self.ts, Part { tm: a, at: way.at });
        let after = self.handed_on();
        let again: Vec<DefId> = (std::mem::take(&mut self.came).into_iter())
        let alike = match ts.get(head.tm) {
        let alike = self.alike(found, way, a, b);
        let alike = self.alike(found, way, a, b.body);
        let alike = self.alike(found, way, p, g);
        let alike = self.alike(found, way, p.tm, g);
        let alike = self.alike_here(found, way, p, g);
        let all = (0..call.binders.len()).rev();
        let all = self.upto.unwrap_or(globals.defs().len());
        let all: Option<Vec<u32>> = parts.iter().map(|a| self.bound_variable(way, *a)).collect();
        let all: Vec<_> = parts.iter().map(path).collect::<Option<_>>()?;
        let among = |some: &[[Tm; 2]], all: &[[Tm; 2]]| {
        let apart = |j: usize| (cube..under).contains(&args[j]) && !args[..j].contains(&args[j]);
        let args = args.into_iter().map(variable).collect::<Option<Vec<_>>>()?;
        let as_at_first = |thing: Thing| {
        let as_said = ts.get(step) == variable(given - 1)
        let asked = |k: usize| -> Vec<Result<bool, Name>> {
        let asked: Vec<Result<bool, Name>> = (self.applied.iter().rev())
        let at = (g, context.map_or(0, |(_, it)| it.depth + beneath));
        let at = shapes.partition_point(|s| s.name < own);
        let at_its_own = (dims.into_iter().map(variable)).eq((0..con.dims).rev().map(Some));
        let before = found.binders.clone();
        let begins = |j: usize, l: usize| all[j].0 == all[l].0 && all[l].1.starts_with(&all[j].1);
        let below = globals.def(memo.below)?;
        let beyond = way.look(way.at, h).err()?;
        let binder = binder_at(shape.over, &shape.kept, beyond as usize)?;
        let binders = (domains, &free[..], may_be_left_out);
        let body = (dims.iter().rev()).fold(body, |t, i| ts.add(Tm::ExtLam(*i, t)));
        let body = (names.iter().rev()).fold(body, |t, x| ts.add(Tm::Lam(*x, t)));
        let body = outside_a_task(self.stack, |s| {
        let body = ts.add(Tm::ExtApp(ts.args(&run)));
        let by_def = |all: &Map<DefId, Vec<Shape>>| {
        let by_sort = |all: &Map<SortRef, Vec<Shape>>| {
        let case = data.nparams() + data.nsorts() + con.method_index as usize;
        let clause = EliminatorOf {
        let clause = EliminatorOf {
        let closed = |t: TmId| antt_text::print::free_indices(ts, t).0.is_empty();
        let closed_terms: Vec<Option<TmId>> = (0..n)
        let count = (&mut left, &mut here.through);
        let count = (&mut self.left, &mut self.went_by);
        let cut_before = std::mem::take(&mut self.cut);
        let decided = |k: usize| {
        let depth = way.given.len() as u32;
        let depth = way.given.len() as u32;
        let domains = super::termmap::peel_telescope(self.ts, unsealed(self.ts, ty)).0;
        let enter = |shapes: &mut Vec<Shape>, shape: Shape| {
        let Entered {
        let env = self.binds.len() as u32;
        let faces: Option<_> = ts.sys_parts(faces).into_iter().map(sides).collect();
        let field = under_a_lambda(&mut body)?;
        let fields = (context.fields.filter(|_| wanted.is_none()).into_iter()).flat_map(|all| {
        let first = here.way.split.iter().all(Option::is_none);
        let first = self.upto.map(|rows| (rows, Vec::new()));
        let frame = (0..data.level_params as usize)
        let frame = (0..levels.len()).map(|i| self.level(at, &ts.level_arg(levels, i)));
        let free: Vec<_> = (own.iter())
        let function = (shape.inside.is_none()).then_some(Tm::Def(shape.shown, shape.levels));
        let given = |shape: &Shape| {
        let h = variable(head)?.checked_sub(under)?;
        let handed = &self.pending[..after];
        let handed = || self.pending[..all].iter().rev().enumerate();
        let hanging = hangs.iter().filter(|h| {
        let head = head_form(&steps, &mut way, Part { tm: head, at }, &mut pending, count)?;
        let head = |mut t: TmId| loop {
        let held = Held {
        let here = std::mem::replace(&mut way.at, memo.at);
        let here = std::mem::replace(&mut way.at, p.at);
        let holds_no_more = clause.args.iter().all(|from| match from {
        let index = self.index;
        let indices = of_the_sort.nindices as usize;
        let is = match (ts.get(below), ts.get(head)) {
        let is = self.instance_here(found, way, solution, args, a, g, own);
        let is = sort == h.sort
        let late = std::mem::take(&mut self.late);
        let late = tail.iter().filter(new).chain(promised).copied().collect();
        let level = |i| (ts.level_arg(memo.levels, i), ts.level_arg(levels, i));
        let levels = (at.frame.checked_sub(1)).map(|k| &self.way.frames[k as usize]);
        let levels = match ts.get(head) {
        let levels = |ls: LevelArgs, ms: LevelArgs| {
        let made = outside_a_task(self.stack, |s| {
        let mark = way.mark();
        let matched = here.way.variable(ts, here.pending[rest]);
        let matched = then.get(indices)?.binder()?;
        let memo = Memo::of(globals, wrapper, usize::checked_sub(all, step as usize)?)?;
        let memo = pending.len().checked_sub(indices + 2)?;
        let memo = |shape: &Shape| usize::from(shape.memo.is_some());
        let memos = (&self.memos, &self.wrappers);
        let mentions = |t: TmId, under: usize, k: usize| {
        let more = (names.len() + dims.len()) as u32;
        let motive = data.nparams() + sort.sort as usize;
        let motive = own.get(data.nparams() + sort.sort as usize);
        let mut a = a;
        let mut args = (pending[step..].iter().rev())
        let mut asking = Asking {
        let mut asking = Asking {
        let mut chosen = vec![None; n];
        let mut component = None;
        let mut escapes = false;
        let mut found = (found.lock()).unwrap_or_else(std::sync::PoisonError::into_inner);
        let mut found = call.clone();
        let mut found = Found {
        let mut found = Found {
        let mut found = Found {
        let mut free: Vec<bool> = (0..n).map(|k| !told(k)).collect();
        let mut in_part = None;
        let mut its = own.iter().chain(
        let mut mentions = |t: &TmId, level: &u32| occurs.ask(ts, *t, clause.env - 1 - level);
        let mut order = Vec::new();
        let mut params = Scope {
        let mut place = at.env;
        let mut ranked: Vec<(u8, &Shape)> = (shapes.iter())
        let mut the_one: Option<(Read, Vec<DefId>)> = None;
        let mut todo: Vec<(Part, u32)> = parts.iter().map(|part| (*part, under)).collect();
        let mut todo: Vec<(usize, bool)> =
        let mut undecided: Vec<usize> = (0..read.args.len())
        let mut variables = (0..more).rev().map(|i| ts.add(Tm::Var(Ix(i))));
        let mut way = Way {
        let name = own;
        let name = Some(ts.name("x"));
        let name = |d: DefId| globals.def(d).map(|def| def.name.clone());
        let named = |level: u32| (free.iter()).any(|of| of.contains(&(clause.env - 1 - level)));
        let names = names.get(it.bound.len()..)?;
        let naming = (shape.own.iter()).filter(|part| antt_text::print::occurs(ts, **part, h));
        let new = std::mem::replace(&mut self.read, defs.len())..self.read;
        let new = Vec::from_iter(settled.filter(|d| !self.apart.contains(d)));
        let new = |d: &&DefId| !promised.contains(d) && self.apart.insert(**d);
        let of = |all: &Vec<Shape>| Vec::from_iter(all.iter().map(|s| (s.shown, s.holder)));
        let of_the_call = |call: &[Made], thing: Thing| {
        let of_the_sort = &data.sorts[sort.sort as usize];
        let of_the_sort = globals.def(wrapper)?.name.strip_suffix(".rec_below")?;
        let own = globals.def(function.shown).map(|def| def.name.clone());
        let own = here.own(rest + indices + 1, head.at);
        let own = match (own, &self.listed.get(&motive)?[..]) {
        let own = name(shape.shown);
        let own = |(i, l): (usize, &Level)| *l == Level::param(LevelParam(i as u32), 0);
        let Part { tm, at } = self.resolved(ts, part);
        let Part { tm, at } = way.resolved(ts, part);
        let path = (variables.by_ref().take(names.len()))
        let path = |tm: &TmId| {
        let paths = cases_that_are_a_path(globals, sort, &shape);
        let place = way.place;
        let place = way.place;
        let read = asking.call_of(t, inside);
        let read = self.call_of(g, None);
        let recurses_on: Vec<(u32, u32)> = (hangs.iter().filter(|h| named(h.level)))
        let rows = globals.defs().len();
        let run: Vec<TmId> = std::iter::once(path).chain(variables).collect();
        let seen = |id| (defs.get(id)).is_some_and(|def| def.block.end as usize <= nodes);
        let seen_from_the_context = |(k, arg): (usize, &Option<Solution>)| match arg {
        let shapes = self.by_sort.entry(sort).or_default();
        let shapes = self.index.at_a_memo.get(&below)?;
        let shifted = outside_a_task(self.stack, |s| shift(ts, s, it.body, more));
        let sides = |(face, _)| match ts.get(face) {
        let Some((declared, _)) = self.context.filter(|_| {
        let Some(bound) = (args.iter())
        let Some(data) = globals.data(sort.data) else {
        let Some(data) = globals.data(sort.data) else {
        let Some(fewer) = left.checked_sub(1) else {
        let Some(frame) = frame else {
        let Some(head) = head_form(&steps, &mut here.way, here.head, &mut here.pending, count)
        let Some(head) = head_form(&steps, way, whole, &mut pending, count) else {
        let Some(k) = todo.checked_sub(1) else {
        let Some(left) = self.left.checked_sub(1) else {
        let Some(left) = self.left.checked_sub(1).filter(|_| self.deep < DEPTH) else {
        let Some(left) = self.left.checked_sub(1).filter(|_| self.deep < DEPTH) else {
        let Some(p) = &way.level(way.at, p) else {
        let Some(rest) = (here.pending.len()).checked_sub(data.elim_shared() + indices + 1) else {
        let Some(Tm::Lam(_, motive)) = motive.map(|p| ts.get(*p)) else {
        let Some(ty) = function.and_then(declared.ty) else {
        let sort = &globals.data(memo.sort.data)?.sorts[memo.sort.sort as usize];
        let splits = splits_of(globals, &self.looked, memos, function);
        let stale: Vec<u32> = (rebuilt.iter().copied())
        let stands = asking.choose(&mut found, &mut chosen, binders, context, n);
        let stands = match *made {
        let step = pending.len().checked_sub(own)?;
        let steps = Steps {
        let tail: Vec<DefId> = tail.filter(|d| self.apart.insert(*d)).collect();
        let taken = (self.applied[rest..].iter().rev())
        let term = match *from {
        let Tm::Def(below, _) = ts.get(below) else {
        let Tm::Def(d, levels) = ts.get(head) else {
        let Tm::Def(shown, levels) = ts.get(head) else {
        let Tm::Elim(sort, levels) = ts.get(head) else {
        let Tm::ExtApp(run) = ts.get(body) else {
        let Tm::Lam(_, under) = ts.get(*body) else {
        let Tm::Lam(_, under) = ts.get(ty) else {
        let Tm::Let(_, _, value, rest) = ts.get(body) else {
        let Tm::Pi(_, domain, rest) = ts.get(ty) else {
        let Tm::Pi(_, domain, rest) = ts.get(ty) else {
        let Tm::Pi(_, domain, rest) = ts.get(ty) else {
        let Tm::Var(Ix(i)) = self.ts.get(a.tm) else {
        let Tm::Var(Ix(step)) = ts.get(spine(ts, body).0) else {
        let told = found.clause(ts, items, motive).cloned();
        let told = told.map(|it| lie(items, it));
        let told = |all: &Map<Eliminator, Vec<(EliminatorOf, DefId)>>| {
        let told = |k: usize| k < own || read.args[k].is_some();
        let ts = globals.terms();
        let ts = globals.terms();
        let ts = globals.terms();
        let ts = globals.terms();
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        let types = (&own[..data.nparams()], own[motive]);
        let under_lambdas = |d: DefId| {
        let unnamed = (context.unnameable.iter()).filter(|(level, _)| {
        let untold = |of: &Found, k: usize| of.binders[k].clone().filter(|_| !of.told.contains(&k));
        let variable = |k: usize| Tm::Var(Ix((all - 1 - k) as u32));
        let variables = (context.variables.iter().chain(unnamed)).map(|it| (it.0, None, it.1));
        let waited = self.enter(ts, items, motive);
        let wanted = found.binders[k].take().map(|s| match self.ts.get(s.body) {
        let way = &mut Way::default();
        let way = self.computed.as_ref().map_or_else(Way::default, |c| Way {
        let whole = globals.def(wrapper)?.body.term()?;
        let whole = Part { tm: p, at: way.at };
        let whole = Solution {
        level: 0,
        level_params,
        level_params,
        levels,
        levels,
        looked,
        looked,
        loop {
        loop {
        loop {
        loop {
        macro_rules! both {
        made.ok()?
        Mark {
        match &self.inside {
        match (asked[j], ts.get(ty)) {
        match (self, fixes) {
        match (self.bind_of(ts, next), next) {
        match (ts.get(a), ts.get(g)) {
        match (ts.get(head.tm), pending.last().copied()) {
        match (ts.get(p), ts.get(g)) {
        match *from {
        match *kind {
        match asking.out_of_stack {
        match at.frame.checked_sub(1) {
        match bind {
        match head(p) {
        match next {
        match next {
        match p.summands() {
        match self {
        match self.bind_of(ts, next)? {
        match self.look(at, i) {
        match ts.get(head) {
        match ts.get(head) {
        match ts.get(p) {
        match ts.get(t) {
        match ts.get(t) {
        match ts.get(tm) {
        match way.look(a.at, i) {
        match way.look(way.at, i) {
        match way.place {
        matched,
        matched,
        matches!(ts.get(spine(ts, value).0), Tm::Elim(..)).then_some(Function {
        may: &May<'_>,
        may: &|_, _, _| None,
        memo,
        memo: None,
        memo: Part,
        memo: shape.memo.as_ref().map(|_| 0),
        motive = body;
        motive: Eliminator,
        mut args: &[TmId],
        mut g: TmId,
        name: None,
        name: None,
        name: Option<Name>,
        natives: &antt_terms::native::NativeBindings,
        natives: &antt_terms::native::NativeBindings,
        natives: None,
        None => ArgumentFrom::Env(level),
        None => memo.map(|k| then.len() as u32 - 1 + k - taken),
        None if own.len() > data.elim_shared() => (own.split_off(data.elim_shared()).iter())
        of_the_call(&self.call, matched)
        Ok(_) => None,
        Ok(undecided)
        on: 0,
        only_by_values: false,
        out = out.max(&at(p.0 as usize)?.plus(u32::try_from(n).ok()?)?);
        out_of_stack: false,
        over,
        over,
        own,
        own,
        own: &[Part],
        own: shape.own.clone(),
        own: u32,
        own: u32,
        owner: clause.env,
        p.len() == g.len()
        p: TmId,
        p: TmId,
        params: usize,
        part
        paths: &[(u32, Vec<Name>)],
        paths: Vec::new(),
        paths: Vec::new(),
        pending.push(field);
        pending.reverse();
        pending: (0..function.binders)
        Pending::Arg(made)
        pending[step] = Pending::Handed(Bind::Step);
        proposed.retain(|(motive, _)| !argued.iter().any(|(other, _)| other == motive));
        proposed: false,
        ranked.sort_by_key(|(rank, _)| *rank);
        read
        read: &mut Read,
        reason = "a test"
        reason = "as for `extend`, whose helper it is"
        reason = "as for `extend`, whose helper it is"
        reason = "as for `Index::extend`, whose helper it is"
        reason = "as for `Index::extend`, whose helper it is: an answer that goes by the two definitions lists them"
        reason = "as for `ToBuild::clause`, whose helper it is"
        reason = "as for `ToBuild::clause`, whose helper it is"
        reason = "four results of one private function"
        reason = "it looks at every definition of the session, and an answer goes by a body that the kernel has listed as read"
        reason = "the index looks at every definition of the session. What it finds counts as read by a group only where an answer goes by it, and those definitions `Seen::shown_call` lists"
        reason = "three results of one private function"
        rebuilt: spine,
        recurses_on: Vec::new(),
        return found;
        return found;
        return found;
        return found;
        return found;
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
        return true;
        return true;
        Scope { env, ..at }
        self.0
        self.1.data(x)
        self.1.def(d)
        self.apart.extend(promised.iter().copied());
        self.applied.truncate(rest);
        self.binds.push((bind, at.env));
        self.binds.truncate(mark.binds);
        self.clauses.get(&(motive, own))?.as_ref()
        self.comes_to(found, way, (whole, Vec::new()), g, free)
        self.computed_alike_but(found, way, p, g, 0)
        self.context = context;
        self.cut |= cut_before;
        self.data(x)
        self.deep += 1;
        self.deep += 1;
        self.deep -= 1;
        self.deep -= 1;
        self.def(d)
        self.frames.push(frame);
        self.frames.truncate(mark.frames);
        self.given.truncate(mark.given);
        self.holds.truncate(beneath);
        self.hypotheses.truncate(mark.hypotheses);
        self.instance(&mut found, &mut Way::default(), &whole, &[], a, b, 0)
        self.kinds.get(&d).copied()
        self.late.push((0, new));
        self.late.push((rows, late));
        self.left = left;
        self.left = left;
        self.left = left;
        self.left = self.left.checked_sub(1)?;
        self.list(ts, items, new);
        self.memos.contains(&d)
        self.memos.contains(&d) && self.steps.contains(&step)
        self.named_steps.contains(&d)
        self.out_of_stack |= body.is_err();
        self.out_of_stack |= made.is_err();
        self.out_of_stack |= shifted.is_err();
        self.read < self.upto.unwrap_or(rows) || !self.came.is_empty() || !self.late.is_empty()
        self.terms()
        self.through.push(d);
        self.upto.get_or_insert(rows);
        self.variables.push(Variable {
        self.went_by.extend(by);
        self.went_by.extend(way.through);
        shape: &Shape,
        shapes.insert(
        short_for: None,
        short_for: None,
        shown: holder,
        shown: holder,
        size_at_most(ts, g, TYPED)?;
        size_at_most(ts, it.body, TYPED)?;
        size_at_most(ts, t, TYPED).and(size_at_most(ts, ty, TYPED))?;
        solution: &Solution,
        solution: &Solution,
        Some((binder, con.ctor_ty))
        Some((names, dims, faces?))
        Some((shapes, levels, args, component))
        Some((then, component))
        Some(0) => ArgumentFrom::StuckOn,
        Some(at) => ArgumentFrom::After(at as u32 - 1),
        Some(EliminatorOf {
        Some(env - 1)
        Some(found)
        Some(level) => (then.iter().skip(1).position(|l| *l == level)).map(|at| at as u32),
        Some(Read {
        Some(read)
        Some(Shape {
        Some(Solution { body, ..it.clone() })
        Some(then) if own.len() == data.elim_shared() => Some(then),
        sort,
        Splits {
        stack,
        stack.push(stands);
        stack.push(term);
        stack: antt_terms::StackBudget,
        stack: antt_terms::StackBudget,
        Steps {
        steps: &Steps<'_>,
        stops_at: None,
        stops_at: Some(memos),
        t = f;
        t: TmId,
        t: TmId,
        taken[..written]
        then,
        then,
        things += 1;
        things - 1
        through: Vec::new(),
        tm: body,
        Tm::App(..) => (body, over, None, None),
        Tm::Def(d, _) if is_numbered(globals, d) => Some(d),
        Tm::Let(..) if !kept.is_empty() => return None,
        Tm::Let(_, _, elim, rest) => {
        Tm::Proj(of, component) => {
        Tm::SubTy(of, _, _) => of,
        Tm::Var(Ix(i)) => i.checked_sub(under),
        Tm::Var(Ix(i)) => Some(i),
        todo: usize,
        told
        true
        ts,
        ts,
        ts,
        ts: &Terms,
        ts: &Terms,
        ts: &Terms,
        ts: &Terms,
        ty = rest;
        ty = rest;
        ty = rest;
        ty = under;
        types.push(domain);
        types.push(domain);
        undecided.retain(|&k| read.args[k].is_none());
        unsure: Vec::new(),
        use super::termmap::{at_levels, outside_a_task, shift, size_at_most, subst0};
        use super::termmap::{map_nodes, outside_a_task, size_at_most};
        use super::termmap::{outside_a_task, shift, size_at_most};
        variables: Vec::new(),
        waiting.is_some()
        wanted.is_none() && self.choose(found, chosen, binders, context, k)
        way.at = here;
        way.at = here;
        way.at = way.beneath(way.at, Bind::Bound(way.given.len() as u32));
        way.back_to(mark);
        way.back_to(mark);
        way.back_to(mark);
        way.back_to(mark);
        way.given.push(name);
        way.place = match ts.get(p) {
        way.place = place.then(fixes);
        way.place = place;
        way.place = place;
        way: &mut Way,
        way: &mut Way,
        way: &mut Way,
        way: &mut Way,
        way: &mut Way,
        way: &mut Way,
        way: &mut Way,
        way: &mut Way,
        way: Way {
        went_by: Vec::new(),
        while let (None, Some((a, before)), Tm::App(f, u)) =
        while let node @ (Tm::Lam(_, b) | Tm::ExtLam(_, b)) = ts.get(body) {
        while let Some((k, fields_done)) = todo.pop() {
        while let Some((part, under)) = todo.pop() {
        while let Some(k) = (0..n).find(|&k| {
        while let Some(k) = place.checked_sub(1) {
        while let Some(k) = place.checked_sub(1) {
        while let Tm::Lam(_, b) = ts.get(body) {
        while let Tm::Lam(_, under) = ts.get(body) {
        while let Tm::Var(Ix(i)) = ts.get(part.tm)
        whole.declare(ts, Part { tm: domain, at });
        whole.pending.push(Pending::Handed(Bind::Unknown));
        within: Map::default(),
        write!(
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
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = entered;
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        }) else {
        }) {
        }));
        }),
        });
        });
        });
        });
        });
        });
        });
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
    !args.is_empty() && matches!(ts.get(head), Tm::Elim(..))
    #[cfg(test)]
    #[default]
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[test]
    (globals.data(sort.data)).map_or(Vec::new(), |data| {
    (globals.def(d)).is_some_and(|def| numbered_by_antt(&def.name))
    (its_own.len() == data.elim_shared()
    (left, through): (&mut u32, &mut Vec<DefId>),
    (looked, wrappers): (&Map<DefId, TmId>, &Map<DefId, usize>),
    (looked, wrappers): (&Map<DefId, TmId>, &Map<DefId, usize>),
    (memos, wrappers): (&crate::hash::Set<DefId>, &Map<DefId, usize>),
    (motive, digest.finish())
    (mut motive, binders): (TmId, usize),
    (one || !asking.cut).then_some(one)
    (rebuilt, hangs): (&[u32], &[Hangs]),
    (sort, levels, at): (SortRef, LevelArgs, Scope),
    (sort, levels, at): (SortRef, LevelArgs, Scope),
    (steps, named): (&mut crate::hash::Set<TmId>, &mut crate::hash::Set<DefId>),
    (t, args)
    (t, numbered): (TmId, bool),
    (ts.get(head) == Tm::Var(Ix(later as u32))).then_some((later, rest))
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> Option<&EliminatorOf> {
    ) -> Option<(&'a Vec<Shape>, LevelArgs, Vec<TmId>, Option<(Name, usize)>)> {
    ) -> Option<EliminatorOf> {
    ) -> Option<Read> {
    ) -> Option<Shape> {
    ) -> Option<Solution> {
    ) -> Option<Solution> {
    ) -> Result<Option<(Read, Vec<DefId>)>, OutOfStack> {
    ) -> Result<Vec<usize>, OutOfStack> {
    ) -> Vec<&(EliminatorOf, DefId)> {
    ) {
    ) {
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    *pending = after;
    // (a binder that stands for a variable that was split can hold what the variable was at first)
    // (a definition that holds a sealed constant's body takes a proof first)
    // (a definition that holds a sealed constant's body takes a proof first, and the constant has the type `A [ψ ↦ u]`)
    // (a list of what is still to be looked at, and no recursion: a body nests as deep as its author likes)
    // (a sealed constant has the type `A [ψ ↦ u]`)
    // (a sealed constant has the type `A [ψ ↦ u]`)
    // (after the eliminator's own arguments come the sort's indices, and then what is eliminated)
    // (Around a whole function the compiler of matches puts a definition that antt numbered, or a data type's `rec_below`. A body that passes neither, but only `Prim.J` or a `below`,
    // (Each of `ā` one of the binders, and none of them twice. But at an indexed family, of the first shape: there an index may stand in `ā` again, and a `Prim.refl`.)
    // (Of a function by cases alone. Each must be a definition that antt made and numbered, `<function>.@<k>`, which no text can name: a
    // (Of the first shape the `let` holds the eliminator with its own arguments and no more. Of the second, what follows them is
    // (the call must tell what the eliminator is stuck on)
    // (the eliminator wrapped: what is read from here on is the wrapper's last argument)
    // (the eliminator's own arguments are written with it)
    // (the first argument is the last of `pending`)
    // (the first things are the call's arguments; the next is the proof that a definition takes first which holds a sealed constant's body)
    // (the memo is the first argument after what is eliminated, and no argument of the call)
    // (What it is applied to beside that must be an argument of the call. A hypothesis handed on would be computed anew by the call, perhaps differently.)
    // (what the function's own eliminator is applied to, as far as it stands in the environment)
    // (What the inner eliminator is applied to is found there, and not in the environment, which a hypothesis leaves as it was.)
    // `ā`, which stands beneath the very binders that they stand beneath.)
    // A body that IS its eliminator, by no step, applied to binders alone, has the second of the two shapes, and `of_the_two_shapes` has answered for it. Any other body that passes no
    // bodies are components of one numbered definition.
    // definition is known: a written `elim q [ … ]`, which is compiled to `let x : Y = q in elim … x`, with or without a `let` of the author's before it; and a match at an indexed family,
    // for each term on the stack: whether a part of it is rebuilt, and whether a part of it is taken from the environment
    // how many binders of the motive's own `ty` stands beneath
    // is a user's own, `id_to_path q = Prim.J … q`. It stays shut, as `double n = plus n n` does.)
    // of the terms in a row, each with its type beneath those before it
    // of the terms in a row, each with its type beneath those before it: whether one with a part from the environment has a type that mentions one that is rebuilt
    // the eliminator with its own arguments, how many binders there are in all, and, of the first shape, which of them each of `ā` is
    // the fields, a recursive one followed by its hypothesis
    // what it eliminates, and what it is applied to after that: variables, by their places in the environment
    // What tells the functions of one `mutual` block: over a `mutual` signature they name one numbered definition for each motive and case; at one data type their
    // what the eliminator takes later, as far as the case binds it
    // which is bare and is applied to more than binders.
    // which of what the inner eliminator takes later is the memo
    // written `elim`, or a case that is a bare reference, can name a definition that another function, declared later, names too.)
    ///
    ///
    ///
    ///
    ///
    ///
    ///
    ///
    ///   ([`a_type_mentions_what_has_changed`]).
    /// ([`Computed`]). A function whose body has one of the two shapes as it stands is matched part by part. (Else calls would be read in terms whose blocks also
    /// ([`Inside`]), and the constructors of the call are built. `inside` renumbers a field that was found beneath binders. `fields`: [`Asking::fields`].
    /// (test hook) What [`calls_told`] makes of each answer, in a session that this thread opens.
    /// - no declared type, of an argument of the function or of a field of a constructor that was matched, mentions an earlier one that the call does not take as it was at first
    /// - the motive types each argument of the call that is handed on by a type that mentions nothing of what is given anew ([`fixed_types`]), so what is given has the type of what was handed on;
    /// - what is eliminated is a part of the call, and its type has no index;
    /// [`Asking::call_within`]'s answers so far, by the part and how many variables are in scope there
    /// [`cases_that_are_a_path`]
    /// [`Index::at_a_memo`]
    /// [`Index::fill`]'s choice for the first `todo` binders, the last of them first. `found`: what stands for each binder, seen from the context.
    /// [`Index::looked`]
    /// [`Index::short_for`], where a part of the application is computed ([`Way::opens`])
    /// [`Self::alike`] of `a` and `b`, each beneath one binder more, which `b`'s side calls `name`.
    /// [`Self::alike`] of `p`, a part that carries its own place in the pattern (`p.at`), and `g`.
    /// [`Self::alike`] of `p`, which computes further ([`Self::computes`]), and `g`, which has been computed: `p` is brought to its head form ([`head_form`]), and `g` must be
    /// [`Self::alike`], at a place that fixes the type of what stands there, or does not.
    /// [`Self::anew`], a hypothesis or a proof, or they are too large to tell.
    /// [`Self::call_of`] `g`, a part of the application in hand that stands `beneath` of its binders. Each function that is tried for the application asks this again, so the answer is kept:
    /// [`Self::computed_alike_but`], of `whole` applied as `pending` says, the LAST of `pending` first.
    /// [`Self::computed_alike`], but that the first `free` arguments of the head form are not held against `g`'s.
    /// [`Self::type_of`] of a head, as it is declared, and the head's levels if it is no variable.
    /// [`Shape::kept`]
    /// [`Shape::then`] and [`Shape::component`] of the eliminator that was passed last, of a sort with so many `indices`. `None`: a component is taken anywhere but directly of what
    /// [`Steps::globals`]
    /// [`Way::binds`] and [`Way::frames`], as the steps left them
    /// [`Way::split`] and [`Way::hypotheses`], as the steps left them
    /// `chosen`: the level of the variable that was chosen for a binder, and the field of it, if that was chosen. `free`: the binders that may be chosen. `may_be_left_out`: as for [`Index::fill`]. A binder for
    /// `domains`: the declared types of the function's first binders, at most as many as `read` has arguments, each a term over the binders before it. `rest`: what
    /// `F ī x`.
    /// `g` has an annotation, or that very definition, at its head.
    /// `had_come`: [`super::Table::had_come`].
    /// `indices`, what it eliminates, and what it hands on. `binds_them`: the step of a `rec_below` binds the indices too; the case of an eliminator does not.
    /// `it`, which was found for the binder `k` of type `domain`, as a term of that type, if a case of the function is `k` at `ā ī` ([`Shape::paths`]) and each face of `domain` is one of
    /// `kept.call`, a definition applied to arguments, taken apart. `None` if it is not of that form.
    /// `l`, a level in the function's level parameters, under what was found for them. `None` if one of its parameters has no level yet.
    /// `module _` blocks. Those are the blocks' own variables, the first of the context. They count as told, and nothing is chosen for them.
    /// `next` as a term of the place, where a part of the application is computed ([`Way::opens`]): a part of the application as it stands, a literal, or a constructor of such parts, which is
    /// `next`; or, if it is a whole call of a definition that is short for a constructor ([`Steps::short_for`]), that constructor, and the definition is noted in [`Self::through`].
    /// `None`: the match found nothing for this binder. It stands nowhere in the function's eliminator, or only where nothing hangs on it: in the type
    /// `part`; or, if it is a variable for which something stands, that; and so on.
    /// `parts` of the pattern as bound variables ([`Self::bound_variable`]) under projections, the innermost label first, if none of them is a part of another. By η for records
    /// `ps P m̄`
    /// `ps` and `P` are not held, in the call or in the eliminator, whose first arguments are `ps` and the motive `λ ī x. Y.Below ps P ī x`. Typing leaves them no room: `x`'s
    /// `q̄ F`, and the two are named after the sort that `below` eliminates, `Y.rec_below` and `Y.below`. (By the bodies it is that a call unfolds to the application. The names keep out a
    /// `Y.below` is `λ ps P F. elim D ℓ̄ ps P'' m̄''`: its level parameters, how many binders it has, and that eliminator's levels and arguments
    /// `Y.rec_below` and `Y.below`, whose bodies a shown call rests on
    /// `ā`
    /// `λ paths. g`, for `g` beneath `depth` binders, if it mentions those only in `paths` ([`Self::paths_apart`]) and has at most [`TYPED`] nodes. The body is built: it
    /// `λ ā ī. it ā ī` has it in any case.
    /// a bound was met, so a "no" may be for want of room
    /// A function that another hand had not yet published when the table went over its number is found when that hand asks.
    /// A variable of an indexed type was split. Then only values tell whether the call is well typed, and the match on terms gets no shape.
    /// All that the part is applied to, the first first, whatever components are taken in between.
    /// an abstract function's body, whose call does not unfold everywhere, a `where` function or a numbered one.
    /// an annotation was passed at the head on the way ([`head_form`]): `the A t`, which no surface text can write
    /// an argument for which no term stands written: a variable of a call at constructors, or what a case is handed for a recursive field ([`Inside`])
    /// An eliminator of a `let`'s variable was passed at the head, `let x : Y = e in elim … x`: what a written `elim` with no motive is compiled to, or a `let` of the author's.
    /// An eliminator on the way eliminates it or hands it on, or a `rec_below` is applied to it. So a hypothesis or a memo can give it anew, and two binders that stand for it can hold two values.
    /// An eliminator or a `rec_below` is passed, whose own arguments begin with `params` and hold `motive`. `pending[..all]` holds what it is applied to, its first argument last: its
    /// An eliminator, or a `rec_below`, of the motive `motive` takes `matched` and is then applied to all that the part is applied to. A hypothesis or a memo comes back to it: it gives all of that
    /// anew, and leaves the environment as it was at the first call. Whether the call is well typed whatever is given. It is, because NO TYPE CAN MOVE:
    /// another limit, and the caller says so to whoever keeps records. With `inside`, `t` is held against the eliminators inside the functions' cases and the components of their memos
    /// Anything else: a binder that has stood there before (an index that the function takes as an argument too), `Prim.refl` for an index equation. The
    /// application must have the same there.
    /// are `indices`. `None`: a component is taken elsewhere than [`Self::applied_to`] allows, or what is eliminated
    /// as [`Index::clauses`]; `None` too where the call would hold more
    /// as in [`Shape`]
    /// at a variable that was split.
    /// beneath a binder whose type is not fixed, or in a cubical form: no place further in fixes anything
    /// beneath when it was passed.
    /// binder is chosen first: where its type mentions an earlier one for which nothing stands yet, `W a` against `W m`, the comparison finds `m`, which is taken
    /// binder's type. Written `_`, it is decided by nothing if no type mentions the binder either, and the text cannot be pasted.
    /// binders mention which are chosen here too is chosen with them.
    /// binders of that part, which stands where `way` says.
    /// binders than the part that mentions it does, so they are a tree, and no row. A binder is added at the end, and taken off when the match leaves it.
    /// built. `None`: anything else, or too little stack or room was left.
    /// choice would be ill typed. So is one whose own type mentions a binder that is left alone so: what that will be is not known here. One that only the types of
    /// Chooses a variable of the context for each binder of `read` for which the match found nothing, where one fits.
    /// comparison ([`Asking::alike`]). So the choice is well typed, and a variable whose type is only convertible with the binder's is passed over. The last
    /// constructor of that extension's type, applied to the constructor forms of what the extension peels off the payload, or to those literals.
    /// data type the constructor that `constant` gives.
    /// definition's λs take.
    /// Each function whose body only computes to its eliminator ([`Computed`]), keyed both by the definition that holds its body and by the one that is shown: how it computes
    /// eliminators one alone may fit, since two would be two calls of which the application tells neither.
    /// else a nest of eliminators over one type would cost the number of its functions to the power of its depth.
    /// explicit argument determines. A print can leave such an argument out, so there `m` may be one of `context.unnameable` too. Whether it does is for the caller
    /// fields of bound variables count as variables ([`Asking::paths_apart`]), and a tuple pattern is read as such fields
    /// first.
    /// for a binder must have stood at a place that fixes its type, or have, as a term, the binder's declared type. `k x` does not tell the type of `k`, and tells that of `x` only through `k`'s; `p.0` does not tell that of `p`.
    /// for each argument, and neither that type nor `t` is over [`TYPED`] nodes.
    /// for each definition that the pattern was looked through: its level arguments, in the function's own level parameters
    /// for each variable of a call at constructors ([`Inside`]): what stands for it, if it was matched on the way. Empty in any other match.
    /// for the function's binders, first to last
    /// for the lookup by a closure: [`Index::typed_clauses`]
    /// for the match on terms: [`Index::inside`]
    /// From here on what was handed on is no longer as it was at first.
    /// Gives each variable of `found` that was split its constructor, at what was found for the fields; if something was found for each. One of a native type, at literals, is the literal.
    /// Goes over to a part that stands beneath the first `beneath` binders alone. What is written beneath more is written where the part does not stand.
    /// handed on. `None` if one stands nowhere any more.
    /// have this binder's type. Then that choice does not stand.
    /// how deep it is in the two terms ([`DEPTH`])
    /// how many arguments `ī x` has
    /// how many binders the function has: the arguments of a call
    /// how many definitions have been gone over
    /// how many indices the eliminated sort has
    /// how many indices the field's sort has
    /// how many of the binders the pattern stands beneath
    /// how many of the function's last arguments the call is short of
    /// how many of them, the first, `ps P m̄` stand beneath
    /// how many rows of the session's definitions have been read
    /// How many things the match looks for: the function's binders and, after them, the fields of the constructors that were matched on the way ([`Inside`]).
    /// how many variables are in scope where the call stands: the context's, and then the binders of the term that is shown
    /// how many variables the context has. Each type in `variables` is a term over all of them.
    /// If `a`, a part of the pattern, is a variable that a binder binds which the other side has too: how many binders the other side stood
    /// If `t` takes a component of a memo at a constructor, `(Y.below ps P F ī (c ȳ)).k ā`, and that component is the result at a recursive field `y`: `t` read as `Y.rec_below ps P F ī' y ā`.
    /// If `wrapper` is `λ q̄ F ī x. F ī x (below q̄ F ī x)`, with `given` binders `q̄ F`, and `below` is `λ q̄ F. elim …`. (Read off the two bodies: it
    /// If `wrapper` is a data type's `rec_below`: it, and the `below` that it calls, each with its body, and how many binders `q̄ F` they have. `wrapper` is a `rec_below` if the two bodies are as [`Self::of`] says, for some number of binders
    /// if it is a variable that the text can name and has that binder's type in its turn. `may_be_left_out`: the binders that are implicit and that the type of a later
    /// If the binder has something already, `g` must be that, applied ([`Self::instance`]). If it has nothing: where `g` is a variable applied to
    /// is by them that a call unfolds to the application.)
    /// is left of the function's declared type after them. Nothing is chosen for an argument past `domains`. `own`: how many of the first arguments the function's bare name stands for where the text is shown, inside
    /// is no new variable.
    /// it has a [`Shape`], by which its own eliminator is known
    /// It is the very value that the thing was at first: an argument as the function was called with it, a field as its case bound it. Not so once a hypothesis or a memo can have given it anew.
    /// it was last handed on. `None` if one stands nowhere, a component is taken, or the levels of a closure there are not those of the call.
    /// its own arguments, and the sort that it eliminates
    /// its own, with `args`, parts of the pattern, for the variables that the solution binds; up to the names of bound variables.
    /// its whole name
    /// Leaves all that was passed since `mark` was taken.
    /// makes for that block and nothing else can name. By those definitions: the definitions that hold the bodies of the block's functions.
    /// mentions only variables that have not moved: each of those has the one value that the call gives it.
    /// name numbered definitions.)
    /// no constructor's, so the arguments of those definitions can be left out.) `None` if a face is not a single equation.
    /// no level yet gets `g − n`. A `p` with another parameter that has none is put off.
    /// nothing here fixes the type, but a place further in may
    /// of a `let`'s binder: the term that it is bound to, and how many binders that stands beneath
    /// of a `let`, in a `let` that is not used, in an argument that a call there never uses. Whatever stands there, the call unfolds to the application.
    /// Of each step `λ ȳ y' H. …` that a definition's body hands to a `rec_below` where a match can stand ([`steps_in`]): what stands beneath its first λ. (No two definitions
    /// of the cases that it stands in: each recursive field with its hypothesis, and each field with the memo
    /// Of the definition `holder`, which has no [`Shape`], if its body is `λ p̄. let f.@elim = elim … in λ r̄. f.@elim ā` all the same: an index in `ā` is no variable, `vhead : Vec A (suc n) → A`.
    /// of the thread that asks: the match recurses
    /// of those, each `rec_below`, with how many binders `q̄ F` it has: the step is the last of them
    /// Once modules are walked side by side: how many rows there were then. What comes later is told ([`Index::is_told`]).
    /// One function's unfolding brings the others' eliminators into a term: `even (suc n)` computes to what `odd n` unfolds to.
    /// One of the function's binders that has stood there before, by its number: of the first shape, where `ā` stands beneath more binders than the eliminator's own arguments do, so that a
    /// One of the function's binders, first to last, where it stands there for the first time. What the application has there stands for the binder.
    /// one that is bound to a hypothesis, a place in [`Way::hypotheses`]
    /// one that is bound to a variable of a call at constructors ([`Inside`])
    /// one that is bound to what the match does not know again: the hypothesis of a field that is a function, the proof that a definition takes first
    /// one that the other side has not, a `let` or the binder of a λ that was applied: what stands for it
    /// one that the other side has too: how many binders the other side stood beneath when it was passed
    /// other side has too, or fields of such ([`Self::paths_apart`]), and the binder gets `λ args. g`, if `g` mentions nothing else of the binders that it stands beneath.
    /// Reads the rows that the session's definitions have got since the last call, and of `tail`, what a hand has admitted, those that are new.
    /// share such a node, so it is that definition's own.)
    /// Something that [`splits_of`] handed on, a hypothesis or a variable that was met before: the application must have that same thing at this place.
    /// stands at its head: a variable for which something stands; a λ, a record value or a `let`; or an annotation, or a definition that is looked through ([`is_looked_through`]), unless
    /// stands beneath one binder more for each path.
    /// such `let` among all that they stand beneath, counted from the outermost, in order. Nothing mentions one.
    /// such a shape with that definition, by the holder of the function's body, until the function is entered
    /// such fields are variables of their own.
    /// taken before, or one of the first `written` of them is not written there.
    /// Takes off `pending` all but its first `rest`: the own arguments of what stands at `at`, if they are written with it.
    /// Takes off the next `n` things that the part is applied to, the first first, each with the term that is written for it where the part stands. `None` if they are not so many, a component is
    /// that budget gave out, so the answer hangs on how much stack was left
    /// that constructor's. When the function was checked, that case had to meet the constructor's boundary, so what `domain` states on such a face is what the case must be there. So `it` has the type `domain` if its own type has the same faces, and
    /// that has nothing yet gets what stands there ([`Self::applied`]). Where `p` has a call and `g` an eliminator, `g` is read as a call
    /// that head, applied alike. Each step counts as a pair of nodes does.
    /// The answer is the shapes to hold it against ([`Index::at_a_memo`]), its levels, its arguments and the component that is taken after `y`, if any. `Y.below` is computed at `t`'s constructors
    /// The answer: the blanks that are left past `domains`, and those that no told argument's type mentions, nor `rest`. `Err`: as for [`Self::read`].
    /// the arguments of the function's call
    /// The binder that the variable `i` of a part that stands at `at` means. `Err`: one of the function's own, or none, and which variable it is seen from beneath those alone.
    /// The binders of the pattern that have been passed, each with the place of the next one out ([`Scope::env`]). What stands for a binder may stand beneath other
    /// the binders that were held at a place which fixes their type
    /// the body of a definition; a sealed one has none
    /// The call that `t` is an instance of, and the definitions whose bodies the answer went by. `Err`: the stack budget gave out. Then there is no answer that holds for another thread or
    /// The call that `t` is an instance of. With `inside`, among the eliminators inside the functions' cases ([`Index::read`]): there every argument must be told, and of the function's
    /// The call that is proposed for the eliminator that was passed last, which stands at `at`, eliminates `matched` and is then applied to the first `after` of `pending`. A variable is looked for where
    /// The comparison itself, which [`Self::instance`] counts.
    /// The constructor that `next` is, with its fields: a variable that was split, a constructor with no field, or any constructor where a part of the application is computed ([`Self::opens`]).
    /// The course-of-values memo, `Y.below ps P F ī x`, of a data type with `params` parameters. The application must have it there, at the same `F ī x`, folded or
    /// the data types' `rec_below` and `below` ([`Memo::wrapped_by`])
    /// the definition that heads the other side, while a question is asked: it is not looked through
    /// the definition whose body has the shape
    /// the definition whose name is shown: the function itself, or the sealed constant that equals it where it unfolds
    /// the definitions of the shape that antt made to hold a body, each until the sealed constant that equals it is admitted
    /// the definitions that a pattern is looked through ([`is_looked_through`]), each with its body
    /// The definitions that are not read in the order of their ids: what a hand has admitted, and what it was promised for ([`Index::installed`]).
    /// the definitions that are short for a constructor, `λ x̄. c ā`, as a `pattern abbrev` is, each with its body ([`Way::opened`])
    /// The definitions that have been given their bodies since the last look, each with the sealed constant whose body it holds.
    /// the definitions that have not been entered, by the body of each motive at their head or in a case
    /// the definitions that the steps looked through, whose bodies a shown call rests on
    /// The definitions that wait under the motive; whether there were any.
    /// the definitions that were looked through
    /// the definitions that were unfolded to their constructors there ([`Self::opened`])
    /// the definitions whose bodies the answer went by
    /// the definitions with the body and the level of the prelude's `Path`
    /// the eliminator gives for what it eliminates.
    /// The eliminators in the bodies of the functions of `by_sort` ([`clauses_of`], [`proposed_for`]), each with the definition that holds the body.
    /// the eliminators inside the cases of those functions ([`Inside`]), likewise
    /// the eliminators of which nothing was known, each with `put_off` as it was then
    /// the eliminators that have been listed, by their motives
    /// the environment levels of what it and each eliminator around it are applied to: the call rebuilds those from the stuck value
    /// the fields of `variables` that a text there can name, worked out when first wanted. `None`: no field is tried; and nothing is chosen if `variables` is empty too.
    /// The function never uses such a binder, so whatever stands there, the call unfolds to the application. What is written there has only to be of the
    /// The functions of a `mutual` block name ONE definition for each motive and case (`antt_matches::sem::Sem::shared`), which antt
    /// The functions whose body comes to `Y.rec_below ps P F ī x ā`, by `Y.below`, likewise. The own arguments of such a shape are `ps P F` ([`Asking::at_a_field`]).
    /// The functions whose eliminator antt has admitted as a definition of its own (matches §9.8a), by that definition, likewise. The own arguments of such a shape are those that the
    /// The innermost binder that it stands beneath, as a place in [`Way::binds`], counted from 1. 0: it stands beneath the function's own binders alone.
    /// The level `l` of a part that stands at `at`, in the function's own level parameters. `None`: it is more than a level can hold.
    /// The lookup by a closure and [`Self::at_a_memo`] keep their entries.
    /// The match itself, which [`Self::alike`] counts.
    /// the names of the binders that the part of the application stands beneath
    /// the pairs of levels that could not be held against each other yet: some parameter of the first had no level
    /// the path in `h a i`, which stands at a place that fixes its type: all of the path's type is fixed but its faces
    /// The result when the walk ran out of steps. The match needs every eliminator of the function to know that one alone fits ([`Asking::call_of`]), so it gets no [`Self::shapes`].
    /// The session's data types, while a definition is entered in the index, and while an eliminator inside a case is asked about. `None`, while any other question is asked: no eliminator fires.
    /// the session's native types, whose closed constructor forms a value holds as literals. `None`: two terms are held against each other as they are.
    /// The shape of what was passed last, for the match on terms. It stands at `at` with its `levels` and its own arguments `own`, and is applied to all of `pending`, of which so many
    /// the sort `Y`
    /// the step `F` of a memo that is opened ([`Asking::at_a_field`])
    /// The steps that are definitions of their own, `Y.rec_below ps P (f.k p̄)`, and the definitions that hold such a step's first split at an indexed family (matches §9.8a).
    /// the terms, no variables, that an eliminator or a `rec_below` on the way was applied to: a hypothesis or a memo can give something else in their place
    /// The type `ty` as `(x̄ : Ā) → (ī : 𝕀) → B [ r = s ↦ … ]`, through definitions that unfold everywhere: `x̄`, `ī`, and the two sides of each face. (A face that names anything but `ī` is
    /// The type of `t`, a term `beneath` binders below the application, if it is a variable of the context, a definition or a type former at arguments, its declared type has a binder
    /// the type of a definition or a type former
    /// The type of a path may instead be judged by its faces ([`Self::by_its_faces`]), which can write the path out in `call`.
    /// The variables that `parts` mention, through what stands for the binders that they mention. They stand beneath `under` binders of a motive. `None`: one mentions such a binder, a term of
    /// The variables that are mentioned by its declared type, and by each type at which it can be given anew. `None`: such a type mentions something else that can be given anew, or cannot be told.
    /// These have settled, in this order.
    /// those of [`splits_of`], likewise: asked for an eliminator of which `clauses` knows nothing
    /// those of `waiting`'s kind that have no shape ([`Function::with_no_shape`])
    /// Those of them that the asker did not see, which another thread may have had in hand, each with its number among all that were put off.
    /// those that a text at the place can name, each by its level, with its type: the outermost first
    /// those that are still to be read, in their order, after so many rows
    /// those that no text there can name, likewise. Empty: none of them is to be chosen.
    /// those that were held at [`Place::Path`]
    /// those that were read with their bodies withheld
    /// to check. Where no variable fits, a field of one may. Where neither fits a binder that no later binder's type mentions, `λ x. x` stands for it at a closed type `A → A`, and at a
    /// to it, and the definition that holds the body, which the answer goes by.
    /// to the names of bound variables and up to the `let`s of `p`, which a term that was read back from a value no longer has. A binder
    /// two functions that have one eliminator the one of the lower rank is shown, and of two of one rank the one whose whole name comes first
    /// type fixes `ps`, and the memo's cases hold `F y b` at each recursive field `y`, which must have the type `P y`. Where no field reaches, `P` stands only in the memo's
    /// type, which is the domain that the function's eliminator expects at `x`: both are stuck on `x`, so conversion has compared them part by part.
    /// unfolded ([`Asking::is_its_memo`]).
    /// until the step `F` heads the result, `F ī' y b ā`; `b` must be the hypothesis at `y`.
    /// user's own definitions of the same form: nobody else can declare those two names.)
    /// variable of `ā` is no part of the pattern. The application must have there what stands for the binder.
    /// what `args` end in, that last argument is dropped on both sides (if it is a bound variable, by η). Otherwise `args` must be distinct bound variables that the
    /// What `next` is bound to, if it is an argument that was handed over, or a variable for which no term stands.
    /// What a hand admitted, `tail`, has been installed with what it was admitted for, `promised`; the kernel's table of definitions has `rows` rows.
    /// What a part of the pattern is brought to its head form by, where it is held against `g`.
    /// what each binder holds that the part stands beneath, the outermost first: the evaluator's environment there has an entry for each
    /// What else `ps P m̄` stand beneath: the annotation of a typed binder, `λ (x : A).`, is kept as `let _ : A = x in` under its λ (spec §4.4). The place of each
    /// What is computed is a part of the application, and no pattern ([`Asking::at_a_field`]). An eliminator fires at a constructor with fields too.
    /// what is to be brought to its head form, and what it is applied to, the LAST first
    /// What it lists, but for the terms.
    /// what that place tells of the type of what stands there
    /// what the cases on the way were handed for their recursive fields; [`Bind::Hypothesis`] is a place in this list
    /// what the part is applied to, the LAST first
    /// Where a match of the eliminator and its own arguments begins.
    /// Where a part stands that stands beneath what `at` stands beneath and then beneath `bind`.
    /// where each of `P m̄` is a reference to a numbered definition that antt made: those definitions ([`Index::families`])
    /// Where each step of the call is found ([`EliminatorOf::args`]), seen from an eliminator that eliminates `matched` and is then applied to `after`: an argument is looked for where it was last
    /// Where it is written in the body that is being followed, if it is: the term, and how many binders that stands beneath.
    /// where the application that is asked about stands. `None`: whether a call is well typed is not asked ([`Asking::is_well_typed`])
    /// where the body only computes to the eliminator
    /// where the eliminator and its own arguments stand
    /// where the eliminator stands inside a case of the function's own
    /// where the eliminator stands wrapped
    /// where the function is a component of the elimination: which, and after how many of `ā` it is taken
    /// where the levels stand
    /// where the part of the pattern stands that is looked at
    /// Whether `a` and `b`, two parts of the application that stand beneath none of its binders, are one term up to the names of bound variables.
    /// Whether `b`, an argument of a call that a part of the application was read as, is `a`, a part of the pattern. `b`'s body stands beneath
    /// Whether `d` is a data type's `rec_below` or `below`, and `step` stands beneath the first λ of a step that some function by cases hands to it.
    /// Whether `d` is a data type's `rec_below` or `below`.
    /// Whether `g` is `p`, a level of the part of the pattern at which `way` stands, under what was found. A parameter that stands alone in `p`, `α + n`, and has
    /// Whether `g` is `p`, a part of a function's own eliminator, under what was `found` for the function's binders and level parameters, up
    /// Whether `g` is the course-of-values memo `memo`, `Y.below ps P F ī x`, of a data type with `params` parameters: that call, or `Y.below`'s own eliminator, at the same
    /// Whether `g` is the function's binder `k` applied to `args`, parts of the pattern.
    /// Whether `g` is the hypothesis `h`, a place in [`Way::hypotheses`]: its eliminator, at what stands for its field; or what that comes to, if the field was split.
    /// Whether `g` is what `bind` binds.
    /// Whether `g`, which stands where `way` says and beneath `own` binders more, is `a`, a part of `solution`'s body beneath as many binders of
    /// Whether `head`, applied or projected from, fixes the types of its arguments.
    /// Whether `held` is the memo of [`Memo`]: `Y.below`'s eliminator, with `step` for `F`, applied to `at`.
    /// Whether `p`, a part of the pattern at which `way` stands, computes further where it is held against `g`. It does if the pattern may ([`Way::steps`]) and, under its applications and components, there
    /// Whether `p`, a part of the pattern, is the constructor form of the literal of the native extension `ext` that has the payload `bytes`: a
    /// Whether antt made `d` to hold such a step, or the step's first split (matches §9.8a).
    /// Whether the body of `d` computes to the eliminator of a data type that is stuck on one of its arguments, and how; with the definition whose body the answer goes by.
    /// Whether the call that `call` gives for `shape` is known to be well typed. The match knows nothing of where the application came from: any term of that shape fits. So what was found
    /// whether the definition (and then the one whose body has the shape) may be shown as a call where the text stands, and then its rank: of
    /// Whether the pattern may be computed further where it is held against the application ([`Asking::computes`]): it is of a function whose body only computes to its eliminator
    /// Whether the variable `i` of a part that stands at `at` is one for which the match looks for something, or is bound by nothing.
    /// Whether the variable `k` is sure to have its declared type at the call's values, whatever a hypothesis or a memo has given anew. It is, if every type at which it can have got a value
    /// WHICH BINDERS. One that the type of a told argument mentions, or `rest`, is left alone: those types decide it when the text is read, and another
    /// Which call an eliminator in a function's body is, at each place where it stands, and the definition that holds that body.
    /// Which call the eliminator is ([`Index::clauses`]), for a term that is built, and not shown: only where [`EliminatorOf::holds_no_more`], and not of a definition that antt made: one that holds
    /// which no variable fits is left as it is. `false`: the type of a variable that was chosen for a later binder wants something here that cannot be written, or is not known to
    /// which of `args` the function matches on
    /// which of the binders the eliminator is applied to as what it eliminates
    /// Which of the function's binders the variable `i` is, of the part of the pattern at which `way` stands, if it is bound by none of `way`'s.
    /// which of what it takes later is the memo of a function through `Below`
    /// Which variable of a call at constructors `next` is, if it is one that was not split.
    /// WHICH VARIABLE. The outermost whose type, as a term, is the binder's declared type under what stands for the binders before it, by the match's own
    /// While [`splits_of`] follows a function's splits: the data types' `rec_below` and `below`, looked through only where the steps begin. While it is set, no hypothesis fires, and no eliminator
    /// Whose level parameters its levels speak of, as a place in [`Way::frames`], counted from 1. 0: the function's own.
    a: TmId,
    after: usize,
    Again(usize),
    anew: Vec<Part>,
    annotated: bool,
    antt_text::readback::CallsTold(Box::new(move |ts, items, motive| {
    apart: crate::hash::Set<DefId>,
    applied: Vec<Applied>,
    Arg(Part),
    args.reverse();
    args: &[ArgumentFrom],
    as_at_first: &dyn Fn(Thing) -> bool,
    as_at_first: bool,
    asked: &[Result<bool, Name>],
    asked: Map<(TmId, Option<u64>), u32>,
    at: Scope,
    at: Scope,
    at: Scope,
    at: Scope,
    at: Scope,
    at_a_memo: Map<DefId, Vec<Shape>>,
    at_a_memo: Option<(DefId, Shape)>,
    b: TmId,
    before: usize,
    below: DefId,
    Binder(usize),
    binders: usize,
    binders: usize,
    binders: usize,
    binders: Vec<Option<Solution>>,
    binds: usize,
    binds: Vec<(Bind, u32)>,
    binds: Vec<(Bind, u32)>,
    Blind,
    Bound(u32),
    bound_to: Option<(TmId, usize)>,
    by_sort: Map<SortRef, Vec<Shape>>,
    c: u32,
    call: &[Made],
    call: Vec<Made>,
    called: Map<DefId, Vec<Shape>>,
    called: Option<(DefId, SortRef, usize)>,
    case: TmId,
    case_at(steps, way, (h.sort, h.levels, h.at), &h.own, field, pending)
    clause: &EliminatorOf,
    clause: EliminatorOf,
    clauses: Map<Eliminator, Option<EliminatorOf>>,
    clauses: Map<Eliminator, Vec<(EliminatorOf, DefId)>>,
    clauses: Vec<(Eliminator, EliminatorOf)>,
    clippy::disallowed_fields,
    clippy::disallowed_fields,
    clippy::disallowed_fields,
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    Component(Name),
    component: Option<Component>,
    computed: Option<Computed>,
    Con(antt_terms::syntax::ConRef, u32),
    con: ConRef,
    con: ConRef,
    context: Option<(&'a Declared<'a>, Context<'a>)>,
    cut: bool,
    data: antt_terms::syntax::DataId,
    deep: u32,
    eliminated: Pending,
    entered: crate::hash::Set<DefId>,
    env: u32,
    families: Map<Box<[DefId]>, Vec<DefId>>,
    family: Option<Box<[DefId]>>,
    family: Option<Box<[DefId]>>,
    field: Pending,
    fields: &[TmId],
    fields: bool,
    fields: std::ops::Range<usize>,
    first.is_some() && variables.all(|it| it == first)
    Fixes,
    fn a_function_in_another_hand_is_not_passed_over() {
    fn abstracted_over(
    fn alike(&mut self, found: &mut Found, way: &mut Way, p: TmId, g: TmId) -> bool {
    fn alike_at(&mut self, found: &mut Found, way: &mut Way, p: Part, g: TmId) -> bool {
    fn alike_here(&mut self, found: &mut Found, way: &mut Way, p: TmId, g: TmId) -> bool {
    fn alike_where(
    fn applied(
    fn applied_to(&self, ts: &Terms, indices: usize) -> Option<(Vec<Then>, Option<Component>)> {
    fn as_a_path(&self, mut ty: TmId) -> Option<(Vec<Name>, Vec<Name>, Vec<[Tm; 2]>)> {
    fn at_a_field(
    fn back_to(&mut self, mark: Mark) {
    fn beneath(
    fn beneath(&mut self, at: Scope, bind: Bind) -> Scope {
    fn bind_of(&self, ts: &Terms, next: Pending) -> Option<Bind> {
    fn binder(found: &Found, way: &Way, i: u32) -> Option<usize> {
    fn binder(self) -> Option<usize> {
    fn bound_variable(&self, way: &Way, a: TmId) -> Option<u32> {
    fn build_the_constructors(
    fn built(&mut self, way: &Way, next: Pending) -> Option<TmId> {
    fn by_its_faces(
    fn call_of(&mut self, t: TmId, inside: Option<&AtThePlace<'_>>) -> Option<Read> {
    fn call_within(&mut self, g: TmId, beneath: u32) -> Option<Read> {
    fn choose(
    fn clause(
    fn clause(
    fn comes_back_well_typed(
    fn comes_to(
    fn computed_alike(&mut self, found: &mut Found, way: &mut Way, p: TmId, g: TmId) -> bool {
    fn computed_alike_but(
    fn computes(&self, way: &Way, p: TmId, g: TmId) -> bool {
    fn constructor(&self, ts: &Terms, next: Pending) -> Option<(ConRef, Vec<Pending>)> {
    fn cut_short(self) -> Splits {
    fn data(&self, x: antt_terms::syntax::DataId) -> Option<&antt_terms::data::DataDecl> {
    fn data(&self, x: antt_terms::syntax::DataId) -> Option<&antt_terms::data::DataDecl> {
    fn data(&self, x: antt_terms::syntax::DataId) -> Option<&antt_terms::data::DataDecl>;
    fn declare(&mut self, ts: &Terms, declared: Part) {
    fn def(&self, d: DefId) -> Option<&antt_terms::globals::Def> {
    fn def(&self, d: DefId) -> Option<&antt_terms::globals::Def> {
    fn def(&self, d: DefId) -> Option<&antt_terms::globals::Def>;
    fn distinct_bound_variables(&self, way: &Way, parts: &[TmId]) -> bool {
    fn enter(&mut self, beneath: usize) {
    fn enter(&mut self, globals: &Globals, sort: SortRef, shape: Shape) {
    fn enter(&mut self, ts: &Terms, items: Items<'_>, motive: TmId) -> bool {
    fn enter_the_splits(&mut self, globals: &Globals, function: &Function) {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn found(&self, matched: Thing, after: &[Thing]) -> Option<Vec<ArgumentFrom>> {
    fn handed_on(&self) -> Vec<Thing> {
    fn instance(
    fn instance_here(
    fn is_bound(&mut self, found: &mut Found, way: &mut Way, bind: Bind, g: TmId) -> bool {
    fn is_its_memo(
    fn is_looked_for(&self, at: Scope, i: u32) -> bool {
    fn is_solution(&mut self, found: &mut Found, way: &mut Way, a: TmId, b: &Solution) -> bool {
    fn is_sure(&self, k: usize) -> bool {
    fn is_the_hypothesis(&mut self, found: &mut Found, way: &mut Way, h: usize, g: TmId) -> bool {
    fn is_the_literal(&mut self, p: TmId, ext: antt_terms::native::ExtIx, bytes: &[u8]) -> bool {
    fn is_the_memo(&mut self, memo: &Memo, step: TmId, at: &[TmId], held: TmId) -> bool {
    fn is_well_typed(&mut self, shape: &Shape, call: &mut Found) -> bool {
    fn level(&self, at: Scope, l: &Level) -> Option<Level> {
    fn level(&self, found: &mut Found, way: &Way, p: &Level, g: &Level) -> bool {
    fn level(&self, l: &Level) -> Option<Level> {
    fn levels_alike(&self, found: &mut Found, way: &Way, p: LevelArgs, g: LevelArgs) -> bool {
    fn list(&mut self, ts: &Terms, items: Items<'_>, ids: Vec<usize>) {
    fn look(&self, at: Scope, mut i: u32) -> Result<Bind, u32> {
    fn mark(&self) -> Mark {
    fn mentioned(&self, ts: &Terms, parts: &[Part], under: u32) -> Option<Vec<usize>> {
    fn of(globals: &dyn Source, wrapper: DefId, given: usize) -> Option<Memo> {
    fn of(shape: &Shape) -> Function {
    fn one_term(&mut self, a: TmId, b: TmId) -> bool {
    fn opened(&mut self, steps: &Steps<'_>, next: Pending) -> Pending {
    fn own(&mut self, rest: usize, at: Scope) -> Option<std::sync::Arc<[Part]>> {
    fn passes(
    fn paths_apart(&self, way: &Way, parts: &[TmId]) -> Option<Vec<(u32, Vec<Name>)>> {
    fn resolved(&self, ts: &Terms, mut part: Part) -> Part {
    fn shape(
    fn steps(&self, g: TmId) -> Steps<'a> {
    fn take(&mut self, n: usize, written: usize) -> Option<Vec<(Thing, Option<TmId>)>> {
    fn terms(&self) -> &Terms {
    fn terms(&self) -> &Terms {
    fn terms(&self) -> &Terms;
    fn then(self, fixes: bool) -> Place {
    fn type_as_declared(&self, head: TmId, beneath: u32) -> Option<(TmId, Option<LevelArgs>)> {
    fn type_of(&mut self, t: TmId, beneath: u32) -> Option<TmId> {
    fn types_its_arguments(&self, ts: &Terms, mut head: Part) -> bool {
    fn variable(&self, ts: &Terms, next: Pending) -> Option<usize> {
    fn variables(&self) -> usize {
    fn way(&self) -> Way {
    fn with_no_shape(ts: &Terms, holder: DefId, level_params: u32, body: TmId) -> Option<Function> {
    fn wrapped_by(globals: &Globals, wrapper: DefId) -> Option<([(DefId, TmId); 2], usize)> {
    for &(p, n) in summands {
    for (field, kind) in fields.into_iter().zip(&con.kinds).rev() {
    for _ in &stack {
    for _ in &stack {
    for _ in 0..binders {
    for from in &clause.args {
    for from in args {
    for j in 0..asked.len() {
    for k in 0..function.binders {
    for kind in &globals.data(data)?.cons[c as usize].kinds {
    for made in call {
    for next in after {
    found
    found
    found
    frame: u32,
    frames: usize,
    frames: Vec<Vec<Level>>,
    frames: Vec<Vec<Level>>,
    function: &Function,
    function: DefId,
    function: DefId,
    given: usize,
    given: Vec<Option<Name>>,
    globals: &dyn Source,
    globals: &dyn Source,
    globals: &dyn Source,
    globals: &dyn Source,
    globals: &Globals,
    globals: &Globals,
    globals: &Globals,
    globals: &Globals,
    globals: &Globals,
    globals: &Globals,
    globals: Option<&'a Globals>,
    globals: Option<&'a Globals>,
    h: usize,
    Handed(Bind),
    Handed(Bind),
    hangs(&stack, &types)
    hangs: Vec<Hangs>,
    head: Part,
    holder: DefId,
    holder: DefId,
    holder: DefId,
    holder: DefId,
    holds: Vec<Held>,
    hypotheses: usize,
    hypotheses: Vec<Hypothesis>,
    hypotheses: Vec<Hypothesis>,
    Hypothesis(usize),
    if !through.is_empty() && !through.iter().any(stands_around_a_function) {
    if (indices == 0 || !by_cases) && (0..then.len()).any(|k| then[k].is_err() || again(k)) {
    if inner.sorts[sort.sort as usize].nindices != 0 || own.len() <= inner.elim_shared() {
    if let Some(memo) = memo_bound {
    if let Tm::Def(d, _) = ts.get(head)
    if let Tm::LamP(..) = ts.get(body) {
    if matches!(ts.get(body), Tm::LamP(..)) {
    if pending.len() <= shared {
    if shape.component.is_some() || indices != 0 || shape.computed.is_some() {
    if steps.stops_at.is_some()
    if through.is_empty() && !way.annotated && head.at.env == 0 && only_binders {
    index: &'a Index,
    indices: usize,
    indices: usize,
    inside: Map<SortRef, Vec<Shape>>,
    inside: Option<Inside>,
    Is(Part),
    is_an_elimination(ts, t) || matches!(ts.get(spine(ts, t).0), Tm::Proj(..))
    keeps: Option<DefId>,
    kept.iter()
    kept: Vec<usize>,
    kept: Vec<usize>,
    kinds: Map<DefId, (ByCases, DefId)>,
    late: Vec<(usize, Vec<DefId>)>,
    left: u32,
    let (below, to_below) = spine(ts, part.tm);
    let (c, fields) = way.constructor(steps.ts, eliminated)?;
    let (constant, summands) = l.summands();
    let (constant, summands) = l.summands();
    let (domains, end) = super::termmap::peel_telescope(ts, t);
    let (elim, binders, then, component) = match ts.get(body) {
    let (eliminator, its_own) = spine(ts, body);
    let (head, after) = spine(ts, t);
    let (head, args, _) = spine_through_a_component(ts, t);
    let (head, given) = spine(ts, motive);
    let (head, mut own) = spine(ts, body);
    let (mut body, mut binders) = (*looked.get(&below)?, 0);
    let (mut body, mut env) = (case, clause.env);
    let (mut fields, mut hangs) = (Vec::new(), hangs.to_vec());
    let (mut head, mut own) = spine(ts, elim);
    let (mut over, mut kept) = (0, Vec::new());
    let (mut then, mut component) = (Vec::new(), None);
    let (mut todo, mut above) = (vec![t], t);
    let (mut todo, mut left) = (vec![(body, whole)], PAIRS);
    let (mut todo, mut left) = (vec![whole], PAIRS);
    let (mut way, mut pending, mut through) = (Way::default(), Vec::new(), Vec::new());
    let (Some(body), Some(mut ty)) = (body, ty) else {
    let (sort, levels) = match (ts.get(head.tm), called) {
    let (ts, mut found) = (globals.terms(), Splits::default());
    let (ts, start) = (steps.ts, head.tm);
    let (ts, way) = (globals.terms(), shape.way());
    let after = pending.split_off(shared);
    let again = |k: usize| then[k].is_ok() && then[..k].contains(&then[k]);
    let args: Option<Vec<ArgumentFrom>> = (0..shape.binders)
    let at_first = |thing: Thing| {
    let at_its_place = |level: u32| match then.iter().position(|l| *l == level) {
    let binders = shape.binders as Thing;
    let body = globals.def(function.holder).and_then(|def| def.body.term());
    let by_cases = then.is_some();
    let bytes = scalar.construct(con.con, &payloads).into();
    let called = |t: TmId| match ts.get(spine(ts, t).0) {
    let case = case_at(steps, way, (sort, levels, at), &own, eliminated, &mut after)?;
    let con = (data.cons.get(c.con as usize))
    let con = antt_terms::syntax::ConRef { data, con: c };
    let count = (&mut { STEPS }, &mut through);
    let data = globals.data(sort.data)?;
    let data = globals.data(sort.data)?;
    let data = globals.data(sort.data)?;
    let data = steps.globals?.data(sort.data)?;
    let data = steps.globals?.data(sort.data)?;
    let eliminated = way.opened(steps, pending[rest]);
    let ext = natives.ext_of_data(con.data)?;
    let family = (own.iter().skip(data.params.len()))
    let family = (own[data.params.len()..].iter())
    let field = way.opened(steps, h.field);
    let first = variables.next().flatten();
    let found = std::sync::Mutex::new(ToBuild::default());
    let h = way.hypotheses[h].clone();
    let hangs = |row: &[(bool, bool)], types: &[TmId]| {
    let head = head_form(&steps, &mut way, whole, &mut pending, count)?;
    let head = spine_through_a_component(ts, rest).0;
    let holds_a_proof = (globals.def(shape.holder))
    let indices = data.sorts.get(sort.sort as usize)?.nindices as usize;
    let indices = data.sorts.get(sort.sort as usize)?.nindices as usize;
    let indices = data.sorts.get(sort.sort as usize)?.nindices as usize;
    let indices = data.sorts[sort.sort as usize].nindices as usize;
    let inner = globals.data(sort.data)?;
    let lead = u32::from(holds_a_proof);
    let left = clause.after - taken;
    let lie = LIE.get();
    let literal = ts.lit(antt_terms::syntax::Lit { ext, bytes }).0;
    let literals = (fields.iter())
    let matched = Some(indices)
    let matched = then.get(indices)?.binder()?;
    let memo = match (ts.get(head), own.last().map(|step| spine(ts, *step))) {
    let memo = match memo_bound {
    let memo = u32::from(shape.memo.is_some());
    let memo_bound = memo.and_then(|k| bound.get(k as usize)).copied();
    let mentions = |row: &[bool], types: &[TmId]| {
    let mut after = pending[..rest].to_vec();
    let mut applied: Vec<Applied> = (0..binders).rev().map(at_first).collect();
    let mut args = Vec::new();
    let mut args = Vec::new();
    let mut asking = Asking {
    let mut at = Scope::default();
    let mut bound = Vec::new();
    let mut digest = antt_terms::store::FixedHasher::default();
    let mut found = Vec::new();
    let mut found = Vec::new();
    let mut later = 0;
    let mut more = all - n;
    let mut new = move || {
    let mut occurs = antt_text::print::Occurs::default();
    let mut out = Level::from_summands(constant, &[])?;
    let mut over = 0;
    let mut own = binders as u32;
    let mut stack: Vec<(bool, bool)> = Vec::new();
    let mut stack: Vec<bool> = Vec::new();
    let mut takes = 0;
    let mut things = binders + 1;
    let mut todo = vec![Entered {
    let mut ty = motive;
    let mut types = Vec::new();
    let mut types = Vec::new();
    let mut under_a_lambda = |body: &mut TmId| {
    let mut variables = parts.map(|(under, part)| match ts.get(part) {
    let mut whole = OnTheWay {
    let named = |k: u32| memo == Some(k) || args.contains(&ArgumentFrom::After(k));
    let numbered = |d: &DefId| is_numbered(globals, *d);
    let of = |data: &antt_terms::data::DataDecl, con: &antt_terms::data::ConDecl| {
    let of_this_case = Hangs {
    let one = asking.one_term(a, b);
    let only_binders = then.iter().all(|t| t.binder().is_some());
    let own = (pending.iter())
    let own = (pending[pending.len() - data.elim_shared()..].iter().rev())
    let own = |field: &antt_terms::native::Field| *field == antt_terms::native::Field::Own;
    let parts = (0..).zip(domains.iter().map(|domain| domain.1).chain([end]));
    let payloads: Vec<&[u8]> = literals.iter().map(|lit| &*lit.bytes).collect();
    let place = (over + kept.len()).checked_sub(1 + i)?;
    let rest = pending.len().checked_sub(taken)?;
    let root = EliminatorOf {
    let scalar = natives.scalar(ext)?;
    let shape = Shape {
    let shape = Shape {
    let shared = called.map_or(data.elim_shared(), |(.., takes)| takes);
    let Some(args) = args else {
    let Some(body) = globals.def(shape.holder).and_then(|def| def.body.term()) else {
    let Some(data) = globals.data(sort.data) else {
    let Some(mut ty) = globals.def(function).map(|def| def.ty) else {
    let Some(mut ty) = globals.def(function).map(|def| def.ty) else {
    let spine = (shape.then.iter().filter_map(|b| b.binder()))
    let stands_around_a_function = |d: &DefId| is_numbered(globals, *d) || wrappers.contains_key(d);
    let steps = Steps {
    let steps = Steps {
    let summands: Option<Vec<_>> = (summands.iter())
    let taken = bound.len() as u32;
    let taken = data.elim_shared() + data.sorts.get(sort.sort as usize)?.nindices as usize + 1;
    let then = then?;
    let then: Option<Vec<Result<usize, TmId>>> = match then {
    let then: Vec<Then> = (0..then.len())
    let then: Vec<u32> = (own.split_off(inner.elim_shared()).iter())
    let Tm::Def(below, _) = ts.get(below) else {
    let Tm::Elim(sort, _) = ts.get(eliminator) else {
    let Tm::Elim(sort, _) = ts.get(head) else {
    let Tm::Elim(sort, levels) = ts.get(head) else {
    let Tm::Let(_, _, bound, of) = ts.get(body) else {
    let told = args.contains(&ArgumentFrom::StuckOn) && (0..then.len() as u32 - 1).all(named);
    let ts = globals.terms();
    let ts = globals.terms();
    let ts = globals.terms();
    let ts = globals.terms();
    let ts = globals.terms();
    let ts = globals.terms();
    let ts = globals.terms();
    let ts = globals.terms();
    let ts = globals.terms();
    let ts = globals.terms();
    let ty = globals.def(function.shown).map(|def| def.ty);
    let variable = |t: TmId| match ts.get(t) {
    let whole = Part {
    let whole = Standing {
    Let(Part),
    level: u32,
    Level::from_summands(constant.checked_sub(n)?, &summands?)
    level_params: u32,
    level_params: u32,
    level_params: u32,
    level_params: u32,
    level_params: u32,
    levels: LevelArgs,
    levels: LevelArgs,
    levels: LevelArgs,
    levels: Vec<Option<Level>>,
    listed: Map<TmId, Vec<u64>>,
    looked: &'a Map<DefId, TmId>,
    looked: &Map<DefId, TmId>,
    looked: Map<DefId, TmId>,
    loop {
    loop {
    match (ts.get(spine(ts, bound).0), ts.get(of)) {
    match kept.binary_search(&place) {
    match ts.get(head) {
    match ts.get(ty) {
    matched: usize,
    matches!(name, "Prim.J" | "Prim.J'") || numbered_by_antt(name)
    may: &'a May<'a>,
    Memo { memo: Part, params: usize },
    memo: Option<Memo>,
    memo: Option<u32>,
    memo: Option<u32>,
    memos: crate::hash::Set<DefId>,
    mentions(&stack, &types)
    moved: bool,
    mut body: TmId,
    mut body: TmId,
    mut head: Part,
    mut left: u32,
    name: Option<std::sync::Arc<str>>,
    named_steps: crate::hash::Set<DefId>,
    natives: &antt_terms::native::NativeBindings,
    natives: Option<&'a antt_terms::native::NativeBindings>,
    Of(Thing),
    on: u32,
    only_by_values: bool,
    Open,
    opens: bool,
    out_of_stack: bool,
    over: usize,
    over: usize,
    own.for_each(|it| it.hash(&mut digest));
    own: &std::sync::Arc<[Part]>,
    own: std::sync::Arc<[Part]>,
    own: Vec<TmId>,
    own: Vec<TmId>,
    own: Vec<TmId>,
    owner: u32,
    Path,
    paths: Vec<(usize, TmId)>,
    paths: Vec<usize>,
    pending.reverse();
    pending: &mut Vec<Pending>,
    pending: &mut Vec<Pending>,
    pending: &mut Vec<Pending>,
    pending: &mut Vec<Pending>,
    pending: Vec<Pending>,
    place: Place,
    place: Place,
    Proj(Name),
    pub args: Vec<Option<Solution>>,
    pub beneath: u32,
    pub body: &'a dyn Fn(DefId) -> Option<TmId>,
    pub body: TmId,
    pub bound: Vec<(u32, Option<Name>)>,
    pub depth: u32,
    pub fields: Option<&'a dyn Fn() -> FieldsInView>,
    pub levels: Vec<Level>,
    pub matched: usize,
    pub over: u32,
    pub short: usize,
    pub shown: DefId,
    pub ty: &'a dyn Fn(Tm) -> Option<TmId>,
    pub unnameable: &'a [(u32, TmId)],
    pub variables: &'a [(u32, TmId)],
    pub(crate) came: Vec<(DefId, DefId)>,
    pub(crate) fn by_cases(&self, d: DefId) -> Option<(ByCases, DefId)> {
    pub(crate) fn census(&self) -> String {
    pub(crate) fn clauses(
    pub(crate) fn extend(&mut self, globals: &Globals, tail: impl Iterator<Item = DefId>) {
    pub(crate) fn fill(
    pub(crate) fn goes_by_what_it_is_told(&mut self, rows: usize) {
    pub(crate) fn installed(&mut self, rows: usize, tail: &[DefId], promised: &[DefId]) {
    pub(crate) fn is_a_memo(&self, d: DefId) -> bool {
    pub(crate) fn is_a_memo_of(&self, d: DefId, step: TmId) -> bool {
    pub(crate) fn is_a_step(&self, d: DefId) -> bool {
    pub(crate) fn is_behind(&self, globals: &Globals) -> bool {
    pub(crate) fn is_told(&mut self, settled: impl Iterator<Item = DefId>) {
    pub(crate) fn of_a_written_call(
    pub(crate) fn read(
    pub(crate) fn sets_apart(&mut self, promised: &[DefId]) {
    pub(crate) paths: Vec<DefId>,
    pub(crate) static LIE: std::cell::Cell<fn(Items<'_>, EliminatorOf) -> EliminatorOf> = const { std::cell::Cell::new(|_, it| it) };
    put_off: u32,
    put_off: Vec<(Level, Level)>,
    read: usize,
    read: usize,
    reason = "as for `Index::extend`, whose helper it is"
    reason = "as for `Index::extend`, whose helper it is"
    reason = "as for `Index::extend`, whose helper it is: an answer that goes by the definitions that were looked through lists them"
    reason = "as for `Index::extend`, whose helper it is: an answer that goes by the function's body lists it"
    reason = "as for `Index::extend`, whose helper it is: an answer that goes by the function's body lists it, and the task has itself unfolded what antt numbered for the function"
    reason = "as for `Index::extend`, whose helper it is: an answer that goes by the function's body lists it, and what was looked through"
    reason = "as for `Index::extend`, whose helpers read through it"
    reason = "as for `Index::extend`; in a question it fires in a body that the answer lists, and that body names the data type"
    reason = "as for `proposed_for`, whose helper it is"
    reason = "as for `proposed_for`, whose helper it is"
    rebuilt: Vec<u32>,
    rests_on: Option<Vec<usize>>,
    shape: &Shape,
    shape: &Shape,
    shaped: bool,
    shapes: Vec<(SortRef, Shape)>,
    short_for: Map<DefId, TmId>,
    short_for: Option<&'a Map<DefId, TmId>>,
    shown: DefId,
    shown: DefId,
    Some((sort, shape))
    Some((sort, shape))
    Some(case)
    Some(out)
    Some(own[data.nparams() + data.nsorts() + con.method_index as usize])
    Some(ts.add(Tm::Lit(literal)))
    sort.hash(&mut digest);
    sort: SortRef,
    sort: SortRef,
    sort: SortRef,
    sort: SortRef,
    split: Vec<Option<Split>>,
    split: Vec<Option<Split>>,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    Step,
    steps: &Steps<'_>,
    steps: &Steps<'_>,
    steps: &Steps<'_>,
    steps: &Steps<'_>,
    steps: bool,
    steps: crate::hash::Set<TmId>,
    stops_at: Option<&'a crate::hash::Set<DefId>>,
    t
    then: Vec<Then>,
    thing: Thing,
    through: Vec<DefId>,
    through: Vec<DefId>,
    through: Vec<DefId>,
    tm: TmId,
    To(Held, Option<(TmId, usize)>),
    to_be_called: Map<DefId, (DefId, Shape)>,
    told.then(|| {
    told: Vec<usize>,
    true
    ts: &'a Terms,
    ts: &'a Terms,
    ts: &Terms,
    ts: &Terms,
    ty = unsealed(ts, ty);
    ty = unsealed(ts, ty);
    ty = unsealed(ts, ty);
    typed_clauses: Map<Eliminator, Vec<(EliminatorOf, DefId)>>,
    Unknown,
    unseen: Vec<(u32, usize)>,
    upto: Option<usize>,
    use antt_terms::data::FieldKind;
    use antt_terms::data::FieldKind;
    use antt_terms::data::FieldKind;
    use std::hash::{Hash, Hasher};
    use super::*;
    Variable(usize),
    variables: Vec<Variable>,
    waiting: Map<DefId, (SortRef, Shape)>,
    waiting: Map<TmId, Vec<DefId>>,
    waiting_too: Map<DefId, Function>,
    way.constructor(steps.ts, eliminated)?;
    way: &mut Way,
    way: &mut Way,
    way: &mut Way,
    way: &mut Way,
    way: Way,
    went_by: Vec<DefId>,
    while (bound.len() as u32) < clause.after
    while let Some((mut t, mut here)) = todo.pop() {
    while let Some(entered) = todo.pop() {
    while let Some(mut here) = todo.pop() {
    while let Some(t) = todo.pop() {
    while let Tm::App(f, u) = ts.get(t) {
    while let Tm::Lam(_, b) = ts.get(body) {
    while let Tm::Lam(_, b) = ts.get(body) {
    while let Tm::Lam(_, b) = ts.get(body) {
    while let Tm::Lam(_, b) = ts.get(rest) {
    while let Tm::Lam(_, of) = ts.get(body) {
    while more > 0 {
    within: Map<(TmId, u32), Option<ReadBy>>,
    without_bodies: crate::hash::Set<DefId>,
    wrapper: DefId,
    wrappers: &Map<DefId, usize>,
    wrappers: Map<DefId, usize>,
    written: bool,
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    }))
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
    };
    };
    };
    }];
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, Default, PartialEq)]
#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[expect(
#[expect(
#[expect(
#[expect(
#[expect(
#[expect(
#[expect(
#[expect(
#[expect(
#[expect(
#[expect(clippy::disallowed_methods, reason = "as for `case_that_fires`")]
) -> bool {
) -> bool {
) -> bool {
) -> Option<(SortRef, Shape)> {
) -> Option<(SortRef, Shape)> {
) -> Option<bool> {
) -> Option<Entered> {
) -> Option<Part> {
) -> Option<Part> {
) -> Option<Part> {
) -> Option<Part> {
) -> Option<TmId> {
) -> Splits {
) -> Vec<(Eliminator, EliminatorOf)> {
) -> Vec<(Eliminator, EliminatorOf)> {
) {
)]
)]
)]
)]
)]
)]
)]
)]
)]
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! A stuck eliminator is DISPLAYED as the call of the function that it was compiled from.
//! An application of an eliminator is matched, on terms, against the eliminators of the functions that have one of two shapes ([`Shape`]). The
//! answer is an [`antt_text::copy::ShownCall`], which only the copier can read, and only into a text. NOTHING IS BUILT: no node is added to the term
//! arena, no term is stored, and no term comes back. (Six exceptions. What is chosen for a binder which nothing tells gets a
//! fields for variables ([`Asking::fields`]).
//! gets it as a term of the place: `Seen::shown_call`. The constructors of a call at constructors are built: [`Index::read`]. So is the type of an argument whose place does not fix it: [`Asking::type_of`]. And so are a function of a variable's fields, [`Asking::abstracted_over`], and a path that is written out, [`Asking::by_its_faces`]. None of it is stored.)
//! node, since it is no part of the application: [`Index::fill`]. Whoever makes the `ShownCall` renumbers an argument that was found beneath binders, so that the copier
//! nothing is shown as a term of the binder's type, if one is at hand ([`Index::fill`]), and else as `_`: whatever stands there, the call
//! only computes to its eliminator, by `the A t` being `t`, by a component of a record value and by an eliminator at a constructor with no field: [`Computed`]). A binder for which it finds
//! such that the call unfolds to the application by δ, β and ζ alone (and η, for a call that is short of its last arguments; by `the A t` being `t` at a tuple pattern; and, for a function whose body
//! The match finds something for each of the function's binders on which its eliminator hangs ([`Solution`]) and a level for each level parameter,
//! unfolds so. A level that it does not determine, or a form that it does not know, leaves the application as it is.
//! Where that names nothing, the display has two more tries: the eliminators inside the functions' cases, and the components of a memo ([`Inside`], [`splits_of`]); then the first match again, with
///
///
///
///
///
///
///
///
///
///
///
///   a tuple, or `λ ps ȳ y'. elim D ℓ̄ ps P̄ m̄ ȳ y'` over a `mutual` signature;
///   family `rest` first takes the equations by `Id`'s eliminator, which meets the call's `refl`;
///   variable that was split ([`case_at`]).
/// ([`EliminatorOf::proposed`]), with the body of the λ that is its motive. `wrappers`: [`Index::wrappers`].
/// ([`Index::called`]), with what [`an_eliminator_alone`] says of it.
/// ([`Index::extend`]). That is sound because of what the kernel promises of a session's definitions (`Globals::end_group`,
/// ([`splits_of`]). The VARIABLES of such a call are the function's binders and then the fields of those constructors, numbered in the order in which they are met.
/// - a component of a record value is the field;
/// - a written `elim y [ … ]` with no motive, `let x : Y = y in elim D ℓ̄ ps P m̄ x` (12.3).
/// - an eliminator at a constructor with no field is that constructor's case (`Prim.J … Prim.refl`), while a definition is entered ([`Steps::globals`]); so is one, or a hypothesis, at a
/// - at an indexed family, `elim D ℓ̄ ps P m̄ ē y Σ refl̄ Δ₂`: no step, but an index may stand in `Σ` again, and each index equation has its `Prim.refl`;
/// - in a `mutual` block, `(f.@k ps ē y).j Σ refl̄ Δ₂`. The numbered definition `f.@k`, which the block's functions share, is such a `Y.rec_below` whose step gives
/// - with a call two constructors down, `Y.rec_below ps P (λ ȳ y' H Σ° q̄ Δ₂. rest) ē y Σ refl̄ Δ₂`, where `rest` splits `y'` and hands `H` on. At an indexed
/// - β, at an abstraction over a proof too, and ζ; a variable for which something stands is that; `the A t` is `t`;
/// - δ, of a definition that is looked through ([`is_looked_through`]), which is added to `through`;
/// [`case_at`] of the hypothesis `h`, a place in [`Way::hypotheses`], at its field.
/// [`Context::fields`]: each with its variable's level, its label and its type, a term over the context.
/// [`Index::read`]'s stack budget gave out.
/// [`Memo::of`] does: it is by the body that a call unfolds to the application.)
/// [`PAIRS`] for the question which call an application is. A function by clauses over a type that is built on `Mu` takes some 7,000 for each variant, and to print its eliminator costs far more.
/// [`proposed_for`].)
/// [`spine`] of `h ā₁ ā₂`, and of `(h ā₁).k ā₂` too: `h`, all of `ā₁ ā₂`, and in the second form `k` and the length of `ā₁`.
/// `as_at_first`. A constructor that was matched is not: the argument may have been another at first. Also `true` where the types cannot be told.
/// `beneath` of the application's binders. `bound` says which of those are `ȳ`, in order, counted from the outermost, each with the name that
/// `clause`'s eliminator takes later. `rebuilt`, `hangs`: those of `clause`'s eliminator ([`Entered`]). `memo`: as there.
/// `crate::session`'s audit of the calls that are shown.
/// `double n = plus n n` gets no shape of its own, and `plus n n` is not shown as `double n`. (For the same reason a body that passes only `Prim.J` or a `below` gets none: [`that_computes`].)
/// `elim` that is written with no motive. Each step keeps the term convertible, but that does not make a shown call well typed: [`OnTheWay::is_sure`], [`Asking::is_well_typed`].
/// `f n x m = elim n [ zero ↦ elim m [ … ] | suc (k → h) ↦ h ]` with `x : T n` comes to `f 0 x m` with `x : T 1`. And the evaluator is run on the call before anything is compared: it stops antt
/// `Globals::abandon_prepared`): a row is appended once, with its definition or empty; a definition is never replaced; one that is withdrawn
/// `l − n`, if every summand of `l` is `n` or more.
/// `l` with what `at` gives for the level parameters. `None` if it gives nothing for one of them.
/// `left`: how many steps may still be taken. `None`: they gave out, or a level grew past what a level can hold.
/// `mutual` block in which several match on one type, which is a component of the one elimination (matches §11.9). In the first shape the eliminator
/// `None` if the case is nothing of the kind.
/// `p : Tf (suc k)`. Also `true` where the types cannot be told.
/// `pending`: the fields, a recursive one followed by its hypothesis.
/// `rec_below` on the way), and where one can, nothing is proposed from there on inward. That leaves out every indexed type, and every function with an argument whose type mentions an
/// `Y.below`'s `ps` and `P` are not held against the wrapper's. Typing leaves them no room: `x`'s type fixes `ps`, and the memo's cases hold `F y b` at
/// A binder that a part of a pattern stands beneath.
/// A call that an application of an eliminator was read as: the definition to show, the level arguments, and the arguments.
/// A call, and the definitions whose bodies the answer went by.
/// A component that is taken of an application, and after how many arguments.
/// A definition's type `ty`, less the seal of a sealed one.
/// A function that is compiled to `λ p̄. let f.@elim = elim D ℓ̄ ps P m̄ in λ r̄. f.@elim ā` (one by cases), or to `λ x̄. elim D ℓ̄ ps P m̄ ā` (one whose body is
/// A function whose body may split its arguments: what [`splits_of`] starts from.
/// A part of a pattern, with where it stands.
/// A step that is a definition of its own goes into `named` ([`Index::named_steps`]). `numbered`: `t` is the body of a definition that antt numbered, which may be such a step: the `let`s above
/// A value that the evaluator hands round while it computes a function's call, known by a number: an argument of the call, a field that a case binds, or anything else. A binder that is
/// A variable of a call at constructors ([`Inside`]).
/// a written `elim`; a typed one of `x̄` has its annotation under it, [`Shape::kept`]), where `ā` are some of the binders, of `p̄` or of `r̄`. Of the first shape there is a second form, `… in λ r̄. (f.@elim ā₁).k ā₂`: a function of a
/// An eliminator in a definition's body: the body of the λ that is its motive for the sort eliminated, and a digest of that sort's number and the nodes of its own arguments. (A body can have one node for many motives.)
/// An eliminator in a function's body, as [`clauses_of`] goes through them.
/// and cases are definitions ([`Index::families`]), an indexed type, and a function whose body only computes to its eliminator ([`Computed`]). (There a call is only proposed:
/// and under what is found for `x̄`, which is what the match asks.
/// application is that call only if the memo is `Y.below`'s own eliminator, at the same `F`, applied to the same `ī x`.
/// argument that its body matches on or hands on to an eliminator or a `rec_below` (a compiled match hands on whatever stands after what it matches on, and whatever a recursive call varies).
/// bound to a variable holds the thing that the variable holds.
/// Brings `head`, a part of a pattern, applied as `pending` says (the LAST of `pending` first), to its head form, and leaves in `pending` what that is still applied to.
/// constructor's fields, mentions an earlier argument or field that is rebuilt from the stuck value. Such a call can be ill typed: `wf k p` with
/// Each case of `shape` that is one of the function's binders, applied to distinct variables of the case and then to just the constructor's dimensions, `λ x̄ ī. h ā ī`, where no other part
/// each recursive field `y`, which must have the type `P y`. Where no field reaches, `P` stands only in the memo's type, which is the domain
/// eliminator's own environment has `owner` entries, and its closure may read any of them. `before`: how long [`Entered::rebuilt`] was for it. So
/// fields. An argument of the call is then looked for where it was last handed on: it is what the eliminator eliminates, or is applied to, or stands in the innermost binder that holds it.
/// For each eliminator in the body of the function `shape`, or in a definition that antt numbered for it, where a match can stand: the call that is PROPOSED for it
/// function's stuck call is its eliminator `F` applied to `ī x`, and then to ONE MORE argument, the memo, before what else it takes. The
/// How deep one question may go into the two terms.
/// How far [`Way`]'s rows went, and where it stood, at some moment.
/// How many nodes a term may have, for another to be built of it ([`Asking::type_of`], [`Asking::abstracted_over`]).
/// How many pairs of nodes one question may compare. Printing counts no step, so the work is bounded here.
/// How many steps the body of one definition may take to come to its eliminator, when it is entered in the index ([`head_form`]).
/// If `body` is `λ p̄. let f.@elim = elim D ℓ̄ ps P m̄ in f.@elim`: the sort that is eliminated, and how many `p̄` there are.
/// If `part` is a course-of-values memo, `below q̄ F ī x`: how many parameters its data type has. It is such a memo if `below` is looked through and is `λ q̄ F. elim …`, an eliminator with its
/// If the eliminator of `sort`, applied as `pending` says, eliminates what [`Way::constructor`] reads as a constructor: its case for that constructor. While a function's splits are followed, a
/// is taken (`Err`), as of the tuple that the functions of a block at one data type are, the type is a record type, and it goes on with that field's type; the earlier fields count as the `z` do. (A
/// It belongs to ONE session, whose table holds it ([`super::Table`]), and is brought up to date before each question
/// It follows the body as the evaluator would at a call on unknown arguments: through λs that are applied, `let`s and the variables that they bind, annotations, and components of record values;
/// it has there. `body` mentions no other of them.
/// it is out of date if the call rebuilds `on`, or an entry of that environment that is rebuilt further in.
/// its λs hold eliminators, and a numbered definition that it calls by a `let` holds its first split.
/// leaves its row empty, and its id is spent. So each row is read once. A function that has been withdrawn since is still listed, and
/// looked through (`Prim.J`'s case, a numbered definition's arguments, a `rec_below`'s own step, in which a further one may stand); and in a field of a record value that stands so (a block's
/// may stand wrapped, `let f.@elim = Y.rec_below ps P (elim D ℓ̄ ps P' m̄) in …`: a function with a call two constructors down ([`Memo`]).
/// memo may be another function's. Read-back shows a proposed call only if the evaluator finds that it computes to the stuck value.
/// motive that antt numbered as a definition of a block is looked through, beneath the parameters that it is given.)
/// motives, and enters a function when it is asked about one of them.
/// name, and the data type that it takes apart.
/// No call is proposed for an eliminator of which a component is taken.
/// No term is built for what the body comes to. It is a part of some body, with an ENVIRONMENT that says what stands for the binders that the steps have
/// NOTHING IS ARGUED HERE OF WHAT A CALL COMPUTES TO, and a proposal may be false: a case may mention an entry of the environment that a hypothesis or a memo has left as it was at the first call, a
/// NOTHING IS BUILT: what stands for a binder that is passed is noted in `way`. The steps, each of them a conversion:
/// numbered, `Prim.J` or `Prim.J'`. With a data type's `rec_below` and `below` ([`Memo::wrapped_by`], which goes by more than their names: a user may call a function `below`), those are
/// Of `rest`, the body of a `let`: if it is `λ r̄. x ā` or `λ r̄. (x ā₁).k ā₂`, with `x` the variable of the `let`: how many `r̄` are, and what stands beneath them. There the variable is read as
/// Of `t`, which is `h ā` or `(h ā₁).k ā₂` with `all` arguments: `h` applied to the first `n` of them, which is a part of `t`.
/// Of a function `λ x̄. b` whose body is no eliminator applied, but comes to one, `elim D ℓ̄ ps P m̄ ā`, stuck on one of `x̄`, by the steps of [`head_form`]. So do
/// Of a function that goes through its type's course-of-values memo (matches §11.7, s6 §6.7). `Y.rec_below ps P F ī x` is `F ī x (Y.below ps P F ī x)`, so the
/// Of a motive `λ ī y. (z₁ : C₁) → … → (zₖ : Cₖ) → R`, where `ī y` are `binders` many: whether, for each `j` that is `asked` after (`Ok(true)`), `Cⱼ` mentions none of `ī y` and no earlier `z`. Where a component
/// Of an eliminator that stands inside a case of a function's own, as that of a nested pattern or of a second argument does. The function's call at constructors, `f (suc n) m`, computes to it
/// of the eliminator names that binder: the binder, and the constructor's type.
/// One of the arguments that a function's eliminator is applied to after its own.
/// One of the steps by which the arguments of a function's call are made of things, as in [`EliminatorOf::args`].
/// One question ([`Index::read`]).
/// Or a function `λ x̄. b` whose body `b` only COMPUTES to `elim D ℓ̄ ps P m̄ ā` ([`Computed`]).
/// own arguments and no more, `q̄` are as many as the data type's parameters and one more, and `ī x` as many as the sort's indices and one more. (Read off the body, as
/// passed ([`Way::binds`]). The steps are conversions at every `x̄`. So a call unfolds to the application if the application is that part under the environment
/// projections; in the value of a `let` whose variable stands so ([`applies_its_let`]); among the arguments of what stands so, if that is an eliminator (its cases) or a definition that is
/// Puts into `steps` ([`Index::steps`]) each step that `t`, a definition's body, hands to a data type's `rec_below` where a match can stand: at its head, beneath λs, `let`s, annotations and
/// stands, and the sort that it eliminates.
/// step gives a tuple). It reads no other definition's body: each is walked when it is entered. `looked`, `wrappers`: [`Index::looked`], [`Index::wrappers`]. `left`: how many nodes it may look at.
/// stuck on one of its binders ([`Computed`]), and the sort that it eliminates. `looked`, `wrappers`: [`Index::looked`], [`Index::wrappers`]. `called`: the steps end at that definition
/// that `F ī x` expects: both are stuck on `x`, so conversion has compared them part by part.
/// THAT THE CALL IS WELL TYPED is seen to here, and that cannot be left to the evaluator. A call can compute to the stuck value and be ill typed, so that its print is not read back:
/// The [`Shape`] of the definition `holder`, whose body is `body` (under the proof that it takes first, if it takes one), if the body computes to an eliminator that is
/// The [`Shape`] of the definition `holder`, whose body is `body` (under the proof that it takes first, if it takes one), if the body has one of the two shapes as it
/// the `let`'s value, as the evaluator reads it: `let f.@elim = elim … in λ r̄. f.@elim ā`.
/// The case of an eliminator of `sort`, with the own arguments `own`, at `eliminated`, if that is a constructor with no dimension ([`Way::constructor`]). What the case is handed goes onto
/// The eliminator that `case` is, the case of `clause`'s eliminator for the constructor `c` of `data`, under its own λs and those of what
/// The eliminators by which `function` splits its arguments, however deep, each with the call at constructors that comes to it ([`Inside`]). `looked`, `memos`, `wrappers`: those of the [`Index`].
/// The eliminators in the body of the function `shape`, which eliminates `sort`: its own, and each that a case is, however deep, under the λs of what
/// The function is applied to variables and brought to its head form. An eliminator that is stuck on a variable splits it: the case of each constructor with no dimension fires ([`case_at`]), and
/// the function takes later. Each with the body of the λ that is its motive. Not looked into: the functions of a `mutual` block, whose motives
/// The functions of that shape that a session holds, by the sort that they eliminate, in the order of their whole names. (Not of their ids,
/// The literal that the constructor `con` of a native type makes of `fields`, if each is a literal of that type.
/// the one that holds its body, and those that hold the bodies of its `mutual` block's functions ([`Index::families`]), itself among them.
/// The place of the binder `k` among the binders and the `let`s at the places `kept`, counted from the outermost: [`binder_at`]'s inverse.
/// the result is brought to its head form in turn. A `rec_below` at the head is opened, and the walk goes on. A hypothesis or a `below` at the head ends that path, and so does, inside a case, an
/// the terms that matches are compiled to after the literature (the matches specification, 9.9, 11.6, 11.7, 11.9.6):
/// The variables of the context of a text that is shown, among which [`Index::fill`] chooses.
/// through a definition that antt numbered; through a data type's `rec_below` into the step that it is handed; and into each case of an eliminator, where what is eliminated becomes the case's constructor at new
/// To look through ANY definition that has a body would be as sound: it is a conversion. This only keeps the user's own definitions shut, so that
/// variable that was split does not count. `pending` is then left with what the case is applied to.
/// What [`calls_told`] has found. Few functions are ever asked about, and to enter one costs far more than to list its motives. So it lists every definition's
/// What [`head_form`] goes by.
/// What [`splits_of`] finds.
/// What a binder holds, or what a part of a function's body is applied to.
/// What a case is handed for a recursive field: the eliminator of the field's sort, with the levels and the own arguments of the eliminator whose case it is, applied to the field.
/// What a match has found so far for a pattern's free variables and level parameters.
/// What a part of a function's body is applied to, or which component of it is taken.
/// What a part of a pattern is still applied to, or which component of it is still taken, while it is brought to its head form.
/// What a place in a pattern tells of the type of what stands there. The application is well typed, so a part of it that stands where the pattern fixes a type has that type.
/// What a session carries for its read-back. It lists no read. A value that holds a function's eliminator has come of that function's body, and the kernel has listed the function, by its
/// What is declared, which counts as read.
/// What stands at `level` in the environment was computed by the eliminator whose case binds it, from the field at `on`: a hypothesis, or the memo. That
/// What stands for a binder of a function: `λ ȳ. body`. `body` is a part of the application that is asked about and stands there beneath
/// What stands for a variable that was matched on the way to an eliminator: the constructor, at the variables that are its fields.
/// what the compiler of matches puts around a function's eliminator.
/// What the readers of a function's shape read: a session, or a task's view of one.
/// What was found beneath binders, as a term of the place where the application stands. `None`: too little stack was left.
/// Where [`splits_of`] stands in a function's body.
/// Where a match stands.
/// Where a part of a function's body stands, for [`proposed_for`].
/// Where a part of a pattern stands.
/// where a value of one type meets the eliminator of another. So a call is proposed only where no type can move ([`Standing::comes_back_well_typed`], asked at each eliminator and each
/// Whether [`Index::read`] can have an answer for `t` at its last try: an elimination, or a component of anything, applied or not.
/// Whether `a` and `b`, two terms of one context, are one term up to the names of bound variables. `None`: they are too large to tell. For
/// Whether `t` is `A → … → A`, with one variable `A`, which then lies in the universe of the whole.
/// Whether `t` is an eliminator applied, or a component of one applied, itself applied or not: what [`Index::read`] knows.
/// Whether a function may be shown, and how it ranks among those that may (the lower first). Asked of the definition whose name would be shown,
/// Whether a pattern is looked through a definition of this whole name, where it stands at the head of what is computed ([`head_form`]): one that antt made and
/// Whether antt made and numbered the definition `d`, `<function>.@<k>`. No text can write such a name.
/// Whether, in the call of `function` at `args` ([`EliminatorOf::args`]), something is taken from the environment whose type, by the function's type or a
/// Whether, in the call of `function` at `call`, a declared type, of an argument by the function's type or of a field by its constructor's, mentions an earlier argument or field that is not
/// which go by the order in which the session took the modules in.)
/// Which of a function's binders the variable `i` is, seen from beneath `over` of them and the `let`s at the places `kept` ([`Shape::kept`]).
/// whoever asks turns it down, since the session no longer holds it.
const DEPTH: u32 = 256;
const PAIRS: u32 = 20_000;
const PAIRS_FOR_A_CALL: u32 = 20 * PAIRS;
const STEPS: u32 = 2_000;
const TYPED: usize = 1_000;
enum Applied {
enum Bind {
enum Made {
enum Pending {
enum Place {
enum Then {
fn a_type_hangs_on_what_is_rebuilt(
fn a_type_mentions_what_has_changed(
fn an_eliminator_alone(ts: &Terms, mut body: TmId) -> Option<(SortRef, usize)> {
fn applied_to_the_first(ts: &Terms, mut t: TmId, all: usize, n: usize) -> TmId {
fn applies_its_let(ts: &Terms, mut rest: TmId) -> Option<(usize, TmId)> {
fn at_levels<'l>(l: &Level, at: impl Fn(usize) -> Option<&'l Level>) -> Option<Level> {
fn binder_at(over: usize, kept: &[usize], i: usize) -> Option<usize> {
fn case_at(
fn case_that_fires(
fn cases_that_are_a_path(globals: &Globals, sort: SortRef, shape: &Shape) -> Vec<(usize, TmId)> {
fn clause_inside(
fn clauses_of(
fn fixed_types(
fn head_form(
fn hypothesis_fires(
fn is_looked_through(name: &str) -> bool {
fn is_numbered(globals: &dyn Source, d: DefId) -> bool {
fn less(l: &Level, n: u64) -> Option<Level> {
fn memo_of(globals: &Globals, looked: &Map<DefId, TmId>, part: Part) -> Option<usize> {
fn of_one_variable(ts: &Terms, t: TmId) -> bool {
fn of_the_two_shapes(
fn place_of(kept: &[usize], k: usize) -> usize {
fn proposed_for(
fn spine(ts: &Terms, mut t: TmId) -> (TmId, Vec<TmId>) {
fn spine_through_a_component(ts: &Terms, t: TmId) -> (TmId, Vec<TmId>, Option<(Name, usize)>) {
fn splits_of(
fn steps_in(
fn that_computes(
fn unsealed(ts: &Terms, ty: TmId) -> TmId {
impl Found {
impl Function {
impl Index {
impl Index {
impl Index {
impl Index {
impl Memo {
impl OnTheWay {
impl Place {
impl Read {
impl Shape {
impl Source for (&Terms, Items<'_>) {
impl Source for Globals {
impl Splits {
impl Standing {
impl std::fmt::Debug for Index {
impl Then {
impl ToBuild {
impl Way {
impl<'a> Asking<'a> {
mod tests {
pub(crate) fn calls_told() -> antt_text::readback::CallsTold {
pub(crate) fn eliminator(motive: TmId, sort: u32, own: impl Iterator<Item = TmId>) -> Eliminator {
pub(crate) fn is_an_elimination(ts: &Terms, t: TmId) -> bool {
pub(crate) fn may_be_a_call(ts: &Terms, t: TmId) -> bool {
pub(crate) fn one_term_but_for_names(
pub(crate) struct Context<'a> {
pub(crate) struct Declared<'a> {
pub(crate) struct Index {
pub(crate) struct OutOfStack;
pub(crate) struct Read {
pub(crate) struct Solution {
pub(crate) type AtThePlace<'a> = dyn Fn(&Solution) -> Option<TmId> + 'a;
pub(crate) type Eliminator = (TmId, u64);
pub(crate) type FieldsInView = std::rc::Rc<[(u32, Name, TmId)]>;
pub(crate) type May<'a> = dyn Fn(DefId, DefId, &[DefId]) -> Option<u8> + 'a;
pub(super) fn literal_of(
struct Asking<'a> {
struct Computed {
struct Entered {
struct Found {
struct Function {
struct Hangs {
struct Held {
struct Hypothesis {
struct Inside {
struct Mark {
struct Memo {
struct OnTheWay {
struct Part {
struct Scope {
struct Shape {
struct Split {
struct Splits {
struct Standing {
struct Steps<'a> {
struct ToBuild {
struct Variable {
struct Way {
thread_local! {
trait Source {
type Component = (Name, usize);
type ReadBy = (Read, Vec<DefId>);
type Thing = u32;
use antt_terms::globals::DefBody;
use antt_terms::Globals;
use antt_terms::level::{Level, LevelParam};
use antt_terms::published::Items;
use antt_terms::syntax::{ConRef, DefId, Ix, LevelArgs, Name, SortRef, Terms, Tm, TmId};
use antt_text::names::{lifted_out, numbered_by_antt};
use antt_text::readback::{ArgumentFrom, ByCases, EliminatorOf};
use crate::hash::Map;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
