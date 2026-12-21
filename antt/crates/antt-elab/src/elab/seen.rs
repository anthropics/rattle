

































































































































































































































































                                && it.cons.iter().all(|con| con.dims == 0);
                                (self.equals_its_body(e, assumed).then_some(equals)?, 0)
                            &crate::message::antt_syntax::term(copy),
                            (it.cons.is_empty() || set && plain).then_some(())?;
                            (Tm::SubTy(.., equals), DefBody::Sealed) => {
                            .find_map(|(l, component)| (l == label).then_some(component)),
                            .flatten()
                            .get(k as usize)
                            .had_come(antt_terms::globals::ItemRef::Data(c.data))
                            .is_some_and(|&it| ts.get(it) == Tm::Var(Ix(under - 1 - k)))
                            .map(|k| ts.field(fields, k))
                            .then(|| self.with_the_variables_of_eta(&args, lacks, room))
                            // (such data is a set if its fields that do not recurse are)
                            _ => (self.def_body_read(e)?.held()?, 0),
                            _ => break,
                            asked.one_line_of(copy.cap()),
                            break (true, cons.collect());
                            break (true, Vec::new());
                            Err(label) => ts.add(Tm::Proj(f, label)),
                            let cons = it.cons.iter().map(|con| (con.fields, &con.kinds[..]));
                            let head = ts.add(Tm::Proj(came_to, label));
                            let plain = matches!(&it.sorts[..], [one] if one.nindices == 0)
                            None => (*a, k == eliminated),
                            Ok(_) => ts.add(Tm::App(f, *both.next().expect("as many").1)),
                            return false;
                            return false;
                            return false;
                            return false;
                            return false;
                            return false;
                            return false;
                            return false;
                            return Some(args.iter().fold(head, |f, a| ts.add(Tm::App(f, *a))));
                            set = true;
                            Some((_, function)) => (*function, true),
                            std::mem::take(&mut args).pop()?
                            Tm::ExtLam(_, b) => (binds + 1, b),
                            Tm::Let(_, _, _, b) => (binds, b),
                            |it: &str| !o.name.is_empty() || !seen.table.bound_in_the_group(it);
                            }
                        && !shows_no_hindrance(
                        && (self.numbered_by_antt(d) || self.cannot_be_written(d)) =>
                        && arguments
                        && ts.level_arg(given, k as usize) == own_level(&place.level_bounds, k)
                        (binds, under) = match ts.get(under) {
                        (body, under(&mut binders, at, args.pop()))
                        (body, under(&mut binders, at, Some((value, at))))
                        (f, at)
                        (false, _) => ShownArg::chosen(arg.body),
                        (family, dimensions.iter().fold(at, beneath))
                        (true, None) => ShownArg::new(arg.body, arg.beneath, arg.bound),
                        (true, Some(term)) => ShownArg::new(term, 0, Vec::new()),
                        ))
                        .flat_map(|it| fields(it.fields, it.nparams())),
                        .into_iter()
                        // (what it comes to may name items that `part` does not)
                        _ => None,
                        args.push((u, at));
                        at.extend(&args);
                        at.insert(0, came_to);
                        beneath: 0,
                        binds - 1 - which.expect("it mentions no other of them") as u32
                        body: *told.next().expect("as many arguments as positions kept"),
                        bound: Vec::new(),
                        break (true, vec![(self.record_read(r)?.fields, &[][..])]);
                        checked(&mut todo, &[formula, at_the_face]);
                        continue;
                        continue;
                        continue;
                        continue;
                        else {
                        false => ts.add(Tm::Let(x, ty, value, came_to)),
                        found.push((level, label, ty));
                        if room.pay(part, came_to).is_none() {
                        if room.pay(part, came_to).is_none() {
                        if room.pay(part, came_to).is_none() {
                        if room.pay(part, under).is_none() {
                        if synthesized && !self.is_read_with_its_type(came_to) {
                        if synthesized && !self.is_read_with_its_type(came_to) {
                        if synthesized && !self.is_read_with_its_type(came_to) {
                        it => {
                        it if &*it.sorts[0].name == "Prim.Id" => {
                        it if &*it.sorts[0].name == "Prim.∥◌∥₁" => {
                        its.extend(paths.filter(|it| free(&it.1)).map(|it| (o, &it.1, &it.2)));
                        let (before, after) = args.split_at(at);
                        let (dimensions, family, faces) = ts.ext_parts(it)?;
                        let _ = self.def_read(d);
                        let beneath = its.fold(head, |f, a| ts.add(Tm::App(f, *a)));
                        let beneath = moved.iter().fold(head, |f, a| ts.add(Tm::App(f, *a)));
                        let beneath = self.comes_to(beneath, room)?;
                        let beneath = self.comes_to(beneath, room)?;
                        let beneath = |at, _| under(&mut binders, at, None);
                        let call = all.iter().fold(head, |f, a| ts.add(Tm::App(f, *a)));
                        let declared = super::termmap::at_levels(ts, s, declared, &levels);
                        let field = way.iter().fold(ts.add(Tm::Def(x, levels)), step);
                        let free =
                        let from = all.paths.partition_point(|it| it.0 < *g);
                        let head = ts.add(Tm::ExtApp(ts.args(&at)));
                        let head = ts.add(Tm::Proj(under, label));
                        let its = moved[..at].iter().chain([&under]).chain(&moved[at..]);
                        let moved = self.beneath_one_binder_more(&args, room)?;
                        let moved = self.beneath_one_binder_more(&others, room)?;
                        let others: Vec<TmId> = before.iter().chain(&after[1..]).copied().collect();
                        let paths = all.paths[from..].iter().take_while(|it| it.0 == *g);
                        let rest = args[given.len()..].iter();
                        let Some(all) = (!synthesized)
                        let step = |f, step: &Result<u32, _>| match *step {
                        let ty = super::termmap::instantiate(ts, s, declared, &before);
                        let under = (0..lacks).fold(call, |body, _| ts.add(Tm::Lam(x, body)));
                        let which = arg.bound.iter().position(|(l, _)| *l == level);
                        let x = ts.name("x");
                        levels.extend((0..l).map(|k| antt_text::copy::own_level(&bounds, k)));
                        match (ts.get(self.def_read(e)?.ty), self.globals.def(e)?.body) {
                        match applied.iter().find(|(case, _)| *case == k) {
                        None => return Some(args.iter().fold(head, |f, a| ts.add(Tm::App(f, *a)))),
                        None => todo.push((con.ctor_ty, 0)),
                        None => {
                        None if args[at] == eliminated => return Some(t),
                        None if came_to == whole => return Some(t),
                        OpenedHead::Lent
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
                        return None;
                        return Ok(None);
                        return Some(());
                        return Some(args.iter().fold(head, |f, a| ts.add(Tm::App(f, *a))));
                        return Some(rest.fold(field, |f, a| ts.add(Tm::App(f, *a))));
                        return Some(t);
                        return Some(t);
                        return Some(ts.add(Tm::Let(x, ty, value, beneath)));
                        return Some(ts.add(Tm::Let(x, ty, value, beneath)));
                        seen.with_an_applied_line((item, whole), way, at, here)
                        self.at_by_beta(came_to, &at, room)?
                        self.case_of_what_a_let_binds(x, value, under, &args, room) =>
                        self.printed(came_to);
                        self.printed(came_to);
                        self.printed(came_to);
                        self.table
                        set |= dimensions.len() == 1 && ts.as_path_boundary(faces).is_some();
                        Some(_) => todo.extend(fields(con.fields, it.nparams())),
                        Some(case) => case,
                        Some(component) => self.at_by_beta(component, &args, room)?,
                        super::termmap::instantiate_sparing(ts, s, elim, &args[..before], spare);
                        these.at((0, 0), &crate::ast::Passes::new(given))
                        Tm::Rec(fields) => (0..fields.len())
                        todo.push((came_to, synthesized));
                        todo.push((came_to, synthesized));
                        todo.push((came_to, synthesized));
                        todo.push((meant, synthesized));
                        todo.push((ts.field(fields, k).1, at, set));
                        todo.push((under, false));
                        true => t,
                        ts.get(body)
                        }
                        }
                        }
                        }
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
                    && let Tm::Lam(_, under) | Tm::ILam(_, under) | Tm::ExtLam(_, under) =
                    (0..arrows).fold(ts.add(Tm::I0), arrow)
                    (body, met) = (past.unwrap_or(under), met + 1);
                    (it, depth, [&way[..], &[Err(label)]].concat())
                    (k as usize) < given.len()
                    (self.computes_to(t, room)?, true)
                    (terms, over) = ((0..t).map(variable).collect(), t);
                    (with_lets.most_with_lets.get()).unwrap_or(with_lets.one_line_of(copy.cap())),
                    *a = super::termmap::shift_sparing(ts, s, *a, 1, spare);
                    *field != antt_text::copy::Position::Explicit && recursive(kind)
                    .clone(),
                    .collect()
                    .filter(|c| {
                    .filter(|it| *it != (0, 0))
                    .for_each(|c| _ = self.data_read(c.data)),
                    .had_come(antt_terms::globals::ItemRef::Def(DefId(*d)))
                    .knowing_the_opened(Box::new(move || seen.opened(&opened, calls_stay)))
                    .left
                    .map(|it| matches!(it, Position::Implicit { told_by, .. } if *told_by != Told::BY_NONE))
                    .name
                    .passed_in(&place.blocks, item)
                    .set(if walk.again { 0 } else { begun.whole.get() });
                    .set(opens.get() || !made && (unfolds || !matches!(ts.get(ty), Tm::SubTy(..))));
                    .table
                    // (a header that was read has `Prim`)
                    // (A projection that is no function's own component: `(gv v).1`. The copier, which is told no call for the whole either, goes on to what stands beneath it.)
                    // (An eliminator that lacks what it eliminates is written under the λs that η gives, `λ x. elim x as … [ … ]`, where antt checks it against a type:
                    // (antt would put implicit arguments behind such a field. The telescope is that of `R.f`, which begins with the parameters and the record.)
                    // (how many dimensions it binds, beneath the `let`s that [`Self::at_by_beta`] goes beneath)
                    // (of a case that is written applied, what is applied is looked through: its λs hold nothing more)
                    // (one of the binders that it stands beneath: one of `ȳ`)
                    // (The eliminator goes beneath a `let` around what it eliminates, as a projection does above: the compiler of matches puts one around a case of a
                    // (The projection and the arguments go beneath a `let`, as arguments do in [`Self::at_by_beta`]: antt synthesizes no type for
                    // (what it comes to, if it computes, is looked through in its place, and is what the copier is given)
                    // `(let y : ℕ = 0 in (y, y)).0`.)
                    // function into an indexed family, `let n' : ℕ = suc n in vcons …`, and the constructor beneath it is what the case is taken at.)
                    // so it stands as an argument of `Y.rec_below`.)
                    [&args[..before], &[elim], &args[before..taken]].concat()
                    _ = seen.sort_that_derived(d).map(|s| seen.data_read(s.data));
                    _ => only_symbols = false,
                    _ => return None,
                    _ => return None,
                    _ => return Some(terms),
                    _ => {}
                    _ if !o.operator && (!o.by_an_open() || o.name.contains('.')) => {
                    applied.push((case, body));
                    args[at] = self.comes_to(eliminated, room)?;
                    arity,
                    arity: 0,
                    at = under(&mut binders, at, None);
                    before.push(ts.add(Tm::Proj(variable, label)));
                    begun.bound.borrow_mut().clear();
                    begun.most_with_lets.take();
                    begun.moved.take();
                    Box::new(move |item, whole, at| seen.passed_by_its_line(item, whole, at, here)),
                    Box::new(move |item, whole, path| seen.with_a_use_line(item, whole, path)),
                    Box::new(move |item, whole, way, at| {
                    break;
                    break;
                    break;
                    call.args.get(call.matched),
                    call.args.iter().all(Option::is_some),
                    case
                    case = beneath(case)?;
                    checked(&mut todo, &[b]);
                    checked(&mut todo, &[family]);
                    checked(&mut todo, &[ty, value]);
                    checked(&mut todo, &args);
                    checked(&mut todo, &args);
                    checked(&mut todo, &args);
                    checked(&mut todo, &at);
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    crate::report::marks_in(&text),
                    f = super::termmap::instantiate_open_sparing(ts, s, body, &left[..met], spare);
                    fixity: o.fixity.map(crate::ast::Fixity::for_the_printer),
                    for (formula, at_the_face) in ts.sys_parts(faces) {
                    found = self.is_a_data_types(name, ".rec_below");
                    given.push(its.fold(elim_of(*sort), |f, a| ts.add(Tm::App(f, *a))));
                    given.push(self.hypothesis_of_a_function(elim, shared, field, *arity, room)?);
                    if !looked_through {
                    if !room.plain.borrow().contains(&Referent::Def(d))
                    if bare && !self.field_is_hidden(id, k) {
                    if binds >= at.len() {
                    if both.clone().map(|it| ts.get(*it.0)).eq(theirs) {
                    if came_to != part {
                    if came_to != part {
                    if came_to != part {
                    if kinds.get(k).is_none_or(|it| *it == FieldKind::Ext) {
                    if let Some(case) =
                    if let Some(lacks) = self.lacks_what_it_eliminates(sort, args.len()) {
                    if let Tm::Let(x, ty, value, under) = ts.get(args[at]) {
                    if let Tm::Let(x, ty, value, under) = ts.get(came_to) {
                    if names_its_variable(case) {
                    if passes.is_empty() {
                    if room.pay(part, meant).is_none() {
                    if self.gives_no_type(body) {
                    if self.gives_no_type(head) {
                    if self.gives_no_type(ts.arg(run, 0)) {
                    if self.gives_no_type(whole) {
                    if synthesized && !self.is_read_with_its_type(meant) {
                    indices,
                    indices,
                    it.of_the_header || !has(&o.name)
                    k < under
                    kept(&p).then(|| Solution {
                    KernelRef::Con(c) => drop(self.data_read(c.data)),
                    KernelRef::Con(c) if o.lent && o.name.contains('.') => OpenedHead::Con(c),
                    KernelRef::Def(d) | KernelRef::Sealed(d) => OpenedHead::Def(d),
                    KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => {
                    KernelRef::Record(r) => drop(self.record_read(r)),
                    KernelRef::Set | KernelRef::Tactic(_) | KernelRef::Unadmitted => {}
                    KernelRef::Sort(s) => drop(self.data_read(s.data)),
                    KernelRef::Waiting(_) => unreachable!("asked for an item that is in hand"),
                    left.drain(..met);
                    let (elim, shared) = (elim_of(*sort), &args[..shared]);
                    let (label, declared) = ts.field(record.fields, k);
                    let (label, it) = ts.field(fields, k);
                    let (mut binds, mut under) = (0, came_to);
                    let arg = arg?;
                    let arrow = |to, _| ts.add(Tm::Pi(ts.name("_"), ts.add(Tm::I1), to));
                    let arrows = if long { 900 + t.index() % 50 } else { 0 };
                    let at = d.elim_shared() + d.sorts[sort.sort as usize].nindices as usize;
                    let at: Vec<TmId> = (1..run.len()).map(|k| ts.arg(run, k)).collect();
                    let bare = !telescope.is_some_and(|it| it.iter().skip(own).any(implicit));
                    let beneath = moved.iter().fold(under, |f, a| ts.add(Tm::App(f, *a)));
                    let both = given.iter().zip(args);
                    let came_to = self.comes_to(beneath, room)?;
                    let came_to = self.comes_to(of, room)?;
                    let came_to = self.comes_to(whole, room)?;
                    let component = match ts.get(came_to) {
                    let d = self.data_read(sort.data)?;
                    let elim =
                    let elim = super::termmap::at_levels(ts, s, elim, &at);
                    let elim = with_its_eliminators_put_in(ts, s, elim);
                    let given = so_far.map(|it| it.0.into_iter().map(Some).collect());
                    let implicit = |at: &Position| matches!(at, Position::Implicit { .. });
                    let index = super::termmap::at_levels(ts, s, ts.arg(indices, j), &at_levels);
                    let indices = indices_of(k, *indices)?;
                    let its = args[..shared].iter().chain(&indices).chain([&field]);
                    let moved = self.beneath_one_binder_more(&args, room)?;
                    let mut at: Vec<TmId> = (1..run.len()).map(|k| ts.arg(run, k)).collect();
                    let mut both = both.filter(|it| ts.get(*it.0) != Tm::Prf);
                    let name = self.def_read(e).map_or("", |it| it.name);
                    let of = ts.arg(run, 0);
                    let own = record.nparams() + 1;
                    let past = super::termmap::past_the_annotation(ts, s, under);
                    let Some(&eliminated) = args.get(at) else {
                    let Some((eliminated, applied)) = self.opens(sort, levels, &args, room) else {
                    let Some((meant, looked_through)) = self.stands_for_within(part, room) else {
                    let Some(came_to) = self.comes_to(part, room) else {
                    let Some(came_to) = self.comes_to(part, room) else {
                    let Some(came_to) = self.comes_to(part, room) else {
                    let Some(levels) = these.levels().iter().cloned().collect() else {
                    let telescope = telescopes(Referent::Field(id, k as u32));
                    let theirs = way.iter().flatten().map(|l| Tm::Var(Ix(depth - 1 - l)));
                    let these = crate::ast::Passes::new(these.clone());
                    let these = given.map_or(these.clone(), |given| {
                    let Tm::Proj(of, _) = ts.get(head_of(ts, t)) else {
                    let variable = |k| seen.terms().add(Tm::Var(Ix(t - 1 - k)));
                    levels,
                    loop {
                    match component {
                    match con.path {
                    match self.case_taken(sort, head, &args, room) {
                    may(d, holder, family).filter(|_| !self.cannot_be_written(d))
                    name: name.as_str().into(),
                    name: x.into(),
                    None => free - arg.beneath + binds,
                    OpenedFrom::Used(it, passes) if it == g => its.push((o, &o.name, passes)),
                    OpenedFrom::UsedBehind(all) => {
                    operator: o.operator,
                    over,
                    parts.extend(is_a_part(name).then_some(e));
                    passed.or((a_constructor || passes.is_empty()).then(Default::default))?;
                    passes: passes.clone(),
                    return Err(line);
                    return false;
                    return false;
                    return false;
                    return false;
                    return false;
                    return false;
                    return None;
                    return None;
                    return None;
                    return Some((needs - 1, applied));
                    return Some(match came_to == under {
                    return true;
                    return true;
                    return;
                    return;
                    room.stay.borrow_mut().push(part);
                    room.stay.borrow_mut().push(part);
                    room.stay.borrow_mut().push(part);
                    seen.passed(s, (&seen.row(*g), passes), (&blocks, &bounds, over))
                    self.felt(&met);
                    self.felt(&met);
                    self.limit_felt(met);
                    self.record_read(r)
                    self.unfolded(t, room)?.0
                    so_far = Some((levels, Vec::new()));
                    Some((Referent::Record(r), KernelRef::Record(r), levels))
                    Some(level) => {
                    Some(match (told, self.at_the_place(&arg)) {
                    sort,
                    sort,
                    super::termmap::instantiate_sparing(ts, s, index, &over, spare)
                    symbols_of(bound, below);
                    t = of;
                    terms,
                    Tm::App(f, _) => (body, terms) = (f, terms + 1),
                    Tm::App(f, u) => {
                    Tm::CofAnd(a, b) => parts.extend([a, b]),
                    Tm::CofSym(s) => symbols.push(s),
                    Tm::CofTop => {}
                    Tm::DataTy(s, _) => match self.data_read(s.data)? {
                    Tm::Def(e, _) => {
                    Tm::Ext(..) => {
                    Tm::Lam(_, body) | Tm::ILam(_, body) | Tm::LamP(_, body) => {
                    Tm::Lam(_, t) | Tm::ILam(_, t) | Tm::CLam(_, t) if terms == 0 => body = t,
                    Tm::Let(_, _, value, body) => {
                    Tm::Pi(.., end) => (end, under(&mut binders, at, None)),
                    Tm::RecordTy(r, _) => {
                    Tm::RecTy(fields) => break (false, vec![(fields, &[][..])]),
                    Tm::SubTy(base, ..) => (base, at),
                    Tm::Var(i) => binders[(0..i.0).fold(at, |at, _| binders[at].1)].0?,
                    todo.extend((args.iter().enumerate()).map(|(k, a)| {
                    todo.push((body, synthesized));
                    todo.push((head, true));
                    todo.push((it, depth + 1, way));
                    todo.push((ts.arg(run, 0), true));
                    todo.push((whole, true));
                    told_by: Default::default(),
                    ts.each_child(part, &mut |child| todo.push((child, false)));
                    ts.each_child(part, &mut |child| todo.push((child, synthesized)));
                    ts.push_children_under(t, i, &mut work);
                    use antt_terms::syntax::{Ix, Tm};
                    use antt_text::copy::ShownArg;
                    Vec::from_iter((0..levels).map(|k| Level::param(LevelParam(k), 0))),
                    Vec::from_iter((0..terms.min(depth)).map(variable)),
                    way.push(Ok(depth));
                    || (tried
                    || (word != "cap" && !self.header_brings(crate::session::PRIM_MODULE_NAME))
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    } else if came_to == of {
                    } else {
                    })
                    })
                    })
                    }));
                    }),
                    });
                    });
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
                !marks.item && !marks.hidden && shows_no_hindrance(&text, most)
                && (!own_alone || prefix.as_deref() == Some(&*self.table.home.prefix))
                && kernels(&text[at + word.len()..])
                && let Some((levels, variables)) = self
                && let Tm::Lam(_, body) = ts.get(at)
                && self
                &'o crate::ast::Passes,
                &'o crate::scope::OpenedHere,
                &'o String,
                (
                (0..indices.len()).map(index).collect::<Vec<_>>()
                (_, false, false) => 3,
                (_, false, true) => 2,
                (_, true, _) => 1,
                (at, met) = (body, met + 1);
                (c, (0..fields.len()).map(|k| ts.arg(fields, k)).collect())
                (copier.with_names_that_are_lent(lends))
                (data(c.data).and_then(|d| d.cons.get(c.con as usize))).map(|c| &c.name)
                (data(s.data).and_then(|d| d.sorts.get(s.sort as usize))).map(|s| &s.name)
                (DefBody::Sealed, _, _) => 0,
                (fields.iter().zip(&con.kinds)).any(|(field, kind)| {
                (head, before) = (f, before + 1);
                (it, at) = match ts.get(it) {
                (levels.get(..takes.0).filter(small), terms.get(..takes.1))
                (rest, taken) = (b, taken + 1);
                (t, false)
                (telescope.as_deref().unwrap_or(&[]).iter())
                )
                )
                ) else {
                );
                );
                *self.0.supposed() = std::mem::take(&mut self.1);
                .all(|it| self.is_a_written_definition(it.0.function))
                .and_then(|g| self.row(g).module.shared_with(&place.blocks))
                .any(|a| self.holds_what_is_always_shown(*a, named, room))
                .any(|it| antt_text::show::first_name(it) == name)
                .any(|may| may.0 == levels && (!passes.gives_terms() || may.1 == terms))
                .chain(place.opened.iter().filter_map(|o| o.spelling()))
                .collect(),
                .collect(),
                .collect();
                .collect::<Option<Vec<TmId>>>();
                .copied()
                .copied(),
                .filter(|d| place.read.holds(**d))
                .find_map(|(label, component)| (label == field).then_some(component))?;
                .get(self.record_read(id)?.params.len() + 1..);
                .into_iter()
                .is_some_and(|body| antt_text::copy::is_the_type_of_paths(self.terms(), body)))
                .is_some_and(|def| antt_text::names::numbered_by_antt(&def.name))
                .is_some_and(|g| self.row(g).kind != crate::scope::GlobalKind::Lifted),
                .is_some_and(|it| it != (0, 0))
                .is_some_and(|it| it != (0, 0))
                .is_some_and(|shared| shared != (0, 0));
                .iter()
                .iter()
                .iter()
                .iter()
                .map(|(arg, told)| {
                .map(|arg| arg.as_ref().map(|arg| arg.body))
                .map(|a| super::termmap::shift_sparing(ts, s, *a, 1, spare));
                .map(|a| super::termmap::shift_sparing(ts, s, *a, lacks as u32, spare));
                .map(|k| ts.field(fields, k))
                .map(|p| {
                .module
                .or_else(|| also.as_ref()?(item))
                .or_else(|| self.body_applied(d, levels, &args, room));
                .or_else(|| self.the_call_around(t, room))
                .paths
                .row_of_definition(self.whose_twin(named).unwrap_or(named))
                .shared_with(&place.blocks)
                .telescope
                .unwrap_or((0, 0))
                // (a call that stands written, or is read off the eliminator's closure, says more than one with a blank)
                // (a component of what an eliminator gives: as for an eliminator, what it comes to is looked through in its place)
                // (A function of a `mutual` block that shares the type it matches on with another is a component of what their one eliminator gives, `(elim … n).1 ā`.)
                // (a module with such names declares nothing)
                // (a type or a constructor has no body to show in its place)
                // (a λ over a dimension too: a path constructor's case in [`Self::case_taken`], what is applied at dimensions in [`Self::comes_to`])
                // (always written: a refusal is printed in full)
                // (An application at dimensions: what is applied is brought to its head's form, and a λ over all the dimensions is met by them. antt synthesizes no type
                // (an item is whole in a declaration that binds its word anywhere, as one that the header brings is)
                // (antt reads an extension type's family as a type, and checks what stands at a face against it)
                // (antt reads the line of a `coe` as a type, and checks what is carried against it)
                // (It checks the cap and the tubes of an `hcom` against the type that it checks the `hcom` against (`hcom`, there), so they stand as the `hcom` stands. What a
                // (no text can write a name that antt made, `f.@elim`)
                // (no variable's type is known here: where one is wanted the read-back keeps its own call)
                // (of a function whose name cannot be written here the eliminator stays as it is)
                // (so this print depends on the stack or arena left: `felt` records that)
                // (so too what an eliminator or such a definition gives at dimensions)
                // (the `let` of an `elim e [ … ]` with no motive, where `e` comes to a constructor whose case can be taken: that case)
                // (the functions of a `mutual` block share their cases, each a definition that antt made and numbered: those are written out first)
                // (What stands beneath a `let` is brought to its head's form there, with the arguments, which go beneath it as in [`Self::at_by_beta`].)
                // (what the place shares with a name of a named block is passed in silence)
                // for `(λ i. loop i) j`.)
                // line or a tube binds stands as the line or the tube does.)
                _ = self.header_says(Of::AsOneItem, word);
                _ => !has(name) || has(&format!("{name}.")),
                _ => "x",
                _ => break,
                _ => break,
                _ => false,
                _ => None,
                _ => None,
                _ => None,
                _ => return false,
                _ => return false,
                _ => return None,
                _ => return None,
                _ => return None,
                _ => return Some(t),
                _ => return true,
                _ => return,
                _ => ts.each_child(part, &mut |child| todo.push((child, true))),
                _ => {}
                _ => {}
                _ => {}
                _ if !args.is_empty() => {
                _ if !seen.table.home.ways.has_blocks() => true,
                _ if found || !look(1) => {}
                antt_text::copy::Referent::ConOfParameters(c) => _ = seen.data_read(c.data),
                antt_text::copy::Referent::Def(d) if seen.table.row_of_item(item).is_none() => {
                antt_text::copy::Referent::Field(record, _) => _ = seen.record_read(record),
                antt_text::show::Ways::rank(&a.name).cmp(&antt_text::show::Ways::rank(&b.name))
                args.push(u);
                arguments.push(x);
                asked.fell_short.get()
                at = args.into_iter().rev().fold(0, given);
                at = ts.add(Tm::App(at, ts.add(Tm::Var(Ix(i)))));
                begun
                begun.again.set(walk.again);
                begun.dear.set(0);
                begun.fell_short.set(false);
                begun.known.borrow_mut().clear();
                begun.levels_named.set(walk.levels_named);
                begun.paid.borrow_mut().clear();
                begun.stay.borrow_mut().clear();
                begun.steps.set(0);
                begun.trees.set(MOST_MEASURED / share);
                begun.tried.set(false);
                begun.whole.set(begun.one_line_of(walk.cap));
                body = f;
                body = under;
                body = under;
                break;
                break;
                case = beneath(case)?;
                case = given.iter().try_fold(body(it)?, |t, _| beneath(t))?;
                clippy::disallowed_methods,
                con,
                con: k as u32,
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                copier.copying_in_place_of(Box::new(move |t, _, _| {
                copier.supposing_use_lines(
                data.sorts[data.cons[c.con as usize].sort as usize]
                data: sort.data,
                data: sort.data,
                depth,
                depth: standing.depth as u32,
                else {
                else {
                Err(met) => {
                Err(met) => {
                f = under;
                false => self.header_brings(name),
                FieldKind::Ext => {}
                FieldKind::Rec {
                FieldKind::Rec {
                FieldKind::Rec { .. } => return None,
                fields: None,
                fields: whole.then_some(&fields),
                fixity: o.fixity.map(crate::ast::Fixity::for_the_printer),
                for a in &mut left {
                for con in &it.cons {
                for k in 0..fields.len() {
                for k in 0..record.fields.len() {
                given.push(instantiate(ts, s, u, terms));
                gone.all(Option::is_none)
                head = f;
                head = f;
                head,
                if !(0..levels).all(level) || !(0..variables).all(own) {
                if !of_steps || limits.max_steps != STEPS_OF_A_CLOSED_CALL {
                if !walk.again && !walk.with_lets {
                if asked.untried {
                if declared.insert((0, d.0)) =>
                if declared.insert((1, data.0)) =>
                if left.is_empty() {
                if let FieldKind::Rec { .. } = kind {
                if let Some((l, t)) = shared.filter(|_| !a_constructor && !passes.gives_terms()) {
                if let Some(DefBody::Symbol(bound)) = self.globals.def(s).map(|d| d.body) {
                if met > 0 {
                if met.insert((t, i)) {
                if self.passed_on_by(whole).is_none() =>
                if ts.get(t) == Tm::Var(Ix(i)) {
                implicit,
                index.read(globals, stack, t, &may, natives, (None, true), context)
                index.read(globals, stack, t, &may, natives, how, context)
                item,
                item: node,
                KernelRef::Def(d) => self.def_body_read(d).and_then(|body| body.term()),
                labels: o.labels.iter().map(|l| l.as_str().into()).collect(),
                left = left.checked_sub(1)?;
                let (head, mut before) = spine_of(ts, ty);
                let (levels, terms) = row.module.shared_with(blocks).unwrap_or((0, 0));
                let (marks, most) = (
                let (mut body, mut met) = (f, 0);
                let (mut levels, mut terms) =
                let (opened, calls_stay) = (place.opened.clone(), place.calls_stay);
                let (Some(Some(stuck_on)), true) = (
                let (Tm::Lam(_, b) | Tm::ILam(_, b)) = ts.get(rest) else {
                let (Tm::Lam(_, under) | Tm::ILam(_, under) | Tm::CLam(_, under)) = ts.get(body)
                let (ts, long) = (self.terms(), DISPLAY.get() == Display::Long);
                let (unfolded, _) = self.at_its_arguments(body, levels, &args, room)?;
                let a = super::termmap::shift_sparing(ts, s, *a, arity, spare);
                let a_constructor = matches!(item, Referent::Con(_));
                let args = self.with_the_variables_of_eta(&args, lacks, room)?;
                let at = (0..at.len()).map(|i| ts.level_arg(at, i)).collect();
                let free = i.0.checked_sub(under)?;
                let given = |at, u| under(&mut binders, at, Some(u));
                let here = place.blocks.levels_of_the_line();
                let how = (false, Some(Default::default()));
                let how = (Some(&place as &super::shown_calls::AtThePlace<'_>), false);
                let index = |j| {
                let lends = opened.iter().any(|o| !o.by_an_open() && !o.operator);
                let level = |k: u32| {
                let levels: Vec<_> = (0..levels.len()).map(|k| ts.level_arg(levels, k)).collect();
                let made = matches!(it, KernelRef::Field(_)) || self.sort_that_derived(d).is_some();
                let may = |d, holder, family: &[DefId]| {
                let met = super::error::Limit::of(met.resource);
                let mut at = at;
                let mut gone = self.row(g).telescope.iter().skip(kept).take(lams);
                let mut over = over;
                let mut seal = Vec::new();
                let now = match arg.beneath.checked_sub(1 + free) {
                let of_steps = met.rank() == super::error::Limit::Steps.rank();
                let over = seen.passed_over(passes);
                let own = |k: u32| {
                let parameters = vec![Some(ImplicitBinder::in_braces("_")); d.params.len()];
                let passed = passed.ok()?.ok()?;
                let passed = super::termmap::outside_a_task(seen.stack(), |s| {
                let place = |arg: &super::shown_calls::Solution| self.at_the_place(arg);
                let share = if self.table.in_a_trial.get() { 16 } else { 1 };
                let shared = seen.row(*g).module.shared_with(&blocks);
                let Some(call) = self.call_read(t, assumed, read, &[], None, how) else {
                let Some(it) = self.data_read(data) else {
                let Some(record) = (self.record_read(id)).filter(|it| it.nparams() == before.len())
                let Some(ty) = self.def_read(d).map(|it| it.ty) else {
                let telescope = &self.row(g).telescope;
                let telescope = (self.telescopes_read())(Referent::Def(call.shown));
                let text = crate::message::antt_syntax::term(copy);
                let Tm::Lam(_, under) = ts.get(body) else {
                let Tm::Let(x, ty, value, under) = ts.get(f) else {
                let Tm::RecordTy(id, levels) = ts.get(head) else {
                let tried = asked.tried.get() || !asked.stay.borrow().is_empty();
                let u = at_levels(ts, s, u, levels);
                let under = (0..lacks).fold(unfolded, |body, _| ts.add(Tm::Lam(x, body)));
                let variable = ts.add(Tm::Var(Ix(over - 1 - level)));
                let variable = |k| ts.add(Tm::Var(Ix(depth - 1 - k)));
                let x = ts.name("x");
                lets.push((x, ty, value));
                Made::Abbrev.above(&it.name).is_some() && self.short(&it.name) != &*it.name
                match &o.head {
                match *w {
                match ts.get(body) {
                match ts.get(phi) {
                name: it.name.to_string(),
                name: o.name.as_str().into(),
                named.push((e, at));
                names_calls: o.by_an_open() && !o.lent && !calls_stay,
                None
                None
                None
                None => (self.globals.cons_named(whole).iter())
                None => args[..taken].to_vec(),
                None => Position::Explicit,
                None => return None,
                None if room.again.get() && self.is_headed_by_a_name_no_text_writes(t) => {
                of(declaration, &mut todo);
                Ok(lowered) => lowered,
                Ok(under) => body = under.unwrap_or(body),
                opened.map(|public| public || self.is_at_the_home_of(id, record))
                OpenedFrom::Global(g) => match self.row(*g).kernel {
                OpenedFrom::Lent => OpenedHead::Lent,
                OpenedFrom::Parameter(k) => OpenedHead::Variable(*k),
                OpenedFrom::Used(..) | OpenedFrom::UsedBehind(_) => return None,
                OpenedFrom::UsedBehind(it) if name.contains('.') => {
                opens
                operator: o.operator,
                over,
                over,
                over: levels.starts_with(&it.levels).then_some(it.over),
                own.unwrap_or(&[]).iter().any(Option::is_some),
                positions(&[&parameters[..], lent.fields.get(c.con as usize)?].concat())
                positions(&lent.formers.get(s.sort as usize)?.0)
                positions(lent.fields.get(c.con as usize)?)
                reason = "the group's key has the stable names of these rows, and the look at the row is noted below"
                Referent::Def(d) => &over.items().def(d)?.name,
                Referent::Record(r) => &over.items().record(r)?.name,
                Referent::Sort(s) => &over.items().data(s.data)?.sorts.get(s.sort as usize)?.name,
                return Err(line);
                return false;
                return false;
                return false;
                return false;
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
                return Ok(None);
                return Some(for_the_copier(false));
                return true;
                return true;
                return Vec::new();
                room.dear.set(room.dear.get() + 1);
                room.fell_short.set(true);
                room.fell_short.set(true);
                room.measured(met.len());
                room.measured(met.len());
                room.measured(met.len());
                room.measured(size);
                room.plain.borrow_mut().insert(item);
                row(KernelRef::Def(d)).or_else(|| row(KernelRef::Sort(self.sort_that_derived(d)?)))
                row.kind.may_be_unfolded() && self.is_kept_from_here(d, whole, &row)
                same = ts.add(Tm::App(same, a));
                seen.out_of_reach(whole)
                seen.own_name_begins(item, whole)
                seen.private_elsewhere(item, whole)
                Segment::Made(_) => None,
                Segment::User(own) => Some(own),
                self.bind(&(e, at), false, met, lets, room)?;
                self.by_the_mounts(&path).into()
                self.felt(&met);
                self.felt(&met);
                self.globals,
                self.header_says(Of::InAPattern, word) | super::own_item_named(*self, word)
                self.row(GlobalId(*line)).module.parameters()
                self.short(name).into()
                self.small_as_trees(&over, room)?;
                self.table.was_not_found(whole);
                Some((elim, before)) => {
                Some((under, false))
                Some(antt_text::copy::Used {
                Some(DataName::Record(record)) => _ = self.record_read(record),
                Some(DataName::Sort(sort)) => _ = self.data_read(sort.data),
                Some(own) if !antt_text::names::numbered_by_antt(whole) => own,
                Some(own) if antt_text::atoms::has_a_hole(own) => "f",
                Some(ts.add(Tm::Var(Ix(now + under))))
                Some(unfolded) => unfolded,
                Some(x) => Position::Implicit {
                Step::Let(_, row) => return Err(GlobalId(*row)),
                Step::Levels(these) => {
                Step::Same => return Ok(None),
                Step::Terms(line) => GlobalId(*line),
                super::shown_helpers::call_of(seen, &helpers, (t, standing))
                super::termmap::measure(self.terms(), *t, &mut room.known.borrow_mut(), most);
                super::termmap::past_the_annotation(ts, s, body)
                super::termmap::subst0(ts, s, f, u)
                symbols_of(psi, &mut seal) && seal.into_iter().all(holds)
                t = stuck_on.body;
                telescope.iter().skip(call.args.len()).any(Option::is_some)
                terms: it.terms,
                through: o.through,
                Tm::App(f, _) | Tm::Proj(f, _) => f,
                Tm::App(f, _) | Tm::Proj(f, _) => f,
                Tm::App(f, _) | Tm::Proj(f, _) => f,
                Tm::App(f, _) | Tm::Proj(f, _) | Tm::Let(_, _, _, f) => f,
                Tm::App(f, case) => found = uses_a_hypothesis(f, case).is_some(),
                Tm::App(of, _) | Tm::Proj(of, _) => t = of,
                Tm::Coe(..) => ts.each_child(part, &mut |child| todo.push((child, false))),
                Tm::Con(..) | Tm::Rec(..) | Tm::RecTy(..) | Tm::Spec(_) => {
                Tm::Con(c, _) if !self.has_no_text(antt_text::copy::Referent::Con(c)) => {}
                Tm::Con(c, _) | Tm::PathCon(c, _) if fails(Referent::Con(c), Self::has_no_text) => {
                Tm::DataTy(s, levels) => Some((Referent::Sort(s), KernelRef::Sort(s), levels)),
                Tm::DataTy(sort, _) if fails(Referent::Sort(sort), Self::has_no_text) => {
                Tm::DataTy(sort, levels) => (Referent::Sort(sort), levels),
                Tm::Def(_, ls) | Tm::DataTy(_, ls) | Tm::RecordTy(_, ls) => open(ls),
                Tm::Def(d, _)
                Tm::Def(d, _) => return !self.numbered_by_antt(d) && !self.cannot_be_written(d),
                Tm::Def(d, _) if fails(Referent::Def(d), Self::is_out_of_reach) => return false,
                Tm::Def(d, _) if self.numbered_by_antt(d) || self.cannot_be_written(d) => {
                Tm::Def(d, _) if twin(d) => return false,
                Tm::Def(d, levels) => (Referent::Def(d), levels),
                Tm::Def(d, levels) => Some((Referent::Def(d), KernelRef::Def(d), levels)),
                Tm::Def(d, levels) if self.is_bound(d, levels, room) => checked(&mut todo, &args),
                Tm::Def(e, _) if read.contains(&e) && met.insert(e) => {
                Tm::Def(it, _) if it == d && lams < way.len() && given.len() <= args.len() => {
                Tm::Elim(..) if let Some(written_out) = self.cases_of(t, room) => written_out,
                Tm::Elim(_, ls) | Tm::PathCon(_, ls) => open(ls),
                Tm::Elim(sort, _) => {
                Tm::Elim(sort, levels) => {
                Tm::Ext(..) if let Some((_, family, faces)) = ts.ext_parts(part) => {
                Tm::ExtApp(parts) => ts.arg(parts, 0),
                Tm::ExtApp(run) => t = ts.arg(run, 0),
                Tm::ExtApp(run) => ts.arg(run, 0),
                Tm::ExtApp(run) => ts.arg(run, 0),
                Tm::ExtApp(run) => ts.arg(run, 0),
                Tm::ExtApp(run) if self.may_compute(ts.arg(run, 0)) => {
                Tm::ExtApp(run) if self.may_compute(ts.arg(run, 0)) => {
                Tm::HCom(..) | Tm::Bind(..) => {
                Tm::ILam(..) | Tm::CLam(..) | Tm::LamP(..) | Tm::ExtLam(..) | Tm::Rec(..) => {
                Tm::Lam(_, b) | Tm::ILam(_, b) | Tm::CLam(_, b) | Tm::ExtLam(_, b) => {
                Tm::Lam(_, body) => return !super::termmap::keeps_an_annotation(ts, body),
                Tm::Lam(_, it) if given.is_empty() => {
                Tm::Lam(_, under) => Some(under),
                Tm::Let(.., it) if given.is_empty() => todo.push((it, depth + 1, way)),
                Tm::Let(_, _, _, body) => body,
                Tm::Let(_, ty, value, body) => {
                Tm::Let(name, ..) if ts.name_str(name).contains('.') => return false,
                Tm::Let(x, _, value, under)
                Tm::Let(x, ty, value, under) => {
                Tm::Lit(l) if ts.with_lit(l, |lit| lit.bytes.len() <= BYTES_OF_A_LITERAL) => {}
                Tm::Meta(_) => true,
                Tm::PathCon(c, levels) => Some((Referent::Con(c), KernelRef::Con(c), levels)),
                Tm::Pi(_, a, b) => checked(&mut todo, &[a, b]),
                Tm::Proj(whole, _) if self.gives_no_type(whole) => return false,
                Tm::Proj(whole, _) if self.may_compute(whole) => {
                Tm::Proj(whole, label) if self.may_compute(whole) => {
                Tm::Rec(fields) => todo.extend((0..fields.len()).map(|k| {
                Tm::RecordTy(r, _) if fails(Referent::Record(r), Self::has_no_text) => {
                Tm::RecordTy(r, levels) => {
                Tm::RecordTy(record, levels) => (Referent::Record(record), levels),
                Tm::The(_, it) if given.is_empty() => todo.push((it, depth, way)),
                Tm::Type(l) => !ts.get_level(l).params_below(named),
                Tm::Var(_) | Tm::DataTy(..) | Tm::RecordTy(..) | Tm::Elim(..) => return true,
                Tm::Var(_) | Tm::Def(..) | Tm::Elim(..) | Tm::Coe(..) => {
                todo.extend(
                todo.extend(it.sorts.iter().map(|sort| (sort.formation_ty, 0)));
                todo.push((ty, 0));
                true => [Of::AsAName, Of::AChild].iter().any(|of| self.header_says(*of, name)),
                ts.add(Tm::Lam(x.unwrap_or_else(|| ts.name("x")), body))
                ts.add(Tm::Lam(y, body))
                ts.add(Tm::Let(x, ty, value, body))
                unnameable,
                unnameable: if whole { &unnameable } else { &[] },
                use antt_terms::syntax::Tm;
                use antt_text::copy::{Position, Referent, Told};
                variables,
                variables: if whole { &variables } else { &[] },
                ways.iter().for_each(|it| _ = self.written(&it.path()));
                while met < left.len()
                whole,
                {
                {
                {
                |g| self.rec.looked_at(g),
                |k: usize| matches!(at(k), Some(Position::Implicit { name, .. }) if name.instance);
                |todo: &mut Vec<_>, parts: &[TmId]| todo.extend(parts.iter().map(|p| (*p, false)));
                || (!seen.by_the_header_alone && seen.rec.begins_a_path(seen.table, word))
                || (only.iter()).any(|l| Some(&*l.name) == wanted && l.way == [&*l.name])
                || (seen.table.home.ways.has_blocks() && seen.header_says(Of::Declared, name))
                || (supposes && seen.table.supposed().now().has_or_bars(name, false))
                || (supposes && seen.table.supposed().now().has_or_bars(name, false))
                || (supposes && seen.table.supposed().now().has_or_bars(name, true))
                || a_part_among(parts.iter().filter_map(|o| o.spelling()), name)
                || a_part_among(wheres.iter().map(|w| &**w), name)
                || seen.another_is_meant(&at.blocks, name)
                || seen.globals.name_taken(&format!("Prim.{name}"))
                || seen.header_says(Of::InAPattern, name)
                || seen.means_something_of_the_declaration(&at, name)
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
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
                } if indices.is_empty() => {
                })
                })
                })
                })
                }))
                })),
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
            !self.a_line_names(call.shown, room) && self.stays(t, room)
            !self.table.is_an_axiom(*d)
            "P (both (elim n as (λ x. ℕ) [ zero ↦ 0 | suc m ↦ m ]) (‹private lib.Low.seen› n))"
            "P (elim ‹out of reach lib.A.In.PL› {0} (λ x. ℕ) 0 xs)"
            "Path" => self.another_path_is_meant(blocks),
            #[expect(
            && !antt_text::atoms::atoms(name).any(a_word)
            && !antt_text::print::occurs(ts, f, 0)
            && !self.table.the_group_binds(|all| all.by_a_star)
            && !whole.starts_with(&*self.table.home.prefix)
            && (self.def_body_read(d).and_then(|body| body.term()))
            && (self.globals.def(d))
            && (self.table.row_of_definition(call.shown)).is_none_or(|g| {
            && (self.table.row_of_definition(d).map(|g| self.row(g))).is_some_and(|row| {
            && a_word("")
            && args.iter().zip(&wrapper.kept).all(at_its_own)
            && at_any_level
            && at_their_own_levels
            && binds_what_clauses_compile_to(ts, name, elim)
            && found.1.len() == proofs.filter(a_proof).count()
            && let Some(lams) = applies_its_let(ts, under)
            && let Tm::App(f, u) = ts.get(inner)
            && let Tm::ILam(i, line) = ts.get(*family)
            && let Tm::Lam(..) = ts.get(inner)
            && let Tm::Lam(_, b) | Tm::ILam(_, b) | Tm::CLam(_, b) | Tm::LamP(_, b) = ts.get(body)
            && ops.iter().all(|d| globals.def(*d).is_some())
            && proofs.iter().all(|it| globals.data(it.0).is_some())
            && self.cannot_be_written(call.shown)
            && self.stays(t, room);
            && self.table.assumed_as(d.0).is_some()
            && shared <= depth
            && takes();
            && ts.get(u) == Tm::Var(Ix(0))
            &telescope,
            &types,
            (!blank && r.checks(at, t, None)).then_some(())?;
            (*a, written_out) = (meant, true);
            (0..all.len()).map(move |k| (ts.field(all, k).1, (under + k) as u32))
            (0..arity).fold(ts.add(Tm::App(same, at)), |body, _| {
            (0..ls.len()).any(|i| !ts.level_arg(ls, i).params_below(named))
            (arg.bound.iter().rev()).fold(body, |body, (_, x)| {
            (at.opened.iter().flat_map(|o| o.spellings()))
            (body, taken) = (b, taken + 1);
            (call.args.into_iter().zip(told))
            (compiled, body) = (Some((elim, before)), rest);
            (DefBody::Checked(_), _) => true,
            (DefBody::Sealed, Tm::SubTy(_, psi, _)) => {
            (Display::Mute | Display::Long, false) => {
            (given[taken..].iter()).fold(meant, |f, u| ts.add(Tm::App(f, *u)))
            (gl.module.lines_may_give())
            (head, args)
            (head, kept) = (f, kept + 1);
            (inner, _) = self.beneath_its_binders(inner, 1)?;
            (inner, contracted) = (lowered, contracted + 1);
            (lams, inner) = (lams + 1, b);
            (lets.into_iter().rev()).fold(applied, |body, (x, ty, value)| {
            (marked.iter()).try_for_each(|it| self.bind(it, true, &mut met, &mut lets, room));
            (place.where_names.iter().map(|w| &**w))
            (reads && !of_a_block && !self.cannot_be_written(d)).then_some((whole, d))
            (Referent::Con(_), _) | (_, true) => None,
            (room.moved.borrow_mut()).shift(ts, s, (t, 0), lets.len() as u32, spare)
            (seen.passed_in(&mine, item))
            (seen.table.row_of_item(item).is_none() && at_home(name)).then_some(())
            (self.globals.def(*it)).is_some_and(|it| members(&it.name).iter().any(|it| it == of))
            (self.globals.def(d)).is_some_and(|it| {
            (self.prim().is_some_and(|p| p.coerced == d), &args[..])
            (self.table).had_come(antt_terms::globals::ItemRef::Data(c.data))
            (self.table.supposed()).applies((&module, &way.rest), &levels)
            (self.terms(), Vec::new(), Set::new(), Set::new());
            (skeleton.iter().any(Option::is_some)).then(|| skeleton.iter().map(position).collect())
            )
            )
            ))
            );
            )]
            *operator.get_or_init(|| seen.operator_for_paths(&here))
            ..
            ..*kept
            ..Default::default()
            ..Default::default()
            ..Default::default()
            ..self
            ..self
            ..session.with_max_steps(session.max_steps.min(STEPS_OF_A_CLOSED_CALL))
            .and_then(|g| self.row(g).module.shared_with(&place.blocks))
            .and_then(|g| self.row(g).module.shared_with(blocks))
            .and_then(|g| self.row(g).module.shared_with(blocks?))
            .and_then(|whole| self.out_of_reach(whole));
            .any(|k| self.terms().field(fields, k).0 == label && self.field_is_hidden(id, k))
            .at_home(home)
            .at_home(self.table.home.clone());
            .checked_sub(given - taken)
            .collect()
            .contains(&given)
            .filter(theirs)
            .filter(|(position, _)| matches!(position, Position::Implicit { .. }))
            .filter(|_| !self.cannot_be_written(call.shown))
            .filter(|c| data.con(*c).fields.is_empty() && data.con(*c).dims == 0)
            .filter(|it| it.nindices == 0)?;
            .filter(|lacks| *lacks > 0)?;
            .filter(|w| w.contains(antt_text::atoms::HOLE));
            .filter_map(its_type)
            .find(|(of, _)| *of == t)
            .find(|c| !self.has_no_text(antt_text::copy::Referent::Con(*c)))
            .find(|it| it.1 == *passes && self.is_free_at(place, &it.0))
            .flatten();
            .flatten();
            .fold((1 << passed) - 1, |bits, (_, k)| bits | 1 << k)
            .for_each(|d| of(KernelRef::Def(*d), &mut todo));
            .for_texts_of_at_most(crate::report::GOAL_CAP)
            .for_texts_of_at_most(crate::report::GOAL_CAP)
            .get(sort.sort as usize)
            .is_some_and(|g| self.row(g).kind == crate::scope::GlobalKind::Def)
            .is_some_and(|shared| shared != (0, 0));
            .iter()
            .keeping_a_count(self.count(&room))
            .knowing_what_gave_way(Box::new(move |d| seen.gave_way(d)))
            .knowing_what_lies_out_of_reach(Box::new(once_a_name(move |whole| {
            .knowing_where_own_names_begin(Box::new(move |item, whole| {
            .map(|&con| antt_terms::syntax::ConRef {
            .map(|(_, meant)| *meant)
            .map(|it| it.0)
            .map_or(0, |(_, variables)| variables as usize);
            .marking_what_cannot_be_written(Box::new(move |item, whole| {
            .set(self.fell_short.get() || paid.len() > MOST_PAID);
            .set(self.fell_short.get() || steps > MOST_STEPS);
            .sorts
            .then(|| needs - given)
            .then(|| self.own_name_begins(item, whole))
            .then(|| self.own_name_begins(item, whole))
            .then(|| Vec::from_iter(given.iter().map(at.shown)).join(", "));
            .unfolding_what_cannot_be_named(Box::new(move |t| seen.stands_for(t, &room)))
            .unwrap_or((0, 0));
            .unwrap_or_else(std::sync::PoisonError::into_inner);
            .where_names
            .whole_name(item)
            .writing_names(crate::names::written)
            .writing_names(crate::names::written)
            .writing_out_the_cases_that_cannot_be_named(Box::new(move |t| seen.cases_of(t, &cases)))
            // (A `where`-bound function; one of another module has no row. So too `f.@unfolding`, which holds a sealed definition's body.)
            // (a case may be a definition of its own)
            // (a guard: η has given a call all the arguments that it can be given, so this is one that lacks a dimension, a cofibration or a proof)
            // (a line among named blocks may have brought it)
            // (a named block further in may have the name; a type and a block share theirs)
            // (a node that is written writes a byte or more)
            // (A parameter or a definition of the blocks is written by its own name whatever the group binds. Where a nearer binder takes the
            // (a part for which a call was kept is known by its number too: [`Self::call_read`])
            // (a record that has entered is not missed)
            // (a small term is not worth remembering: a pass is through it sooner than its nodes are entered in a table)
            // (A text that stands over fewer variables than the goal, as a kept value does, is not read where all of them are in scope.)
            // (a typed binder's annotation, which is shown on its binder)
            // (All the λs at the head are taken off in one pass: a pass for each would walk what the earlier ones put in again. What that makes may have λs at its
            // (an eliminator that a function was compiled to comes into a term by that function's unfolding, or by that of another
            // (an operator of the blocks' own: a parameter or a definition. Or a label of a record type with no name, whose type binds no implicit argument.
            // (as [`Seen::names_a_part_at`])
            // (asked of a path constructor alone: a point constructor is printed with its fields only)
            // (first what this declaration unfolds by its own line, then what this module or one above it declares, then what the header brings)
            // (it may stand in a block further out than the one that was applied)
            // (no further than 256 arguments, or a long spine would cost its square)
            // (not the constant that antt makes of an `unfold … in`, `x.@unfold-1`, which no text can write either)
            // (one that the module's text does not let it name is written by its whole name, or as a mark if it is private, as every such item is)
            // (One with no row is one that antt made: another module's `where`-bound function, an auxiliary definition. A twin counts as the `abbrev`
            // (One with no row is turned down by the caller's scan. Of a variable's positions nothing is known here: its type may take
            // (so that the answer is listed)
            // (That question says yes with or without what took the word, so that the ways hold no start is a read of its own, [`Of::AsOneItem`],
            // (the arguments are not the blocks' own variables, so none counts as told by a bare name)
            // (the bound above is the same in every run, so the print may be saved; a lower `--step-limit` or any other limit is this run's, so it may not)
            // (the entry of `R.f` lists the record's parameters, the record, and then the field's own telescope)
            // (The header is asked as a pattern reads it: what the group binds somewhere counts too, but for a word that is only a qualifier's first segment. The
            // (the header's list always has `Prim`, the prelude's own qualifier, which hides nothing: an item that is brought under that word does, and a child)
            // (the nearest line stands in blocks around the place, or in none)
            // (the variable does not occur, so nothing is put in for it: the other free variables come down by one)
            // (the very item, and not only its spelling: what is written whole is not brought)
            // (the word, and not the end of a name such as `prelim`)
            // (The λs are the match's own, made for `F ȳ` in the function's text. Where they only apply a definition they are taken off again: `map entry xs`, not `map (λ x. entry x) xs`.)
            // (The λs at the field's head are met by the first of the new variables, in their order. So the field's own binders become those variables as they stand,
            // (what was too large was walked as far as the bound; what this walk has measured before costs nothing)
            // (With no room left, as in the second walk, what is not plain would be turned down: no work is done for it.)
            // an implicit argument too, and an argument of the shorthand may come to stand in its place.)
            // and every index in the body beneath them, bound by one of them or free, grows by the number of new variables that are left: one pass, or none.)
            // function of its `mutual` block, which calls it)
            // head in its turn.)
            // Or a path that a host lends)
            // prelude is open everywhere, and is compiled into antt: no read.)
            // spelling, the copier sees that binder.)
            // TODO: along a written path of modules, and through sets of sets, terms that name two of the step before still double
            // whose body it holds: [`super::twin`].)
            // whose doc lists the causes. Where they hold one, how the header lets its item be written is listed below, which goes by the ways too.)
            [&tells, &|_| false, &|_| false],
            [.., Step::Terms(line)] if may.any(|it| it != least) => listed(line).unwrap_or(least),
            [Step::Let(_, row)] => self.row(GlobalId(row)).module.parameters(),
            _ = antt_text::copy::at_their_bounds(gl.level_bounds, &mut it.0);
            _ = kept.set(found.clone());
            _ => (self.def_read(x)?.ty, Vec::new()),
            _ => 0,
            _ => break,
            _ => copier,
            _ => false,
            _ => false,
            _ => false,
            _ => false,
            _ => false,
            _ => least,
            _ => match self.unfolded(t, room) {
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => of_a_row(item),
            _ => return 0,
            _ => return false,
            _ => return None,
            _ => return None,
            _ => room.copy(ts, declared, declared),
            _ => rowless_at_home(item).and(never_bare),
            _ => self.by_the_mounts(name).into(),
            _ => self.by_the_mounts(whole).into(),
            _ => self.charged(room, |s, _| applied_on_terms(ts, s, meant, &args[taken..]))?,
            _ => self.passed_in(&place.blocks, item),
            _ => true,
            _ => true,
            _ => {
            _ => {}
            _ => {}
            _ if self.short(name) != name && !self.table.home.ways.has_blocks() => {
            again: Box::new(move |copy| {
            all.contains(&symbol)
            all.len() - 1
            all.push((given, around));
            answer
            antt_terms::globals::ItemRef::Def(it) => self.globals.def(it)?.name.strip_prefix(of),
            antt_text::copy::Part::Body => seen.def_body_read(d)?.term(),
            antt_text::copy::Part::DeclaredType => seen.def_read(d).map(|iface| iface.ty),
            antt_text::copy::Referent::Def(d) => self.table.row_of_definition(d),
            antt_text::copy::takes_a_type_at_any_level(self.terms(), d.level_params, d.ty)
            applies_its_let(ts, under).filter(|_| binds_what_clauses_compile_to(ts, name, elim))?;
            args.len(),
            args.reverse();
            args: (0..upto)
            arguments.reverse();
            assumed: place.symbols.clone(),
            at = super::termmap::shift_sparing(ts, s, at, arity - met, spare);
            begins: Box::new(move |walk| {
            binding: Box::new(move |copy, marked, t| self.beneath_lets(copy, marked, t, &binds)),
            blank
            blocks,
            body = beneath;
            body: &|d| self.def_body_read(d)?.term(),
            Box::new(move |t, standing| {
            by_the_header_alone: false,
            by_the_header_alone: true,
            call,
            call.args.clone_from(&kept_alone);
            call.levels,
            call.matched,
            call.shown,
            callers_stack: None,
            callers_stack: Some(stack),
            case = under;
            case = under;
            clause.clone()
            clippy::disallowed_methods,
            computed: t,
            continue;
            copier.for_the_text_of_a_data_declaration(Box::new(move |data| own(data).is_some()));
            copier.knowing_what_lies_out_of_reach(Box::new(move |whole| seen.out_of_reach(whole)));
            copier.unfolding_what_cannot_be_named(Box::new(move |t| seen.stands_for(t, &room)));
            copier.unfolding_what_cannot_be_named(Box::new(move |t| seen.stands_for(t, &room)));
            crate::hash::Set::<TmId>::default(),
            crate::hash::Set::new(),
            crate::report::GOAL_PRINT_CAP
            crate::scope::GlobalKind::Field { record, opened, .. } => {
            depth,
            digests,
            domains.push(domain);
            else {
            Err(met) => {
            Err(met) => {
            Err(met) => {
            fails
            false
            false => copier,
            false => copier,
            false => self.twin_folded(place, node, (scope, depth + under), stays),
            false => t,
            false => ts.add(Tm::Elim(SortRef { sort: of, ..sort }, levels)),
            false => {
            false => {
            fn drop(&mut self) {
            for &(level, ty) in variables {
            for (fields, kinds) in parts {
            for _ in 0..binds {
            for _ in 0..lams {
            for _ in terms {
            for a in shared {
            for i in (0..arity - met).rev() {
            for kind in &con.kinds {
            for o in opened.iter().filter(|o| !o.bound_in_the_group) {
            for w in wanted {
            found |= matches!(ts.get(node), antt_terms::syntax::Tm::Def(d, _) if self.whose_twin(d).is_some());
            given.push(field);
            given.reverse();
            globals,
            globals,
            head = match ts.get(head) {
            head = match ts.get(head) {
            head = match ts.get(head) {
            head = match ts.get(head) {
            home.mounts = Default::default();
            i < levels.len() && ts.level_arg(levels, i) == own
            if !fails {
            if !indices.is_empty() {
            if !matches!(a_type, Some(DataName::Record(_))) {
            if !met.insert((whole, under)) {
            if !met.insert(node) {
            if !met.insert(part) {
            if !met.insert(part) {
            if !plain && room.left.get() == 0 {
            if !read.holds(holder) && !family.iter().any(|member| read.holds(*member)) {
            if !seen.insert((t, depth, lams, lams < way.len())) {
            if !self.numbered_by_antt(d) {
            if args.len() - taken < lams {
            if implicit || self.has_no_text(item) {
            if let Some((item, declaration, given)) = item
            if let Some(size) = small {
            if let Tm::Def(e, at) = node {
            if let Tm::Def(it, _) = ts.get(shared) {
            if met.len() > crate::report::GOAL_PRINT_CAP.min(room.to_measure()?) {
            if met.len() > MOST_LOOKED_AT {
            if o.bound_in_the_group && o.by_an_open() {
            if of_an_item {
            if opens.get() || met.len() > 1 << 14 {
            if room.draw().is_none() {
            if row.kind != crate::scope::GlobalKind::Def {
            if self.numbered_by_antt(e) || self.cannot_be_written(e) {
            if shown || met.len() > most {
            if super::shown_calls::is_an_elimination(ts, t) {
            if whole.is_some() || place.unnameable.is_empty() {
            index
            its.filter(|its| its.tree as usize <= crate::report::GOAL_PRINT_CAP)?;
            its.retain(|(o, name, _)| match &o.head {
            KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d)
            KernelRef::Record(r) if declared.insert((2, r.0)) => {
            KernelRef::Sort(SortRef { data, .. }) | KernelRef::Con(ConRef { data, .. })
            known.borrow_mut().insert(name.to_string(), answer.clone());
            known: &room.known.borrow(),
            lacks += 1;
            left: &room.trees,
            let (before, mut rest) = (taken, under);
            let (head, args) = spine_of(ts, part);
            let (head, given) = spine_of(ts, t);
            let (head, mut args) = spine_of(ts, t);
            let (item, levels) = match it {
            let (its, visited) =
            let (levels, terms) = (it.0.len() as u32, it.1.len() as u32);
            let (levels, terms) = so_far.unwrap_or_else(|| {
            let (meant, looked_through) = self.stands_for_within(t, room)?;
            let (mut at, mut met) = (field, 0);
            let (mut f, mut left, mut lets) = (f, given.to_vec(), Vec::new());
            let (mut head, mut args) = (t, Vec::new());
            let (mut head, mut arguments) = (whole, Vec::new());
            let (mut parts, mut only_symbols) = (vec![phi], true);
            let (mut work, mut met) = (vec![(t, 0)], crate::hash::Set::<_>::default());
            let (named, given) = spine(*a);
            let (of_an_item, parts) = loop {
            let (of_the_call, used) = (free(kept.call), free(kept.computed));
            let (shared, given) = spine_of(ts, case);
            let (Some(levels), Some(terms)) =
            let (ts, mut body, mut terms) = (self.terms(), self.def_body_read(d)?.term()?, 0);
            let (value, plain) = self.unfolded(of, room)?;
            let a = self.twins_folded_beneath(place, a, (scope, depth), stays);
            let a_type = self.table.lookup_data(self.globals, whole);
            let all = assumed.with_what_they_entail(|s, below| {
            let answer = ask(name);
            let applied = left.iter().fold(f, |f, a| ts.add(Tm::App(f, *a)));
            let at = (0..at.len()).map(|k| ts.level_arg(at, k));
            let at = r.holding(&[]);
            let at = |k: usize| telescope.as_deref().and_then(|it| it.get(k));
            let beneath = |t| match ts.get(t) {
            let binds = con.kinds.len() + con.kinds.iter().filter(|kind| recursive(kind)).count();
            let blank = seen.gives_a_proof(d, &assumed).is_some();
            let body = match row.kernel {
            let body = super::termmap::at_levels(ts, s, body, &at);
            let body = super::termmap::at_levels(ts, s, body, &at);
            let body = super::termmap::map_vars_with(ts, s, arg.body, 0, false, renumbered);
            let body = with_its_eliminators_put_in(ts, s, body);
            let brings = |start: &&antt_text::show::Start| !start.module && *start.text == *word;
            let brought = !std::ptr::eq(self.written(&def.name), &*def.name);
            let c = ConRef {
            let call = args.iter().fold(held, |f, a| ts.add(Tm::App(f, *a)));
            let call = super::shown_calls::Read::of_a_written_call(ts, kept)?;
            let case = parameters + d.nsorts() + k;
            let checked =
            let chosen = |p: usize| !kept(&(p as u32));
            let coe = ts.add(Tm::Coe(*r, *s, ts.add(Tm::Bind(i, line)), *x));
            let component = (0..fields.len())
            let con = data.cons.iter().find(|it| it.method_index as usize == k)?;
            let context = Context {
            let context = super::shown_calls::Context {
            let crate::scope::GlobalKind::Field { record, .. } = field.kind else {
            let data = self.data_read(c.data)?;
            let data = self.data_read(of.data)?;
            let def = self.globals.def(d)?;
            let fails = !room.plain.borrow().contains(&item) && test(self, item);
            let field = self.row(field);
            let fields = || (fields.get_or_init(|| seen.fields_in_view(over, &variables))).clone();
            let for_the_copier = |implicit| antt_text::copy::Opened {
            let g = self.table.row_of_definition(d).filter(|_| unfolds)?;
            let given = match compiled {
            let has = |name: &str| seen.header_says(Of::InABlock, name);
            let head = match &o.head {
            let home = super::at_home(&def.name, row.name, own_prefix);
            let implicit = telescopes(item).is_some_and(|fields| {
            let item = antt_text::copy::Referent::Con(c);
            let item = match ts.get(head) {
            let k = before.checked_sub(data.params.len() + data.sorts.len())?;
            let KernelRef::Def(d) = self.row(GlobalId(line)).kernel else {
            let KernelRef::Record(id) = self.row(record).kernel else {
            let lams = way.iter().filter(|it| it.is_ok()).count();
            let lent = over.items().data(data)?;
            let levels = Vec::from_iter((0..levels.len()).map(|k| ts.level_arg(levels, k)));
            let line = match step {
            let looked_up =
            let lowered = match lowered {
            let lowered = super::termmap::outside_a_task(self.stack(), |s| {
            let meant = (self.as_a_field(d, levels, &args, room))
            let meant = self.body_applied(d, levels, &given, room)?;
            let meant = self.charged(room, |s, _| applied_on_terms(ts, s, component, &args))?;
            let meant = super::termmap::instantiate_sparing(ts, s, body, &given[..taken], spare);
            let members = |it: &str| antt_text::names::symbol_members(it);
            let most = room.to_measure()?.min(crate::report::GOAL_PRINT_CAP);
            let moved = &mut room.moved.borrow_mut();
            let moved = args
            let moved = terms
            let mut args = Vec::new();
            let mut before = 0_usize;
            let mut body = args[case];
            let mut body = body.ok_or(line)?;
            let mut free = |t| known.of(self.terms(), t, u32::MAX).0;
            let mut given = Vec::new();
            let mut its = Vec::new();
            let mut same = elim;
            let mut used = Vec::from_iter(its.into_iter().filter_map(told));
            let name = match item {
            let name = ts.name(match own {
            let of_a_block = (self.table.row_in_a_block(KernelRef::Def(d)))
            let only = self.lends(id, k);
            let over: Vec<TmId> = (args[..d.nparams()].iter().chain(&met[..k]))
            let own = antt_text::copy::own_level(&place.level_bounds, i as u32);
            let own = field
            let own = segments(whole).rev().find_map(|it| match it {
            let own = |p: u32| ts.add(Tm::Var(Ix(depth - 1 - p)));
            let passed_on = self.passed_on_here(whole, name);
            let past = super::termmap::outside_a_task(self.stack(), |s| {
            let path = passed_on.as_deref().unwrap_or(path);
            let position = |x: &Option<ImplicitBinder>| match x {
            let proofs = (0..).zip(*fields).filter(|(_, f)| **f == Field::Proof);
            let put_in = super::termmap::subst0(ts, s, body, value);
            let reads = self.in_operator_form_at(place, &whole, self.written(&whole));
            let recursive = |kind: &FieldKind| matches!(kind, FieldKind::Rec { .. });
            let renumbered = &mut |_: &mut _, under: u32, i: Ix| {
            let room = (&*stuck, standing);
            let row = self.row(g);
            let row = self.row(line);
            let shown = match ts.get(part) {
            let small = super::termmap::size_at_most(self.terms(), *t, WORTH_REMEMBERING.min(most));
            let small = |it: &&[Level]| it.iter().all(Level::is_small);
            let Some(field) = o.field else {
            let Some(g) = &seen.table.row_of_item(item) else {
            let Some(part) = as_a_tree.pop() else { break };
            let Some(room) = room.filter(|_| self.cannot_be_written(call.shown)) else {
            let Some(start) = home.ways.starts().find(brings) else {
            let stays = |node| stays(node) || here.written.iter().any(|kept| kept.computed == node);
            let takes = (row.level_names.len(), row.module.parameters() as usize);
            let telescope = (self.telescopes_read())(Referent::Def(call.shown));
            let Tm::Def(_, at) = ts.get(at_levels(ts, s, body, levels)) else {
            let Tm::Def(d, levels) = ts.get(named) else {
            let Tm::Elim(of, _) = ts.get(head) else {
            let Tm::ExtLam(_, under) = ts.get(case) else {
            let Tm::Lam(_, under) = ts.get(case) else {
            let Tm::Pi(_, domain, codomain) = ts.get(rest) else {
            let Tm::Rec(fields) = ts.get(value) else {
            let told = |(o, name, passes): Its<'_>| {
            let under = super::termmap::past_the_annotation(ts, s, under).unwrap_or(under);
            let unfolds = self.equals_its_body(d, assumed);
            let unused = of_the_call.into_iter().filter(move |i| !used.contains(i));
            let value = r.eval(at, t);
            let whole = format!("{}{name}", prefix.as_deref().unwrap_or_default());
            let whole = self.def_read(d)?.name.clone();
            let whole = self.globals.def(*d).map_or("", |def| &*def.name);
            let whole = standing.context == over as usize;
            let y = ts.name("y");
            lets.push((it.clone(), ty, value));
            level_params: d.level_params,
            levels: (0..levels.len()).map(|i| ts.level_arg(levels, i)).collect(),
            look(before);
            look(given.len() + data.cons.len());
            loop {
            loop {
            match a_type {
            match item {
            match kind {
            match past {
            match ts.get(head) {
            match ts.get(head) {
            match ts.get(part) {
            match ts.get(t) {
            matched: usize::MAX,
            matches!(text[..at].chars().next_back(), None | Some(' ' | '(' | '⟨'))
            moved.collect()
            moved.collect::<Vec<_>>()
            moved.shift(self.terms(), s, (kept.call, under), lets, spare)
            name: &d.name,
            names.extend(used(item).into_iter().map(|it| super::ByALine {
            None
            None => (String::new(), whole.to_string()),
            None => after.split(' ').next().unwrap_or(""),
            None => self.at_its_arguments(body, levels, &args, room),
            None => self.eta_contracted(body)?,
            None => Some(0),
            None::<()>
            o.name == name && matches!(o.head, crate::scope::OpenedFrom::UsedBehind(_))
            Ok(datum) => datum?,
            Ok(None) => {
            Ok(None) if inside => {
            Ok(None) if inside => {
            Ok(Some(answer)) => Some(answer),
            Ok(term) => Some(self.eta_contracted(term).unwrap_or(term)),
            only.is_empty()
            only_symbols
            opened: place.opened.clone(),
            OpenedFrom::Used(it, _) => *it == g,
            OpenedFrom::UsedBehind(all) => all.paths.binary_search_by_key(&g, |it| it.0).is_ok(),
            out.extend(proofs.map(|(k, _)| (sort.data, con, k)));
            own.into()
            parts.into_iter().flatten().collect::<Vec<_>>(),
            plain &= self.may_stand_in_a_plain_shorthand(part);
            plain.push(matches!(ts.get(rest), Tm::Lam(..)));
            public: false,
            read => read,
            read => read,
            read: place.read.clone(),
            reason = "no read holds it: a kept goal may keep a line that has gone stale"
            rec,
            rec,
            record,
            Referent::Con(c) => own(c.data).map(|d| (d.level_params, d.params.len() as u32)),
            Referent::Con(c) => row(KernelRef::Con(c)),
            Referent::Con(c) => {
            Referent::Con(c) if own(c.data).is_some() => {
            Referent::ConOfParameters(c) if let Some(d) = own(c.data) => {
            Referent::Def(d) => self.globals.def(d).map(|d| &d.name),
            Referent::Def(d) => {
            Referent::Record(r) => row(KernelRef::Record(r)),
            Referent::Record(r) => self.globals.record(r).map(|r| &r.name),
            Referent::Sort(s) => row(KernelRef::Sort(s)),
            Referent::Sort(s) => {
            Referent::Sort(s) if own(s.data).is_some() => Some(blocks),
            Referent::Sort(s) if own(s.data).is_some() => {
            Referent::Variable(_) | Referent::Field(..) | Referent::ConOfParameters(_) => None,
            rest = b;
            rest = codomain;
            rest = of;
            rest = Some(codomain);
            return !self.by_the_header_alone;
            return (!unfolded(&call)).then_some(call);
            return (ops.clone(), proofs.clone());
            return copier;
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
            return self.field_is_hidden(record, k as usize);
            return self.unfolded(call, room);
            return Some(());
            return Some((0..upto).fold(mention, |call, p| ts.add(Tm::App(call, own(p)))));
            return Some((call, true));
            return Some((d, Vec::new()));
            return Some((meant, false));
            return Some((meant?, true));
            return Some((more.iter().fold(coe, |f, a| ts.add(Tm::App(f, *a))), true));
            return Some((needs - 1, applied));
            return Some(*kept);
            return Some(0);
            return Some(antt_text::show::Spelling::OutOfReach([].into()));
            return Some(t);
            return synthesizes_by_its_head(ts, meant).then_some((meant, plain));
            return true;
            return true;
            return true;
            return true;
            return true;
            return Vec::new();
            room.draw()?;
            room.draw()?;
            room.fell_short.set(true);
            room.left.set(left);
            room.left.set(room.left.get().saturating_sub(1));
            room.left.set(room.whole.get());
            room.measured(1 + way.len());
            room.measured(1);
            room.measured(visited);
            room.most_with_lets.set(Some(most));
            room.named.borrow_mut().insert(d);
            room.step()?;
            room.tried.set(room.tried.get() || looked_through);
            row => row.is_none_or(|row| row.kind == GlobalKind::Lifted) && lifted_out(whole),
            seen.cases_of(t, &cases)
            seen.cases_of(t, &cases)
            seen.globals.data(data).is_none().then_some(lent)
            seen.header_says(Of::BeginsAPath, word)
            seen.hides_a_library(&at, name)
            seen.is_no_value_before_a_dot(&at, name)
            seen.names_a_part_of_an_operator(name)
            seen.own_name_begins(item, whole)
            seen.private_elsewhere(item, whole)
            seen.row(g);
            seen.shown_call(t, &symbols, &read, &written, room, (context, &blocks))
            seen.table.supposed().now().left_blank |= blank && written;
            seen.twins_folded(&here, t, standing, &stays)
            seen.twins_folded(&place, t, standing, stays)
            seen.twins_folded(&place, t, standing, stays)
            self.charged(room, |s, spare| {
            self.choose_from_the_context(&mut call, context, None);
            self.con_shares_its_name(*c);
            self.def_body_read(*holder);
            self.def_body_read(d);
            self.def_body_read(holder);
            self.felt(&met);
            self.header_says(Of::AFixity, &format!("{whole} {fixity:?}"));
            self.is_an_axiom(d);
            self.left.get(),
            self.left.set(before.0);
            self.limit_felt(super::error::Limit::Stack);
            self.limit_felt(super::error::Limit::Stack);
            self.limit_felt(super::error::Limit::Stack);
            self.limit_felt(super::error::Limit::Stack);
            self.limit_felt(super::error::Limit::Stack);
            self.limit_felt(super::error::Limit::Stack);
            self.limit_felt(super::error::Limit::Stack);
            self.means_something_of_the_declaration(place, name)
            self.paid.borrow().len(),
            self.paid.borrow_mut().truncate(before.1);
            self.passed_in(&place.blocks, Referent::Def(**d))
            self.printed(meant);
            self.printed(ty);
            self.rec.looked_at(row);
            self.row(*g)
            self.stay.borrow().len(),
            self.stay.borrow_mut().truncate(before.2);
            self.table.refused_bodies().contains(&whole)
            self.table.supposed().now().takes(path)
            self.writes_none_that_cannot_be_named(place, h, args, &chosen, depth)
            self.written(&start.node);
            short: 0,
            shown: h,
            shown_whole: true,
            so_far = Some((at.collect(), given));
            Some(
            Some((home, own)) => (home.trim_end_matches('.').to_string(), own.to_string()),
            Some(_) => body,
            Some(antt_text::show::Spelling::OutOfReach(ways)) => {
            Some(antt_text::show::Spelling::Through(path))
            Some(antt_text::show::Spelling::Through(path)) => _ = self.written(path),
            Some(antt_text::show::Spelling::Through(path)) => self.by_the_mounts(&path).into(),
            Some(antt_text::show::Step::Terms(line)) => {
            Some(end) => &after[..'‹'.len_utf8() + end + '›'.len_utf8()],
            Some(for_the_copier(
            Some(lacks) => {
            Some(match (def.body, home, brought) {
            Some(meant)
            Some(r.quote_in(Q::new(0), value, Unfolding::Everything))
            Some(row) if row.kind == GlobalKind::Def => self.is_kept_from_here(d, whole, &row),
            Some(those) => those.then_some(takes),
            Some(ts.add(Tm::App(f, arg.filter(|arg| arg.beneath == 0)?.body)))
            Some(with_its_eliminators_put_in(ts, s, put_in))
            Spelling::Behind(_, from) => own.is_some_and(|own| own > from),
            Spelling::ByName | Spelling::Whole => true,
            stack: self.stack(),
            stands: Box::new(move |copy| {
            start.node.clone()
            super::own_item_named(seen, name)
            super::termmap::at_levels(ts, s, declared, levels)
            super::termmap::instantiate_sparing(ts, s, body, &given, spare)
            super::termmap::subst0(ts, s, under, *u)
            t = match ts.get(head) {
            t = match ts.get(t) {
            table,
            telescopes(item)
            Tm::App(f, _) | Tm::Proj(f, _) => f,
            Tm::App(f, a) if lacks_it(a) => f,
            Tm::Con(c, _) => Referent::Con(c),
            Tm::Con(c, _) | Tm::PathCon(c, _) => Referent::Con(c),
            Tm::Con(c, _) | Tm::PathCon(c, _) => self.globals.data(c.data).is_some(),
            Tm::Con(c, fields) if applied_to.is_empty() => {
            Tm::DataTy(s, _) => Referent::Sort(s),
            Tm::DataTy(s, _) => Referent::Sort(s),
            Tm::DataTy(s, _) | Tm::Elim(s, _) => self.globals.data(s.data).is_some(),
            Tm::DataTy(x, _) => Some(self.data_read(x.data)?.sorts[x.sort as usize].formation_ty),
            Tm::Def(d, _) => Referent::Def(d),
            Tm::Def(d, _) => self.table.row_of_definition(d).is_some_and(|g| {
            Tm::Def(d, _) => Some(self.def_read(d)?.ty),
            Tm::Def(d, _) if self.can_be_written_here(d) => Referent::Def(d),
            Tm::Def(d, _) | Tm::CofSym(d) => self.globals.def(d).is_some(),
            Tm::Def(named, _) => (self.table)
            Tm::Elim(..) | Tm::Let(..) | Tm::ExtLam(..) | Tm::Ext(..) | Tm::Bind(..) => false,
            Tm::Elim(..) | Tm::Rec(..) | Tm::Let(..) | Tm::ExtLam(..)
            Tm::ExtApp(parts) => ts.arg(parts, 0),
            Tm::ExtApp(run) if (1..run.len()).all(|k| lacks_it(ts.arg(run, k))) => ts.arg(run, 0),
            Tm::ExtApp(run) if self.is_headed_by_a_name_no_text_writes(ts.arg(run, 0)) => {
            Tm::Lam(..) | Tm::ILam(..) | Tm::CLam(..) | Tm::LamP(..) | Tm::ExtLam(..) | Tm::Rec(..)
            Tm::Let(..) if super::termmap::keeps_an_annotation(ts, part) => true,
            Tm::Let(..) if taken < args.len() => self.at_by_beta(meant, &args[taken..], room)?,
            Tm::PathCon(c, _) => (c, applied_to.get(d.nparams()..)?.to_vec()),
            Tm::Proj(whole, _) => whole,
            Tm::Proj(whole, _) if self.is_headed_by_a_name_no_text_writes(whole) => (t, false),
            Tm::RecordTy(r, _) => Referent::Record(r),
            Tm::RecordTy(r, _) => Referent::Record(r),
            Tm::RecordTy(r, _) => self.globals.record(r).is_some(),
            Tm::RecordTy(r, _) => Some(self.record_read(r)?.formation_ty),
            Tm::SubTy(a, ..) => room.copy(ts, declared, a),
            Tm::SubTy(ty, face, _) => (ty, super::symbols_of(ts, face)?),
            Tm::Var(Ix(i)) => list.iter().any(|(level, _)| level + 1 + i == depth),
            Tm::Var(Ix(i)) if i == binders => return Some(lams),
            todo.extend(arguments.into_iter().map(|it| (it, under)));
            true => copier,
            true => copier.knowing_what_lines_pass(self.used_at(place)),
            true => elim,
            true => self.twins_folded_beneath(place, t, at, &stays),
            true => Some(node),
            true => Vec::new(),
            true => {
            ts,
            ts, stack, call, declared, binders, context, natives, &constant,
            ts.add(Tm::App(call, a))
            ts.add(Tm::Let(name, *ty, *value, body))
            ts.each_child(part, &mut |child| as_a_tree.push(child));
            ts.each_child(part, &mut |child| todo.push(child));
            ts.each_child(part, &mut |child| todo.push(child));
            ts.each_child(part, &mut |child| todo.push(child));
            ts.for_each_reachable(body(part).as_slice(), |_, node| match node {
            ts.get(head),
            ts.get(head),
            ts.push_children_under(head, under, &mut todo);
            ts.push_children_under(node, 0, &mut work);
            ty: &declared,
            ty: d.ty,
            type Its<'o> = (
            types.push(domain);
            undecided.into_iter().any(|k| !looked_up(k))
            untried: place.untried,
            unused.filter_map(|i| Some(kept.depth.checked_sub(1 + i)? as usize))
            use antt_text::copy::{Position, Referent};
            used
            used.sort_by(|a, b| {
            vec![(body, 0, Vec::<Result<u32, _>>::new())],
            while let (Tm::App(f, _), ..256) = (ts.get(head), before) {
            while let Some((t, i)) = work.pop().filter(|_| look(1)) {
            while let Some(phi) = parts.pop() {
            while let Tm::App(f, u) = ts.get(body) {
            while let Tm::App(f, u) = ts.get(head) {
            while let Tm::App(f, x) = ts.get(head) {
            while met < arity
            whole = (call.args.iter())
            {
            {
            {
            {
            {
            |(a, p): (&TmId, &u32)| matches!(ts.get(*a), Tm::Var(Ix(i)) if i + 1 + *p == depth);
            || !all
            || !self.equals_its_body(d, &room.assumed)
            || !self.equals_its_body(f, assumed)
            || !self.is_a_written_definition(f)
            || (place.opened.iter().flat_map(|o| o.spellings())).any(|it| it == name)
            || (self.data_read(c.data)).is_some_and(|d| self.shares_with_the_header(&d.con(c).name))
            || (self.table).named_by_a_row_that_is_private_elsewhere(
            || (self.table.home.ways.has_blocks() && self.header_says(Of::Declared, name))
            || a_part_among(place.opened.iter().filter_map(|o| o.spelling()), name)
            || a_part_among(place.where_names.iter().map(|w| &**w), name)
            || args.len() != (0..upto).filter(kept).count()
            || args.len() < proofs.len()
            || crate::tactic::is_the_preludes(name)
            || left_out
            || match name == crate::session::PRIM_MODULE_NAME {
            || own.iter().enumerate().any(elsewhere)
            || place.declared.iter().any(|d| **d == *name)
            || place.opened.iter().any(a_module)
            || place.where_names.iter().any(|w| **w == *name)
            || self.cannot_be_written(f)
            || self.cannot_be_written(h)
            || self.header_says(Of::AModule, name)
            || self.is_out_of_reach(item)
            || self.the_prelude_has(name)
            || self.would_be_marked_out_of_reach(d, whole)
            || super::own_item_named(*self, name)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            })
            })
            })
            })
            })
            })
            }) as _
            }))
            }))
            })))
            }));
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
            });
            });
            });
            });
            });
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
        !(explicit
        !made_by_antt
        !name.is_empty() && !name.starts_with('(') && after[name.len()..].starts_with(" {")
        !opens.get()
        !self.is_at_the_home_of(id, record)
        !self.numbered_by_antt(d) && !self.cannot_be_written(d)
        !self.the_group_binds(first) && !declared.any(|name| **name == *first)
        !undecided.is_empty() && {
        #[cfg(test)]
        #[cfg(test)]
        #[cfg(test)]
        #[cfg(test)]
        #[expect(
        #[expect(clippy::disallowed_methods, reason = "listed on the next line")]
        && !text.ends_with(antt_text::print::CUT_MARKER)
        && !text.match_indices("elim ").any(|(at, word)| {
        &(ref named, unfolds, ref told): &super::NamedBare,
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
        &self.table.home.prefix
        &self.table.parts_of_the_goal
        'a: 'n,
        'a: 'n,
        'a: 'r,
        'a: 'r,
        'a: 'r,
        'a: 'r,
        'a: 'r,
        'a: 'r,
        'a: 'r,
        'a: 'r,
        (!(self.is_an_axiom(id) || self.table.is_an_axiom(id.0))).then_some(name)
        (!lacks_an_implicit && !unfolded(&call)).then_some(call)
        (!row.private && of_the_body).then_some(())?;
        (!self.table.home.prefix.is_empty()).then_some(())?;
        (0..args.len()).all(|p| !unnamed(p) || matches!(told[p], Some((_, true))))
        (0..fields.len())
        (all.iter().flat_map(|all| all.iter()).filter(had))
        (all.map(|path| format!("{}{path}{name}", home.prefix))).find(|it| self.name_taken(it))
        (blocks, bounds, depth): (&super::ModulePrefix, &antt_text::copy::LevelBounds, u32),
        (call.args.into_iter().try_fold(head, applied))
        (d, whole): (DefId, &str),
        (d.elim_shared()..needs)
        (depth == kept.depth + lets).then_some(())?;
        (gl, passes): (&Row<'_>, &crate::ast::Passes),
        (home.ways_to(whole, own), own)
        (inside, context): (bool, Option<super::shown_calls::Context<'_>>),
        (item, whole): (antt_text::copy::Referent, &str),
        (its.cons.iter())
        (known && in_view).then_some(())?;
        (left > 0).then_some(left)
        (mut context, blocks): (super::shown_calls::Context<'_>, &super::ModulePrefix),
        (named.iter().copied().filter(shares)).for_each(|g| of(self.row(g).kernel, &mut todo));
        (names.into_iter().map(|it| it.name)).find(|it| self.is_free_at(place, it))
        (of_the_header.chain(late.map(|it| (it.name, it.passes))))
        (paid.len() <= MOST_PAID).then_some(())
        (place.declared.iter().chain(place.where_names.iter())).any(|d| **d == *name)
        (place.named_bare.as_deref()).is_some_and(|it| self.keep_to_the_blocks(place, it))
        (plain.iter().rev().take(lacks).all(|plain| *plain)).then_some(lacks)
        (room, standing): (&Unfolded, antt_text::copy::Standing),
        (room.bound.borrow().iter()).any(|((e, its), _)| *e == d && its.iter().cloned().eq(at()))
        (room.left).set(room.most_with_lets.get().unwrap_or(room.whole.get()));
        (row.private && self.table.keeps_from_here(whole, row.name, row.kind))
        (row.unfoldable || !shut.iter().any(its_own)).then_some(())?;
        (scope, depth): (u32, u32),
        (scope, depth): (u32, u32),
        (self.callers_stack).unwrap_or_else(|| self.globals.limits().stack)
        (self.equals_its_body(x, &room.assumed)).then_some(())?;
        (self.every_derived()).filter_map(move |s| Some((s, globals.data(s.sort.data)?)))
        (self.field_row(id, k as u32)).map_or(&[], |field| self.row(field).lends)
        (self.globals).lookup(super::twin::wrapper_name(&self.globals.def(d)?.name)?)
        (self.globals.def(d)).map_or_else(|| format!("<def #{}>", d.0), |def| def.name.to_string())
        (self.globals.def(id)).filter(|it| antt_text::names::names_a_form(&it.name))?;
        (self.out_of_reach(&path).is_none()).then(|| self.by_the_mounts(&path).into_owned())
        (self.table).gave_way(self.globals, d, |data| _ = self.data_read(data))
        (self.table).listed_by_now(*self.table.field((record, k))?)
        (self.table).own_name_begins(self.globals, item, whole, |g| self.rec.looked_at(g))
        (self.table).passed_on_by(&self.table.as_asked(self.globals, whole))
        (self.table).the_group_binds(|all| all.names.contains(name) || all.labels.contains(name))
        (self.table).with_the_watch_set_aside(|| work(Seen { rec, ..self }))
        (self.table, self.globals, self.rec)
        (self.table.all_assumed()).any(|(d, (prefix, _))| {
        (self.table.assumed_as(id.0)).is_some_and(|(prefix, name)| {
        (self.table.heads?)(&self.globals.def(h)?.name).then_some(())?;
        (self.table.row_of_definition(d))
        (self.table.row_of_definition(d)).is_some_and(|g| self.row(g).pattern)
        (self.table.row_of_definition(id)).is_some_and(|g| self.row(g).axiom)
        (self.table.row_of_item(item)).inspect(|g| _ = self.row(*g))
        (self.whole_name(item)).is_some_and(|whole| self.private_elsewhere(item, whole))
        (steps <= MOST_STEPS).then_some(())
        (telescope.iter().flat_map(|it| it.iter()).zip(0..64))
        (under, lams) = (b, lams + 1);
        (wrapper.twin == d).then(|| (h, lacks.collect()))
        (written != name && written != antt_text::names::bare(name)).then_some(whole)
        )
        ) || self.is_headed_by_a_name_no_text_writes(head)
        ));
        ));
        );
        );
        );
        );
        );
        );
        );
        )]
        *room.bound.borrow_mut() = bound.collect();
        .collect()
        .filter_map(|(_, ext)| ext.scalar())
        .flat_map(|scalar| scalar.ops().iter().filter_map(|op| globals.lookup(op)))
        .is_some_and(|g| self.row(g).instance);
        // (`set`: beneath a path or `Id`, where being a set is enough)
        // (`taken` of the arguments go to `p̄`; the rest, if there are more than `p̄`, to `r̄`)
        // (`unfolded`, below, may come back here)
        // (A call that is short of its last arguments is written so only if all of those are explicit: antt would fill an implicit one in.)
        // (a component of what such a definition gives, `(pf n).0 m`, and what it gives at a dimension, `lp i`, are for [`Self::comes_to`] as they stand)
        // (a definition that antt made and numbered, wherever it stands: no reader can write its name)
        // (a field of another type of a `mutual` block is eliminated by that type's eliminator, at the same motives and cases)
        // (A field of what stands for a record value, applied: `(ops T).op U`. The printer takes a field's component by itself only where the field is
        // (a first copy that `antt check` shows whole does not give way to one that it cuts)
        // (a form of the signature, or one inside it, may have any type)
        // (a function by clauses that is given fewer arguments than its clauses take, `map localTy xs`, is unfolded under the λs that η gives)
        // (A function whose name cannot be written here is shown unfolded: its eliminator stays, if that can be written. Else the call,
        // (a host may pass a parameter without its bound)
        // (a join that is too large is refused where the levels are used)
        // (a line that brought an instance would add a candidate to every look-up)
        // (a mark is short and says what it is: it gives way only to what passes this look-through)
        // (a mention of a sealed definition is a reference like any other: spec §4.14, "A mention")
        // (a nearer name that is spelled `bare` has its parts too)
        // (a sealed constant has the type `A [ψ ↦ u]`)
        // (a sealed definition, where it unfolds, is what holds its body)
        // (a text with no module's name has no place to be shown from)
        // (a text with no module's name is held to the plain printer)
        // (A type that ends in a name for a function type, `List Val → ℕ → W 𝓤 Val`, is not looked behind. The arguments that fall inside the name have their types in
        // (a variable that no text can name is not chosen for a blank)
        // (after the count: it walks what stands beneath the λs once for each of them)
        // (all or none: `λ x. Op x x` for `λ x y. Op x x y` would be no shorter to read)
        // (Also where the group binds the word somewhere: outside that binder the header's item is meant, and under it the copier sees the variable.)
        // (an operator's fixity is known under its own name alone)
        // (and of a definition that is derived for a data type, on how many parameters the type's declaration has)
        // (another module's item has no shorter name that could be taken for it at the blocks' variables)
        // (as a tree: equal nodes of an admitted body are one, and each is written out)
        // (asked anew for each copier, whose reads it is)
        // (asking notes a look at the row, so only where a variable that no text can name is on offer)
        // (at the blocks' own levels too: at others the variables that the twin lacks would not have their types)
        // (both questions are listed with their answers, as for a variable's display name)
        // (each answer is listed as read: an interface, or a body)
        // (each with whether antt synthesizes a type there)
        // (from the innermost λ out: its variable is the last argument, and stands nowhere else)
        // (how many λs stand at the head, and what stands beneath them)
        // (in a goal's room alone: a message is cut in the middle of a long term, and the `let`s would be all that is left to read)
        // (it calls itself, once for each field that stands before an applied field, and once for a sealed definition)
        // (kept calls nest: `known` keeps the free indices of the parts, so that most of them are not walked again)
        // (looked at again: a body that has come since is the one that was hashed)
        // (looked at again: a body that has come since is the one that was hashed)
        // (more than any spine gives, so the bare name never stands for it: `Copier::inside_blocks`)
        // (no module is set while antt's built-in texts are checked)
        // (no module is set while antt's built-in texts are checked)
        // (no module is set while antt's built-in texts are checked)
        // (no variable and no field is on offer: the types of the text's variables are not known)
        // (one count for all that is shown unfolded in one printed term, be it a name or a stuck eliminator)
        // (Out of stack: the blanks stay. Which of the two is shown then hangs on how much stack was left, so this goal goes into no record.)
        // (Out of stack: the eliminator is shown as it is. Which of the two is shown then hangs on how much stack was left: no record.)
        // (scopes: each has its variable's value with that value's scope, if known, and its parent; 0 is the empty scope, its own parent)
        // (so too `f.@unfolding`, which holds a sealed definition's body)
        // (the `coe` that a tactic wrote under a name, which takes no room)
        // (The arguments that are left over go beneath a `let` ([`Self::at_by_beta`]), or into a λ that they meet.)
        // (the bodies name items that `t` does not)
        // (the eliminator's levels are the declaration's, and then the motives')
        // (the kernel's λ has no mark for an implicit position: the row has)
        // (the last that may be looked at: the room has given out)
        // (the path may begin in a library that is mounted)
        // (The scan also bounds the work: what any other body comes to is counted as a tree, below.)
        // (the twin of an `abbrev` of this module has no row)
        // (the value of a `let` of the last walk has a first walk's room)
        // (this and [`Self::can_be_written`] call each other, once for each name that stands within another's body)
        // (this and [`Self::twins_folded_beneath`] call each other, once for each twin that stands in an argument of another)
        // (under no module's name a copy is what the plain printer prints, as for [`Self::stands_for`])
        // (up to the last position that the twin lacks; what comes after it stands in the spine as it is written, for both)
        // (Variables that a text can name come first: a choice that holds among them is not given up for one that reaches a variable no text can name.)
        // (what is printed of `r.f` hangs on the declaration of the record too: which fields it has, and of what types)
        // (What the arguments make when they are put in is contracted: `fst p = p.0` at `(b, b)` is `b`. What is left at the head after that, a path's λ
        // (what the budget does not reach stays as it is)
        // (which of `r̄` are plain λs: η gives no other)
        // (which of an item's positions are implicit, and how each is determined, is read off its row: the look is noted)
        // (with a blank that nothing decides the call does not paste, and the eliminator does)
        // (with how many binders lie around, and the way there: the level of a λ, or a label)
        // `Y.rec_below P (elim …)` for the value: [`applies_its_let`], [`binds_what_clauses_compile_to`].) Such a `let` is put in; any other is printed as it stands.
        // A function by clauses is `λ p̄. let f.@elim = elim … in λ r̄. f.@elim ā`: the variable of the `let` stands once, at the head. (Or `(f.@elim ā).k b̄`, or with
        // a mark that is left is no hindrance
        // A PLAIN SHORTHAND: no elimination, binders by λ and Π alone, no name that antt made, at most [`SHORTHAND_NODES`] nodes.
        // a text with no mark may be as long as the record holds; one with a mark only as long as `antt check` shows whole
        // not applied, `antt_text::copy`'s `component_meant`.)
        // or a record value that is applied or projected, is something for which antt synthesizes no type.)
        // the constructor, and what it is applied to after the parameters: its fields, and a path constructor's dimensions
        // the indices at which the recursive field `k` stands
        // the kernel's form is, also where the type's name is itself a mark; `prelim {0}` is a name
        // what is left of `p̄`
        // what is left, `rest`.)
        // with a mark. `room` is `None` for the read-back and the audit, which want the call. Where a line names the function, the copier decides.)
        _ => crate::report::PRINT_CAP,
        _ => None,
        _ => ts.add(Tm::App(f, *u)),
        all.extend((0..lacks as u32).rev().map(|i| ts.add(Tm::Var(Ix(i)))));
        all.iter().map(one).collect()
        also: Option<Also<'r>>,
        also: Option<Also<'r>>,
        antt_text::copy::Copier::of(self.globals, self.stack())
        antt_text::copy::Count {
        antt_text::print::Printer::of(self.globals, self.stack())
        applied.next().is_some() || room.opened.iter().any(brings)
        args.push(u);
        args: &[TmId],
        args: &[TmId],
        args: &[TmId],
        args: &[TmId],
        args: &[TmId],
        args: &[TmId],
        args: &[TmId],
        args: &[TmId],
        arity: u32,
        asks && self.is_out_of_reach(item)
        assert!(!stands(
        assert!(!stands("P (elim Lst {0} (?1 n) (λ x. ℕ) 0 xs)"));
        assert!(!stands(&"x".repeat(most + 1)));
        assert!(!stands(&format!("{long}‹private lib.Low.seen›")));
        assert!(failed.is_none() && !room.fell_short.get());
        assert!(long.len() <= most && stands(&long));
        assert!(room.draw().is_none());
        assert!(room.draw().is_some() && room.fell_short.get());
        assert!(stands(
        assert!(stands("P (elim n as (λ x. ℕ) [ zero ↦ 0 | suc m ↦ m ])"));
        assert!(stands("P (prelim {0} n)"));
        assert_eq!((room.left.get(), room.trees.get()), (10, 1));
        assert_eq!((room.left.get(), room.trees.get()), (9, 0));
        assumed: &super::LineSymbols,
        assumed: &super::LineSymbols,
        assumed: &super::LineSymbols,
        assumed: &super::LineSymbols,
        assumed: &super::LineSymbols,
        at: antt_text::copy::AtLevels<'_>,
        at: antt_text::copy::AtLevels<'_>,
        bare: &str,
        blocks: &super::ModulePrefix,
        blocks: Option<&super::ModulePrefix>,
        blocks: super::ModulePrefix,
        Box::new(move |item| {
        Box::new(move |item| {
        Box::new(move |record, k, wanted| seen.looks_through(record, k, Some(wanted)))
        call: &mut super::shown_calls::Read,
        calls_stay: bool,
        chosen: &dyn Fn(usize) -> bool,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        context.unnameable = &[];
        context: super::shown_calls::Context<'_>,
        copier.copying_in_place_of(Box::new(move |t, standing, stays| {
        copier.copying_in_place_of(Box::new(move |t, standing, stays| {
        copier.inside_blocks(Box::new(move |item| {
        copier.knowing_implicits(Box::new(move |item| match item {
        copier.knowing_implicits(self.telescopes_read())
        copier: antt_text::copy::Copier<'a>,
        copier: antt_text::copy::Copier<'r>,
        copier: antt_text::copy::Copier<'r>,
        copier: antt_text::copy::Copier<'r>,
        copier: antt_text::copy::Copier<'r>,
        copier: antt_text::copy::Copier<'r>,
        copy: &antt_text::show::Term,
        crate::directory::TableData::new(self.table, self.rec)
        crate::evacuate::copied_in(ts, 0, &[part], copies.entry(whole).or_default())[0]
        d: DefId,
        d: DefId,
        d: DefId,
        d: DefId,
        d: DefId,
        d: DefId,
        depth: u32,
        digests: &'a antt_text::digest::Digests,
        done
        drop(index);
        drop(index);
        elim: TmId,
        elim: TmId,
        else {
        false
        false
        false => most,
        field: TmId,
        for (con, fields) in (0..).zip(scalar.shape()) {
        for (e, at) in named {
        for (k, (field, kind)) in met.iter().copied().zip(&con.kinds).enumerate() {
        for (k, con) in d.cons.iter().enumerate() {
        for _ in &call.args {
        for _ in 0..con.dims {
        for _ in 0..con.kinds.len() + con.kinds.iter().filter(recursive).count() {
        for _ in 0..SHORTHAND_NODES {
        for a in &mut args[own] {
        for holder in went_by {
        for step in crate::ast::over_bounds(passes, bounds).fewest() {
        for t in terms {
        for unnameable in [&[][..], &place.unnameable[..]] {
        format!("‹out of reach {}›", crate::names::written(&shown))
        found
        found
        found
        found
        found.into()
        found?;
        free.then_some(fixity)
        given.extend(&args[eliminated + 1..]);
        given.extend(&met[con.kinds.len()..]);
        given: &[TmId],
        globals: &'a Globals,
        h: DefId,
        had.unwrap_or_else(|| {
        head = match ts.get(head) {
        here: u32,
        here: u32,
        home.texts(name).filter(move |_| !none)
        home.texts_before_a_constructor(name).filter(move |_| !none)
        if !(0..args.len()).any(unnamed) {
        if !matches!(self.globals.def(d)?.body, DefBody::Sealed)
        if !matches!(ts.get(head_of(ts, value)), Tm::Con(..) | Tm::PathCon(..))
        if !matches!(ts.get(held), Tm::Def(held, _) if held == d)
        if !plain && room.left.get() == 0 {
        if !room.again.get() && crate::message::antt_syntax::term(copy).len() <= most {
        if !self.can_be_written(meant, room) {
        if !self.equals_its_body(d, assumed) {
        if !synthesizes_by_its_head(ts, meant) {
        if !written_out {
        if (0..levels.len()).any(|i| !ts.level_arg(levels, i).params_below(named))
        if all.len() > 8
        if arg.beneath == 0 {
        if args.len() < needs {
        if args.len() <= eliminated {
        if as_it_is {
        if at_the_blocks_own {
        if bound {
        if bound {
        if con.dims == 0 {
        if contracted < lams || lams == 0 {
        if done.is_none() {
        if found.0.len() == scalars().map(|it| it.ops().len()).sum::<usize>()
        if found.is_none() {
        if free && antt_text::atoms::has_a_hole(name) {
        if h == d {
        if let (ReadKind::Body, ItemRef::Def(d)) = (read.kind, read.item())
        if let (Tm::Proj(of, field), false) = (ts.get(head), args.is_empty()) {
        if let (true, [r, s, family, x, more @ ..]) =
        if let antt_text::copy::Referent::Field(record, k) = item {
        if let Err(met) = done {
        if let Some((ops, proofs)) = kept.get()
        if let Some(call) = self.by_the_sealed_name(d, levels, &args, &room.assumed) {
        if let Some(held) = self.what_holds_its_body(d, levels, room) {
        if let Some(it) = &mut passed {
        if let Some(kept) = written.iter().find(|kept| kept.computed == t) {
        if let Some(row) = (self.table).row_of_item(antt_text::copy::Referent::Sort(s)) {
        if let Tm::Con(..) = ts.get(t) {
        if let Tm::HCom(..) = ts.get(head) {
        if let Tm::LamP(_, beneath) = ts.get(body) {
        if let Tm::Let(name, _, elim, under) = ts.get(body)
        if let Tm::SubTy(of, _, _) = ts.get(rest) {
        if lets == 0 {
        if Made::Generated.above(whole).is_some() || self.has_no_names() {
        if marked || !plain {
        if marked.is_empty() || room.untried || room.whole.get() != crate::report::GOAL_PRINT_CAP {
        if matches!(DISPLAY.get(), Display::Mute | Display::OutOfReach) {
        if met.contains(it) {
        if met.len() != con.kinds.len() + con.dims as usize || !self.binds_its_dimensions(case, con)
        if own_prefix.is_empty() {
        if own_prefix.is_empty() {
        if place.blocks.blocks.is_empty() && also.is_none() {
        if room.dear.get() == DEAR_CALLS || !antt_text::print::free_indices(ts, t).0.is_empty() {
        if room.left.get() == 0 {
        if room.named.borrow().contains(&d) || !self.cannot_be_written(d) {
        if scope != over || variables.is_empty() {
        if self.by_the_header_alone {
        if self.by_the_header_alone {
        if self.choose_from_the_context(&mut call, context, Some(blocks)) && self.stays(t, room) {
        if self.numbered_by_antt(d) {
        if self.stack().exhausted() {
        if self.stack().exhausted() {
        if self.stack().exhausted() {
        if self.stack().exhausted() {
        if self.stack().exhausted() {
        if self.table.home.prefix.is_empty() {
        if self.table.home.prefix.is_empty() {
        if self.table.home.prefix.is_empty() {
        if self.table.no_call_shown {
        if super::parts_of(bare).any(shared) {
        if told.iter().any(|&d| twin(d)) {
        if ts.get(*own.get(at)?) != Tm::Var(Ix(0)) {
        if untold || call.args.iter().all(Option::is_some) {
        if upto <= shared
        if wrapper.twin != twin
        impl Drop for PutBack<'_> {
        index.is_a_memo_of(d, step)
        it: &antt_text::copy::Instance,
        item: antt_text::copy::Referent,
        item: antt_text::copy::Referent,
        item: antt_text::copy::Referent,
        item: antt_text::copy::Referent,
        item: antt_text::copy::Referent,
        item: antt_text::copy::Referent,
        Items {
        Items::new(self.globals, self.rec, self.table.digests())
        lacks: usize,
        lent: super::Lent<'r>,
        let ((over, variables), blocks) = (place.variables.clone(), place.blocks.clone());
        let (_, name) = self.table.assumed_as(id.0)?;
        let (begun, asked, binds) = (room.clone(), room.clone(), room.clone());
        let (body, plain) = self.unfolded(value, room)?;
        let (body, taken) = self.beneath_its_binders(body, given.len())?;
        let (c, met): (_, Vec<TmId>) = match ts.get(head) {
        let (call, went_by) = read?;
        let (cases, mut home) = (room.clone(), self.table.home.clone());
        let (d, levels) = it;
        let (depth, lets) = (standing.depth as u32, room.bound.borrow().len() as u32);
        let (elim, own) = spine_of(ts, under);
        let (globals, kept) = (self.globals, &self.table.common.natives);
        let (globals, stack) = (self.globals, self.stack());
        let (head, applied_to) = spine_of(ts, args[eliminated]);
        let (head, args) = spine_of(ts, node);
        let (head, args) = spine_of(ts, t);
        let (head, mut args) = spine(t);
        let (held, proofs) = spine_of(ts, equals);
        let (here, known) = (place.clone(), std::cell::OnceCell::new());
        let (here, operator) = (place.clone(), std::cell::OnceCell::new());
        let (home, none): (&'a antt_text::show::Home, _) = (&self.table.home, self.has_no_names());
        let (home, none): (&'n antt_text::show::Home, _) = (&self.table.home, self.has_no_names());
        let (item, home) = (antt_text::copy::Referent::Def(d), &self.table.home);
        let (kind, holder) = index.by_cases(d)?;
        let (meant, as_it_is) = match ts.get(head_of(ts, t)) {
        let (mut body, mut taken) = self.beneath_its_binders(whole, args.len())?;
        let (mut head, mut kept) = (inner, 0);
        let (mut inner, taken) = self.beneath_its_binders(body, given)?;
        let (mut lams, mut inner) = (0, t);
        let (mut met, mut lets) = (Vec::new(), Vec::new());
        let (mut met, mut work) = (crate::hash::Set::<TmId>::default(), vec![(t, 0)]);
        let (mut parts, mut met) = (vec![d], crate::hash::Set::<_>::from_iter([d]));
        let (mut plain, mut rest) = (Vec::new(), under);
        let (mut todo, mut left) = (vec![(self.globals.def(d)?.ty, 0, false)], 256u32);
        let (mut todo, mut met) = (
        let (mut todo, mut met) = (vec![t], crate::hash::Set::<TmId>::default());
        let (mut todo, mut seen) = (
        let (mut types, mut rest) = (Vec::new(), self.def_read(h).map(|def| def.ty));
        let (of, last) = self.globals.def(d)?.name.rsplit_once('.')?;
        let (over, variables) = (place.variables.0, &place.variables.1[..]);
        let (own_levels, shared) = (self.table.row_in_a_block(KernelRef::Def(h)))
        let (parameters, indices) = (d.nparams(), d.sorts[sort.sort as usize].nindices as usize);
        let (parts, wheres) = (place.opened.clone(), Vec::from_iter(operators.cloned()));
        let (read, mut written) = (place.read.clone(), place.written.to_vec());
        let (seen, opened, blocks) = (*self, place.opened.clone(), place.blocks.clone());
        let (seen, over) = (*self, self.globals.showing().of(refused));
        let (seen, place) = (*self, place.clone());
        let (seen, supposes) = (*self, place.supposes);
        let (shared, eliminated) = (d.elim_shared(), d.elim_prefix(sort.sort));
        let (Some(g), Some(def)) = (self.table.row_of_definition(d), self.globals.def(d)) else {
        let (stuck, cases) = (room.clone(), room.clone());
        let (ts, binds) = (self.terms(), arg.bound.len() as u32);
        let (ts, how) = (self.terms(), (false, None));
        let (ts, mut found) = (self.terms(), false);
        let (ts, mut found) = (self.terms(), Vec::new());
        let (ts, mut so_far) = (self.terms(), None::<Passed>);
        let (ts, mut todo, mut met, mut declared) =
        let (ts, used, mut names) = (self.terms(), self.used_at(place), Vec::new());
        let (ty, shut) = match ts.get(self.def_read(x)?.ty) {
        let (whole, own) = (self.record_read(id), self.row(record));
        let (word, home) = ("Path", &self.table.home);
        let _back = PutBack(self.table, kept);
        let a_module = |o: &crate::scope::OpenedHere| {
        let a_proof = |f: &&_| **f == antt_terms::native::Field::Proof;
        let a_word = |word: &str| self.header_says(Of::AWord, word);
        let all = (self.own_item_named(name)).map(|whole| self.globals.cons_named(&whole));
        let all = [spine_of(ts, put_in).1.as_slice(), args].concat();
        let all = home.ways.paths_around();
        let all = index.clauses(motive, had_come);
        let alone = move || *known.get_or_init(|| seen.keeps_to_the_blocks(&here));
        let also = move |item| match item {
        let among = |list: &[(u32, TmId)], a: TmId| match ts.get(a) {
        let an_instance = match item {
        let applied = |f, arg: Option<super::shown_calls::Solution>| {
        let asked = move |d, written| {
        let asked = self.table.as_asked(self.globals, whole);
        let asks = match home.written_where(whole, own, &|_| 0).0 {
        let assumed = place.symbols.clone();
        let at = &mut |_: &mut _, under, node| match stays(node) {
        let at = (standing.context as u32, standing.depth as u32);
        let at = place.clone();
        let at = place.clone();
        let at = place.clone();
        let at = self.data_read(sort.data)?.elim_prefix(sort.sort);
        let at = || (0..levels.len()).map(|i| ts.level_arg(levels, i));
        let at: Vec<_> = (0..levels.len()).map(|i| ts.level_arg(levels, i)).collect();
        let at: Vec<_> = (0..levels.len()).map(|i| ts.level_arg(levels, i)).collect();
        let at: Vec<_> = (0..levels.len()).map(|i| ts.level_arg(levels, i)).collect();
        let at_any_level = self.def_read(d).is_some_and(|d| {
        let at_home = move |name: &str| seen.table.home.short(name).len() != name.len();
        let at_its_own =
        let at_levels: Vec<_> = (0..levels.len()).map(|i| ts.level_arg(levels, i)).collect();
        let at_the_blocks_own = (self.table.row_in_a_block(KernelRef::Def(d)))
        let at_their_own_levels = (0..own_levels as usize).all(|i| {
        let before = (
        let beneath = (lets.iter().rev()).fold(over, |body, ((d, _), ty, value)| {
        let binders = (own, &may_be_left_out[..]);
        let blocks = (place.blocks.blocks.iter()).fold((0, 0), |(l, v), b| (l + b.1, v + b.2));
        let body = match compiled {
        let body = room.copy(ts, body, body);
        let body = room.copy(ts, whole, body);
        let body = self.charged(room, |s, _| with_its_eliminators_put_in(ts, s, body))?;
        let body = self.def_body_read(d)?.term()?;
        let body = self.def_body_read(d)?.term()?;
        let body = |d| read.contains(&d).then(|| self.def_body_read(d)?.held())?;
        let body_hash = || hashes().body_hash(id).expect(HELD);
        let body_hash = || self.table.hashes(self.globals).body_hash(id).expect(HELD);
        let bound = lets.iter().map(|(it, _, value)| (it.clone(), *value));
        let bound = room.bound.borrow().iter().any(|(_, value)| *value == t);
        let bounds = place.level_bounds.clone();
        let brings = |o: &crate::scope::OpenedHere| match &o.head {
        let by = self.table.passes_on(whole);
        let call = self.call_read(t, &room.assumed, &room.read, &[], None, how)?;
        let call = self.charged(room, |s, spare| {
        let case = args[d.nparams() + d.nsorts() + c.con as usize];
        let cases = room.clone();
        let compiled = compiled.map(|(elim, before)| (room.copy(ts, whole, elim), before));
        let con = d.cons.get(c.con as usize).filter(|_| c.data == sort.data)?;
        let constant = |sort| self.constant_of(sort);
        let context = context.map(|it| (&declared, it));
        let copier =
        let copier =
        let copier =
        let copier =
        let copier = copier.at_the_blocks_alone(Box::new(alone));
        let copier = copier.copying_in_place_of(Box::new(move |t, standing, stays| {
        let copier = copier.folding_what_is_passed_on(folds);
        let copier = copier.hidden_by(place.where_names.clone());
        let copier = copier.keeping_a_count(self.count(&room));
        let copier = copier.keeping_a_count(self.count(&room));
        let copier = copier.knowing_the_parents(self.parents_read());
        let copier = copier.knowing_the_parts_of_operators(Box::new(move |name| {
        let copier = copier.knowing_what_a_pattern_reads_as_an_item(Box::new(move |name| {
        let copier = copier.knowing_what_begins_a_path(Box::new(move |word| {
        let copier = copier.knowing_what_gave_way(Box::new(move |d| seen.gave_way(d)));
        let copier = copier.knowing_what_hides_a_library(Box::new(hides));
        let copier = copier.knowing_what_hides_the_prelude(Box::new(move |name| {
        let copier = copier.knowing_what_is_no_value_before_a_dot(Box::new(move |name| {
        let copier = copier.knowing_where_own_names_begin(Box::new(move |item, whole| {
        let copier = copier.leaving_forms_blank(of_a_goal.then(|| Box::new(asked) as _));
        let copier = copier.marking_what_cannot_be_written(Box::new(move |item, whole| {
        let copier = copier.naming_local_functions((!helpers.is_empty()).then(|| {
        let copier = copier.naming_what_only_a_call_mentions(only_in_a_call.collect());
        let copier = copier.numbering_the_metavariables(place.metas.clone());
        let copier = copier.reading_definitions(Box::new(move |d, part| match part {
        let copier = copier.showing_calls(Box::new(move |t, standing| {
        let copier = copier.showing_implicits(shown && !self.by_the_header_alone);
        let copier = copier.with_level_bounds(place.level_bounds.clone());
        let copier = copier.writing_out_the_cases_that_cannot_be_named(Box::new(move |t| {
        let copier = copier.writing_out_the_cases_that_cannot_be_named(Box::new(move |t| {
        let copier = copier.writing_paths_by(Some(Box::new(move || {
        let copier = Copier::of_a_refusal(over)
        let copier = match (DISPLAY.get(), self.by_the_header_alone) {
        let copier = match place.opened.is_empty() {
        let copier = match place.opened.iter().any(is_used) {
        let copier = match place.supposes {
        let copier = self.knowing_the_names_at(copier, place);
        let copier = self.placed(copier, place, Some(Box::new(also)));
        let crate::scope::GlobalKind::Field {
        let d = self.data_read(sort.data)?;
        let d = self.data_read(sort.data)?;
        let d = self.data_read(sort.data)?;
        let d = self.globals.data(id)?;
        let d = self.globals.def(id)?;
        let d = self.globals.def(id)?;
        let d = self.globals.def(id)?;
        let data = self.data_read(sort.data)?;
        let data = self.data_read(sort.data)?;
        let data = |d| self.globals.data(d);
        let datum = match made.or_noted(self.rec)? {
        let declared = (&domains[..], rest);
        let declared = match ts.get(declared) {
        let declared = self.def_read(*d)?.ty;
        let declared = super::shown_calls::Declared {
        let declared = |item| match item {
        let done = super::termmap::outside_a_task(self.stack(), |s| {
        let done = work();
        let elim_of = |of: u32| match of == sort.sort {
        let elsewhere = |(k, a): (usize, &TmId)| k != at && antt_text::print::occurs(ts, *a, 0);
        let elsewhere = |whole: &str| self.short(whole) == whole && self.module_of(whole).is_some();
        let enabled = globals.natives();
        let explicit = (self.telescopes_read())(Referent::Def(d)).is_none();
        let f = self.globals.lookup(Made::Unfolding.above(whole)?)?;
        let failed = room.trying(|| {
        let fails = |item, test: fn(&Self, Referent) -> bool| {
        let field = (self.field_row(id, k as u32)).expect("a record in view has its fields' rows");
        let fields = self.record_read(id).expect("admitted").fields;
        let fields = std::cell::OnceCell::new();
        let fields = |all: antt_terms::syntax::Fields, under: usize| {
        let first = antt_text::show::first_name(text);
        let fixity = self.table.fixity_of(whole);
        let folds = self.table.folds.filter(|_| !self.by_the_header_alone);
        let found =
        let found = (native_ops(globals), native_proof_fields(globals));
        let found = self.table.lookup(self.globals, whole);
        let free = !an_instance
        let g = match item {
        let globals = self.globals;
        let h = self.whose_twin(d).unwrap_or(d);
        let h = self.whose_twin(twin)?;
        let had = known.borrow().get(name).cloned();
        let had = |c: &&antt_terms::syntax::ConRef| {
        let had_come = |d| self.table.had_come(antt_terms::globals::ItemRef::Def(d));
        let hash = || self.digests.of(self.globals).data_hash(id).expect(HELD);
        let hash = || self.digests.of(self.globals).record_hash(id).expect(HELD);
        let hashes = self.table.hashes(self.globals);
        let hashes = || self.table.hashes(self.globals);
        let head = ts.add(Tm::Def(call.shown, ts.level_args(&levels)));
        let helpers = place.helpers.clone();
        let here = place.clone();
        let hides = once_a_name(move |name| {
        let holder = self.globals.lookup(&Made::Unfolding.below(of));
        let holds = |symbol: DefId| {
        let home = &self.table.home;
        let home = &self.table.home;
        let home = &self.table.home;
        let home = Some(&self.table.home).filter(|it| !it.prefix.is_empty())?;
        let how = (true, Some(context));
        let ids: Vec<_> = levels.iter().map(|l| ts.level(l.clone())).collect();
        let iface_hash = || hashes().iface_hash(id).expect(HELD);
        let iface_hash = || self.digests.of(self.globals).iface_hash(id).expect(HELD);
        let in_view = at.levels.iter().all(|l| l.params_below(here));
        let index = (self.table.common.shown_calls.read())
        let index = self.table.shown_calls_now(self.globals);
        let index = self.table.shown_calls_now(self.globals);
        let index = self.table.shown_calls_now(self.globals);
        let index = self.table.shown_calls_now(self.globals);
        let index = self.table.shown_calls_now(self.globals);
        let indices_of = |k: usize, indices: antt_terms::syntax::Args| {
        let is_used = |o: &crate::scope::OpenedHere| o.by_an_open() && o.labels.is_empty();
        let item = match head {
        let item = match node {
        let its = data
        let its_own = |it: &DefId| {
        let its_type = |c: &antt_terms::syntax::ConRef| {
        let kept = kept.filter(|kept| kept.computed == was)?;
        let kept = self.kept_for(t, written, standing, room);
        let kept = std::mem::take(&mut *self.table.supposed());
        let kept = written.get(written.partition_point(|kept| kept.computed < was));
        let kept = |p: &u32| wrapper.kept.contains(p);
        let kept_alone = call.args.clone();
        let known = !antt_text::atoms::has_a_hole(name) || whole.ends_with(&format!(".{name}"));
        let lacks = (0..wrapper.lambdas).filter(|p| !wrapper.kept.contains(p));
        let lacks = (lacks + lams)
        let lacks_an_implicit = call.short > 0
        let lams =
        let late = self.used_at(place)(antt_text::copy::Referent::Def(d)).into_iter();
        let least = may.next().unwrap_or(0);
        let left = room.left.get();
        let left = self.left.get().checked_sub(1);
        let left = self.trees.get().saturating_sub(nodes);
        let left = self.trees.get();
        let left = std::cell::Cell::new(MOST_LOOKED_AT);
        let left_out = (args[..parameters].iter()).chain(&args[needs - 1 - indices..needs - 1]);
        let levels = Vec::from_iter(at.levels.iter().map(at.shown)).join(", ");
        let levels: Vec<_> = call.levels.into_iter().map(|l| ts.level(l)).collect();
        let library = antt_text::show::first_name(whole);
        let limits = antt_terms::store::Limits {
        let listed = |line| {
        let long = "x ".repeat(crate::report::WHOLE_IN_TEXT / 2 + 1);
        let look = |n| looks.replace(looks.get().saturating_sub(n)) > 0;
        let made = crate::values::computing(*self, limits, |r| {
        let made = super::termmap::outside_a_task(self.stack(), |s| {
        let made_by_antt = Made::Generated.above(whole).is_some() || lifted_out(whole);
        let may = |d: DefId, holder: DefId, family: &[DefId]| {
        let may_be_left_out: Vec<bool> = match context.unnameable.is_empty() {
        let meant = args.into_iter().fold(head, |f, u| ts.add(Tm::App(f, u)));
        let meant = match ts.get(meant) {
        let meant = room.paid_for(t).or_else(|| room.trying(work));
        let meant = self.charged(room, |s, spare| {
        let meant = self.comes_to(meant, room)?;
        let mention = ts.add(Tm::Def(f, levels));
        let mention = ts.add(Tm::Def(h, levels));
        let met = (given.iter().all(|l| l.params_below(here)))
        let mine = place.blocks.clone();
        let module = self.by_the_mounts(&way.module);
        let most = (room.to_measure()).map_or(0, |left| left.min(crate::report::GOAL_PRINT_CAP));
        let most = crate::report::GOAL_PRINT_CAP;
        let most = crate::report::WHOLE_IN_TEXT;
        let mut all = self.charged(room, |s, spare| {
        let mut applied = self.table.home.ways.at_levels_to(&def.name);
        let mut applied = Vec::new();
        let mut as_a_tree: Vec<TmId> = parts.into_iter().flatten().collect();
        let mut binders = vec![(None, 0)];
        let mut blank = false;
        let mut body = self.def_body_read(holder.unwrap_or(x))?.held()?;
        let mut call = Read {
        let mut call = self.call_read(t, assumed, read, kept.as_slice(), Some(room), how)?;
        let mut children = self.table.home.mounts.children.iter();
        let mut compiled = None;
        let mut contracted = 0;
        let mut copies = self.copies.borrow_mut();
        let mut declared = place.declared.iter().chain(place.where_names.iter());
        let mut domains = Vec::with_capacity(call.args.len());
        let mut found = false;
        let mut given = Vec::new();
        let mut head = args[needs - 1];
        let mut head = t;
        let mut head = t;
        let mut head = u;
        let mut known = antt_text::print::FreeIndices::default();
        let mut lacks = 0;
        let mut may = gl.module.lines_may_give().map(|it| it.1);
        let mut named = crate::by_need::named_in(self.globals, ty).into_iter();
        let mut named = Vec::new();
        let mut of = |it: KernelRef, todo: &mut Vec<(TmId, u32)>| match it {
        let mut paid = self.paid.borrow_mut();
        let mut passed = so_far.filter(|it| {
        let mut plain = true;
        let mut shown = antt_text::copy::ShownCall::new(
        let mut taken = 0;
        let mut todo = vec![(t, false)];
        let mut todo = vec![datum];
        let mut told = args.iter();
        let mut whole = None;
        let mut written_out = false;
        let name = &whole[self.own_name_begins(item, whole)? as usize..];
        let name = Made::Clauses.below(self.def_read(d)?.name);
        let name = match after.strip_prefix('‹').and_then(|mark| mark.find('›')) {
        let name = way.rest.rsplit('.').next()?;
        let named = (whole.strip_suffix(then)).and_then(|it| self.globals.lookup_data(it));
        let named = room.levels_named.get() as u32;
        let names = self.used_at(place)(item);
        let names_its_variable = |t| {
        let natives = self.native_bindings();
        let natives = self.native_bindings();
        let nearer = |name: &str| {
        let nearer = || {
        let needs = d.elim_shared() + d.sorts[sort.sort as usize].nindices as usize + 1;
        let needs = d.elim_shared() + indices + 1;
        let never_bare = (blocks != (0, 0)).then_some((u32::MAX, u32::MAX));
        let nodes = super::termmap::size_at_most(ts, t, SHORTHAND_NODES)?;
        let of_a_goal = self.table.supposed().is_of_a_goal();
        let of_a_row = self.telescopes_read();
        let of_the_body = !named.any(|it| own(it).is_some_and(|it| it.starts_with(".@")));
        let of_the_header = home.ways.at_levels_to(whole);
        let of_the_header = of_the_header.map(|it| (it.0.text.clone(), it.1.clone()));
        let Ok(read) = read else {
        let Ok(undecided) = undecided else {
        let one = |(clause, holder): &&(antt_text::readback::EliminatorOf, DefId)| {
        let one = |o: &crate::scope::OpenedHere| {
        let only_by_a_line = self.a_line_names(call.shown, room)
        let only_in_a_call = place.written.iter().flat_map(|kept| {
        let open = |ls: antt_terms::syntax::LevelArgs| {
        let opens = std::cell::Cell::new(false);
        let operators = place
        let over = self.charged(room, |s, spare| {
        let own = (home.ways.leads_down())
        let own = (home.ways.leads_down())
        let own = (self.table.row_in_a_block(KernelRef::Def(call.shown)))
        let own = (self.table.row_of_definition(id)).map(|g| self.row(g).name);
        let own = data.params.len().min(args.len())..data.elim_shared().min(args.len());
        let own = move |data| {
        let own = |it| match it {
        let own_alone = self.table.reaches_a_hole == Some(false);
        let own_prefix = &self.table.home.prefix;
        let own_prefix = &self.table.home.prefix;
        let paid = room.stay.borrow().contains(&t);
        let paid = self.paid.borrow();
        let parts = [Some(body), compiled.map(|(elim, _)| elim)];
        let passed = match (item, place.blocks.blocks.is_empty()) {
        let passed = passed.map_or(0, |(_, variables)| variables.min(63));
        let path = (!by.is_empty()).then(|| format!("{by}.{name}"))?;
        let path = self.by_the_mounts(way.as_deref().unwrap_or(whole));
        let place = Place {
        let positions = |skeleton: &[Option<ImplicitBinder>]| {
        let proofs = scalars().flat_map(|it| it.shape().iter().flat_map(|con| con.iter()));
        let put_in = self.at_by_beta(ts.add(Tm::Lam(x, under)), &[value], room)?;
        let r = self.globals.record(id)?;
        let read = match index.read(globals, stack, t, &may, natives, (None, false), context) {
        let read = match read {
        let read = Vec::from_iter(
        let read_alike = match ts.get(head) {
        let rec = self.rec.for_words();
        let recursive = |kind: &&FieldKind| matches!(kind, FieldKind::Rec { .. });
        let room = std::rc::Rc::new(Unfolded {
        let room = std::rc::Rc::new(Unfolded {
        let room = std::rc::Rc::new(Unfolded::default());
        let room = Unfolded::default();
        let row = self.row(self.table.row_of_definition(x)?);
        let row = self.table.get(g);
        let row = self.table.row_of_item(item).map(|g| self.row(g));
        let row = |item| self.table.row_in_a_block(item);
        let rowless_at_home = move |item| {
        let scalars = || (enabled.iter()).filter_map(|(_, ext)| ext.scalar());
        let seen = *self;
        let seen = *self;
        let seen = *self;
        let seen = *self;
        let seen = *self;
        let seen = *self;
        let serves = |d: DefId| {
        let session = self.globals.limits();
        let settled = self.table.supposed().is_settled(&path);
        let shared = |p| a_part_among(nearer(), p) || self.table.a_part_bound_in_the_group(p);
        let shares = |g: &GlobalId| {
        let shown = self.table.home.mounts.in_a_mark(whole);
        let shown = self.table.implicits_shown;
        let shown = shown || DISPLAY.get() == Display::WithImplicits;
        let Some((id, _)) = self.table.row_that_is(wanted) else {
        let Some(d) = self.definition_or_a_read_of_what_is(&whole) else {
        let Some(DataName::Sort(sort)) = globals.lookup_data(scalar.sort()) else {
        let Some(def) = self.globals.def(d) else {
        let Some(given) = at.levels.get(..takes).filter(|it| !it.is_empty()) else {
        let Some(mut rest) = self.def_read(call.shown).map(|def| def.ty) else {
        let Some(telescope) = (self.telescopes_read())(Referent::Def(h)) else {
        let Some(whole) = self.globals.def(d).map(|def| &def.name) else {
        let Some(whole) = self.globals.def(d).map(|def| &def.name) else {
        let spare = super::termmap::Sparing {
        let spine = |t: TmId| {
        let stack = self.stack();
        let stands = |text: &str| shows_no_hindrance(text, most);
        let stays = |node| stays(node) || left.replace(left.get().saturating_sub(1)) == 0;
        let steps = self.steps.get() + 1;
        let symbols = place.symbols.clone();
        let symbols_of = |phi: TmId, symbols: &mut Vec<DefId>| {
        let takes = row.map_or(0, |row| row.module.levels_of_its_module()) as usize;
        let telescope = self.telescopes_read()(item);
        let telescopes = seen.table.telescopes(seen.globals, move |g| {
        let telescopes = self.telescopes_read();
        let telescopes = self.telescopes_read();
        let tells = |j: usize| among(&place.variables.1, args[j]);
        let theirs = |d: &&DefId| {
        let Tm::Def(d, levels) = ts.get(head) else {
        let Tm::Def(twin, levels) = ts.get(head) else {
        let Tm::Elim(_, levels) = ts.get(elim) else {
        let Tm::Elim(sort, _) = ts.get(elim) else {
        let Tm::Elim(sort, _) = ts.get(head) else {
        let Tm::Let(name, _, elim, under) = ts.get(inner) else {
        let Tm::SubTy(_, _, equals) = ts.get(self.def_read(d)?.ty) else {
        let Tm::SubTy(_, _, equals) = ts.get(self.def_read(f)?.ty) else {
        let told = implicits_told(
        let told: Vec<bool> = call.args.iter().map(Option::is_some).collect();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let twin = |d| {
        let ty = self.charged(room, |s, _| {
        let uncounted = &mut super::termmap::Uncounted::in_a_task(self.stack());
        let undecided = index.fill(
        let under = kept.depth.checked_sub(standing.context as u32)?;
        let under = |all: &mut Vec<_>, around: usize, given: Option<(TmId, usize)>| {
        let unfolded = |call: &super::shown_calls::Read| {
        let unnameable = place.unnameable.clone();
        let unnamed = |p: usize| chosen(p) && among(&place.unnameable, args[p]);
        let untold = context.variables.is_empty() && context.fields.is_none();
        let upto = (0..wrapper.lambdas).rev().find(|p| !kept(p))? + 1;
        let uses_a_hypothesis = |mut head: TmId, mut case: TmId| -> Option<()> {
        let value = self.comes_to(value, room)?;
        let value = ts.add(Tm::Def(*d, ts.level_args(&ids)));
        let wanted = !settled && (at.always_written)();
        let was = room.moved.borrow().was(t);
        let way = self
        let way = self.table.out_of_reach(&asked);
        let way = self.table.way_that_gives_its_levels(whole);
        let whole = &self.globals.def(d)?.name;
        let whole = (home.ways.bear_on_own_items()).then(|| format!("{}{name}", home.prefix))?;
        let whole = self.def_read(id).expect("admitted").name;
        let whole = whole.filter(|args| {
        let whole: std::sync::Arc<str> = if let Some(own) = self.own_item_named(word) {
        let with_lets = room.clone();
        let work = || {
        let wrapper = super::twin::wrapper_of(self.terms(), self.def_body_read(h)?.term()?)?;
        let wrapper = super::twin::wrapper_of(ts, self.def_body_read(h)?.term()?)?;
        let written = self.written(&whole);
        let x = (self.globals.lookup(of)).filter(|&x| self.can_be_written_here(x))?;
        lets: &mut Vec<(antt_text::copy::Instance, TmId, TmId)>,
        levels: antt_terms::syntax::LevelArgs,
        levels: antt_terms::syntax::LevelArgs,
        levels: antt_terms::syntax::LevelArgs,
        levels: antt_terms::syntax::LevelArgs,
        levels: antt_terms::syntax::LevelArgs,
        levels: antt_terms::syntax::LevelArgs,
        lifted_out(whole)
        looks: &std::cell::Cell<usize>,
        loop {
        loop {
        loop {
        loop {
        loop {
        loop {
        loop {
        marked: &[antt_text::copy::Instance],
        marked: bool,
        match &way {
        match (children.find(|it| it.1 == library)).and_then(|_| self.out_of_reach(whole)) {
        match (def.body, ts.get(def.ty)) {
        match form {
        match item {
        match made {
        match own.and_then(|own| Some((whole.strip_suffix(own)?, own))) {
        match passes.fewest().first() {
        match self.arguments_that_its_clauses_lack(body, args.len()) {
        match self.mentions_a_twin(t) {
        match self.out_of_reach(name) {
        match self.row(self.field_row(id, k as u32)?).kind {
        match self.table.row_of_definition(d).map(|g| self.row(g)) {
        match self.table.supposed().gives(&path, met.as_deref(), wanted) {
        match super::termmap::outside_a_task_at_a_charge(self.stack(), spare, |s| pass(s, spare)) {
        match ts.get(part) {
        match word {
        matches!(
        matches!(Made::at_the_start_of(last), Some((Made::Form(_), ""))).then_some(())?;
        matches!(named, Some(antt_terms::globals::DataName::Sort(_)))
        matches!(ts.get(head), Tm::Def(d, _) if self.numbered_by_antt(d) || self.cannot_be_written(d))
        meant
        met.push(it.clone());
        met: &mut Vec<antt_text::copy::Instance>,
        motive: super::shown_calls::Eliminator,
        mut t: TmId,
        name: &str,
        name: &str,
        name: &str,
        names
        nearer(name)
        node: TmId,
        None
        Ok(passed)
        one_line_of(cap.or(self.shown_whole.then_some(crate::report::GOAL_PRINT_CAP)))
        opened.iter().filter_map(one).collect()
        opened: &[crate::scope::OpenedHere],
        over: u32,
        paid || (room.trying(|| self.can_be_written(t, room).then_some(()))).is_some()
        paid.iter()
        paid.push((t, meant));
        pass: impl FnOnce(&mut super::termmap::Charged<'_>, super::termmap::Sparing<'_>) -> R,
        passes.gives_terms().then_some(())?;
        passes: &crate::ast::Passes,
        path.rsplit_once('.').filter(|(_, last)| *last == name)?;
        path: &str,
        place: &Place,
        place: &Place,
        place: &Place,
        place: &Place,
        place: &Place,
        place: &Place,
        place: &Place,
        place: &Place,
        place: &Place,
        place: &Place,
        place: &Place,
        place: &Place,
        place: &Place,
        place: &super::Place,
        place: &super::Place,
        plain &= as_a_tree.is_empty();
        read: &crate::hash::Set<DefId>,
        read: &super::BodiesRead,
        read: &super::BodiesRead,
        read: &super::BodiesRead,
        reason = "only the proposal of a missing case asks; no record keeps that refusal, and a line only while all that its module reaches is unchanged"
        reason = "the caller lists that the name is taken, or how the header lets it be written; whatever has it is listed as read, here or by the caller"
        reason = "the looks are noted apart, for the refusal alone"
        reason = "whether there is one, who shares its name, and each declaration are listed as read"
        rec: &'a Recorder,
        refused: &'r antt_terms::Error,
        room.left.set(0);
        room.left.set(10);
        room.measured(made.steps as usize);
        room.measured(met.len());
        room.measured(met.len());
        room.measured(nodes);
        room.to_measure()?;
        room.trees.set(3);
        room.trees.set(MOST_MEASURED);
        room: &Unfolded,
        room: &Unfolded,
        room: &Unfolded,
        room: &Unfolded,
        room: &Unfolded,
        room: &Unfolded,
        room: &Unfolded,
        room: &Unfolded,
        room: &Unfolded,
        room: &Unfolded,
        room: &Unfolded,
        room: &Unfolded,
        room: &Unfolded,
        room: Option<&Unfolded>,
        Row::of(row)
        s: &mut S,
        Seen {
        Seen {
        Seen {
        self.at_by_beta(case, &given, room)
        self.brought_by_a_line(item, whole, name, &|| {
        self.brought_by_a_line(item, whole, name, &|| {
        self.case_taken(sort, elim, &all, room)
        self.charged(room, |s, _| super::termmap::at_levels(ts, s, equals, &at))
        self.charged(room, |s, spare| {
        self.charged(room, |s, spare| {
        self.charged(room, |s, spare| {
        self.charged(room, |s, spare| {
        self.data_read(s.data)?;
        self.def_body_read(holder);
        self.def_body_read(id)?;
        self.def_read(id)
        self.definition_or_a_read_of_what_is(&name)
        self.fell_short
        self.fell_short
        self.fell_short.set(self.fell_short.get() || left == 0);
        self.fell_short.set(self.fell_short.get() || left == 0);
        self.fell_short.set(self.fell_short.get() || left.is_none());
        self.field_is_opened(id, k) == Some(true) && {
        self.globals.limits().max_steps
        self.globals.lookup(whole)
        self.globals.name_taken(&format!("Prim.{name}"))
        self.globals.native_bindings()
        self.globals.terms()
        self.header_says(Of::Brings, spelling)
        self.header_says(Of::PassedOn, &format!("{whole} {by}"));
        self.inside_the_blocks_at(copier, place, also)
        self.items().data_read(id)
        self.items().def_read(id)
        self.items().record_read(id)
        self.left.set(left?);
        self.limit_felt(met.limit.map_or(Limit::Stack, Limit::of));
        self.measured(1);
        self.name_taken(&name).then_some(())?;
        self.names_a_part_of_an_operator(name)
        self.number_of_the_row(wanted).map(|g| self.row(g))
        self.placed(copier, place, None)
        self.printed(meant);
        self.printed(meant);
        self.rec.constructor_written(&self.table.home, name);
        self.rec.header_says_to_show(self.table, of, word)
        self.rec.instances(read);
        self.rec.item(&d.name, ReadKind::Body, body_hash);
        self.rec.item(&d.name, ReadKind::Body, body_hash);
        self.rec.item(&d.name, ReadKind::Iface, iface_hash);
        self.rec.item(&d.name, ReadKind::Iface, iface_hash);
        self.rec.item(&d.sorts[0].name, ReadKind::Iface, hash);
        self.rec.item(&r.name, ReadKind::Iface, hash);
        self.rec.limit_felt(which);
        self.rec.looked_at(g);
        self.rec.looked_at(id);
        self.rec.name_taken((self.table, self.globals), name)
        self.rec.out_of_reach(&asked, way.as_ref());
        self.rec.printed(hashes, self.globals, &self.table.home, t);
        self.rec.shares_its_name(self.globals, c)
        self.rec.written(&self.table.home, &asked);
        self.rec.written(&self.table.home, name)
        self.rec.written(&self.table.home, name);
        self.rec.written(&self.table.home, name);
        self.rec.written(&self.table.home, whole);
        self.rec.written(&self.table.home, whole);
        self.rec.written(&self.table.home, whole);
        self.rec.written(home, whole);
        self.rec.written(home, whole);
        self.rec.written(home, whole);
        self.record_read(record)?;
        self.row(g).kernel
        self.row(g?).module.shared_with(blocks)
        self.small_as_trees(&[field], room)?;
        self.small_as_trees(args, room)?;
        self.small_as_trees(args, room)?;
        self.small_as_trees(given, room)?;
        self.small_as_trees(given, room)?;
        self.small_as_trees(shared, room)?;
        self.small_as_trees(terms, room)?;
        self.steps.set(steps);
        self.table.all_derived().map(|it| it.1)
        self.table.bound_in_the_group(name)
        self.table.bound_in_the_group(name)
        self.table.computed_types
        self.table.derived_for_sort((s.data.0, s.sort)).cloned()
        self.table.heads.is_some()
        self.table.holes_of_the_group.clone()
        self.table.home.in_its_block(name)
        self.table.home.in_operator_form(whole)
        self.table.home.mounts.written(whole)
        self.table.home.shares_with_the_header(name)
        self.table.home.short(name)
        self.table.is_a_memo_or_a_step(self.globals, d)[0]
        self.table.is_a_memo_or_a_step(self.globals, d)[1]
        self.table.module_of(whole)
        self.table.normal_form_of
        self.table.patterns_by_name(self.globals)
        self.table.prim
        self.table.printing_a_goal(hole)
        self.table.row_of_definition(d).is_none()
        self.table.sort_that_derived(self.globals, d)
        self.table.supposed().settled()
        self.table.supposed().unsettles(from)
        self.table.types_within
        self.to_measure()?;
        self.trees.set(left);
        self.whole_name(item).is_some_and(|it| elsewhere(it)) && !self.has_no_text(item)
        shared: &[TmId],
        shown.only_by_a_line = only_by_a_line;
        Some(&self.globals.def(id)?.body)
        Some(&self.globals.def(id)?.body)
        Some(())
        Some(())
        Some(())
        Some(())
        Some((args[proofs.len()..].iter()).fold(mention, |call, a| ts.add(Tm::App(call, *a))))
        Some((beneath, lets.into_iter().map(|(it, ..)| it).collect()))
        Some((body, taken))
        Some((meant, plain))
        Some((meant, true))
        Some((whole?.into_iter()).fold(mention, |call, a| {
        Some(all)
        Some(antt_text::readback::WrittenCall {
        Some(crate::report::GOAL_PRINT_CAP | crate::report::COMPUTED_PRINT_CAP) => {
        Some(d)
        Some(datum)
        Some(DefIface {
        Some(id)
        Some(if read_alike { inner } else { t })
        Some(kind)
        Some(match *passes.fewest() {
        Some(meant)
        Some(r)
        Some(read.into_iter().filter_map(serves).min()?.1)
        Some(shown)
        sort: SortRef,
        sort: SortRef,
        standing: antt_text::copy::Standing,
        standing: antt_text::copy::Standing,
        stays: &dyn Fn(TmId) -> bool,
        stays: &dyn Fn(TmId) -> bool,
        stays: &dyn Fn(TmId) -> bool,
        std::ptr::eq(self.rec, other.rec)
        std::sync::Arc::clone(self.table.tactic(number))
        struct PutBack<'t>(&'t Table, super::Supposing);
        super::PARTS_OF_THE_PRELUDES_OPERATORS.contains(&name) || self.header_says(Of::APart, name)
        super::termmap::map_nodes_of_a_graph(self.terms(), uncounted, t, false, at)
        super::termmap::size_at_most(ts, datum, nodes)?;
        t = f;
        t: TmId,
        t: TmId,
        t: TmId,
        t: TmId,
        t: TmId,
        t: TmId,
        takes: &dyn Fn() -> bool,
        Tm::Lam(_, under) | Tm::ILam(_, under) | Tm::CLam(_, under) => {
        Tm::Let(name, _, value, body) if Made::Eliminator.above(&ts.name_str(name)).is_some() => {
        told.iter()
        true
        true
        true => most.min(crate::report::WHOLE_IN_TEXT),
        ts.for_each_reachable(&[t], |_, form| blank |= matches!(form, Tm::Meta(_)));
        ts.for_each_reachable(&[t], |node, it| {
        ts.for_each_reachable(&[ty, body], |_, node| {
        under = match ts.get(under) {
        under: TmId,
        use antt_terms::data::FieldKind;
        use antt_terms::data::FieldKind;
        use antt_terms::data::FieldKind;
        use antt_terms::data::FieldKind;
        use antt_terms::globals::DataName;
        use antt_terms::globals::DefBody;
        use antt_terms::globals::DefBody;
        use antt_terms::level::{Level, LevelParam};
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::Tm;
        use antt_terms::syntax::{ConRef, Ix, Tm};
        use antt_terms::syntax::{ConRef, Tm};
        use antt_terms::syntax::{Ix, Tm};
        use antt_terms::syntax::{Ix, Tm};
        use antt_terms::syntax::{Ix, Tm};
        use antt_terms::syntax::{Ix, Tm};
        use antt_terms::syntax::{Ix, Tm};
        use antt_terms::syntax::{Ix, Tm};
        use antt_terms::syntax::{Ix, Tm};
        use antt_terms::syntax::{Ix, Tm};
        use antt_terms::syntax::{Ix, Tm};
        use antt_terms::syntax::{Ix, Tm};
        use antt_terms::syntax::{Ix, Tm};
        use antt_terms::{data::FieldKind, globals::DefBody, syntax::Tm};
        use antt_terms::{globals::DefBody, syntax::Tm};
        use antt_terms::{globals::ItemRef, trace::ReadKind};
        use antt_text::copy::OpenedHead;
        use antt_text::copy::Referent;
        use antt_text::copy::Referent;
        use antt_text::copy::Referent;
        use antt_text::copy::Referent;
        use antt_text::copy::Referent;
        use antt_text::copy::Referent;
        use antt_text::copy::Referent;
        use antt_text::copy::{Copier, Position, Referent};
        use antt_text::copy::{Position, Referent};
        use antt_text::copy::{Position, Referent};
        use antt_text::copy::{Referent, implicits_told};
        use antt_text::copy::{Referent, own_level};
        use antt_text::show::Spelling;
        use antt_text::show::Step;
        use antt_text::show::Step;
        use crate::hash::Set;
        use crate::scope::GlobalKind;
        use crate::scope::OpenedFrom;
        use crate::scope::OpenedFrom;
        use crate::scope::OpenedFrom;
        use crate::values::read::{Q, Unfolding};
        use super::error::Limit;
        use super::shown_calls::{Context, Read, Solution};
        use super::termmap::{at_levels, instantiate};
        value: TmId,
        variables: &[(u32, TmId)],
        way
        way.is_some_and(|it| it.is_out_of_reach())
        way: &antt_text::show::Applying,
        while contracted < lams
        while let Some((mut it, mut at, mut set)) = todo.pop() {
        while let Some((node, _)) = work.pop() {
        while let Some((part, synthesized)) = todo.pop() {
        while let Some((t, depth, mut way)) = todo.pop() {
        while let Some((whole, under)) = todo.pop() {
        while let Some(part) = parts.pop().filter(|_| !found && look(1)) {
        while let Some(part) = todo.pop() {
        while let Some(part) = todo.pop() {
        while let Some(part) = todo.pop() {
        while let Some(Tm::Pi(_, domain, codomain)) = rest.map(|ty| ts.get(ty)) {
        while let Tm::App(f, _) = ts.get(head) {
        while let Tm::Lam(_, b) = ts.get(inner) {
        while let Tm::Lam(_, b) | Tm::ILam(_, b) = ts.get(rest) {
        while taken < most
        while taken == given
        whole.is_some_and(|decl| super::at_home(&decl.name, own.name, self.prefix()))
        whole: &str,
        whole: &str,
        whole: &str,
        whole: &str,
        whole: &str,
        whole: TmId,
        work()
        written.sort_by_key(|kept| kept.computed);
        written: &[antt_text::readback::WrittenCall],
        written: &[antt_text::readback::WrittenCall],
        written: &[antt_text::readback::WrittenCall],
        x: antt_terms::syntax::Name,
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
        {
        {
        {
        {
        {
        || !matches!(
        || Made::Eliminator.above(&ts.name_str(name)).is_some()
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = self.row(field).kind
        } else if self.has_no_names() {
        } else if self.header_says(Of::InAPattern, word) {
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
        })
        })
        })
        })
        })
        })
        }))
        }))
        }))
        }))
        }))
        })));
        }));
        }));
        }));
        }));
        }));
        }));
        }));
        }));
        }));
        }));
        }));
        }));
        }));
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
        });
        });
        });
        });
        })?;
        })?;
        })?;
        })?;
        })?;
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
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
    #[expect(
    #[expect(
    #[expect(
    #[test]
    #[test]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    (globals.natives().iter())
    (t, args)
    ) -> (Vec<antt_text::show::Spelling>, Option<u32>) {
    ) -> antt_text::copy::Copier<'a> {
    ) -> antt_text::copy::Copier<'r>
    ) -> antt_text::copy::Copier<'r>
    ) -> antt_text::copy::Copier<'r>
    ) -> antt_text::copy::Copier<'r>
    ) -> antt_text::copy::Copier<'r>
    ) -> antt_text::copy::Copier<'r>
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> impl Iterator<Item = &'a str> + use<'a> {
    ) -> impl Iterator<Item = (&'a derived::SortDerived, &'a antt_terms::data::DataDecl)> {
    ) -> Items<'a> {
    ) -> Option<()> {
    ) -> Option<(TmId, bool)> {
    ) -> Option<(TmId, Vec<antt_text::copy::Instance>)> {
    ) -> Option<(u32, u32)> {
    ) -> Option<(usize, Vec<(usize, TmId)>)> {
    ) -> Option<antt_text::copy::ShownCall> {
    ) -> Option<antt_text::readback::ByCases> {
    ) -> Option<antt_text::readback::WrittenCall> {
    ) -> Option<Option<antt_text::show::Fixity>> {
    ) -> Option<Option<antt_text::show::Fixity>> {
    ) -> Option<Option<antt_text::show::Fixity>> {
    ) -> Option<R> {
    ) -> Option<std::sync::Arc<str>> {
    ) -> Option<std::sync::Arc<str>> {
    ) -> Option<super::shown_calls::Read> {
    ) -> Option<TmId> {
    ) -> Option<TmId> {
    ) -> Option<TmId> {
    ) -> Option<TmId> {
    ) -> Option<TmId> {
    ) -> Option<TmId> {
    ) -> Option<TmId> {
    ) -> Option<TmId> {
    ) -> Option<usize> {
    ) -> Option<Vec<TmId>> {
    ) -> Result<Option<Passed>, GlobalId> {
    ) -> super::shown_calls::FieldsInView {
    ) -> TmId {
    ) -> TmId {
    ) -> Vec<antt_text::copy::Opened> {
    ) -> Vec<antt_text::readback::EliminatorOf> {
    )]
    )]
    )]
    )]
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
    ///
    ///
    ///
    ///
    ///
    ///
    ///
    ///
    ///    `{M : Type 1}` is often "(not in scope)" in a goal.
    ///    position that the twin lacks ([`Self::choose_from_the_context`]). A blank there would be decided by nothing. The variable is one that a
    ///    text can name. Failing that, at an implicit position that the print leaves out ([`Self::writes_none_that_cannot_be_named`]), it need not be: a block's
    ///    variable: `h` at those variables, which prints as a mention of `h` there always has. This is the inverse of the citation.
    ///   `antt_text::copy`'s `Walk::meant` asks. Every place counts as one where a type is synthesized but those that are known to be checked;
    ///   an application the copier writes no type, and antt refuses `elim (hcom … a) as …`, as it does `elim nil as …`. One that is projected from, or applied to a
    ///   dimension, would be read: to say no to those too is the simpler test, and errs toward the mark.
    ///   may be spelled like a child, whose helpers are told by their names. (Not followed: a host's entry, where the modules beneath are those that were begun earlier.)
    ///   that η gives, where antt checks it against a type;
    ///   under the λs that η gives ([`Self::arguments_that_its_clauses_lack`]);
    ///   with its type there, `elim (let x : A = hcom … in x) as …`. Not one that stands beneath an application or a projection. At the head of
    ///   λs, since it is written applied to the rest, `tt n x ↦ (elim n as … [ … ]) x`. (So is a path constructor's case to the dimensions that it does not bind, `loop i ↦ p i`.)
    /// "yes" where the header's ways hold no start of the word for one item lists just that, whatever the cause ([`Of::AsOneItem`]).
    /// # Panics
    /// # Panics
    /// # Panics
    /// ([`crate::elab::Shared::assumed`]). Lists a BODY read whatever the answer, since a yes changes when the holes are filled and a no when a hole is put in. `None` for an axiom,
    /// ([`MOST_MEASURED`]).
    /// ([`Of::Brings`]); the question is listed with its answer.
    /// ([`Recorder::looked_at`]): when the group ends it becomes a scope-level read, unless the row is
    /// ([`Seen::own_name_begins`]).
    /// ([`Seen::written`]). Call it beside each print.
    /// ([`Self::body_applied`]), whatever that body is.
    /// ([`Self::can_be_written`]). A definition that antt numbered and a plain shorthand are given out as they are, room or none, in both walks, as long as any of [`MOST_MEASURED`] is left, and are not tried. (A plain
    /// ([`Self::case_of_what_a_let_binds`]). `t` itself if nothing of that stands at its head.
    /// ([`Self::choose_from_the_context`]).
    /// ([`Self::private_elsewhere`]), or out of reach.
    /// ([`Self::would_be_marked_out_of_reach`]). The look at its row is noted.
    /// (`antt_text::copy::implicits_told`). Only a variable that a text can name counts here as telling its type, which is stricter than the copier: the copier may
    /// (`antt_text::copy`'s `Walk::meant`, `Walk::with_its_arguments_as_shown`).
    /// (`Copier::knowing_what_lies_out_of_reach`). `None`: by its whole name. The answer is listed, in the read of how the item is
    /// (`Copier::marking_what_cannot_be_written`). What is shown then hangs on the row by which a text names the item: the look is noted.
    /// (`Copier::writing_out_the_cases_that_cannot_be_named`). No text can write such a name, and the surface's own `elim` wants each case a λ.
    /// (`crate::artifact::Header`, the `limits` lines). Whoever lets something that is admitted hang on how much of it is left calls [`Self::limit_felt`].
    /// (`crate::incr::row`). The declaration's hash does neither: which positions count as dependent goes by conversion, which unfolds
    /// (`Showing::of`). In its own text a sort of it is written without the variables of the blocks, and a path constructor of it
    /// (No hash of the kernel's item would: an `abbrev` that becomes an axiom keeps its interface, and a declaration with holes that becomes one
    /// (Pass the forms of ONE item: on a hit the other forms' misses list nothing.)
    /// (spec §2.4, R2). The table does not say where a group binds a variable, so one that it binds anywhere counts. The
    /// (η for functions is definitional: docs/kernel/core.md.) Only where a definition is applied beneath the λs and no dropped argument
    /// - An own item's name does not lie under a child module's prefix: every dotted name of its own is headed by an item of its own, and only a definition
    /// - Another module's item could not stand in a term here unless its module were reached. So the read that brought the item fixes the answer.
    /// - applied as far as what it eliminates. Over a `mutual` block it is `as P Q`, with the cases of every type;
    /// - each definition in it that cannot be written stands for such text in its turn, and where antt synthesizes a type for text that has one to give, as
    /// - each eliminator in it computes to such text ([`Self::comes_to`]), or has the surface's form ([`Self::opens`]). One that lacks what it eliminates is taken under the λs
    /// - if `room` gives out.
    /// - if a function by clauses is given fewer arguments than its clauses take, and one that it lacks is a dimension, a cofibration or a proof. Else it is unfolded
    /// - if what it comes to does not pass [`Self::can_be_written`]: a mark is not to give way to the kernel's form, nor to text that holds a mark;
    /// - it equals its body there: it is no sealed constant, or each symbol of its seal is among `assumed` or is entailed by one of them;
    /// - it has a row, for a definition that the user wrote.
    /// - it names no item that is private to another module or out of reach and has no body.
    /// - no implicit field that is recursive; each constructor's name can be written; a case that binds fewer than the fields and their hypotheses has a type to give under its
    /// - no metavariable in what the form leaves out ([`Self::holds_what_is_always_shown`]);
    /// - nothing is applied or projected from that has no type to give ([`Self::gives_no_type`]);
    /// - the task has unfolded it, or another function of its `mutual` block ([`super::BodiesRead`]);
    /// - what is eliminated tells its type: a variable, a definition, an eliminator or a `coe` stands at its head. Or it is itself a composition: the copier writes that
    /// 1. Where the place shares the blocks' variables and levels with `h`, and each argument of the twin that stands for one of the variables is that
    /// 2. Else, in a text over the whole context of a goal's record: `h` at all its parameters, if something can be chosen for EVERY
    /// 3. What is not folded is left, for [`Self::stands_for`] to write as its body: so too where `h` itself cannot be written.
    /// [`antt_text::copy::Copier::knowing_what_lines_pass`]'s question.
    /// [`antt_text::copy::Walked::again`]
    /// [`antt_text::show::Home::in_its_block`]. No read, as above.
    /// [`antt_text::show::Home::shares_with_the_header`] of the constructor `name`. The answer is listed as read.
    /// [`antt_text::show::Home::texts_before_a_constructor`], with the question listed as for [`Seen::texts`].
    /// [`antt_text::show::Mounts::written`] for this module. The read of how `whole` is written holds the answer.
    /// [`crate::session::CheckOptions::computed_types`]. No read, as above.
    /// [`crate::session::CheckOptions::implicits_shown`]
    /// [`crate::session::CheckOptions::normal_form_of`]. No read, as above.
    /// [`crate::session::CheckOptions::parts_of_the_goal`]. No read: it is in every record's key.
    /// [`crate::session::CheckOptions::types_within`]. No read: a group of which types are recorded has no record.
    /// [`OfNatives`]. No read, as for [`Seen::native_bindings`]. The answer is kept once every name is found, and used while all its items are visible:
    /// [`one_line_of`], taking a copy with no cap as a goal's where [`Self::shown_whole`] is set.
    /// [`Place::opened`]; none where the copier is told of no place
    /// [`Place::untried`]
    /// [`Seen::at_place`]. `also`, if given, answers [`antt_text::copy::Copier::inside_blocks`]'s question for an item that has no row.
    /// [`Seen::by_the_header_alone`]
    /// [`Seen::copier`] at `place` ([`Seen::at_place`]) for the terms that `refused` shows: what the kernel refuses of a declaration that
    /// [`Seen::derived_read`].
    /// [`Seen::every_derived`]'s entries, each with its data declaration (an entry whose declaration is
    /// [`Seen::field_is_hidden`] of the field so labeled.
    /// [`Seen::on_the_stack_of`]
    /// [`Seen::printer`] for a term that is copied out to be printed later: it reads the same, and the
    /// [`Seen::row_of_kernel`], by its number.
    /// [`Seen::row`] does, whether or not there is an entry. The row's hash covers each field of the entry, and tells a missing entry from a present one
    /// [`Seen::row`].
    /// [`Seen::stack`] gives. The kernel's own was measured on the thread that checked, and may be asked on no other.
    /// [`Self::by_the_mounts`] of an item's whole name; through a child that is in sight, if its library is mounted as one. It ends in the name under which the item was declared.
    /// [`Self::copy`]'s nodes: by the definition's type or body, and the node of that
    /// [`Self::def_read`], if `id` is the constant of an `unfold … in`. No read otherwise: a name alone, of an item in a term or value that the task has in hand.
    /// [`Self::eta_contracted`]). A function by clauses comes to its eliminator at the arguments, which is written `elim x as (…) [ … ]`, or to its case where a
    /// [`Self::limit_felt`] of the limit that ended a pass outside a task ([`super::termmap::outside_a_task`], whose error names it).
    /// [`Self::names_a_part_of_an_operator`], or of an operator that an `open` line above the declaration at `place` brought, or that one of its `where` blocks
    /// [`Self::short`] for a sentence that is worded after a task, with no place at hand. Where no path leads from this module to the item's own, it is the path through a
    /// [`Self::shown_call`], as what the match found. `inside`: where nothing else names `t`, it is held against the eliminators inside the functions' cases, and then with fields for variables. Not for the read-back, which has
    /// [`Self::twins_folded`] for `t`, a part of a text over `scope` variables that stands under `depth`.
    /// [`Self::twins_folded`] for the one node `node`. `None`: `node` is not a twin applied to exactly the arguments that stand before its last dropped position, or
    /// [`super::around::Around::passed_on_by`], of an item of which [`Self::out_of_reach`] was asked: nothing more is listed.
    /// [`super::Filled::by_lines`] of `t`, which stands at `place`.
    /// [`super::shown_calls::Index::by_cases`], where the symbols `assumed` hold. The body that the answer goes by counts as read. A sealed function that does not equal its body
    /// [`super::shown_calls::Index::is_a_memo_of`]
    /// [`super::shown_calls::Index::is_a_memo`]
    /// [`super::shown_calls::Index::is_a_step`]
    /// [`super::shows::Elab::field_is_hidden`].
    /// [`super::Supposing::settled`]. No read.
    /// [`super::Supposing::unsettles`]. No read.
    /// [`Table::bound_in_the_group`]. No read is listed: the answer follows from the group's own text and the blocks around it, which are in the record's key.
    /// [`Table::gave_way`], with its read listed.
    /// [`Table::header_says`]; the question is listed with its answer.
    /// [`Table::module_of`], of an item that the asker holds. It lists no read: the read that brought the item fixes its whole name, and of that name the module is the longest beginning
    /// [`Table::own_name_begins`]. `None`: no module's start serves the item, and it keeps its whole name. What is shown hangs on the row that the answer goes by:
    /// [`Table::patterns_by_name`]. No read.
    /// [`Table::printing_a_goal`]. No read.
    /// [`Table::sort_that_derived`]
    /// `abbrev`s that the declaration only names, and an entry whose definitions were refused at a limit is missing.
    /// `arg`, which the match found beneath binders of the eliminator, `λ ȳ. body`, as a term of the place where the eliminator stands. The body mentions none of those binders but `ȳ`, so it is the
    /// `bare`, which then means that function and not the item, or if a `where`-bound function, a name that an `open` line or the `module _` blocks
    /// `body` beneath the λs at its head, `most` of them at the most, and how many those are. (A function with an `unfolding` line has cases that take a
    /// `body`, the body of a definition whose name cannot be written, at `levels` and `args`: the rest of [`Self::unfolded`], which says what is answered.
    /// `context`, `blocks`: the variables among which an argument that nothing tells is chosen, and the `module _` blocks that the place lies in
    /// `Copier::supposing_use_lines`'s question: yes for an item that stands in another module under one name, which nothing in the file's text or scope spells and no other print has taken. Not for an instance,
    /// `Copier::supposing_use_lines`'s second question. The line gives its module the levels at which the item is first met, if no arguments can tell all its levels, and the module declares
    /// `Copier::supposing_use_lines`'s third question: as the first, if the levels name no parameter but the first `here`, and no other print has the line give others. Not for an operator under another name.
    /// `copier`, folding twins at `place` ([`Self::twins_folded`]) and unfolding nothing: one that is not folded is written by its own name.
    /// `copier`, for a closed type that the session itself prints once the check has ended, of an item that stands in `blocks` (`antt type`, a hover): twins are
    /// `copier`, told what hides an item of the module at `place` (`Copier::hidden_by`, `Copier::inside_blocks`), and which names `open`
    /// `copier`, told what holds of any text shown at `place`, whether a term of the declaration's context or a closed one: an item's implicit positions, the
    /// `copier`, told which items were declared under the `module _` blocks that `place` lies in (`Copier::inside_blocks`). Such an item at the blocks' own
    /// `d` at `levels` and `args`, written by the name of the sealed definition `f` whose body `d` holds. antt admits a definition that does
    /// `elim nil as …`, and the case says more. At a path constructor the case is met by the dimensions too, if it binds them all. In an indexed family the hypothesis
    /// `Err`: the row of a line that was not admitted, or that is no such line.
    /// `f` at `given`, with the λs at the head of `f` taken off (β). The annotation of a typed binder goes with its λ, as in [`Self::beneath_its_binders`]. Arguments go
    /// `f` is found by the holder's name and then held to its type, which names the holder. What is shown hangs on that type, which is listed as read, and on
    /// `Globals::data/record/def` are not the evaluator's RECORDED accessors, so a task's own trace
    /// `Globals::data`, listing a read of the declaration's INTERFACE (crate::incr:
    /// `Globals::record`, listing an interface read (as [`Seen::data_read`]).
    /// `lent`: [`super::Lent`].
    /// `let` around what it eliminates. Only the `let` of an `elim e [ … ]` with no motive gives way, where `e` comes to a constructor whose case can be taken
    /// `mutual` block share such definitions, `antt_matches::sem::Sem::shared`): `t` with each such reference replaced by the
    /// `name` as [`antt_text::show::Home::written`] gives it. The question how the file's
    /// `nodes` more have been looked at. If none are left, the room has given out.
    /// `None` also where [`Self::at_by_beta`] answers so.
    /// `None`: a name there does not unfold, or there were too many steps or too little stack.
    /// `None`: too little stack was left.
    /// `opened` for the copier. Left out: a field's name that the group's own text binds somewhere, and a name whose value's head the kernel did not
    /// `part` of `whole`, an admitted definition's type or body, in nodes that are made for that definition alone, each once. What is remembered here and in the copier goes by the
    /// `pre zero` and then to a case of `pre`, where `elim (elim 0 as …) as …` would not be read. An eliminator's cases that are definitions which antt numbered are written
    /// `rec_below` is called. `read`: the bodies that may be looked at. It gives up after `looks` nodes, which it counts down.
    /// `rec`: as for [`Seen::new`].
    /// `room`: the bound on this walk's work ([`Unfolded`]). What a name stands for may name others that cannot be written, each of
    /// `Some` if each of `terms` has at most as many nodes, written as a tree, as a goal's print has bytes ([`crate::report::GOAL_PRINT_CAP`]). What puts an
    /// `Some` if the type of `d`, unfolded where `assumed` hold, has one element at most by its shape: an empty type, `∥ A ∥₁`, a path with both ends or `Id` in a set,
    /// `stays`: the nodes that must keep their numbers (`antt_text::copy::InPlaceOf`). They are left alone, with all beneath them.
    /// `t` beneath a `let` for each of `marked`, which `copy` marks, and for each definition that no text can write and that their types and bodies name, except a plain shorthand, which is
    /// `t` is paid for, and stands for `meant`. `None`: more than [`MOST_PAID`] are, which counts as room that gave out. The copier unfolds only so many in
    /// `t` was printed into the group's report: lists, for each constructor that it mentions, who else
    /// `t` with the λs at its head η-contracted, all or none: `λ p. λ q. op a p q` is `op a`; `λ k. W (V k)` and `λ x. λ y. f x x y` stay.
    /// `t`, a term that stands at `standing` in a text shown at `place`, with each twin in it written by its `abbrev` `h` where that gives a text ([`super::twin`]).
    /// `t`, an application of a definition whose name cannot be written, or such a definition alone, with that definition unfolded once: [`Self::stands_for`]
    /// `terms`, each as it reads beneath one binder more than it stands beneath. `None`: one is too large ([`Self::small_as_trees`]), or too little stack was left.
    /// `where`-bound function by its own name inside its declaration; a field of an `open` line's value by the name that the line gives it, within the line's reach; a twin by
    /// `whole` at which the item's own name begins, if that matters. [`Seen::texts`] is asked with a name alone. This is asked with the item, so it also knows the ways that
    /// `work`, all or nothing: if it answers `None`, the room that it drew and what it paid for are given back, but not what it spent of [`MOST_MEASURED`].
    /// `work`, handed this with the recorder for a refusal's words: what it asks of the tables is a read of a refusal that is kept, and of no group that a later run admits. (What the kernel reads
    /// `written`: the calls that the read-back of a normal form kept, sorted by `computed`. One of them is shown in the place of what it has computed to.
    /// a closure to look those up by. `context`: where `t` stands; with none, whether the call is well typed is not asked.
    /// A copy that was told no cap has a goal's room: it is all that its reader is shown, and nothing cuts it ([`Seen::for_a_declared_type`]).
    /// A definition's body, listing a BODY read (and the interface's).
    /// A definition's body, listing a BODY read and no other: for whoever looks at the body and at nothing of the interface. (Of a definition that
    /// A definition's interface, listing an INTERFACE read.
    /// a derived definition: at its data type's). For any other item no look is noted for that.
    /// A function that a `where` block binds, `f.@where.g`, counts too: no text of any
    /// A look-up goes through the instances in scope.
    /// A name for `item` that a line in force at `place` has brought, and that nothing of the declaration hides.
    /// A name for the definition `d`, of the whole name `whole`, that a line brought with exactly `passes`, and that nothing of the declaration hides.
    /// A printer over everything the kernel has admitted, on the task's stack budget ([`Seen::stack`]).
    /// A task's step limit. No read. It is in every RECORD's key, by its exact value. A checked file states it, and serves that value alone
    /// about an item that was declared under some `module _` block, and has not left it, notes a look at its row, as [`Seen::row`] does (for
    /// about the module is listed with its answer.
    /// Adds `it` to `lets`, with its type and itself as a term, after what its type and body name. `marked`: the copy marks it, so it is bound also if it is a plain shorthand.
    /// admit as a definition.
    /// An item's name as it is written inside the checked module ([`antt_text::show::Home::short`]): one of the module's own items loses the prefix. It goes by
    /// and such a definition has no row.
    /// and the task has looked through the bodies `read`. A function is shown so only if
    /// answer. Or of one of the prelude's operators, which are in
    /// antt made.
    /// antt writes `f.@where.go` and no text can write so: its body at the level arguments, applied to the arguments of `t`, β-reduced on
    /// Any other is given out as what it comes to at its head ([`Self::comes_to`]); in the second walk, as the datum that it computes to ([`Self::computes_to`]).
    /// application. The one is shown that this declaration unfolds by its own line; failing that, one of this module or of a module above
    /// argument under a binder walks it as a tree, and a term that is shown may be a graph that unfolds to a far
    /// as [`Seen::row`] does; asked by a KERNEL id, a miss notes one at the row of the data type that the
    /// As [`Table::get`] does.
    /// As `TableData::new` does.
    /// at the row, whose hash holds what stands for the code ([`Table::enter_tactic`]).
    /// be written, at a place where it unfolds ([`Self::what_holds_its_body`]). A λ is taken off
    /// beneath a `let` that would be applied: `(let y : ℕ = 0 in λ n. y) a`, for which antt synthesizes no type, is `let y : ℕ = 0 in y`. `None`: an argument is too
    /// beneath binders", lists where the two differ).
    /// beside each print whose text may land in the group's report; each use says that it does, or why
    /// binds anywhere ([`Table::bound_in_the_group`]), the declaration in hand, a constructor of it or a sibling of its `mutual` block, a `where`-bound function, or a
    /// body unfolds the private definition with it, since the one symbol entails the other: so there its name, which cannot be written, gives way to its body. The
    /// brought, or a variable that the declaration's group binds is an operator that has one of its parts: two operators that share a part are read together
    /// can be written by that definition's name ([`Self::by_the_sealed_name`]): that counts as a plain shorthand.
    /// can name ([`Place::unnameable`]): each such is an implicit argument that the copier leaves out, by the copier's own test
    /// component is taken; where it is a `let`, the projection and the arguments go beneath it. So too what is applied at dimensions: a λ over all of them
    /// constructor is eliminated ([`Self::case_taken`]). Except for a plain shorthand ([`Self::stands_for_within`]), the name keeps its mark
    /// constructor, say), so it lists an interface read of each declaration that `wanted` points into.
    /// constructors and their fields. Each question notes a look at the row that it asks about or finds,
    /// copier calls it (`antt_text::copy`'s `Walk::reference`): the header has no text for the name, or only a qualifier for a module above the
    /// declares. (Those lines and blocks are in the record's key: no read.)
    /// definition among these may unfold: no body is read.
    /// definition with no implicit position that unfolds everywhere to that very type, at whatever level, as a library's own `Path` does: the text then
    /// definition's body at the level arguments, applied to the reference's arguments, β-reduced on terms
    /// definition's own. How the header lets the name be written is listed as read, as it is when the name is printed.
    /// dimensions, and projections: of a projection from such a `t`, or of its application at dimensions, [`Self::comes_to`] may have something to do.
    /// does not see these reads).
    /// does not stand for `λ A x. op {A} x`.
    /// eliminates is brought to ITS head's form first; and where that is a constructor, the case is taken ([`Self::case_taken`]). So `pre (dd zero)` comes to
    /// entailed by one of them, standing in the bound of a symbol that holds.
    /// every key.
    /// every name is out of reach
    /// Every sort's derived-definition entry, by `(DataId.0, sort index)`. It lists NOTHING, so each
    /// every term is printed as `0`, and every name is out of reach
    /// every term is printed long, at one of 50 lengths
    /// Every way to write `item`, whose whole name is `whole`, in this module otherwise than whole, the best first ([`antt_text::show::Home::ways_to`]); and the byte of
    /// extensions enabled, and every key holds both.
    /// field that an `open` line above it brings, or an operator of the blocks around it. No read is listed: all of it follows from the group's own text, the blocks around it and
    /// field. Lists an interface read of the record, whose hash covers its fields. For the row itself:
    /// For [`super::shown_calls::Context::fields`]: the fields that a text here can name, of each of `variables` whose type is a declared record at all its parameters. `over`: how many
    /// For a print that is only measured, and by whose length counted work goes: its copier knows no mount, folds nothing, and takes every module to be in reach.
    /// For an answer that is made when the check is over, perhaps on another thread than the one that checked: `stack`, the calling thread's budget, is what
    /// for each argument. The λs that are then left over at the head are η-contracted if all of them can be (`λ p q. op p q` is `op`:
    /// For the core's looks, each of which lists its own read.
    /// For the session, which holds all three. `rec` must be the recorder of the group that is about
    /// form there. Of several, the one whose whole name comes first.
    /// generated the name (`hint.@generated`: the value of an `open` line that is a call), or it is out of reach
    /// go down from a module's start: `Q.T.Below`, `Z.K.x`. The same question is listed as for [`Seen::written`], and the look at the item's row is noted.
    /// group gets no record.
    /// hand declares, or that the group binds in its own text: `x` under `◌x◌`. No binder can be written so. The question is listed with its
    /// has a constructor of that name, and a read of its declaration ([`Recorder::printed`]); and, for each item of another
    /// has no body to show, they have more nodes than the room has bytes, or `t` is too large.
    /// has no body, a sealed one above all, such a read holds for as long as it has none: it does not go by what is sealed.)
    /// header lets it be written is listed with its answer, where that can change ([`Recorder::written`]).
    /// header lets the items in the body be written: all are listed as read.
    /// header lets the items of other modules be written is asked of [`Seen::written`] and its kin, which list the question.)
    /// holds: the group's text, the `open` lines above it and its `where` blocks.
    /// how many calls ran out of steps in this walk ([`DEAR_CALLS`])
    /// how many level parameters have names in this copy: one past them is a level metavariable
    /// how many nodes may still be looked at ([`MOST_MEASURED`])
    /// How many nodes more may be looked at ([`MOST_MEASURED`]). `None`: none, which counts as room that gave out.
    /// How many of a context's first entries the terms of [`Self::passed`] may name: the parameters of the blocks in which the nearest line stands.
    /// How many parameters of the blocks of `gl` the lines give, if they give terms.
    /// how many steps [`Seen::comes_to`] has made
    /// How the item of the whole name `whole` is written where no shorter text for it can be and no path leads from this module to its own
    /// id names is learned only from the methods above, which list the read. (The arena does hold the session's history: which names and nodes were
    /// id points into.
    /// If `body` is that of a function by clauses, `λ p̄. let f.@elim = elim … in λ r̄. f.@elim ā`, and `given` arguments are fewer than `p̄` and `r̄` together: how many
    /// If `d` is a sealed definition, `d : A [ψ ↦ d.@unfolding]` (spec §4.14; with a proof, as [`Self::by_the_sealed_name`] says), and `ψ` holds at the place that `room` is of: what `d` equals there, at `levels`. By the
    /// If `elim`, the eliminator of `sort`, is applied in `args` to a constructor: what that computes to by the ι-rule, made on terms. It is the constructor's case at
    /// If `t` applies the definition that antt admitted for a function's eliminator alone (matches §9.8a): the call of that function which unfolds to `t`, if a text can write it.
    /// If `t` is an eliminator applied whose motive or some case is a reference to a definition that antt made of it (`f.3 A`: the functions of a
    /// If the body mentions a binder that it stands beneath and does not bind ([`super::shown_calls::Solution`]).
    /// If the declared record `id` opens its field `k`: whether the text being checked looks through that. Notes a look at the field's row.
    /// If the eliminator of `sort` has its motives and cases among `given` arguments and not yet what it eliminates: how many arguments it lacks up to that one, the
    /// If the head of `t` is a definition that antt made and numbered ([`Self::numbered_by_antt`]), which no reader can write: its body, applied
    /// If the head of `t` is another module's private `abbrev`, which a reader of this module cannot write, or a `where`-bound function, which
    /// If the host names `d`, or the `abbrev` whose twin it is ([`crate::session::CheckOptions::heads`]): that definition, and the places of its parameters that a call of `d` lacks.
    /// If this is a read of the body of a definition that has none: a look at its row.
    /// implicit. A function's implicit arguments stand in its leading telescope alone, so the type that is expected at the place has a plain Π for each.)
    /// indices among them.
    /// interface and its body, and of an imported one how the header lets it be written. A "yes" for what is no definition lists that item's declaration. A
    /// is [`Self::opens`]'s to say.) antt gives a `let` the type of its body, so a `let` counts if its body does.
    /// is met by them. A `let` at the head stays, and what stands beneath it is brought to its head's form, with the arguments; an eliminator goes beneath a
    /// is written applied, with what is applied. The tests are those of `antt_text::copy`'s `open_an_elim_keeping` and `nothing_always_shown_is_left_out`, or stricter:
    /// it cannot be folded.
    /// It counts toward what the walk may look at ([`MOST_MEASURED`]). With nothing left to look at, `t` counts as holding such a thing, and the call keeps its mark.
    /// it lacks. `None` also where one that it lacks is bound by no plain λ: a dimension, a cofibration, a proof. (The kernel's λ does not say whether its argument is
    /// It lists no read, and nothing checks that this is safe. It is safe only if the caller passes the name of an item that it already holds:
    /// It lists NOTHING: it reads the names of the
    /// it need not (crates/antt-elab/clippy.toml).
    /// it or a host's table says that it passes it on at those ([`crate::passes::Row::gives_its_levels`]). They must name no parameter but the first `here`, those of this file's `module` line.
    /// it would be without those parameters is not looked at. That "yes" lists the definition's row.
    /// it; then one that the header brings; then any other, by its whole name. Of two alike in that, the one whose whole name comes first.
    /// items that a term mentions, and whether two constructors share a name. Call [`Seen::printed`]
    /// its `abbrev`'s name. The copier knows the place. The look at the row is noted.
    /// keeps its body's hash too.) A definition with no row is none.
    /// kept for `t`, or `t` stands at another depth.
    /// kernel's ι-rule has it (`FieldKind::Rec`). Where the field is itself a λ, `field ȳ` is its body. `None`: as for [`Self::case_taken`].
    /// large ([`Self::small_as_trees`]), or too little stack was left.
    /// larger tree. A call with a larger argument is shown as it stands. So is every call once the walk has measured all that it may
    /// leads to its module, and no module that the file reaches passes it or that module on.
    /// leave out more. It leaves out less where a later argument of the same name is written, or two implicit arguments might wait for each other.
    /// lines brought there (`Copier::knowing_the_opened`; the look at each one's rows is noted when the copier first asks). An answer
    /// listed as for [`Seen::written`], and its answer holds every way: so whoever goes through the texts needs no read of their own.
    /// listed as read.
    /// listed. Whoever goes on to name one asks of that one, which lists the read; and a comparison can only be stuck on one whose body it has asked for.
    /// means the same. (One at a fixed level, `(A : Type 0) → …`, takes no type of another level, so it counts as something else.) But in a group
    /// meanwhile stays in the task's trace.)
    /// module can write such a name. That answer goes by the name alone, and no look is noted.
    /// module of its own, but for a definition, whose helpers are told by their names. It is for a datum of a message or a goal alone.
    /// module that it mentions, how the file's header lets it be written: by a name that a line brings it under, behind a qualifier, or whole
    /// module that passes the item on, as in a term that is printed here ([`Self::out_of_reach`], which lists the read).
    /// module's, a name that the header brings, or a name of the prelude's, tactics included. The questions about the module and the header are listed
    /// name that begins so is hidden there, and is written behind `package.`: something of the declaration's own, an item of the
    /// need be, and reads back.
    /// no fixity for it there, so only its prefix form is sure to be read. Something gets in the way if a `where`-bound function of the declaration is spelled
    /// node, and two definitions share a node or not by how they came into the session.
    /// nor in a record with a line `open f use *`.
    /// not installed is left out). It lists NOTHING, so each use says why it needs no read.
    /// Not looked at: a record's private FIELD, which the display writes like any other. `t` is walked as a tree, and each node draws on `room`.
    /// not unfold everywhere as `f : A [ψ ↦ f.@unfolding *]`, and its body as the ordinary definition `f.@unfolding`, which no text can write (spec
    /// noted as [`Seen::row`]'s is. A MISS tells the caller something too (that a data type has no third
    /// of its declaration is listed as read, so that the question is put again once a definition has the name.
    /// of its own; a call of `f` takes none. `None`: `d` is no such holder, `f` does not unfold where `assumed` hold, or the name of `f` cannot be written either, be it
    /// of such a group the header's ways hold no start for the word, so what it denotes is not looked at. The print is then longer than it
    /// One node more is looked at. (It counts toward [`MOST_MEASURED`] too, which [`Self::trying`] does not give back: many calls may each be looked through as far as the
    /// One step more of [`Seen::comes_to`]. `None`: there have been [`MOST_STEPS`] in this walk, which counts as room that gave out.
    /// one walk, and writes the rest by their names (`antt_text::copy`'s `UNFOLDINGS`).
    /// one, or else a field of one or a closed term ([`super::shown_calls::Index::fill`]). The function's declared type counts as read. `blocks`: the `module _` blocks that the place lies in. Of a function
    /// one. So it can be neither applied nor projected from.
    /// only some of what it reads, so it wants [`Seen::printed`] beside each copy, also one that is dropped when a later run admits the declaration.
    /// or a record of or a function into such. `None` at a definition that stays shut, or when the steps run out.
    /// or one that a `use` line brings (`Copier::knowing_what_hides_the_prelude`). It also says yes where no header was read, but of `Path` and `cap`, the words of two forms, which were always bare there.
    /// or the arena gave out, and then what is shown goes by how much of those was left.
    /// out before all that ([`Self::cases_of`]), also where it is stuck. What a projection there is taken from is brought to its head's form too, and where that is a tuple, the
    /// own form would be another λ. No text is known that comes to that.) `None`: it stands beneath none, and is such a term already; or too little stack was left.
    /// owner's rule a private definition may stand in a body that other modules see if that body's `unfolding` line names it. Whoever unfolds that
    /// parameters is written by its bare name. Anywhere else it is written by its module's whole path with its arguments. So in a closed
    /// passed with the λ: an argument is put in for the binder, and no text is left to show the annotation on. `None`: the stack gave out.
    /// past the first `named`. The surface's `elim` leaves out the levels, the parameters and the indices, and is not written if one of them holds such a thing.
    /// prelude itself is checked. No read: the prelude is compiled into antt, and the build is in
    /// private elsewhere or of antt's own making.
    /// proof first, and so does a `where`-bound function under such a line.) The annotation of a typed binder, which is kept under its λ (spec §4.4), is
    /// question that is listed is [`Seen::written`]'s, whose answer holds the module's half; the rest is in the record's key.
    /// record that a definition's call is of, and what a bare name means there. Each answer is listed as a read, or follows from what the record's key
    /// room goes, and fail.)
    /// Runs `work`, and leaves the supposed `use` lines as they were ([`super::Supposed`]).
    /// same term but for the numbers of its variables. The copier asks nothing of an argument that stands in a deeper context: it would tell no implicit argument and no level, and those
    /// says how. With the term: whether antt numbered the definition, or it is a plain shorthand. What holds a sealed definition's body is not unfolded where it
    /// scope in every text: an item can be declared `¬`, and is then written `(¬)`. The prelude is compiled into antt: no read.
    /// shape of each constructor's declaration (a closed number is copied as a numeral). It lists
    /// shorthand may be one that is out of reach, so it can be unfolded beside a mark that stays.)
    /// so used everywhere in this module ([`antt_text::show::Home::in_operator_form`]), and nothing of the declaration's own gets in the way. Otherwise there may be
    /// Something here depended on HOW MUCH was left before the limit `which` ([`Recorder::limit_felt`]): the
    /// something was unfolded in this walk that is no plain shorthand and that antt did not number, so the copy is to be tried
    /// stands a variable, a data or record type, a definition that can be written, or an eliminator, whose surface form states its motives. (Whether it has that form
    /// stands at an implicit position of it: antt reads the text `op` of `op : {A : Type 0} → A → T` with an `{A}` inserted, so that text
    /// stands at the field's own indices, which the declaration gives as terms over the parameters and the earlier fields; not for a field that is a function into one.
    /// stands there, after its elaboration ([`super::Teller::tell`]). No table holds a data declaration that was refused, so the refusal lends it
    /// stands. Narrower than [`Self::cannot_be_written`], which also holds of names that antt made. Some of those a text can write in another way, at some places: a
    /// steps count against [`MOST_MEASURED`].
    /// takes first, so its bare name could mean it applied to others.
    /// takes no such term where antt synthesizes a type, and asks what an argument tells of the argument as it is shown
    /// term an item that takes a variable of the blocks is never bare. `also`: as for [`Seen::placed`].
    /// term with no type, as a refused declaration's print may hold. The task assumes nothing, so the call and the datum are equal wherever they are shown. The task's
    /// terms (`Copier::unfolding_what_cannot_be_named`). What unfolds everywhere is unfolded so, and a sealed definition whose name cannot
    /// that binds the word somewhere, whatever the header brings under it counts as something else, a library's own `Path` too: for the length
    /// that is a function into the type, the hypothesis is `λ ȳ. elim … (r ȳ)`: [`Self::hypothesis_of_a_function`].) The λs of the case are taken off (β). antt reads no
    /// that is a module's name ([`super::around::Nodes::module_of`]). No module that comes or goes elsewhere can change that, so long as a module declares nothing that is spelled like a child
    /// that is being checked: an item of its own, or one that a `use` line brings (`Copier::knowing_what_hides_the_prelude`). Not a
    /// that is named. To apply that takes another node than an application.)
    /// that was declared under some of them the bare name is written, which means the call at those blocks' own variables ([`Self::inside_the_blocks_at`]): so
    /// The `abbrev` whose twin `d` is, by its name. No read: a name alone, and the twin stands in a term that the task has in hand.
    /// the `open` lines above it, which are in the record's key.
    /// The answer is listed as read.
    /// The answer: whether a blank is known to be left that no type decides and that antt does not look up.
    /// The arguments of `t x̄` under `λ x̄`, where `t` has the arguments `args` and `x̄` are `lacks` variables: `args`, moved under those λs, and then the variables.
    /// The body of `d` at `levels`, applied to `given`, β-reduced on terms. The body is listed as read. `None`: it has none, an argument is
    /// The call of `written` (sorted by `computed`) that was kept for `t`, as a call of the place where `t` stands: beneath the `let`s of [`Self::beneath_lets`] it is shifted as the term was. `None`: no call was
    /// The call that `t`, an application of an eliminator, is displayed as (`shown_calls`) where the symbols `assumed` hold
    /// The calls that an eliminator in a function's body may be, if they can be shown by name. The function's body counts as read.
    /// the case would therefore not be taken, and `elim (nd g) as …` would be shown.
    /// The code behind a tactic's row, by the number that the row holds. It lists nothing: whoever has the number has looked
    /// The constant `d` of an `unfold … in` of `x`, at `levels` and `args`, as the field of `x` that it is: `(x a).law b`. `None`: `x` cannot be written, or does not unfold under the line;
    /// the constant does not stand beneath its λs, `let`s and record values alone, at the variables of those λs; or `x` is private or abstract, so that nothing has held the field to one element, and the reader is to see what it waits for.
    /// The copier puts `e` back in the eliminator's place (`antt_text::copy`'s `with_what_it_eliminates_in_place`), but only after this look-through runs. Without this function
    /// The data types of this module, of those that have come so far, that have a constructor `name`, by their whole names. Which they are is listed as read.
    /// The datum that the closed call `t` computes to: constructors that can be written here, and literals, in no more nodes than the call has, since nothing tries
    /// The declared name of `id`, if that is a definition that was admitted without its body, since it or its `mutual` block has holes
    /// The definition named `whole`, a name that is known to be taken. If a data type, a record or a constructor has the name, the interface
    /// The definition of that name. No read: the name is to come from a print that shows the definition, or from a symbol that the task has read, which enters a session with its definitions.
    /// the definitions that `let`s bind in the last walk, each with the value of its `let` ([`Seen::beneath_lets`])
    /// the definitions that have been found to have a name here
    /// the definitions that the task has unfolded ([`Place::read`]); none where the copier is told of no place
    /// The derived-definition table entry of sort `s` (`Table::derived`). Lists an interface read of its declaration, and notes a look at the SORT's row, as
    /// The directory of all admitted data declarations: of any data type, its
    /// the fields, each recursive field followed by its hypothesis, which is the eliminator of the field's type at that field, with the same motives and cases; then the arguments that are left over. (Of a field `r`
    /// The first constructor of `sort`, a type with no indices, that has no field and no dimension, and that a text here can write.
    /// The first row, in table order, that stands for one of `wanted` in the kernel; the look at it is
    /// The fixity under which a line brings `item` as `name`, if one may and it `takes` the name.
    /// the group's own or compiled into antt.
    /// the group's read recorder (one that is not enabled keeps no reads)
    /// The holes of the text of the top-level group that is being admitted ([`Table::holes_of_the_group`]). No read: it is of the group's own text, which is in its key.
    /// The hypothesis of the recursive field `field`, a function of `arity` arguments into the type that `elim` at `shared` eliminates: `λ ȳ. elim shared (field ȳ)`, as the
    /// The ids of the built-in prelude's items that the elaborator builds terms from; `None` while the
    /// the items that [`Seen::can_be_written`] has found to be written as they stand
    /// the look is noted.
    /// The mark for the item `whole`, to which no path leads.
    /// The module that declares `id`, and its own name. Of a definition with no row: no module, and its whole name.
    /// the most bytes of the copy beneath those `let`s, if that is less than a print on one line may have
    /// The operator by which a type of paths is written at `place`: one that is defined as that type, whose body the task has read, as for [`Self::shown_call`], and that is read in operator
    /// The path to the item `whole`, whose own name is `name`, through a module of the header that passes it on ([`Of::PassedOn`]). `None`: there is no such module, or no path leads to it.
    /// the prefix, and by which modules BENEATH this one the file reaches through its imports. No key holds
    /// the prelude admits them before there is a second hand, and an id is issued once.
    /// the room gave out in this walk
    /// the room goes.
    /// the room of a first walk
    /// the row of `f`.
    /// The row of `item`. Lists a read of it.
    /// The row of a name, as far as its hash covers it ([`Row`]). Notes the look
    /// the second walk's length. `None` also if `t` is large, has a free variable, or is refused by the kernel's rules as `antt-values` has them, which refuse a metavariable, a level parameter, and a
    /// The session's term arena. No read: of another declaration a term holds only the id, and what an
    /// the shift of the term beneath those `let`s
    /// The stack that a task may use. No read, and it is in NO key: how much is left depends on
    /// the stuck eliminators that have been paid for, and stay as they are
    /// the symbols of the `unfolding` line of the declaration in whose body the term is shown ([`Place::symbols`]); none where the copier is told of no place
    /// The table id of a record's `k`-th field (its projection function `R.f`); `None` if it has no such
    /// The text of what it comes to need not fix its type, as the name did: it may be a λ, a tuple, a constructor. The copier sees to that. It
    /// the thread. Ask it only in order to refuse at the limit, since such a refusal is not kept, or say [`Self::limit_felt`].
    /// The two are equal by unfolding `h`, whatever stands at the positions that the twin lacks.
    /// The ways to write `name` in this module other than its whole name, the best first ([`antt_text::show::Home::texts`]). The same question is
    /// The whole name of `d`, for the words of the audit's panic (`crate::session::audit_shown_calls`).
    /// The whole name of `item`.
    /// The whole name of the module's own item that `name` can mean at the place: of the nearest named block around it that has one, else of the module. Each question is listed.
    /// The whole name of the own item `name`, if a host's term of this group means something else by `name`. The question is listed as for [`Seen::written`].
    /// The word is judged at the place, inside `blocks`. A `Path` that was declared under some of them stands there at their own parameters and level parameters (spec
    /// The work of [`Self::stands_for`], which gives the room back if this answers `None`. With the term: whether it has been looked through and counted
    /// there gets no answer: its call does not unfold, so nothing hangs on the answer, and a group that has not read the body is not to hang on it.
    /// things what the display then does: it is yes of a function whose name the place cannot write, which the display prints unfolded (the case "beneath a projection, and
    /// This runs for every definition that a printed term mentions, and [`Self::out_of_reach`] lists a read at each call. So that is called only where the
    /// those stand for its first arguments, and nothing is chosen there. `None`: the call is written with all its arguments, wherever the place lies.
    /// those.
    /// to be elaborated: a read is listed there and nowhere else.
    /// To how many level parameters and variables of `blocks` a use of `item`'s name stands applied there, unwritten. `None` if `item` has no row in a block that it shares with them.
    /// told: the outermost, the one that it waits on, and so on down to what is no elimination. The read-back keeps a call of its own only where the answer is no. The answer is not in all
    /// too large ([`Self::small_as_trees`]), or the stack gave out.
    /// twice, and `value` comes to a constructor whose case can be taken ([`Self::case_taken`]). That `let` is what antt makes of an `elim e [ … ]` with no motive (matches §12.3).
    /// Two functions may have one eliminator (`plus n m`, and `m + n` that matches on its second argument). Each is convertible with the
    /// type of `d` is listed as read.
    /// unfolded where it stands. The `let`s are as [`antt_text::copy::Binding`] says. Each definition is closed and unfolds here, so the term converts with `t`. `None`: one
    /// use says why it needs no read (crates/antt-elab/clippy.toml). For one sort's entry:
    /// variables the context has.
    /// went by. All of those are among the group's reads.
    /// What `(let x : T = value in under) args` computes to by ζ and ι, if `under` is an eliminator that eliminates `x`, which stands nowhere else in it, so that nothing is copied
    /// What `pass` answers, a pass over terms that puts arguments under binders. Each node that it visits is charged to the walk ([`MOST_MEASURED`]), and it does not enter
    /// What `t` comes to at its head, on terms: a definition there whose name cannot be written is unfolded ([`Self::unfolded`]); what an eliminator there
    /// What a "no" hangs on is listed as read. `blocks`: the `module _` blocks around the place for which the word is written; none for the file's top level.
    /// What a "no" hangs on is listed as read: that the module has no such item and the header brings none; or the definition's row, its
    /// What a copier is told of the fields that the text being checked looks through (`antt_text::copy::Copier::knowing_the_parents`), each answer listed as a read.
    /// What a copier is told of the items' implicit positions (`antt_text::copy::Copier::knowing_implicits`), each answer listed as a read.
    /// What a look that fails drew of the room is given back. What it spent of all that the walk may look at is not: else each of many calls could be looked through as far as
    /// What a name of `gl` that passes `passes` stands applied to, in a context of `depth` entries inside `blocks`, where the level parameters have `bounds`: levels and terms. `Ok(None)`: the item takes nothing of it, or a level is not given or too large.
    /// What has been paid for inside something unfolded, with what it stands for. The copier asks about each again when it comes to it, which then costs nothing.
    /// What is shown hangs on the term, on which bodies the task has read, and on the rows and the bodies of the definitions that the answer
    /// What is shown then hangs on the definition's row and body, on the rows of the definitions that the body names, and on how the
    /// What is shown then hangs on those definitions' bodies and on how the items that they name are written: all are
    /// What no text of the module can name is unfolded, as in a goal ([`Self::stands_for`]).
    /// What the `open` line under the field `k` of `id` lists ([`super::Global::lends`]).
    /// What the copier is given so that `room` starts afresh at each walk, and the copy is tried (`antt_text::copy::Copier::keeping_a_count`; [`Unfolded`]).
    /// What the names of the checked module's own items begin with: `lib.M.`. No read: it is in every key. (`Seen` hands out no more of [`Table::home`]: how the
    /// What the row stands for in the kernel: which item, of what kind, or that it was not admitted.
    /// What the trial judges.
    /// what the walk knows to have no free variable ([`Unfolded::known`]). `None`: the walk may look at no more, which counts as room that gave out; or the stack
    /// what this walk has measured ([`Seen::small_as_trees`]): each node's size, and whether it has free variables
    /// Where `room` gives out, the answer is no.
    /// where the hashes of `globals`' items are kept ([`Table::digests`])
    /// Where the header has a qualifier from which a path goes down, a look at the row of each item that is copied is noted
    /// Where the match found nothing for an argument of `call`, a variable of `context` that has the argument's declared type stands for it, if there is
    /// Whether [`crate::session::CheckOptions::heads`] is given. No read: that is in every record's key.
    /// Whether `case`, the case of the constructor `con`, is a λ over each field and hypothesis and then over each dimension. (A case may leave its dimensions unbound: a path
    /// Whether `id` is an axiom: its row says so ([`crate::elab::Global::axiom`]). Notes a look at the row, whose hash pins the answer either way.
    /// Whether `id` stands by its signature since it was refused. (No read: only the words of a refusal hang on it.)
    /// Whether `item` would be printed as the mark `‹out of reach …›` if no shorter text stood for it ([`Self::out_of_reach`], which lists its answer as read).
    /// Whether `item`, whose whole name is `whole`, is private to another module, so that no text of this module can name it
    /// Whether `name` is a part of the name of an operator that a `use` line of the file's header brings, that a declaration at or above the group in
    /// Whether `t` has at most [`MOST_LOOKED_AT`] nodes and mentions a twin. Most terms mention none, and this look is cheaper than the fold.
    /// Whether `t` holds what a print always shows (`antt_text::copy`'s `always_shown`): a metavariable, or a level metavariable, which is a level parameter
    /// Whether `t`, which would be shown in the place of a name that cannot be written, is itself text that antt reads:
    /// Whether `whole` is a data type's name followed by `then`, which no text can declare. No read: a data type is there before what is derived for it.
    /// Whether `word`, a name of the prelude that antt writes bare, means something else in the module that is being checked: an item of its own,
    /// Whether a `let` of the last walk binds `d` at `levels`.
    /// Whether a `use` line in force brings a name that passes something to `d`.
    /// Whether a `use` line of the file's header brings `spelling`, or a declaration at or above the group in hand declares it, or it is the prelude's and the file declares it anywhere
    /// Whether a call of `d` can be shown by the name of `d`: the user wrote the definition.
    /// Whether a definition of this module, or of one that it reaches, stands by its signature ([`Self::stands_by_its_signature`]): in a run with no holes, none does. No read is
    /// Whether a definition whose name cannot be written, or that antt numbered, stands at the head of `t`, beneath applications, also at dimensions, and projections.
    /// Whether a kernel item of exactly that name exists; the question is listed with its answer.
    /// Whether a path leads to `node`.
    /// Whether a print of `h` at `args`, which stands under `depth` variables in a goal's record, writes none of the arguments that were `chosen` and that no text
    /// Whether a test's display has put every name out of reach.
    /// Whether a text of this module can write the name of `d` ([`Self::cannot_be_written`]), and antt did not make and number it.
    /// Whether an eliminator, a definition whose name cannot be written or that antt numbered, a tuple, a λ over a dimension or a `let` stands at the head of `t`, beneath applications, also at
    /// Whether another constructor can be written as `c` is here: one of `c`'s whole name ([`Recorder::shares_its_name`]), or one with which it shares its name in this file ([`Self::shares_with_the_header`]). The answer is listed as read.
    /// Whether antt made `d` and numbered it, `f.@3`: of a motive or a case, or of a solution that is worth sharing. No text can write such a name,
    /// Whether antt synthesizes a type for the text of `u`, by its form, as `antt_text::copy`'s `Walk::is_read_with_its_type` asks, and stricter: at its head
    /// Whether antt synthesizes no type for the text of `t`, whatever stands around it: it is a λ with no type on its binder, a tuple or a record value, or a `let` around
    /// Whether every eliminator that waits in `t`, the term of a stuck value, is shown as a call ([`Self::shown_call`]) of which each argument is
    /// Whether its looks are listed where those of `other` are.
    /// Whether no text of this module can write the name of the definition `d`: it is private to another module, a `where` block binds it, antt
    /// Whether no text of this module stands for `item`, a data type, a constructor or a record type: it is private to another module
    /// Whether something nearer than the libraries is spelled `name` where a text of the declaration at `place` is shown, so that a whole
    /// Whether the bare `name` of a definition is read otherwise before a dot in the declaration at `place`: it is being declared there, or a module has it too. The question
    /// Whether the bare word `Path`, by which antt writes a type of paths that the kernel holds unfolded, means something else in the module
    /// Whether the body of `d`, with the parts that antt has made definitions of their own, holds a recursion: a case of an eliminator uses a hypothesis, or a data type's
    /// Whether the definition `d` equals its body where the symbols `assumed` hold: it is no sealed constant, or each symbol of its seal is among them or is
    /// Whether the definition `d` was declared by a text and is private to another module or out of reach: no text can write its name, wherever in this module the text
    /// Whether the definition `d`, of the whole name `whole` and the row `row`, is private to another module or out of reach ([`Self::would_be_marked_out_of_reach`]).
    /// Whether the definition `d`, of the whole name `whole`, would be printed as the mark `‹out of reach …›` where nothing nearer hides a name: no path
    /// Whether the eliminator of `sort` at `levels` and `args` is written `elim x as (…) [ … ]`, and antt reads that. If so: which of `args` is eliminated, and each case that
    /// Whether the group binds `name`, or a pattern of it has that label: no name that the display makes is spelled so.
    /// Whether the module being checked is that of the record `id`, whose row is `record`, or below it.
    /// Whether the node `part` may stand in a plain shorthand: no elimination, no binder but a λ's or a Π's, no name that
    /// Whether the operator whose whole name is `whole`, and which is written `bare`, is sure to be read in operator form in a text of the declaration at `place`: it can be
    /// Whether the prelude, which is open in every file, has an item `name`. The prelude is compiled into antt: no read.
    /// Whether the session holds the item that `form`, a node of a term in hand, names, if any. No read.
    /// Whether the stuck eliminator `t` can be shown as it is ([`Self::can_be_written`]). It is paid for once.
    /// Whether the text at `place`, and all of its blocks to which it leads through types and declarations, has the blocks' items at their own levels and parameters alone. Not if a
    /// Whether the text being checked looks through the field `k` of `id`: for the label `wanted` under its own name, or with none for every name.
    /// Whether, somewhere in the declaration at `place`, the bare name `name` means something of the declaration's own: a variable that its group
    /// which gets its row once the group is admitted, and what antt made for some declaration. Nothing at hand says which blocks' variables it
    /// which its row tells from a hole.
    /// which may name two more: they all draw on the one count. A name that keeps its mark gives back the room that it drew.
    /// Which native extension a data type is bound to. No read: that is fixed by the build and by the
    /// Which of the first 64 arguments of `head` a text at `place` leaves out as a rule, a bit for each: the implicit ones, and the variables of the `module _` blocks around both `head`'s declaration and `place`.
    /// with their answers. The prelude is compiled into antt: no read.
    /// without any parameter. Any other item of the module that has no row is written whole inside blocks, with all its arguments: the group's own,
    /// would be written out, `map {A = A} {B = B} f xs`. Each of `ȳ` gets a λ over a term. (Were one of them a dimension, the kernel's
    /// written ([`Seen::written`]).
    /// written as anywhere ([`Self::twins_folded`]). The blocks' variables are the type's leading binders, so a sibling stands there at all its parameters.
    /// written first. Nothing stops code from looking at that.)
    /// §4.12): inside `module _ {ℓ} (A : Type ℓ)`, `abbrev Path : A → A → Type ℓ` takes no type. So if those blocks have any, it counts as something else there. What
    /// §4.14). Where `ψ` holds the two are equal, and `f` is what the author wrote. The holder takes a proof first if the body was elaborated under symbols
    again: std::cell::Cell<bool>,
    args.iter().fold(f, |f, u| match ts.get(f) {
    args.reverse();
    args: &[TmId],
    AsItIs,
    assumed: super::LineSymbols,
    bound: std::cell::RefCell<Vec<(antt_text::copy::Instance, TmId)>>,
    by_the_header_alone: bool,
    callers_stack: Option<antt_terms::StackBudget>,
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    copies: std::cell::RefCell<crate::hash::Map<TmId, crate::hash::Map<TmId, TmId>>>,
    dear: std::cell::Cell<u32>,
    digests: &'a antt_text::digest::Digests,
    f: TmId,
    fell_short: std::cell::Cell<bool>,
    fn a_line_names(&self, d: DefId, room: &Unfolded) -> bool {
    fn a_look_that_fails_gives_back_the_room_and_not_the_work() {
    fn another_path_is_meant(&self, blocks: &super::ModulePrefix) -> bool {
    fn arguments_that_its_clauses_lack(&self, body: TmId, given: usize) -> Option<usize> {
    fn as_a_field(
    fn at_by_beta(&self, f: TmId, given: &[TmId], room: &Unfolded) -> Option<TmId> {
    fn at_its_arguments(
    fn at_the_place(&self, arg: &super::shown_calls::Solution) -> Option<TmId> {
    fn beneath_its_binders(&self, mut body: TmId, most: usize) -> Option<(TmId, usize)> {
    fn beneath_lets(
    fn beneath_one_binder_more(&self, terms: &[TmId], room: &Unfolded) -> Option<Vec<TmId>> {
    fn bind(
    fn binds_its_dimensions(&self, mut case: TmId, con: &antt_terms::data::ConDecl) -> bool {
    fn body_applied(
    fn brought_by_a_line(
    fn by_the_sealed_name(
    fn can_be_written(&self, t: TmId, room: &Unfolded) -> bool {
    fn cannot_be_written(&self, d: DefId) -> bool {
    fn case_of_what_a_let_binds(
    fn case_taken(
    fn cases_of(&self, t: TmId, room: &Unfolded) -> Option<TmId> {
    fn charged<R>(
    fn choose_from_the_context(
    fn comes_to(&self, mut t: TmId, room: &Unfolded) -> Option<TmId> {
    fn computes_to(&self, t: TmId, room: &Unfolded) -> Option<TmId> {
    fn constant_of(&self, sort: SortRef) -> Option<antt_terms::syntax::ConRef> {
    fn copy(&self, ts: &antt_terms::syntax::Terms, whole: TmId, part: TmId) -> TmId {
    fn count(self, room: &std::rc::Rc<Unfolded>) -> antt_text::copy::Count<'a> {
    fn data_read(&self, id: DataId) -> Option<&'a antt_terms::data::DataDecl> {
    fn def_read(&self, id: DefId) -> Option<DefIface<'a>> {
    fn definition_or_a_read_of_what_is(&self, whole: &str) -> Option<DefId> {
    fn draw(&self) -> Option<()> {
    fn equals_its_body(&self, d: DefId, assumed: &super::LineSymbols) -> bool {
    fn eta_contracted(&self, t: TmId) -> Option<TmId> {
    fn felt(&self, met: &antt_text::refusal::Refusal) {
    fn fields_in_view(
    fn gave_way(&self, d: DefId) -> Option<String> {
    fn gives_a_proof(&self, d: DefId, assumed: &super::LineSymbols) -> Option<()> {
    fn gives_no_type(&self, mut t: TmId) -> bool {
    fn has_no_names(&self) -> bool {
    fn has_no_text(&self, item: antt_text::copy::Referent) -> bool {
    fn holds_what_is_always_shown(&self, t: TmId, named: u32, room: &Unfolded) -> bool {
    fn hypothesis_of_a_function(
    fn is_at_the_home_of(&self, id: RecordId, record: GlobalId) -> bool {
    fn is_bound(&self, d: DefId, levels: antt_terms::syntax::LevelArgs, room: &Unfolded) -> bool {
    fn is_free_at(&self, place: &Place, text: &str) -> bool {
    fn is_headed_by_a_name_no_text_writes(&self, t: TmId) -> bool {
    fn is_kept_from_here(&self, d: DefId, whole: &str, row: &Row<'_>) -> bool {
    fn is_out_of_reach(&self, item: antt_text::copy::Referent) -> bool {
    fn is_read_with_its_type(&self, u: TmId) -> bool {
    fn keep_to_the_blocks(
    fn kept_for(
    fn lacks_what_it_eliminates(&self, sort: SortRef, given: usize) -> Option<usize> {
    fn may_compute(&self, t: TmId) -> bool {
    fn may_stand_in_a_plain_shorthand(&self, part: TmId) -> bool {
    fn measured(&self, nodes: usize) {
    fn mentions_a_twin(&self, t: TmId) -> bool {
    fn one_line_of(&self, cap: Option<usize>) -> usize {
    fn opened(
    fn opens(
    fn operator_for_paths(&self, place: &super::Place) -> Option<DefId> {
    fn own_name_begins(&self, item: antt_text::copy::Referent, whole: &str) -> Option<u32> {
    fn paid_for(&self, t: TmId) -> Option<TmId> {
    fn passed_by_its_line(
    fn passed_in(
    fn passed_on_here(&self, whole: &str, name: &str) -> Option<String> {
    fn pay(&self, t: TmId, meant: TmId) -> Option<()> {
    fn placed<'r>(
    fn private_elsewhere(&self, item: antt_text::copy::Referent, whole: &str) -> bool {
    fn record_read(&self, id: RecordId) -> Option<&'a antt_terms::record::RecordDecl> {
    fn shown_call(
    fn small_as_trees(&self, terms: &[TmId], room: &Unfolded) -> Option<()> {
    fn sort_that_derived(&self, d: DefId) -> Option<SortRef> {
    fn stands_for(&self, t: TmId, room: &Unfolded) -> Option<TmId> {
    fn stands_for_within(&self, t: TmId, room: &Unfolded) -> Option<(TmId, bool)> {
    fn stays(&self, t: TmId, room: &Unfolded) -> bool {
    fn step(&self) -> Option<()> {
    fn telescopes_read<'r>(&self) -> antt_text::copy::Telescopes<'r>
    fn the_call_around(&self, t: TmId, room: &Unfolded) -> Option<TmId> {
    fn to_measure(&self) -> Option<usize> {
    fn trying<T>(&self, work: impl FnOnce() -> Option<T>) -> Option<T> {
    fn twin_folded(
    fn twins_folded_beneath(
    fn unfolded(&self, t: TmId, room: &Unfolded) -> Option<(TmId, bool)> {
    fn used_at(&self, place: &Place) -> antt_text::copy::AsksForUsed<'a> {
    fn what_holds_its_body(
    fn what_sends_a_print_back_to_its_marks() {
    fn whole_name(&self, item: antt_text::copy::Referent) -> Option<&'a std::sync::Arc<str>> {
    fn with_a_use_line(
    fn with_an_applied_line(
    fn with_the_variables_of_eta(
    fn would_be_marked_out_of_reach(&self, d: DefId, whole: &str) -> bool {
    fn writes_none_that_cannot_be_named(
    for scalar in (globals.natives().iter()).filter_map(|(_, ext)| ext.scalar()) {
    globals: &'a Globals,
    globals: &'a Globals,
    head == t
    known: std::cell::RefCell<super::termmap::Measures>,
    left: std::cell::Cell<usize>,
    let binders = lams as u32;
    let kernels = |after: &str| {
    let known = std::cell::RefCell::new(crate::hash::TextMap::<String, T>::default());
    let lacks_it = |a: TmId| !antt_text::print::occurs(ts, a, binders);
    let last = name.rsplit('.').next().and_then(Made::at_the_start_of);
    let most = match text.contains('‹') {
    let mut args = Vec::new();
    let mut head = t;
    let mut lams = 0;
    let mut out = Vec::new();
    levels_named: std::cell::Cell<usize>,
    Long,
    loop {
    loop {
    match cap {
    matches!(last, Some((Made::Shared(_) | Made::Call(_), _)))
    matches!(ts.get(head_of(ts, value)), antt_terms::syntax::Tm::Elim(..))
    most_with_lets: std::cell::Cell<Option<usize>>,
    move |name| {
    moved: std::cell::RefCell<super::termmap::Moved>,
    Mute,
    named: std::cell::RefCell<crate::hash::Set<DefId>>,
    opened: std::sync::Arc<[crate::scope::OpenedHere]>,
    operators.any(|o| super::parts_of(o).any(|part| part == name))
    out
    OutOfReach,
    paid: std::cell::RefCell<Vec<(TmId, TmId)>>,
    plain: std::cell::RefCell<crate::hash::Set<antt_text::copy::Referent>>,
    pub fn at_place(
    pub fn copier(&self) -> antt_text::copy::Copier<'a> {
    pub fn data_read(&self, id: DataId) -> Option<&'a antt_terms::data::DataDecl> {
    pub fn def_body_alone_read(&self, id: DefId) -> Option<&'a antt_terms::globals::DefBody> {
    pub fn def_body_read(&self, id: DefId) -> Option<&'a antt_terms::globals::DefBody> {
    pub fn def_read(&self, id: DefId) -> Option<DefIface<'a>> {
    pub fn derived_read(&self, s: SortRef) -> Option<derived::SortDerived> {
    pub fn directory(&self) -> crate::directory::TableData<'a> {
    pub fn every_derived(&self) -> impl Iterator<Item = &'a derived::SortDerived> + use<'a> {
    pub fn every_derived_with_its_declaration(
    pub fn field_is_opened(&self, id: RecordId, k: usize) -> Option<bool> {
    pub fn field_row(&self, record: RecordId, k: u32) -> Option<GlobalId> {
    pub fn header_brings(&self, spelling: &str) -> bool {
    pub fn header_says(&self, of: Of, word: &str) -> bool {
    pub fn kernel_of(&self, g: GlobalId) -> KernelRef {
    pub fn lends(&self, id: RecordId, k: usize) -> &'a [super::Listed] {
    pub fn limit_felt(&self, which: super::error::Limit) {
    pub fn looks_through(&self, id: RecordId, k: usize, wanted: Option<&str>) -> bool {
    pub fn max_steps(&self) -> u64 {
    pub fn name_taken(&self, name: &str) -> bool {
    pub fn names_a_part_of_an_operator(&self, name: &str) -> bool {
    pub fn native_bindings(&self) -> &'a antt_terms::native::NativeBindings {
    pub fn new(table: &'a Table, globals: &'a Globals, rec: &'a Recorder) -> Seen<'a> {
    pub fn on_the_stack_of(self, stack: antt_terms::StackBudget) -> Seen<'a> {
    pub fn prim(&self) -> Option<crate::session::Prim> {
    pub fn printed(&self, t: TmId) {
    pub fn printer(&self) -> antt_text::print::Printer<'a> {
    pub fn record_read(&self, id: RecordId) -> Option<&'a antt_terms::record::RecordDecl> {
    pub fn row(&self, g: GlobalId) -> Row<'a> {
    pub fn row_of_kernel(&self, wanted: &[KernelRef]) -> Option<Row<'a>> {
    pub fn stack(&self) -> antt_terms::StackBudget {
    pub fn tactic(&self, number: u32) -> std::sync::Arc<dyn crate::tactic::Tactic> {
    pub fn terms(&self) -> &'a Terms {
    pub fn texts<'n>(&self, name: &'n str) -> impl Iterator<Item = &'n str> + use<'n>
    pub fn the_prelude_has(&self, name: &str) -> bool {
    pub fn written<'n>(&self, name: &'n str) -> &'n str
    pub level_params: u32,
    pub name: &'a std::sync::Arc<str>,
    pub ty: TmId,
    pub(crate) fn a_path_leads_to(&self, node: antt_terms::syntax::Tm) -> bool {
    pub(crate) fn another_is_meant(&self, blocks: &super::ModulePrefix, word: &str) -> bool {
    pub(crate) fn by_a_line(
    pub(crate) fn by_a_line_that_passes(
    pub(crate) fn by_cases(
    pub(crate) fn by_the_header_alone(self) -> Seen<'a> {
    pub(crate) fn by_the_mounts<'s>(&self, whole: &'s str) -> std::borrow::Cow<'s, str> {
    pub(crate) fn call_read(
    pub(crate) fn can_be_written_here(&self, d: DefId) -> bool {
    pub(crate) fn clauses(
    pub(crate) fn computed_types(&self) -> bool {
    pub(crate) fn con_shares_its_name(&self, c: antt_terms::syntax::ConRef) -> bool {
    pub(crate) fn copier_of<'r>(
    pub(crate) fn definition_met(&self, whole: &str) -> Option<DefId> {
    pub(crate) fn eliminators_are_shown_as_calls(
    pub(crate) fn field_is_hidden(&self, id: RecordId, k: usize) -> bool {
    pub(crate) fn folding_twins<'r>(
    pub(crate) fn for_a_declared_type<'r>(
    pub(crate) fn for_a_refusal_alone<R>(self, work: impl FnOnce(Seen<'a>) -> R) -> R {
    pub(crate) fn form_read(&self, id: DefId) -> Option<DefIface<'a>> {
    pub(crate) fn heads_are_wanted(&self) -> bool {
    pub(crate) fn hides_a_library(&self, place: &super::Place, name: &str) -> bool {
    pub(crate) fn holds_the_clauses_of(&self, d: DefId) -> Option<DefId> {
    pub(crate) fn holes_of_the_group(&self) -> super::meta::HolesOfTheText {
    pub(crate) fn in_its_block<'s>(&self, name: &'s str) -> &'s str {
    pub(crate) fn in_operator_form_at(
    pub(crate) fn inside_the_blocks_at<'r>(
    pub(crate) fn instances_are_read(&self, read: crate::records::Read) {
    pub(crate) fn is_a_data_types(&self, whole: &str, then: &str) -> bool {
    pub(crate) fn is_a_memo(&self, d: DefId) -> bool {
    pub(crate) fn is_a_memo_of(&self, d: DefId, step: TmId) -> bool {
    pub(crate) fn is_a_pattern(&self, d: DefId) -> bool {
    pub(crate) fn is_a_step(&self, d: DefId) -> bool {
    pub(crate) fn is_a_written_definition(&self, d: DefId) -> bool {
    pub(crate) fn is_an_axiom(&self, id: DefId) -> bool {
    pub(crate) fn is_no_value_before_a_dot(&self, place: &super::Place, name: &str) -> bool {
    pub(crate) fn is_written_nowhere_here(&self, d: DefId) -> bool {
    pub(crate) fn items(&self) -> Items<'a> {
    pub(crate) fn keeps_to_the_blocks(&self, place: &Place) -> bool {
    pub(crate) fn knowing_the_names_at<'r>(
    pub(crate) fn label_is_hidden(&self, id: RecordId, label: antt_terms::syntax::Name) -> bool {
    pub(crate) fn left_out_at(&self, place: &Place, head: antt_terms::syntax::Tm) -> u64 {
    pub(crate) fn lists_as(self, other: Seen<'_>) -> bool {
    pub(crate) fn means_something_of_the_declaration(
    pub(crate) fn module_of<'w>(&self, whole: &'w str) -> Option<&'w str> {
    pub(crate) fn name_of_a_definition(&self, d: DefId) -> String {
    pub(crate) fn named_by_the_host(&self, d: DefId) -> Option<(DefId, Vec<u32>)> {
    pub(crate) fn names_a_part_at(&self, place: &super::Place, name: &str) -> bool {
    pub(crate) fn names_by_lines(&self, place: &Place, t: TmId) -> Vec<super::ByALine> {
    pub(crate) fn natives(&self) -> OfNatives {
    pub(crate) fn new(
    pub(crate) fn normal_form_of(&self) -> Option<crate::session::TermAsked> {
    pub(crate) fn number_of_the_row(&self, wanted: &[KernelRef]) -> Option<GlobalId> {
    pub(crate) fn numbered_by_antt(&self, d: DefId) -> bool {
    pub(crate) fn out_of_reach(&self, whole: &str) -> Option<antt_text::show::Spelling> {
    pub(crate) fn out_of_reach_mark(&self, whole: &str) -> String {
    pub(crate) fn own_item_named(&self, name: &str) -> Option<String> {
    pub(crate) fn parents_read<'r>(&self) -> antt_text::copy::LooksThrough<'r>
    pub(crate) fn parts(&self) -> (&'a Table, &'a Globals, &'a Recorder) {
    pub(crate) fn parts_of_the_goal(&self) -> &[crate::session::WantedArgument] {
    pub(crate) fn passed<S: super::termmap::Steps>(
    pub(crate) fn passed_on_by(&self, whole: &str) -> Option<String> {
    pub(crate) fn passed_over(&self, passes: &crate::ast::Passes) -> u32 {
    pub(crate) fn patterns_by_name(&self) -> Vec<(String, GlobalId)> {
    pub(crate) fn prefix(&self) -> &'a std::sync::Arc<str> {
    pub(crate) fn printing_a_goal(&self, hole: crate::span::Span) -> super::PrintingAGoal<'a> {
    pub(crate) fn recurses(
    pub(crate) fn shares_with_the_header(&self, name: &str) -> bool {
    pub(crate) fn short<'s>(&self, name: &'s str) -> &'s str {
    pub(crate) fn short_or_through(&self, name: &str) -> String {
    pub(crate) fn something_stands_by_its_signature(&self) -> bool {
    pub(crate) fn stands_by_its_signature(&self, id: DefId) -> Option<&'a str> {
    pub(crate) fn stands_in_refused(&self, id: DefId) -> bool {
    pub(crate) fn tells_a_hole_from_an_axiom(&self, read: &antt_terms::trace::Read) {
    pub(crate) fn terms_given(&self, gl: &Row<'_>, passes: &crate::ast::Passes) -> Option<u32> {
    pub(crate) fn texts_before_a_constructor(
    pub(crate) fn the_group_binds(&self, name: &str) -> bool {
    pub(crate) fn the_group_binds_or_labels(&self, name: &str) -> bool {
    pub(crate) fn twins_folded(
    pub(crate) fn types_with_the_constructor(&self, name: &str) -> Vec<std::sync::Arc<str>> {
    pub(crate) fn types_within(&self) -> Option<crate::span::Span> {
    pub(crate) fn ways_to(
    pub(crate) fn where_a_definition_is_declared(&self, id: DefId) -> (String, String) {
    pub(crate) fn whole_by_the_mounts(&self, whole: &str) -> String {
    pub(crate) fn whole_where_taken(&self, name: &str) -> Option<String> {
    pub(crate) fn whose_twin(&self, d: DefId) -> Option<DefId> {
    pub(crate) static DISPLAY: std::cell::Cell<Display> = const { std::cell::Cell::new(Display::AsItIs) };
    pub(super) fn holds_what_it_names(&self, form: antt_terms::syntax::Tm) -> bool {
    pub(super) fn lines_settled(&self) -> usize {
    pub(super) fn row_of(&self, item: antt_text::copy::Referent) -> Option<GlobalId> {
    pub(super) fn supposing_apart<R>(&self, work: impl FnOnce() -> R) -> R {
    pub(super) fn unsettles_lines(&self, from: usize) -> bool {
    read: super::BodiesRead,
    reason = "this is where the elaborator's reads of other declarations are made and listed"
    rec: &'a Recorder,
    rec: &'a Recorder,
    s: &mut S,
    shown_whole: bool,
    spine_of(ts, t).0
    stay: std::cell::RefCell<Vec<TmId>>,
    steps: std::cell::Cell<usize>,
    super::termmap::map_nodes_of_a_graph(ts, s, t, false, &mut |s, _, node| match ts.get(node) {
    table: &'a Table,
    text.len() <= most
    trees: std::cell::Cell<usize>,
    tried: std::cell::Cell<bool>,
    ts: &Terms,
    untried: bool,
    use antt_terms::syntax::Tm;
    use antt_terms::syntax::Tm;
    use antt_terms::syntax::Tm;
    use antt_terms::syntax::{Ix, Tm};
    use antt_terms::{globals::DataName, native::Field};
    use super::{Unfolded, shows_no_hindrance};
    where
    where
    where
    where
    where
    where
    where
    where
    where
    where
    while let antt_terms::syntax::Tm::App(f, u) = ts.get(t) {
    while let Tm::Lam(_, b) | Tm::ILam(_, b) = ts.get(under) {
    whole: std::cell::Cell<usize>,
    WithImplicits,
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
    };
#![allow(
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Debug)]
#[derive(Default)]
) -> TmId {
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!   `crates/antt-elab/clippy.toml` are all that stands.
//!   item has.
//!   keeps code from the four fields that are no part of its interface.
//!   not.
//!   nothing either: a lint asks each use of the three for its reason.
//! - [`Seen::data_read`] and [`Seen::record_read`] hand out the kernel's whole declaration; a lint
//! - [`Seen::printer`], [`Seen::every_derived`] and [`Seen::every_derived_with_its_declaration`] list
//! - A method whose doc says "No read" lists nothing, and says why. Nor does a read by an id that no
//! - A question added to `directory.rs` must note its look by hand: no lint sees one that does
//! - The session's own code holds a table: there the lints of
//! [`Seen::parts`], and a lint asks each use for its reason. A method that answers from a declaration lists the read for the cache itself (of a row: notes the look,
//! [`Seen::row`]).
//! learns it. The elaborator's [`Table`], the kernel's [`Globals`] and
//! the group's [`Recorder`] are private fields of [`Seen`]. One method gives them out,
//! What one declaration group's elaboration may learn of OTHER declarations, and the only way it
//! WHAT THIS DOES NOT PREVENT.
///
/// ([`crate::report::PRINT_CAP`]), whatever it was told: a hover's type for a program may be megabytes long. (The bounds on a walk's work do not go by the cap.)
/// ([`Seen::charged`]). Such a pass walks the body that it puts them into, and each argument that lands under a binder of that body. So a long case costs its length at each
/// (`antt_text::copy::Copier::with_output_cap`). A copy for a goal's record is told [`crate::report::GOAL_PRINT_CAP`], and has that room; so has one that is told [`crate::report::COMPUTED_PRINT_CAP`]. Every other copy has a message's
/// [`antt_text::copy::Copier::inside_blocks`]'s question, answered for the items that the answerer knows of.
/// [`native_ops`] and [`native_proof_fields`].
/// [`Seen`]'s reads of the kernel's declarations, each listed for the cache, without a table.
/// ```
/// ```compile_fail,E0603
/// `ask`, for a copier, which lasts for one print: each name is asked about once, and what the answer reads is listed then.
/// `f` applied to `args`, on terms: an argument is put into a λ that it meets, of whichever sort, past a typed binder's annotation. So `fid f = f` at
/// `fid (λ y. y) b` is `b`.
/// `t` as what is applied and its arguments.
/// `t` with each `let f.@elim = …` put in (ζ): the compiler of matches binds eliminators so, in and around a recursion's step (matches §9.8a), and no text can write the name. Each is used once.
/// A HOVER'S TYPE IS NOT TRIED ([`Place::untried`]): there is one walk, and its copy stands. A name that is met once the room has given out keeps its mark.
/// A term that is to be printed and has more nodes than this is copied as it is: [`Seen::twins_folded`] folds nothing in it. It is also the most nodes that one
/// A walk that begins in a trial run of the help with `unfolding` has a sixteenth of this, since a refusal may get many such runs.
/// A λ over `𝕀` counts among `r̄`, and `x ā` may be applied at dimensions: `λ n. λ (i : 𝕀). (x n).1 @ i`.
/// An argument of more nodes than this is measured node by node, and what is found is remembered for the walk ([`Seen::small_as_trees`], [`Unfolded::known`]).
/// and a closed call of a name that no text writes is shown as the datum that it computes to ([`Seen::stands_for_within`]). Otherwise the copy stands, also where a name in it keeps its mark because it did not unfold: that mark would stand in the shorter
/// Beside the kernel's form the marks are kept: without them the print would look as if it could be pasted. A mark (`‹private …›`) is itself no hindrance: it stands for a
/// binders ([`Unfolded::known`], [`WORTH_REMEMBERING`]).
/// BY TRIAL: the term is walked with all unfolded that can be, and the copy is laid out ([`Seen::count`]). If the room gave out on the way, or the text is cut, or holds an
/// constructor, `Y.rec_below P (elim …)` (matches §11.7), which antt binds by the name `f.@elim`. No text can write that name.
/// declaration, the constructor's place in it, the field's place. Fixed as [`native_ops`] is.
/// eliminator in the kernel's form ([`shows_no_hindrance`]), the copier walks over the term again, and then nothing is unfolded but a plain shorthand and what antt numbered,
/// fn from_outside(_: antt_elab::elab::seen::Seen<'_>) {}
/// form is `elim X {0} …`: a name, or a mark for one, and then a brace. The surface's is `elim x as …`, and what it eliminates stands in brackets unless it is a name alone.
/// How many calls may run out of those steps in one walk before no more are tried.
/// In a goal's record, what the copy still marks is bound by `let`s in a last walk, whose copy stands if it holds no mark and passes the trial ([`Seen::beneath_lets`]; in the first copy's place the copier asks more).
/// looked through as far as the room goes. A longer term without free variables is measured once in a walk, and the passes do not enter it: it is the same under any
/// name that did not unfold, and would stand in the shorter text too. But a text with a mark in it cannot be pasted, so it is there to be read, and is held to what `antt check`
/// Of the body of a `let`: if it is `λ r̄. x ā`, with `x` the variable of the `let`, which stands nowhere in `ā`: how many λs `r̄` is. A component may be taken on the
/// scans ([`Seen::unfolded`], [`Seen::holds_what_is_always_shown`]), what it looks through ([`Unfolded::draw`]), and every node that a pass visits which puts arguments in
/// shows whole ([`crate::report::WHOLE_IN_TEXT`]): of a longer one a reader would see the beginning alone, and perhaps no mark.
/// step, and a function whose case holds its hypothesis under a binder of its own costs the square of the length of what it recurses down; and each of many calls may be
/// such fold looks at, all told. Past it a twin is shown as its body, or, where that cannot be written or nothing unfolds, by its mark or its own name.
/// Test hook: a display that answers otherwise, for the rule that no count goes by the display.
/// text too, beside the marks of all that did. The text is not read back, so the trial does not know that it pastes.
/// The definitions for which an enabled native extension answers at literals. That is fixed by the build and by the extensions enabled.
/// The most bytes of a literal in a datum that is shown for a call.
/// The most bytes that the print of a copy may have on one line if what cannot be named is to be shown unfolded in it, for a copier that was told `cap`
/// The most names that one walk may have paid for ([`Unfolded`]): half of what the copier unfolds in one walk, since it may ask about one more than once.
/// The most nodes that one walk looks at, all told, to find out what can be shown unfolded: the arguments that it measures as trees ([`Seen::small_as_trees`]), the bodies that it
/// The most nodes that the body of a plain shorthand may have ([`Seen::stands_for_within`]).
/// The most steps in which [`Seen::computes_to`] types and computes a call.
/// The most steps that [`Seen::comes_to`] makes in one walk.
/// The proof fields of the data types that carry an enabled extension's literals (`antt_terms::native::Field::Proof`): the
/// THE ROOM only bounds the work of a walk that unfolds: as many nodes as the print may have bytes ([`one_line_of`]), since a node that is written writes a byte or more.
/// The session as one group's elaboration sees it. A copy is as good as the original: it holds
/// three borrows, which are private.
/// way, `λ r̄. (x ā).k b̄`: functions of a `mutual` block that match on one type are the components of one eliminator's tuple (matches §11.9).
/// What a panic says if the kernel gives an item and there is no hash of it.
/// What an interface read of a definition covers, and no more of the definition.
/// What is applied in `t`.
/// What one copier shows unfolded in the term that it is walking over ([`Seen::stands_for`], [`Seen::call_read`]).
/// Whether `let name = value` binds what a function by clauses was compiled to: an eliminator at its motives and cases, or, for a function that recurses below one
/// Whether `name` is a part of one of the `operators`' names.
/// Whether `name` is that of a part of a definition which antt keeps apart, `f.@3` or `f.@call-1`. The members of a `mutual` block share such parts.
/// Whether `t` is not an introduction that is applied or projected, for which antt synthesizes no type: `(λ⟨i⟩ …) @ r`, `(a, b).0 c`.
/// Whether `text`, a printed term with all unfolded that can be, is to stand: it is not cut and no longer than `most` bytes, and holds no eliminator in the kernel's form. That
const BYTES_OF_A_LITERAL: usize = 16;
const DEAR_CALLS: u32 = 16;
const HELD: &str = "there is a hash of every item that the kernel holds";
const MOST_LOOKED_AT: usize = 65_536;
const MOST_MEASURED: usize = 4_000_000;
const MOST_PAID: usize = antt_text::copy::UNFOLDINGS as usize / 2;
const MOST_STEPS: usize = 16_384;
const SHORTHAND_NODES: usize = 256;
const STEPS_OF_A_CLOSED_CALL: u64 = 2_048;
const WORTH_REMEMBERING: usize = 64;
fn a_part_among<'n>(mut operators: impl Iterator<Item = &'n str>, name: &str) -> bool {
fn applied_on_terms<S: super::termmap::Steps>(
fn applies_its_let(ts: &Terms, mut under: TmId) -> Option<usize> {
fn binds_what_clauses_compile_to(ts: &Terms, name: antt_terms::syntax::Name, value: TmId) -> bool {
fn head_of(ts: &Terms, t: TmId) -> TmId {
fn once_a_name<T: Clone>(ask: impl Fn(&str) -> T) -> impl Fn(&str) -> T {
fn one_line_of(cap: Option<usize>) -> usize {
fn shows_no_hindrance(text: &str, most: usize) -> bool {
fn spine_of(ts: &Terms, mut t: TmId) -> (TmId, Vec<TmId>) {
fn synthesizes_by_its_head(ts: &Terms, t: TmId) -> bool {
fn with_its_eliminators_put_in<S: super::termmap::Steps>(ts: &Terms, s: &mut S, t: TmId) -> TmId {
impl Unfolded {
impl<'a> Items<'a> {
impl<'a> Seen<'a> {
mod tests {
pub use crate::incr::row::Row;
pub(crate) enum Display {
pub(crate) fn is_a_part(name: &str) -> bool {
pub(crate) fn native_ops(globals: &Globals) -> Vec<DefId> {
pub(crate) fn native_proof_fields(globals: &Globals) -> Vec<(DataId, u32, u32)> {
pub(crate) struct DefIface<'a> {
pub(crate) struct Items<'a> {
pub(crate) struct Seen<'a> {
pub(crate) struct Unfolded {
pub(crate) type OfNatives = (Vec<DefId>, Vec<(DataId, u32, u32)>);
pub(crate) type Passed = (Vec<antt_terms::level::Level>, Vec<TmId>);
thread_local! {
type Also<'r> = Box<dyn Fn(antt_text::copy::Referent) -> Option<(u32, u32)> + 'r>;
use antt_terms::Globals;
use antt_terms::syntax::{DataId, DefId, RecordId, SortRef, Terms, TmId};
use antt_text::names::{Made, Segment, lifted_out, segments};
use crate::ast::{GlobalId, ImplicitBinder};
use crate::incr::{ReadKind, Recorder};
use super::OfTheHeader as Of;
use super::{KernelRef, Place, Table, derived};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
