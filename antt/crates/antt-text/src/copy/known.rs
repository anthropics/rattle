









































                                applied.fold(var(indices + 1), |f, i| ts.add(Tm::App(f, var(i))));
                                let ty = || self.type_of_the_binder_at(position);
                                self.at_a_face(ty, &mut args, steps)?
                                || (self.of.definitions.as_ref()?)(d, Part::DeclaredType);
                            .collect();
                            .iter()
                            .map(put_in)
                            .rev()
                            args.push(Frame::To(None));
                            Frame::Field(_) => None,
                            Frame::To(u) => *u,
                            let applied =
                            let applied = (0..=indices).rev();
                            let declared =
                            let over = [put_in(&motive)].into_iter().chain(at);
                            let over = self.with_all(Env::default(), over);
                            let ty = || Some(Known::Whole(Closed::with_nothing_known(declared()?)));
                            let var = |i: usize| ts.add(Tm::Var(Ix(i as u32)));
                            None => {
                            return None;
                            return Some(Closed(face[1], env));
                            self.at_a_face(ty, &mut args, steps)?
                            Some(Known::Whole(Closed(applied, over)))
                            Some(value) => value,
                            }
                        (b, env) = (inner, self.with(env, u));
                        .collect::<Vec<_>>()
                        // (The scrutinee is not seen to be a point constructor. Whatever it is, the eliminator's type is its own type's motive at the indices and the scrutinee, and at
                        // a face of that type it is what stands there. The type is written over variables for which those are put in: the motive is the outermost, the scrutinee the
                        // variable 0. It is made only if it is asked for.)
                        _ => None,
                        _ => None,
                        _ => p || q,
                        args.push(Frame::To(field));
                        args.truncate(rest);
                        c,
                        Closed(tm, env) = self.at_a_face(ty, &mut args, steps)?;
                        continue;
                        continue;
                        false => a,
                        fields.map(|u| Some(Closed(u, env))).collect(),
                        followed.types.insert(base, ty);
                        if let antt_terms::data::FieldKind::Rec { .. } = kind {
                        if let Some(face) = faces.as_chunks::<2>().0.iter().find(holds) {
                        let at: Vec<_> = args[rest..=rest + indices]
                        let ends = (self.end(Closed(r, env)), self.end(Closed(s, env)));
                        let faces = ts.arg_vec(faces);
                        let Frame::To(u) = args.pop()? else {
                        let holds = |face: &&[TmId; 2]| self.holds(Closed(face[0], env));
                        let motive = argument(&args, data.nparams() + sort.sort as usize);
                        let put_in = |frame: &Frame| match frame {
                        let set = self.at_ends.iter().rev().find(|(at, _)| *at == position);
                        let ty = || {
                        matches!(ends, (Some(r), Some(s)) if r == s)
                        next.extend([Next::Join(p), Next::Look(a), Next::Look(b)]);
                        None => {
                        return None;
                        return None;
                        return None;
                        return None;
                        return None;
                        return None;
                        return set.map(|(_, end)| *end);
                        Some(body) => Closed::with_nothing_known(body),
                        Some(Shape::Con(c, fields)) => Some((c, fields)),
                        Some(Shape::Literal(l)) => self.peeled(sort, l),
                        Tm::CofAnd(..) => p && q,
                        Tm::The(a, _) => Some(Known::Whole(Closed(a, env))),
                        true => b,
                        Variable::At(position) => match self.defined_at(position) {
                        Variable::Is(what) => what,
                        }
                        }
                        }
                        },
                        };
                        };
                        };
                    (a, env)
                    (self.levels_met).set(self.was_met(env).then_some(levels));
                    (Some(Variable::At(p)), Some(Variable::At(q))) if p == q => {}
                    ));
                    // (the argument number `k`: the first of them stands last)
                    // (the innermost face that speaks of it: under a true face no two disagree)
                    // (the variable of a `let` on the way, for which [`Self::type_of`] put its value in under its type)
                    _ => false,
                    _ => return false,
                    _ => Some(Closed(u, env)),
                    _ if let Some(&it) = known.get(&p) => it,
                    args.extend(dimensions.map(|r| Frame::To(Some(Closed(r, env)))));
                    args.push(Frame::Field(f));
                    args.truncate(rest);
                    base = body;
                    break ty;
                    break;
                    Closed(tm, env) = case;
                    Closed(tm, env) = match body(d) {
                    Closed(tm, env) = match self.variable(env, i.0)? {
                    Closed(tm, env) = self.at_a_face(ty, &mut args, steps)?;
                    continue;
                    continue;
                    each.map(|(k, env)| Some(Closed(ts.field(fields, k).1, env)))
                    env = self.with(env, Some(Closed(ts.add(Tm::The(a, value)), env)));
                    env = self.with(env, Some(Closed(value, env)));
                    env = self.with(env, u);
                    env = self.with(env, u);
                    for (field, kind) in fields.into_iter().zip(&con.kinds).rev() {
                    if c.data != sort.data || con.dims != 0 || fields.len() != con.kinds.len() {
                    if env == here {
                    if let Tm::Sys(faces) = ts.get(boundary) {
                    if matches!(args.last(), Some(Frame::To(_))) =>
                    it
                    known.insert(whole, it);
                    let (p, q) = (seen.pop() == Some(true), seen.pop() == Some(true));
                    let (path, dimensions) = ts.ext_app_parts(run);
                    let argument = |args: &[Frame], k: usize| args[args.len() - 1 - k];
                    let at_a_constructor = match self.shape_within(Known::Whole(scrutinee), steps) {
                    let case = data.nparams() + data.nsorts() + con.method_index as usize;
                    let con = data.cons.get(c.con as usize)?;
                    let data = self.of.items.data(sort.data)?;
                    let dimensions = dimensions.into_iter().rev();
                    let each = (0..fields.len()).zip(under);
                    let env = self.with(env, Some(Closed(ts.arg(args, k), here)));
                    let env = self.with(env, Some(Closed(u, here)));
                    let faces = ts.arg_vec(faces);
                    let fields = ts.arg_vec(fields).into_iter();
                    let Frame::To(Some(case)) = argument(&args, case) else {
                    let Frame::To(Some(scrutinee)) = args[rest] else {
                    let holds = |face: &&[TmId; 2]| self.holds(Closed(face[0], env));
                    let indices = data.sorts.get(sort.sort as usize)?.nindices as usize;
                    let it = match self.ts.get(whole) {
                    let k = (0..fields.len()).find(|k| ts.field(fields, *k).0 == f)?;
                    let looked_at = |item| (self.of.telescopes.as_ref()).map(|of| drop(of(item)));
                    let rest = args.len().checked_sub(data.elim_prefix(sort.sort) + 1)?;
                    let Some((c, fields)) = at_a_constructor else {
                    let Some(Frame::Field(f)) = args.pop() else {
                    let Some(Frame::To(u)) = args.pop() else {
                    let stuck = Closed(tm, env);
                    let Tm::ExtBody(a, boundary) = ts.get(b) else {
                    let ty = self.type_at_the_base(Closed(base, env));
                    let ty = || self.type_at_the_base(stuck);
                    let under = std::iter::successors(Some(env), |env| Some(self.with(*env, None)));
                    looked_at(Referent::Con(c))?;
                    looked_at(Referent::Sort(sort))?;
                    pairs.extend([(Closed(g, e), Closed(h, f)), (Closed(x, e), Closed(y, f))])
                    pairs.push((Closed(t, e), it))
                    pairs.push((Closed(x, e), Closed(y, f)))
                    pairs.push((it, Closed(u, f)))
                    return Some(Shape::Con(
                    return Some(Shape::Data(sort, given(args)?));
                    return Some(Shape::Pi(x, Closed(a, env), Closed(b, env)));
                    Some(Known::Whole(Closed(b, env)))
                    Some(Known::Whole(Closed(b, env)))
                    super::mark_bare(&ts.get_level(l), &mut told);
                    tm = b;
                    tm = b;
                    tm = faces.as_chunks::<2>().0.iter().find(holds)?[1];
                    tm = match self.end(Closed(r, env))? {
                    tm = path;
                    tm = ts.field(fields, k).1;
                    tm = whole;
                    Tm::CofAnd(a, b) | Tm::CofOr(a, b) => {
                    Tm::CofEq(r, s) => {
                    Tm::CofTop => true,
                    Tm::Var(i) => self.put_in_for(env, i.0).or(Some(Closed(u, env))),
                    ty = self.field_within(ty, f, &|_| None, steps)?.0;
                    Variable::At(position) => self.type_of_the_binder_at(position),
                    Variable::At(position) => {
                    Variable::Is(Closed(value, env)) => match self.ts.get(value) {
                    Variable::Is(what) => Closed(r, env) = what,
                    while let Tm::Ext(_, inner) = ts.get(b) {
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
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
                (_, Tm::Var(j)) if let Some(Variable::Is(it)) = self.variable(f, j.0) => {
                (body, vec![Frame::To(None); given])
                (Closed(ty, self.met_under(self.floor + over)), Vec::new())
                (fields, env, k as usize, Some((record, k)))
                (fields, env, k, None)
                (ps, qs)
                (ps, qs)
                (Tm::App(g, x), Tm::App(h, y)) => {
                (Tm::Def(a, ls), Tm::Def(b, _)) if a == b && ls.is_empty() => {}
                (Tm::Proj(x, a), Tm::Proj(y, b)) if a == b => {
                (Tm::Var(i), _) if let Some(Variable::Is(it)) = self.variable(e, i.0) => {
                (Tm::Var(i), Tm::Var(j)) => match (self.variable(e, i.0), self.variable(f, j.0)) {
                (types(fs, e), types(gs, f))
                .and_then(|level| self.written.record(level))
                .binary_search_by_key(&position, |(at, _)| *at)
                .map(Known::Headed),
                .map(|k| self.types[k].1),
                .ok()
                .or_else(|| (self.of.behind_seals.as_ref()?)(d))
                // (`in_s` and `out_s` move a value into a subtype and out of it, and a subtype counts as its base)
                // (A `let` has the type of its body, with its value for the variable. The value is put in under the type that the `let` shows, which is what is asked for
                // (a coercion or a composition is stuck here; at a face of its type it is what stands there)
                // (a field of a stuck value has the type that the value's type gives it; of the fields before it nothing is known here)
                // (a field of a value that comes to a record literal or a tuple: `d.T` where `d` is a `let` of one, a definition that unfolds to one, or itself such a field)
                // (a point constructor's term holds its fields itself, so no arguments stand on the list)
                // (An eliminator at a point constructor is that constructor's case at the fields: `F zero`, where `F` is a function by clauses into a universe. Its arguments: the
                // (as a function of its dimensions too, which is what the kernel infers for it)
                // (both are taken off, whatever the first says)
                // (the dimensions are arguments like the others, the first of them last)
                // (what the kernel keeps at a face that is a disjunction: it is whatever stands at a face that holds)
                // if the body comes down to the variable: antt writes a composition so, `let x : A = hcom … in x`.)
                // its hypothesis, of which nothing is known here: a type that hangs on one stays unknown.)
                // parameters, a motive for each sort of the block, a case for each constructor, the indices, the scrutinee. A case binds each field, and after a recursive one
                _ => None,
                _ => None,
                _ => return false,
                _ => return None,
                _ => return None,
                _ => return None,
                _ => Vec::new(),
                _ => {
                _ if let Some(parts) = of_one_head() => pairs.extend(parts),
                _ if steps == 0 => return false,
                args.push(Frame::To(match ts.get(u) {
                both.and_then(|both| self.side_by_side(both))
                break *known;
                by_the_types(former, data.level_params, ps.len())?;
                by_the_types(record.formation_ty, record.level_params, ps.len())?;
                con.path.as_ref().map_or(con.ctor_ty, |path| path.fn_ty)
                env = self.with(env, Some(self.met(names, *u)));
                followed.types.insert(value, ty);
                former = b;
                Frame::Field(_) => None,
                Frame::Field(f) => {
                Frame::To(u) => Some(u),
                Frame::To(u) => u,
                if let Tm::Type(l) = ts.get(a) {
                items.data(s.data)?.sorts.get(s.sort as usize)?.elim_ty
                items.data(s.data)?.sorts.get(s.sort as usize)?.formation_ty
                items.record(r)?.formation_ty
                let body = Closed::with_nothing_known(body(d)?);
                let both = shape(t, e).and_then(|one| Some((one, shape(u, f)?)));
                let con = items.data(c.data)?.cons.get(c.con as usize)?;
                let data = items.data(r.data)?;
                let earlier = |g| Some(Closed(ts.add(Tm::Proj(whole, g)), here));
                let env = self.with(env, u.map(|u| Closed(u, here)));
                let env = self.with_all(Env::default(), parameters);
                let fields = self.of.items.record(record)?.fields;
                let former = data.sorts.get(r.sort as usize)?.formation_ty;
                let k = (0..fields.len()).find(|k| ts.field(fields, *k).0 == f)?;
                let k = self.field_in(record, f)?.0;
                let mut own = steps.min(STEPS);
                let parameters = self.of.items.record(record)?.nparams();
                let record = items.record(r)?;
                let shape = self.shape_within(Known::Whole(Closed(t, env)), &mut own);
                let Tm::Pi(_, a, b) = ts.get(former) else {
                let types = |fields: Fields, env| {
                looked_at(Referent::Con(c))?;
                looked_at(Referent::Record(r))?;
                looked_at(Referent::Sort(s))?;
                looked_at(Referent::Sort(s))?;
                Next::Join(whole) => {
                Next::Look(p) => match self.ts.get(p) {
                PutIn::For { rest, .. } => (env, i) = (rest, i - 1),
                PutIn::For { rest, .. } => env = rest,
                PutIn::For { what, .. } if i == 0 => return what.map(Variable::Is),
                PutIn::Met { .. } => return true,
                PutIn::Met { open } => return open.checked_sub(1 + i as usize).map(Variable::At),
                return match self.variable(env, i.0)? {
                return Some(false);
                return Some(Shape::Record(record, vec![None; parameters]));
                shape
                Shape::Ext(Closed(b, env)) => {
                Shape::Ext(Closed(mut b, mut env)) => {
                Shape::Pi(_, _, Closed(b, env)) => (b, self.with(env, u)),
                Shape::Pi(_, _, Closed(b, env)) => {
                Some(Known::Whole(Closed(b, env)))
                Some(self.field_at(ty, f, &earlier)?.0)
                Some(Shape::Data(..)) => return None,
                Some(Shape::Data(sort, args)) if sort.data == c.data => args,
                steps += own;
                steps -= own;
                tm = f;
                Tm::App(f, _) | Tm::Proj(f, _) | Tm::OutS(f) => f,
                Tm::Coe(..) | Tm::HCom(_) => {
                Tm::Con(c, fields) if args.is_empty() => {
                Tm::DataTy(sort, levels) => {
                Tm::Def(d, _) => {
                Tm::Elim(sort, _) => {
                Tm::Ext(_, b) if args.is_empty() => return Some(Shape::Ext(Closed(b, env))),
                Tm::ExtApp(args) => ts.arg(args, 0),
                Tm::ExtApp(run) => {
                Tm::I0 => return Some(false),
                Tm::I1 => return Some(true),
                Tm::Lam(_, b)
                Tm::Let(_, _, value, b) => {
                Tm::Let(_, a, value, body) => {
                Tm::Lit(l) if args.is_empty() => return Some(Shape::Literal(l)),
                Tm::Pi(x, a, b) if args.is_empty() => {
                Tm::Proj(whole, f) => {
                Tm::Rec(fields) => {
                Tm::RecordTy(record, _) => return Some(Shape::Record(record, given(args)?)),
                Tm::RecTy(fields) if args.is_empty() => return Some(Shape::Fields(fields, env)),
                Tm::SubTy(a, _, _) | Tm::ExtBody(a, _) if args.is_empty() => tm = a,
                Tm::Sys(faces) => {
                Tm::The(_, u) | Tm::InS(u) | Tm::OutS(u) => tm = u,
                Tm::V(r, a, b, _) if args.is_empty() => {
                Tm::Var(i) => match self.variable(env, i.0)? {
                Tm::Var(i) => {
                types.push(Known::Whole(Closed(ts.field(fields, k).1, env)));
                Variable::At(position) => return Some(position == self.floor + k),
                Variable::Is(what) => it = Some(what),
                {
                | Tm::CLam(_, b)
                | Tm::ExtLam(_, b)
                | Tm::ILam(_, b)
                | Tm::LamP(_, b)
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }));
                },
                },
                },
                };
                };
                };
            && at == open
            && env != Env::default()
            (followed.open, followed.moved) = now;
            (self.of.definitions.as_ref()?)(d, Part::Body)
            (Shape::Con(c, ps), Shape::Con(d, qs)) if c == d => (ps, qs),
            (Shape::Data(r, ps), Shape::Data(s, qs)) if r == s => {
            (Shape::Fields(fs, e), Shape::Fields(gs, f)) if labels(fs).eq(labels(gs)) => {
            (Shape::Literal(l), Shape::Literal(m)) if l == m => Default::default(),
            (Shape::Record(r, ps), Shape::Record(s, qs)) if r == s => {
            *steps = left;
            .filter(|(one, _)| matches!(one, Shape::Record(..)));
            // ([`Self::shape`] takes a subtype for its base)
            // (a term under fewer of the scope's variables has binders of its own at those positions)
            // (Called for its effect: the caller records that what is printed now depends on the constructor's declaration.)
            // (of a field's type that names an earlier field nothing is seen)
            // (The arguments cost no step: there are no more of them than the term has nodes. A variable is looked up here, where it is put in: else the parameter
            // (the run is `r, s, A, cap, …`)
            // (the type of a later field may name an earlier one, which is that field of the same value)
            // (what a coercion gives has the type of its line at the end that it moves to)
            // of a list's type would stand one look-up further off at each element.)
            _ => None,
            _ => None,
            _ => None,
            _ => return None,
            _ => return None,
            _ => return None,
            _ => return None,
            args.resize(data.params.len(), None);
            arguments.collect::<Option<Vec<_>>>()
            base = below;
            Closed::with_nothing_known(declared),
            con: peeled.con,
            data: sort.data,
            drop((self.of.telescopes.as_ref()?)(Referent::Con(c)));
            false => (position.checked_sub(self.floor))
            false => Some(false),
            followed.types.clear();
            for (k, u) in given.iter().enumerate().take(fields.len()) {
            for _ in 0..given {
            if env == here {
            if let (true, Some(known)) = (env == here, followed.types.get(&base)) {
            Join(TmId),
            Known::Headed(TypeHead::Definition(d, given)) => {
            Known::Headed(TypeHead::Record(record)) => {
            Known::Headed(TypeHead::Whole(ty, _)) => (Closed::with_nothing_known(ty), Vec::new()),
            Known::Headed(TypeHead::Whole(ty, over)) if self.floor + over <= self.given => {
            Known::Whole(ty) => (ty, Vec::new()),
            let (b, env) = match self.shape_within(ty, steps)? {
            let arguments = args.into_iter().rev().map(|frame| match frame {
            let below = match ts.get(base) {
            let bound = natives.ext_of_data(sort.data) == Some(lit.ext);
            let bytes = bytes.into();
            let Closed(t, env) = it?;
            let data = self.of.items.data(c.data)?;
            let field = ts.add(Tm::Lit(ts.lit(antt_terms::syntax::Lit { ext, bytes }).0));
            let fields = data.cons.get(c.con as usize)?.fields;
            let given = self.ts.level_arg(self.levels_met.get()?, j as usize);
            let holds = match step {
            let mut args = match ty.and_then(|ty| self.shape(ty)) {
            let mut env = self.with_all(Env::default(), args);
            let mut of_one_head = || {
            let mut shape = |t, env| {
            let mut told = vec![false; levels as usize];
            let mut types = Vec::with_capacity(given.len());
            let peeled = natives.scalar(lit.ext).filter(|_| bound)?.peel(&lit.bytes);
            let Tm::Var(i) = self.ts.get(t) else {
            let u = match frame {
            Look(TmId),
            match (self.ts.get(t), self.ts.get(u)) {
            match *cells.get(env.0.checked_sub(1)? as usize)? {
            match cell {
            match self.ts.get(r) {
            match self.variable(env, i.0)? {
            match ts.get(tm) {
            return env;
            return false;
            return None;
            return None;
            return None;
            return None;
            seen.push(holds);
            self.met_under(names.len()),
            Shape::Ext(b) => (None, b),
            Shape::Fields(fields, env) => {
            Shape::Pi(_, _, Closed(b, env)) => {
            Shape::Pi(_, a, b) => (Some(Known::Whole(a)), b),
            Shape::Record(record, _) => Some(record),
            Shape::Record(record, parameters) => {
            Some((lit.ext, peeled))
            Some(Closed::with_nothing_known(field))
            Some(given == super::own_level(&self.of.level_bounds, j))
            Some(types)
            Tm::App(_, u) => match self.shape(ty)? {
            Tm::Coe(_, s, line, _) | Tm::FCoe(_, s, line, _) => return self.line_in(env, line, s),
            Tm::DataTy(s, _) => {
            Tm::Def(d, _) => (self.of.definitions.as_ref()?)(d, Part::DeclaredType)?,
            Tm::Elim(s, _) => {
            Tm::ExtApp(args) => (1..args.len()).try_fold(ty, |ty, k| match self.shape(ty)? {
            Tm::HCom(run) => return Some(Known::Whole(Closed(self.ts.arg(run, 2), env))),
            Tm::OutS(_) => Some(ty),
            Tm::PathCon(c, _) => {
            Tm::Proj(whole, f) => {
            Tm::RecordTy(r, _) => {
            Tm::The(a, _) => return Some(Known::Whole(Closed(a, env))),
            Tm::Var(i) => {
            told.into_iter().all(|told| told).then_some(())
            true => (!all.contains(&None)).then_some(true),
            true => (self.types)
            ty = Known::Whole(Closed(b, env));
            ty = ty.and_then(|ty| self.type_after(ty, value, env));
            Variable::At(position) => self.defined_at(position),
            Variable::Is(what) => Some(what),
            way.push((base, env));
            while let Tm::App(f, u) = ts.get(tm) {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }),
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
        &self,
        &self,
        &self,
        &self,
        &self,
        (ps.len() == qs.len()).then_some(())?;
        );
        // (a type is at one level, so a level that stands as an argument's `Type ℓ` goes by that argument)
        // (An answer is kept for a term that stands under those names alone. Under a `let` on the way the same node may stand for something else.)
        // (Called for its effect: the caller records that what is printed now depends on this item's declaration.)
        // (the arguments of a type former, the first of them first)
        // (what the head is applied to and projected by, the first of them last)
        args.try_fold(Known::Whole(head), |ty, u| match self.shape(ty)? {
        args: &mut Vec<Frame>,
        c: ConRef,
        cells.push(PutIn::For { what, rest: env });
        cells.push(PutIn::Met { open });
        Closed(t, Env::default())
        Closed(t, self.met_under(names.len()))
        def: DefId,
        earlier: &dyn Fn(Name) -> Option<Closed>,
        earlier: &dyn Fn(Name) -> Option<Closed>,
        enum Next {
        env
        Env(cells.len() as u32)
        f: Name,
        f: Name,
        false
        for (value, env) in way.into_iter().rev() {
        given: &[TmId],
        if !args.iter().any(an_end) {
        if (followed.open, followed.moved) != now {
        if let (at, env) = self.last_met.get()
        if shape.len() != peeled.fields.len() || shape.iter().any(|field| *field != Field::Own) {
        k.ok().map(|k| self.defined[k].1)
        Known::Whole(Closed(body, self.with(outside, Some(end))))
        let (Closed(mut tm, mut env), mut args) = match ty {
        let (domain, Closed(b, env)) = match self.shape(ty)? {
        let (ext, peeled) = ts.with_lit(l, |lit| {
        let (fields, env, k, of) = match self.shape_within(ty, steps)? {
        let (head, here) = (
        let (levels, variables) = self.of.silent.as_ref()?(Referent::Sort(sort));
        let (mut base, mut env, mut way) = (t, here, Vec::new());
        let (mut next, mut seen) = (vec![Next::Look(phi)], Vec::new());
        let (ps, qs) = match both {
        let (ts, items) = (self.ts, &self.of.items);
        let (ts, natives) = (self.ts, self.of.items.natives());
        let all = Vec::from_iter(given.map(own).chain((0..levels).map(level)));
        let an_end = |frame: &Frame| matches!(frame, Frame::To(Some(u)) if self.end(*u).is_some());
        let at_r = self.with(env, Some(Closed(r, env)));
        let body = |d| {
        let both = (self.shape(one).zip(self.shape(other)))
        let by_the_types = |mut former: TmId, levels: u32, given: usize| {
        let c = ConRef {
        let cells = self.put_in.borrow();
        let cells = self.put_in.borrow();
        let declared = (self.of.definitions.as_ref()?)(def, Part::DeclaredType)?;
        let declared = match self.ts.get(base) {
        let end = Closed::with_nothing_known(self.ts.add(end));
        let env = Env(cells.len() as u32);
        let env = self.with(env, Some(its_variable));
        let env = self.with_all(env, (0..k).map(|j| earlier(ts.field(fields, j).0)));
        let given = given.into_iter().take(variables as usize).enumerate();
        let given = |args: Vec<Frame>| {
        let here = self.met_under(open);
        let items = &self.of.items;
        let its_variable = Closed(self.ts.add(Tm::Var(Ix(0))), self.met_under(open + 1));
        let k = (self.defined).binary_search_by_key(&position, |(at, _)| *at);
        let labels = |fields: Fields| (0..fields.len()).map(move |k| ts.field(fields, k).0);
        let level = |j: u32| {
        let literal = |bytes: Vec<u8>| {
        let looked_at = |item| (self.of.telescopes.as_ref()).map(|of| drop(of(item)));
        let mut cells = self.put_in.borrow_mut();
        let mut cells = self.put_in.borrow_mut();
        let mut followed = self.followed.borrow_mut();
        let mut known = crate::hashed::Map::<TmId, bool>::default();
        let mut steps = 4 * STEPS;
        let mut ty = loop {
        let mut ty = ty()?;
        let now = (open, self.types_moved);
        let outside = self.met_under(names.len() - 1);
        let own = |(k, mut it): (usize, Option<Closed>)| loop {
        let shape = natives.scalar(ext)?.shape().get(peeled.con as usize)?;
        let Shape::Data(sort, given) = self.shape(ty?)? else {
        let Some(mut pairs) = both.and_then(|both| self.side_by_side(both)) else {
        let Tm::Bind(_, body) = self.ts.get(line) else {
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        let types = || {
        loop {
        loop {
        match position >= self.given {
        match self.shape(ty)? {
        match self.variable(env, i)? {
        match sort.data == c.data && !all.contains(&Some(false)) {
        match ts.get(value) {
        mut args: impl Iterator<Item = Option<TmId>>,
        names: &Names,
        names: &Names,
        None
        None
        ps.into_iter().zip(qs).map(|(p, q)| p.zip(q)).collect()
        seen.pop() == Some(true)
        self.field_within(ty, f, earlier, &mut { STEPS })
        self.last_met.set((open, env));
        self.line_in(self.met_under(names.len()), line, r)
        self.shape_within(ty, &mut { STEPS })
        self.type_under(names.len(), t)
        Some((c, peeled.fields.into_iter().map(literal).collect()))
        Some((domain, Known::Whole(Closed(b, env))))
        Some((Known::Whole(Closed(ts.field(fields, k).1, env)), of))
        Some(Known::Whole(Closed(body, at_r)))
        Some(Known::Whole(Closed::with_nothing_known(declared)))
        steps: &mut usize,
        steps: &mut usize,
        true
        ty
        ty: impl FnOnce() -> Option<Known>,
        ty: Known,
        ty: Known,
        ty: Option<Known>,
        types().unwrap_or_default()
        use antt_terms::native::Field;
        what.into_iter().fold(env, |env, what| self.with(env, what))
        while let Some((Closed(t, e), Closed(u, f))) = pairs.pop() {
        while let Some(cell) = env.0.checked_sub(1).map(|at| cells[at as usize]) {
        while let Some(frame) = args.pop() {
        while let Some(left) = steps.checked_sub(1) {
        while let Some(step) = next.pop() {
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
        })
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
    #[inline(never)]
    #[inline(never)]
    ) -> Option<(Known, Option<(RecordId, u32)>)> {
    ) -> Option<(Known, Option<(RecordId, u32)>)> {
    ) -> Option<Closed> {
    ) -> Option<Known> {
    ) -> Vec<Known> {
    ///
    /// ([`super::Copier::reading_definitions`]), or the caller sees through seals ([`super::Copier::seeing_through_seals`]). A
    /// [`Self::field_at`] within `steps` steps ([`Self::shape_within`]).
    /// [`Self::line_at`] for a line and a dimension under `env`.
    /// [`Self::shape`] in at most `steps` steps, which it counts down. The types that it asks for on the way are computed within the same steps ([`Self::at_a_face`]), each after a step
    /// [`Self::type_of`] of `base`, which is no application, projection or `let`.
    /// [`Self::type_of`] of `def` applied to `args`, which stand under `names`. `None` is an argument that is not known.
    /// [`Self::type_of`] of `value`, an application, a projection, an application to dimensions or an `out_s`, where what it is made from has the type `ty`. `here`: the list for
    /// [`Self::type_of`] of a term under `open` names.
    /// [`super::Variables::record`]), a global, an ascription, a coercion or a composition; or such a term applied, projected from, applied to dimensions, or under `let`s.
    /// `(p : Path (Type 1) A B) (s : (i : 𝕀) → p i) → …`. Never inlined, as [`Self::shape`].
    /// `(x : A) → B`: `x`, `A`, and `B`, in which the variable 0 is `x`
    /// `body`, which stands under `names`, the last of which is a dimension, taken at `end` of that dimension (`Tm::I0` or `Tm::I1`).
    /// `env` with `what` for one more variable, the innermost.
    /// `env` with each of `what` in turn, the last of them the innermost.
    /// `t` with nothing known of its variables. (A part of the term that is being copied says
    /// `t`, a part of the term that is being copied, which stands under `names`. It is asked about only while the binders that are open now stay open.
    /// a constructor. `None` unless the literal's extension is the one that is bound to `sort`'s declaration (in a well-typed term it is), and each
    /// a part of `value` ([`Self::met_under`]).
    /// a record type that is written out in place, such as a tuple's: field `k` stands under the fields before it
    /// A stuck term of the type `ty` is applied to `args` and projected by them, the first of them last. If, on the way along them, the dimensions that a path is applied to make a face of its
    /// all that a caller knows of the type of a variable of the scope ([`super::Variables::record`])
    /// an extension type: what stands under its first dimension, which is the variable 0 there
    /// an instance of a data type, at these parameters and then these indices
    /// an instance of a declared record, at these parameters, as far as they are known
    /// argument that is read by its type, so a term on the way is answered once while the same binders stay open ([`super::Followed`]).
    /// at unless an argument is an end of the interval: an equation is seen to hold only between two ends.
    /// definitions with no level argument, all the way down. The parts share the steps of four looks.
    /// field of the constructor that it opens to is again a literal of it.
    /// it is applied to an argument or a dimension: what that is, if it is known
    /// it nothing is seen. (No recursion: a formula can be as deep as a text is long. And it can be a graph.)
    /// mentions none. Empty if `ty` shows another data type.
    /// no type: a native extension's literal, which stands for a constructor's term ([`Walk::peeled`])
    /// no type: a point constructor at these fields, which is what an eliminator on the way asks for
    /// none), and the type of the λ's body. `open`: how many names are open outside the λ. The λ's own variable is put in for the type's: a later binder's type may name it,
    /// Of a type that a λ of some kind is held against: the type of the λ's variable, if it has one that is a term (a dimension of an extension type has
    /// of this one's, and so is an eliminator's scrutinee: so this function and that one call themselves and each other no deeper than [`STEPS`].
    /// One constructor's layer of the literal `l`, which is the scrutinee of the eliminator of `sort`: `0` is `zero`, and `3` is `suc 2`, as the kernel opens it where a rule matches on
    /// subtype `A [ φ ↦ u ]` counts as its `A`: antt puts `in_s` and `out_s` in itself. Never inlined: [`Walk::go`]'s frame is paid once for each level of a term.
    /// the binder at this position among the names
    /// The declared record that `ty` is an instance of.
    /// The list ends here. The term was met under `open` names ([`Walk::met`]), so its next variable is the binder at the position `open - 1`.
    /// The list for a term that is met under `open` names, with nothing put in. (One cell serves every term that is met at one depth in a row.)
    /// The parts of two shapes that have one head, in pairs: if those are equal, so are the two. `None`: the heads differ, a part is not known, or a level may differ.
    /// The type `ty` with its head computed, if it comes to one of [`Shape`]'s forms. A definition is seen through if it unfolds everywhere
    /// The type line `line`, which stands under `names`, at the dimension `r`, which stands there too. `None` if it is no binder.
    /// The type of `t`, where antt synthesizes one and the declared types tell it: `t` is a variable whose type is known ([`Walk::types`],
    /// The type of the binder at `position` among the names, if it is known: one of the term's own by [`Walk::types`], one of the scope by what the caller tells.
    /// The type of the field `f` of a value of the type `ty`, and for a declared record that record and the field's number in it. `earlier` gives what is known to stand in
    /// The types of the fields of the point constructor `c`, applied to `given`, which stand under `names`, where it is held against the type `ty`, if that is known. The
    /// The value of the binder at `position`, if that is an open `let` of the term.
    /// the value's field of a given name, for the fields before `f`, which the type of `f` may mention.
    /// The way from `t` down to its base is followed however long it is, without recursion. The walk asks this at each application of a field and at each
    /// this field of it is taken
    /// this was put in for it
    /// type tells the data type's parameters. Where it tells none, the fields' declared types are followed with nothing known of the parameters: many a field's type
    /// type's boundary true, the whole computes to what stands at that face, applied to the arguments that `args` then still holds. Nothing is looked
    /// What stands for the variable `i` under `env`: what was put in for it, or the value of the `let` of the term that binds it ([`Walk::defined`]).
    /// what stands for the variable, if that is known, and the list for the variables further out
    /// What the variable `i` is under `env`, if anything is known of it.
    /// where it was met: [`Walk::met`].)
    /// Whether `ty`, the type of a value of the constructor `c`, has for its first levels and parameters those of the blocks that declare it and that the place lies in. `None`: it is not known.
    /// Whether a term under `env` is a part of what is being copied or of its context, so that its levels are the place's.
    /// Whether the cofibration `phi` is seen to hold, by its `∧`s and `∨`s: a `⊤` holds, and an equation between two dimensions that are the same end. Of whatever else stands in
    /// Whether the two are seen to be one instance of a declared record: their parts compute to one head, or are the same variables, applications, projections and
    /// Which end of the interval the dimension `r` is, if it is one, in itself or under the faces around the walk ([`Walk::at_ends`]): `false` for 0.
    At(usize),
    Con(ConRef, Vec<Option<Closed>>),
    Data(SortRef, Vec<Option<Closed>>),
    Ext(Closed),
    Field(Name),
    Fields(Fields, Env),
    fn at_a_face(
    fn defined_at(&self, position: usize) -> Option<Closed> {
    fn end(&self, Closed(mut r, mut env): Closed) -> Option<bool> {
    fn field_within(
    fn holds(&self, Closed(phi, env): Closed) -> bool {
    fn line_in(&self, env: Env, line: TmId, r: TmId) -> Option<Known> {
    fn peeled(&self, sort: SortRef, l: LitId) -> Option<(ConRef, Vec<Option<Closed>>)> {
    fn put_in_for(&self, env: Env, i: u32) -> Option<Closed> {
    fn shape_within(&self, ty: Known, steps: &mut usize) -> Option<Shape> {
    fn side_by_side(&self, both: (Shape, Shape)) -> Option<Vec<(Closed, Closed)>> {
    fn type_after(&self, ty: Known, value: TmId, here: Env) -> Option<Known> {
    fn type_at_the_base(&self, Closed(base, env): Closed) -> Option<Known> {
    fn type_of_the_binder_at(&self, position: usize) -> Option<Known> {
    fn variable(&self, mut env: Env, mut i: u32) -> Option<Variable> {
    fn was_met(&self, mut env: Env) -> bool {
    fn with(&self, env: Env, what: Option<Closed>) -> Env {
    fn with_all(&self, env: Env, what: impl IntoIterator<Item = Option<Closed>>) -> Env {
    For { what: Option<Closed>, rest: Env },
    Headed(TypeHead),
    Is(Closed),
    Literal(LitId),
    Met { open: usize },
    Pi(Name, Closed, Closed),
    pub(super) fn at_an_end(&self, names: &Names, body: TmId, end: Tm) -> Known {
    pub(super) fn at_the_blocks(&self, ty: Option<Known>, c: ConRef) -> Option<bool> {
    pub(super) fn field_at(
    pub(super) fn fields_of_a_constructor(
    pub(super) fn line_at(&self, names: &Names, line: TmId, r: TmId) -> Option<Known> {
    pub(super) fn met(&self, names: &Names, t: TmId) -> Closed {
    pub(super) fn met_under(&self, open: usize) -> Env {
    pub(super) fn one_record_type(&self, one: Known, other: Known) -> bool {
    pub(super) fn record_at(&self, ty: Known) -> Option<RecordId> {
    pub(super) fn shape(&self, ty: Known) -> Option<Shape> {
    pub(super) fn type_of(&self, names: &Names, t: TmId) -> Option<Known> {
    pub(super) fn type_of_a_call(
    pub(super) fn type_under(&self, open: usize, t: TmId) -> Option<Known> {
    pub(super) fn under_a_binder(&self, ty: Known, open: usize) -> Option<(Option<Known>, Known)> {
    pub(super) fn with_nothing_known(t: TmId) -> Closed {
    Record(RecordId, Vec<Option<Closed>>),
    To(Option<Closed>),
    Whole(Closed),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! a system at a face that holds, a field of what comes to a record literal or a tuple, an eliminator at a constructor or a native literal.
//! antt reads some forms by the type that it holds them against, and a kernel term states few types. So the walk follows the types beside the term, as a
//! bidirectional checker does. Only heads are computed ([`Walk::shape`]), by the kernel's own rules: a λ that is applied, a variable for which a term was put in or
//! that a `let` of the term binds, a `let`, a definition that unfolds, a V type at an end of its dimension, a path at dimensions that make a face of its type true,
//! The types of the parts of a term that is being copied, as far as the declared types tell them.
//! Whatever else stands at a head is stuck, and the type counts as not known. So of a well-typed term an answer may be missing, and is never wrong.
/// A cell of such a list.
/// A term with what stands for its free variables.
/// A type whose head has been computed ([`Walk::shape`]), or the constructor or the literal that an eliminator's scrutinee comes to.
/// A type, as far as it is known.
/// How many steps [`Walk::shape`] takes before it gives up, which bounds what a print costs. A type that needs more counts as not known.
/// open there ([`PutIn::Met`]); past the end of the empty list nothing is known of it. (An index and not an `Rc`: a list can be as long as
/// the term is deep, and dropping a linked list recurses that deep, where running out of stack can't be reported.)
/// variable past the end belongs to the context in which the term was met. Which binder of that context it is, is known if the list says how many were
/// What a variable of a term is, under an [`Env`].
/// What stands for the free variables of a term, the innermost first: the index, plus one, of its first cell in [`Walk::put_in`], and 0 for the empty list. A
/// What the head of a type is eliminated by, while that head is computed ([`Walk::shape`]).
const STEPS: usize = 256;
enum Frame {
enum Variable {
impl Closed {
impl Walk<'_, '_> {
pub(super) enum Known {
pub(super) enum PutIn {
pub(super) enum Shape {
pub(super) struct Closed(pub(super) TmId, pub(super) Env);
pub(super) struct Env(u32);
use antt_terms::syntax::{ConRef, DefId, Fields, Ix, LitId, Name, RecordId, SortRef, Tm, TmId};
use super::{Names, Part, Referent, TypeHead, Walk};
}
}
}
}
}
}
}
