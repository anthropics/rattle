






































































                            (sort, unread(s.params.len()), unread(s.indices.len()))
                            let part = st.fresh(scope.read(self.prog, b.ty, None));
                            let s = &self.prog.sorts[&sort];
                            let unread = |n: usize| vec![Term::Unread(why); n];
                            parts.push(part);
                            scope.bind(b.name, part.clone());
                            self.by_patterns = true;
                            unreachable!("the reader has written it out")
                            work.push_front(equation);
                        // (what is left over binds the dimensions of a path constructor whose
                        // type ends in a path type by name)
                        body: clause.body,
                        break introduced;
                        cells,
                        continue;
                        Err(why) => return Found::Undecided(why),
                        Fit::No => continue,
                        Fit::Stuck(why) => st.doubt = st.doubt.or(Some(why)),
                        Fit::Yes | Fit::Kept => {}
                        for b in binders.iter() {
                        for equation in xs.into_iter().zip(ys).rev() {
                        found = Found::Covered;
                        Found::Covered => {}
                        let mut parts = Vec::with_capacity(binders.len());
                        let mut scope = (*scope).clone();
                        missing @ Found::Missing(_) => return missing,
                        None => return Found::Undecided(why),
                        Ok((cells, over)) if !over.iter().any(refutable) => cells,
                        Ok(_) => return Found::Undecided(Why::PatternBeyondWrittenType),
                        parts
                        past_unread = past_unread.or(unread_in(&t));
                        PatHead::Con(named) => named.contains(&c),
                        PatHead::Def(_) | PatHead::As(..) | PatHead::Rest => {
                        PatHead::Sibling(tok) => self.home.text.declared.get(tok) == Some(&c),
                        return Fit::Stuck(Why::VariableFromBeforeTheElim);
                        return past_unread.map_or(Fit::No, Fit::Stuck);
                        self.values[x] = Some(t);
                        Some(sort) => {
                        Term::Fixed
                        Term::Neither
                        undecided => found = undecided,
                        }
                        }
                        }
                        }
                    (_, now @ Term::Var(_)) => now,
                    (Some(c), _) | (None, [c]) => self.con(prog, *c, &args),
                    (Term::Var(x), _) => st.fresh(st.types[*x].clone()),
                    ..
                    ..
                    .and_then(sort_of)
                    .declared
                    .get(tok)
                    .home
                    .into_iter())
                    .iter()
                    .text
                    .zip(con.direct.iter().map(|d| direct && alone && *d)),
                    // (Whether an `elim` expression refines a variable from before it depends on how
                    // its motive is made, matches §5.1: in the goal it may, in the context never.)
                    _ => Found::Covered,
                    _ => return Err(Why::TupleShape),
                    _ => return Found::Undecided(Why::PatternAtNoDataType),
                    _ => st.fresh(Term::Unread(Why::ScrutineeNotRead)),
                    _ => Term::Unread(Why::OverloadedConstructor),
                    beyond.push(over);
                    cells.push(Some(p));
                    cells.push(Some(p));
                    con: head, pats, ..
                    con: PatHead::Con(named),
                    con: PatHead::Sibling(tok),
                    continue 'patterns;
                    continue 'patterns;
                    if !matches!(fit, Fit::No) && !std::mem::replace(&mut fits, true) {
                    if !names_c {
                    if bare {
                    if place.spelled.as_deref() == Some(written_in.spelled(n.tok)) =>
                    let (fields, target) = st.instance(self.prog, &self.scope, c, &params);
                    let by_name = places.get(k).filter(|p| p.takes != Takes::Positional);
                    let fit = st.unify(self.prog, target.into_iter().zip(indices.iter().cloned()));
                    let mut st = st.clone();
                    let names_c = match head {
                    match align(&self.home.text, &con.fields, pats) {
                    match fit {
                    match self.branch(st, columns, rows, j, c, fields, tail) {
                    matches!(self.home.ast.get(*y), Tm::Head(Head::Local(y)) if *y == self.home.text.binder(*name))
                    name: Some(*d),
                    None => break st.fresh(Term::Unread(Why::PatternBeyondWrittenType)),
                    None => return Term::Unread(Why::PartialApplication),
                    None => return Term::Unread(Why::PartialApplication),
                    Occurs::Cycle => return past_unread.map_or(Fit::No, Fit::Stuck),
                    Occurs::No => {
                    Occurs::No if x < self.from => {
                    Occurs::Otherwise => return Fit::Stuck(Why::OccursOtherwise),
                    return None;
                    return Term::Unread(Why::OtherTerm); // a section
                    rows.push(Row {
                    self.values[y] = Some(Term::Var(x));
                    Shape::Higher => Found::Undecided(Why::EmptyHigherFamily),
                    Shape::Higher => return Fit::Kept,
                    Shape::Mixed => return Fit::Stuck(Why::IndexNotPlain),
                    Shape::Plain { .. } => {
                    Shape::Plain { .. } if c != d => {
                    show_at(prog, &st, by_name, column, &mut row);
                    Some((place, introduced)) if place.takes == Takes::Positional => {
                    Some(_) => {}
                    Some(e) => self.read(prog, e, None),
                    Some(e) => self.read(prog, e, want),
                    spelled: None,
                    st.values[x] = Some(Term::Con(c, fields.clone()));
                    takes: Takes::Positional,
                    Term::Data(sort, params, indices) => (sort, params, indices),
                    Term::Product(scope, binders) => {
                    Term::Unread(why) => (0..arity).map(|_| st.fresh(Term::Unread(why))).collect(),
                    Term::Unread(why) => match self.sort_named(rows, j) {
                    ty: None,
                    unreachable!("the reader has written it out")
                    }
                    }
                    }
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
                    },
                    };
                "a case that only an indexed higher inductive type with no constructor that fits would excuse"
                "a constructor pattern at a type that is a variable, a function type or a record"
                "a data type or constructor applied to too few or too many arguments"
                "a path constructor of an indexed family whose indices are not visible"
                "a pattern where a match elsewhere has fixed the value, and not to a constructor applied"
                "a pattern {x = p} whose place is not in the written type"
                "a record's pattern, or a tuple pattern at no × type or of another arity"
                "a type or index is one of the function's own variables applied"
                "a type or index is some other term (λ, let, projection, section, hole, tuple)"
                "a type or index mentions a variable of the enclosing clause, or (in a data declaration) of a module block"
                "an implicit argument of a data type or constructor is left out in a type"
                "an index equation between a variable and a term holding it, not a cycle of matches §7.4"
                "an index equation between constructors of an indexed or mixed declaration"
                "an overloaded constructor in a type, at a place whose sort is not visible"
                "inside an elim expression, an index equation at a variable from before it"
                && matches!(st.resolve(&columns[j]), Term::Var(_))
                &mut fields
                (_, None) => Term::Unread(Why::ImplicitNotWritten),
                (_, Some(name)) => self.named(prog, name, args, want),
                (ArgPat::Explicit(p), Takes::Positional) => {
                (ArgPat::Named(..), Takes::Positional) => return Err(Why::NamedArgumentNotFound),
                (ArgPat::Named(n, p), Takes::ByName)
                (None, _) => Term::Unread(Why::OuterVariable),
                (None, bare) if self.fixed.contains(&(self.home.text.file, *b)) => {
                (None, Found::Covered) => Verdict::Covered,
                (None, Found::Missing(st)) => Verdict::Missing(show(self.prog, &st, &column)),
                (None, Found::Undecided(why)) => Verdict::Undecided(why),
                (self.prog.sorts[&sort].block.len() == motives.len()).then_some(sort)
                (Some(_), false) => Term::Unread(Why::AppliedVariable),
                (Some(constructor), _) => Verdict::Missing(constructor),
                (Some(Term::Var(x)), false) => Term::Applied(*x),
                (Some(value), true) => value.clone(),
                (Takes::ByName, Some(name)) => self.named(prog, name, args, None),
                (Takes::ByName, Some(name)) => self.named(prog, name, args, want),
                (Takes::Positional, _) => match written.next() {
                (Takes::Positional, _) => match written.next() {
                (Takes::Positional, _) => self.read(prog, *written.next().unwrap(), want),
                (Term::Con(c, xs), Term::Con(d, ys)) => match prog.sorts[&prog.cons[&c].sort].shape
                (Term::Fixed, _) | (_, Term::Fixed) => return Fit::Stuck(Why::FixedVariable),
                (Term::Unread(why), _) | (_, Term::Unread(why)) => return Fit::Stuck(why),
                (Term::Var(x), t) | (t, Term::Var(x)) => match occurs(prog, x, &t, true) {
                (Term::Var(x), Term::Var(y)) if x < self.from && self.from <= y => {
                (Term::Var(x), Term::Var(y)) if x == y => return Fit::Kept,
                .as_ref()
                .collect(),
                .map_or(Term::Neither, |ty| scope.read(prog, ty, None));
                .map_or(Term::Var(*x), |v| self.resolve(v)),
                .ty
                // (no constructor of a family with a path constructor fits: this reading does not say what antt makes of that)
                // (where a match has determined the variable, an `elim` expression on it still
                // wants a case for every constructor that fits its type)
                _ => cells.push(None),
                _ => false,
                _ => None,
                _ => None,
                _ => return Fit::Stuck(Why::IndexNoConstructorForm),
                _ => Term::Unread(Why::AppliedVariable),
                _ => Term::Unread(Why::ImplicitNotWritten),
                _ => Term::Unread(Why::ImplicitNotWritten),
                _ => vec![None; parts.len()],
                _ => Vec::new(),
                _ => Vec::new(),
                after: Some(after),
                args.push(a.clone());
                args.splice(0..0, filled.into_iter().map(Arg::Explicit));
                body.bind(Some(*x), value);
                body: *body,
                body: row.body,
                cells,
                cells: vec![Some(pat)],
                ClauseLhs::Alias => &[],
                ClauseLhs::Patterns { pats, .. } => pats.as_slice(),
                continue;
                continue;
                Err(why) => return Verdict::Undecided(why),
                for &c in &self.prog.sorts[&sort].cons {
                for (k, column) in columns.iter().enumerate() {
                format!("({out})")
                found
                let (ArgPat::Explicit(p) | ArgPat::Named(_, p)) = p;
                let (LamBinder::Name(x) | LamBinder::Typed { name: x, .. }) = b else {
                let (sort, params, indices) = match st.resolve(&st.types[x]) {
                let by_name = Some(place).filter(|p| p.takes != Takes::Positional);
                let column = match (&columns[j], st.resolve(&columns[j])) {
                let mut fits = false;
                let mut found = match self.prog.sorts[&sort].shape {
                let mut row = home.text.spelled(name).to_string();
                let mut st = st.clone();
                let parts: Vec<Term> = match st.resolve(&st.types[x]) {
                let reading = self.elim(st, column, node, tail);
                let Some(filled) = holes.iter().copied().collect::<Option<Vec<TmRef>>>() else {
                let sort = self.prog.cons.get(c)?.sort;
                let wanted = |c: &&GlobalId| prog.cons.get(c).map(|k| k.sort) == want;
                match (named.iter().find(wanted), named.as_slice()) {
                match tail.next(self.prog, &mut st) {
                names.push(*x);
                None => here,
                None => Term::Unread(Why::Definition),
                Occurs::Cycle => return Occurs::Cycle,
                Occurs::No => {}
                Occurs::Otherwise => found = Occurs::Otherwise,
                Ok((cells, over)) => {
                op
                op, args: holes, ..
                out
                parts
                Pat::Con {
                Pat::Con {
                PatHead::Con(named) => named.iter().filter_map(sort_of).collect(),
                PatHead::Def(_) | PatHead::As(..) | PatHead::Rest => {
                PatHead::Sibling(tok) => (self
                places.extend(binders.iter().map(|b| Place::of(home, b)));
                places.extend(dimensions.iter().map(|d| Place {
                places: places.into(),
                return Found::Covered;
                return Found::Undecided(why);
                return None;
                return self.split(st, &columns, &[], j, tail);
                return Verdict::Undecided(Why::TooManyUnfoldings);
                scope: (*scope).clone(),
                self.after = None;
                self.elims.push((node, reading));
                self.free.push((row.body, *name));
                self.leaf(st, &columns, &row, tail);
                self.of_the_tree.push(row.body);
                self.reached.push(row.body);
                show_at(prog, st, by_name, field, &mut out);
                Some(g) => global(*g),
                Some(p)
                Some(Pat::Con {
                Some(Pat::Tuple(_) | Pat::Con { .. }) => return Err(Why::TupleShape),
                Some(Pat::Tuple(parts)) => Some(parts.len()),
                Some(Pat::Tuple(ps)) if ps.len() == parts.len() => ps.iter().map(Some).collect(),
                Some(so_far) => so_far.into_iter().filter(|s| here.contains(s)).collect(),
                st.values[x] = Some(Term::Tuple(parts.clone()));
                t = *after;
                t = *after;
                Term::Data(sort, ..) => Some(sort),
                Term::Fixed => Term::Neither,
                Term::Var(y) => Term::Applied(y),
                Tm::Elim { scrut: Some(y), .. } => {
                Verdict::Missing(row)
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
                } => (self.home.text.declared.get(tok).copied().into_iter()).collect(),
                } => named.clone(),
                }) => {
                }));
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
            " {{{} = {shown}}}",
            (self.pats.iter().filter_map(explicit).collect(), self.body);
            )
            *self = Tail {
            ..self.clone()
            .any(|p| matches!(p, ArgPat::Named(..)))
            .collect();
            .collect();
            .count();
            .expect("some row has a constructor pattern");
            .filter(|p| p.takes == Takes::Positional)
            .find(|&j| asking(j) == rows.len())
            .find(|c| !written.contains(c))
            .flat_map(|o| o.iter())
            .iter()
            .iter()
            .map(|(pat, body)| Row {
            .map(|c| self.prog.table.get(*c).name.clone())
            .map_or(Term::Neither, |ty| self.scope.read(prog, ty, None));
            .or_else(|| (0..columns.len()).find(|&j| asking(j) > 0))
            .params
            .take(1000)
            .ty
            // (an absurd row below other rows speaks only of the cases that they leave)
            // `ahead` shares `tail`'s count of unfoldings, so `tail` can run out before it
            // a match elsewhere has determined this place (matches §4.1)
            // reaches the places that `ahead` found
            [one] => Some(*one),
            _ => Found::Undecided(Why::PatternAtDeterminedPlace),
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => return (places, t),
            _ => return Err(Why::PatternAtDeterminedPlace),
            _ => return Term::Unread(Why::OtherTerm),
            _ => self.unfold(prog, g, &args, want),
            _ => Term::Unread(Why::OtherTerm),
            _ => vec![Term::Unread(Why::PathConstructorTarget); sort.indices.len()],
            among(
            among(&mut params.iter().chain(indices).map(|p| (p, false)))
            Arg::Named(n, e) if self.home.text.spelled(n.tok) == name => Some(*e),
            ArgPat::Explicit(Pat::Var(x)) => Some(*x),
            BinderKind::Cof => Takes::Nothing,
            BinderKind::Explicit => Takes::Positional,
            BinderKind::Implicit | BinderKind::Instance => Takes::ByName,
            body = *under;
            by_patterns: std::mem::replace(&mut self.by_patterns, outer),
            cases,
            cases.insert(node.0, written.iter().map(as_pattern).collect::<Vec<_>>());
            cells.splice(j..=j, inner);
            columns.push(column);
            decl.bind(place.name, value.clone());
            depth: 32,
            env: Rc::default(),
            env: Rc::default(),
            fields.push(field);
            fields.push(match (place.takes, &place.spelled) {
            fixed: Rc::new(fixed.iter().map(place).collect()),
            for (place, field) in con.fields.iter().zip(&fields) {
            for b in binders {
            for node in cases.keys().map(|n| TmRef(*n)).filter(is_on_it) {
            format!("({})", parts.join(" , "))
            Found::Covered => Verdict::Covered,
            Found::Missing(st) => {
            Found::Undecided(why) => Verdict::Undecided(why),
            GlobalKind::Con { .. } => self.con(prog, g, &args),
            GlobalKind::Record => Term::Neither,
            GlobalKind::Sort => self.data(prog, g, &args),
            head = *f;
            Head::Con(named) => {
            Head::Global(g, _) => global(*g),
            Head::Local(b) => match (self.env.get(b), args.is_empty()) {
            Head::Sibling(tok) => match self.home.text.declared.get(tok) {
            Head::Where(_) | Head::Derived(_) => Term::Unread(Why::Definition),
            home: Rc::clone(home),
            home: Rc::clone(home),
            if !matches!(a, Arg::Levels(_)) {
            if k == 0 {
            if let Err(why) = self.untuple(&mut st, &mut columns, &mut rows, j, arity) {
            if let Some(Pat::Var(x)) = cell {
            if out.contains(' ') {
            if st.doubt.is_none() && matches!(st.resolve(&columns[j]), Term::Var(_)) {
            inner.resize(fields.len(), None);
            kept.push(Row {
            let (mut st, mut tail) = (st, (**tail).clone());
            let (places, after) = telescope(&scope.home, node);
            let alone = prog.sorts[&con.sort].shape == Shape::Plain { alone: true };
            let as_pattern = |c: &Case| (c.pattern(), c.body);
            let column = loop {
            let column = st.fresh(Term::Unread(Why::ScrutineeNotRead));
            let con = &prog.cons[&c];
            let con = &prog.cons[c];
            let field = self.fresh(ty);
            let here: Vec<GlobalId> = match con {
            let inner = match row.cells[j] {
            let is_on_it = |node: &TmRef| match self.home.ast.get(*node) {
            let mut cells = row.cells.clone();
            let mut inner = match row.cells[j] {
            let mut out = prog.table.get(c).name.clone();
            let mut st = State::default();
            let parts: Vec<String> = parts.iter().map(|p| show(prog, st, p)).collect();
            let pats = match &clause.lhs {
            let reading = self.elim(st, column, row.body, &Rc::new(tail));
            let reading = walk.elim(st, column, node, &nowhere);
            let row = rows[k].clone();
            let Some((_, column)) = tail.next(prog, &mut st) else {
            let Some(j) = self.absurd_at(&st, &columns, &row) else {
            let Some(Pat::Con { con, .. }) = row.cells[j] else {
            let Some(Pat::Var(name)) = cell else {
            let Term::Function(scope, node) = self.scope.read(prog, self.after?, None) else {
            let ty = place
            let value = match (place.takes, &place.spelled) {
            let value = match (place.takes, &place.spelled) {
            let want = decl.sort_of(prog, place.ty);
            let want = decl.sort_of(prog, place.ty);
            match (pat, place.takes) {
            match (self.resolve(&a), self.resolve(&b)) {
            match align(&home.text, &places, pats) {
            match occurs(prog, x, part, direct) {
            match pat {
            matches!(row.cells[j], Some(Pat::Var(name)) if self.home.text.binder(*name) == *y)
            motives,
            name: b.name,
            named(&cases.first()?.0).iter().find_map(|c| {
            None => body.read(prog, def.body, want),
            None => Found::Missing(Box::new(st)),
            None => Term::Con(c, fields),
            other => other.clone(),
            p.spelled.as_deref().unwrap_or("_")
            Rc::make_mut(&mut self.env).insert(self.home.text.binder(t), value);
            return Found::Undecided(Why::TooManyCases);
            return Found::Undecided(Why::TupleShape);
            return None;
            return None;
            return None;
            return None;
            return None;
            return self.no_clause_left(st);
            return Term::Unread(Why::DeclarationNotFound);
            return Term::Unread(Why::DeclarationNotFound);
            return Term::Unread(Why::Definition);
            return Term::Unread(Why::Definition);
            return Term::Unread(Why::ImplicitIndex);
            return Term::Unread(Why::PartialApplication);
            return Term::Unread(Why::TooManyUnfoldings);
            return Verdict::Undecided(Why::NamedArgumentNotFound);
            row.cells.extend(over.iter().map(|p| {
            row.cells.resize(columns.len(), None);
            row.cells.resize(reached, None);
            row.cells.splice(j..=j, inner);
            rows.iter().find_map(|r| match r.cells[j] {
            scope.bind(place.name, field.clone());
            scope.bind(place.name, value.clone());
            scrut: Some(y),
            self.elims.push((row.body, reading));
            self.read(prog, e, want)
            Some(_) => Term::Unread(Why::Definition),
            Some(_) => Term::Unread(Why::PartialApplication),
            Some(why) => Found::Undecided(why),
            sorts = Some(match sorts {
            spelled: b.name.map(|n| home.text.spelled(n).to_string()),
            takes,
            Term::Applied(x) => match self.resolve(&Term::Var(*x)) {
            Term::Con(c, fields) => self.branch(st, columns, rows, j, c, fields, tail),
            Term::Con(c, fields) => Term::Con(*c, all(fields)),
            Term::Data(s, _, indices) if s == con.sort => indices,
            Term::Data(s, params, indices) => Term::Data(*s, all(params), all(indices)),
            Term::Data(sort, ..) => Some(sort),
            Term::Tuple(parts) => parts,
            Term::Tuple(parts) => Term::Tuple(all(parts)),
            Term::Var(x) => match st.resolve(&st.types[x]) {
            Term::Var(x) => self.values[*x]
            Term::Var(x) => {
            Term::Var(x) => {
            Tm::Ext(dimensions, after, _) => {
            Tm::Head(h) => h,
            Tm::Numeral(_) | Tm::Dim(_) => return Term::Unread(Why::Numeral),
            Tm::OpApp {
            Tm::Pi(..) | Tm::Ext(..) => return Term::Function(Rc::new(self.clone()), t),
            Tm::Pi(binders, after) => {
            Tm::Sub(..) | Tm::Type(_) | Tm::I | Tm::F | Tm::Prf(_) => return Term::Neither,
            Tm::Times(parts) => return Term::Product(Rc::new(self.clone()), parts.clone().into()),
            ty: matched.then_some(b.ty),
            unfoldings: Rc::new(Cell::new(10_000)),
            value
            verdict: match (without, found) {
            walk.elims.push((node, reading));
            Why::AppliedVariable => {
            Why::DeclarationNotFound => "the data declaration was not found",
            Why::Definition => "a type or index is a definition that this reading does not unfold",
            Why::EmptyHigherFamily => {
            Why::FixedVariable => "an index equation at a variable bound outside the function",
            Why::ImplicitIndex => "a data type with an implicit index",
            Why::ImplicitNotWritten => {
            Why::IndexNoConstructorForm => "an index equation at a tuple, a type or a function",
            Why::IndexNotPlain => {
            Why::NamedArgumentNotFound => {
            Why::Numeral => "a numeral in a type",
            Why::OccursOtherwise => {
            Why::OtherTerm => {
            Why::OuterVariable => {
            Why::OverloadedConstructor => {
            Why::PartialApplication => {
            Why::PathConstructorTarget => {
            Why::PatternAtDeterminedPlace => {
            Why::PatternAtNoDataType => {
            Why::PatternBeyondWrittenType => "more patterns than the written type has places",
            Why::ScrutineeNotRead => "an elim expression whose scrutinee's type is not read",
            Why::TooManyCases => "the walk gave up after 200,000 nodes",
            Why::TooManyUnfoldings => "the reading gave up after unfolding 10,000 definitions",
            Why::TupleShape => {
            Why::VariableFromBeforeTheElim => {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            } else {
            })
            })
            })
            }));
            });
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
            };
            };
        !ends_in_its_sort || self.fields.iter().any(Place::is_dimension)
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self,
        (0..columns.len()).find(|&j| {
        (block.iter().flat_map(|s| &self.prog.sorts[s].cons))
        (fields, indices)
        )),
        .all(|c| matches!(c.lhs, ClauseLhs::Patterns { .. }));
        .iter()
        // (an `elim` splits its scrutinee whatever its cases are, none included)
        // (an applied variable's arguments, and what a type closes over, are not looked into)
        // (past the end of what can be read, patterns are laid by position: one by name has no place)
        // (Where the scrutinee's type is not read: the sort of a constructor that the first case names, if its block has a sort for each motive. The name
        // A variable was solved to a term with an unread part. antt, which sees that part, may have
        // exact split has none, and coverage does not depend on the choice
        // for what follows, and neither "it fits" nor a later conflict is relied on.
        // found the variable in it (a cycle, or an equation it leaves stuck): the solution is kept
        // matches §4.1: the places introduced are those that some clause's patterns reach
        // matches §4.4: the leftmost column where every row has a constructor; a clause set that is no
        // may be another type's too.)
        // the head of the application and its arguments, level arguments apart
        // the places of the whole type, as far as it can be read (on a copy: nothing is introduced)
        _ => "_".to_string(),
        _ => None,
        _ => None,
        _ => Occurs::No,
        after: None,
        after: Some(ty),
        Arg::Explicit(e) => Some(*e),
        args.reverse();
        arity: usize,
        BinderId::at(self.toks.span(t))
        body.depth = depth;
        by_patterns: false,
        by_patterns: walk.by_patterns,
        c: GlobalId,
        c: GlobalId,
        cases: &[(Pat, TmRef)],
        cases: &cases,
        clauses,
        column: &Term,
        columns.extend((0..over).map(|_| st.fresh(Term::Unread(Why::PatternBeyondWrittenType))));
        columns.splice(j..=j, fields);
        columns.splice(j..=j, parts);
        columns: &[Term],
        columns: &[Term],
        columns: &mut Vec<Term>,
        elims,
        elims: Vec::new(),
        else {
        fields: Vec<Term>,
        for (j, cell) in row.cells.iter().enumerate() {
        for (part, direct) in parts {
        for (place, cell) in def.places.iter().zip(cells) {
        for (place, value) in sort.params.iter().zip(params) {
        for (row, over) in rows.iter_mut().zip(beyond) {
        for _ in 0..reached {
        for clause in clauses {
        for place in &con.fields {
        for place in &con.fields {
        for place in places.by_ref() {
        for row in rows {
        for row in rows {
        for row in rows {
        found
        free,
        free: Vec::new(),
        from: &Scope,
        fuel: 200_000,
        home,
        if !motives.is_empty() || !cases.is_empty() {
        if !walk.elims.iter().any(|(read, _)| *read == node) && !walk.of_the_tree.contains(&node) {
        if (rows.iter().flat_map(|r| &r.cells)).any(|p| matches!(p, Some(Pat::Record(..)))) {
        if beyond
        if let Some(k) = rows.iter().position(|r| !r.cells.iter().any(is_con)) {
        if let Some(t) = name {
        if let Tm::Elim { cases: written, .. } = ast.get(node) {
        if let Tm::Elim { scrut: None, .. } = self.home.ast.get(row.body) {
        if motives.len() < 2 || cases.iter().any(|(pat, _)| !matches!(pat, Pat::Con { .. })) {
        if rows.is_empty() {
        if sort.indices.iter().any(|p| p.takes != Takes::Positional) {
        j: usize,
        j: usize,
        j: usize,
        let (mut ahead, mut scratch) = (tail.clone(), State::default());
        let (mut head, mut args) = (t, Vec::new());
        let (mut names, mut body): (Vec<_>, _) =
        let (mut rows, mut beyond) = (Vec::new(), Vec::new());
        let (prog, home) = (self.prog, self.home);
        let (Some(def), Some(depth)) = (prog.defs.get(&g), self.depth.checked_sub(1)) else {
        let all = |ts: &[Term]| ts.iter().map(|t| self.resolve(t)).collect();
        let asking = |j: usize| rows.iter().filter(|r| is_con(&r.cells[j])).count();
        let ast = &self.home.ast;
        let block = &self.prog.sorts.get(&sort)?.block;
        let by_the_first_case = || {
        let cases = self.cases;
        let cases: &'a Vec<(Pat, TmRef)> = &self.cases[&node.0];
        let con = &prog.cons[&c];
        let con = &self.prog.cons[&c];
        let decl = self.of(home);
        let explicit = |p: &ArgPat| match p {
        let explicit: Vec<TmRef> = args.iter().filter_map(explicit).collect();
        let found = self.split(st, std::slice::from_ref(&column), &rows, 0, tail);
        let global = |g: GlobalId| match prog.table.get(g).kind {
        let head = match ast.get(head) {
        let home = &prog.sorts[&con.sort].home;
        let indices = match scope.read(prog, con.target, None) {
        let indices = sort.indices.iter().map(&mut at).collect();
        let introduced = st.fresh(ty);
        let j = (0..columns.len())
        let matched = takes != Takes::Nothing && !matches!(home.ast.get(b.ty), Tm::I);
        let mut at = |place: &Place| {
        let mut body = self.of(&def.home);
        let mut columns = columns.to_vec();
        let mut columns: Vec<Term> = Vec::new();
        let mut decl = self.of(&sort.home);
        let mut fields = Vec::with_capacity(con.fields.len());
        let mut fields = Vec::with_capacity(con.fields.len());
        let mut found = Occurs::No;
        let mut kept = Vec::new();
        let mut past_unread: Option<Why> = None;
        let mut scope = from.of(&sort.home);
        let mut sorts: Option<Vec<GlobalId>> = None;
        let mut st = State::default();
        let mut work: VecDeque<(Term, Term)> = equations.collect();
        let mut written = args.iter().filter_map(explicit);
        let mut written = args.iter().filter_map(explicit);
        let mut written = explicit[first..].iter();
        let named = |pat: &Pat| -> Vec<GlobalId> {
        let of_the_column = match st.resolve(column) {
        let Ok((cells, [])) = align(&def.home.text, &def.places, &def.pats) else {
        let outer = std::mem::replace(&mut self.by_patterns, false);
        let over = beyond.iter().map(|o| o.len()).max().unwrap_or(0);
        let own = sort
        let params = sort.params.iter().map(&mut at).collect();
        let parts = match st.resolve(&columns[j]) {
        let place = self.places.pop_front()?;
        let place = |t: &TokIx| (home.text.file, home.text.binder(*t));
        let places: Vec<Place> = std::iter::from_fn(|| Some(ahead.next(prog, &mut scratch)?.0))
        let reached = rows.iter().map(|r| r.cells.len()).max().unwrap_or(0);
        let rows: Vec<Row<'a>> = (cases.iter())
        let Some(con) = prog.cons.get(&c) else {
        let Some(first) = explicit.len().checked_sub(own + sort.indices.len()) else {
        let Some(fuel) = self.fuel.checked_sub(1) else {
        let Some(left) = self.unfoldings.get().checked_sub(1) else {
        let Some(sort) = prog.sorts.get(&g) else {
        let sort = &prog.sorts[&con.sort];
        let sort = of_the_column.or_else(by_the_first_case)?;
        let sort_of = |c: &GlobalId| Some(self.prog.cons.get(c)?.sort);
        let takes = match b.kind {
        let Tm::Elim {
        let Tm::Elim { motives, .. } = self.home.ast.get(node) else {
        let Tm::Head(Head::Local(y)) = self.home.ast.get(*y) else {
        let tuple_at = |rows: &[Row<'a>], j: usize| {
        let ty = place
        let without = self.constructor_without_a_case(&st, &column, node, cases);
        let written = args.iter().find_map(|a| match a {
        let written: Vec<GlobalId> = cases.iter().flat_map(|(pat, _)| named(pat)).collect();
        match head {
        match home.ast.get(t) {
        match self {
        match self.cover(st, columns.clone(), rows, &Rc::new(tail)) {
        match self.read(prog, ty?, None) {
        match sorts?.as_slice() {
        match st.doubt {
        match st.resolve(&columns[j]) {
        match t {
        match written.next() {
        match written.next() {
        mut columns: Vec<Term>,
        mut rows: Vec<Row<'a>>,
        mut st: State,
        node: TmRef,
        None => out.push_str(&format!(" {shown}")),
        of_the_tree: Vec::new(),
        Ok(())
        params: &[Term],
        past_unread.map_or(Fit::Yes, Fit::Stuck)
        Place {
        places: VecDeque::new(),
        places: VecDeque::new(),
        prog,
        prog: &Program,
        reached,
        reached: Vec::new(),
        Reading {
        return Ok((cells, &pats[k..]));
        rows: &[Row<'a>],
        rows: &[Row<'a>],
        rows: &mut [Row<'a>],
        Scope {
        Scope {
        scope,
        scope: scope.clone(),
        scope: scope.clone(),
        self.cover(st, columns, kept, tail)
        self.fuel = fuel;
        self.reached.push(row.body);
        self.scope.bind(place.name, introduced.clone());
        self.split(st, &columns, &rows, j, tail)
        self.toks.text(&self.src, t)
        self.ty.is_none() && self.takes == Takes::Positional
        self.types.push(ty);
        self.unfoldings.set(left);
        self.values.push(None);
        Some((names, body))
        Some((place, introduced))
        Some(_) if shown == "_" => {}
        Some(p) => out.push_str(&format!(
        st.from = st.types.len();
        st: &mut State,
        st: &State,
        st: State,
        st: State,
        tail: &Rc<Tail>,
        tail: &Rc<Tail>,
        tail: &Rc<Tail>,
        Term::Applied(_) => Some(Why::AppliedVariable),
        Term::Con(_, parts) | Term::Tuple(parts) => parts.iter().find_map(unread_in),
        Term::Con(c, fields) => {
        Term::Con(c, fields) => {
        Term::Data(_, params, indices) => params.iter().chain(indices).find_map(unread_in),
        Term::Data(_, params, indices) => {
        Term::Data(g, params, indices)
        Term::Function(..) | Term::Product(..) => Some(Why::IndexNoConstructorForm),
        Term::Tuple(parts) => among(&mut parts.iter().map(|p| (p, false))),
        Term::Tuple(parts) => {
        Term::Unread(why) => Some(*why),
        Term::Var(self.types.len() - 1)
        Term::Var(y) if *y == x && direct => Occurs::Cycle,
        Term::Var(y) | Term::Applied(y) if *y == x => Occurs::Otherwise,
        verdict,
        Verdict::Covered => 2,
        Verdict::Missing(_) => 0,
        Verdict::Undecided(_) => 1,
        while let Some((a, b)) = work.pop_front() {
        while let Some((j, arity)) = (0..columns.len()).find_map(|j| Some((j, tuple_at(&rows, j)?)))
        while let Tm::App(f, a) = ast.get(head) {
        while let Tm::Lam(binders, under) = self.home.ast.get(body) {
        while self.places.is_empty() {
        written.map_or(Term::Unread(Why::ImplicitNotWritten), |e| {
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
        } = self.home.ast.get(row.body)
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
    'patterns: for (k, pat) in pats.iter().enumerate() {
    ) -> (Vec<Term>, Vec<Term>) {
    ) -> Found {
    ) -> Found {
    ) -> Found {
    ) -> Option<String> {
    ) -> Result<(), Why> {
    // (in an exact split each clause reaches one leaf, matches §13; about a clause that reaches several,
    // (when the clauses are not an exact split, one clause can reach several leaves: the worst
    // nothing is said)
    // reading stands)
    // the other `elim` expressions, each on its own: nothing is known of the scrutinee's type
    /// ([`Scope::fixed`])
    /// ([`Walk::sort_named`])
    /// `elim e as P Q [ … ]`, with a motive for each sort of a `mutual` block, is the eliminator itself (spec §4.10, "Several motives, as built"). So it wants a case
    /// `t` with every variable that has a value replaced by it.
    /// a `[φ]` proof: never written
    /// a `×` type; each component's type is read when a tuple pattern takes it apart
    /// a constructor on all its fields
    /// a data type: its sort, its own parameters, its indices
    /// a function type or a path type, at its node; its places are read when patterns reach them
    /// A row asks nothing more here, so the case is covered. This is also where the types of the
    /// A scope for another declaration's terms, nothing bound yet, seen from the same function.
    /// a variable bound outside the function that nothing the function does can refine
    /// An equation that no rule of matches §7.4 simplifies and no evaluation could change (one of the
    /// an explicit place: the next pattern written without braces
    /// an implicit place: `{x}` or `{x = p}`, or nothing
    /// An index equation above was beyond this reading, so antt may know more here than this
    /// and disjoint. `alone`: the declaration has this one sort, so the cycle rule applies too.
    /// and the kernel's of the eliminator, not on antt's coverage. Its parameters and indices stay
    /// beneath constructors of its own plain sort, at direct recursive fields all the way down
    /// column; and a body that is `elim [ … ]`, which matches the function's next argument.
    /// conflict or cycle: the constructor cannot occur
    /// Constructor `c` applied to `args`: one term per field.
    /// Constructor `c` at parameters `params`, a fresh variable for each field: the fields, and
    /// constructor stays, and antt learns nothing from the later equations either.
    /// constructor there drop out, and the fields take the column's place.
    /// Definition `g` applied to `args`: its body, read with its clause's variables standing for
    /// eliminates. The clause is then a split of that column with no clause beneath it, and no leaf. Where a match elsewhere
    /// every equation solved
    /// for each constructor of each sort of the block, whatever the indices. This gives the first constructor that has none, by its name. `None` too for an `elim`
    /// function of the clause's `where` block they are what a module's parameters are.
    /// function's variables against itself, two constructors of a higher inductive type): the
    /// has determined the variable, the clause is a leaf, and its body an `elim` expression like any other.
    /// how many definitions deep this scope may still unfold
    /// how many unfoldings the reading of this function may still make, all its scopes together
    /// If `row`, which has no constructor left to match, is an absurd clause: the column of the variable that its body
    /// in, the block's parameters come first, and are passed over.
    /// Indexed, or declared together with an indexed or a higher sort: this reading does not say.
    /// Inside an `elim` expression: the first variable that descends from its scrutinee. Only from
    /// Introduce the next place: the place, and the fresh variable that stands for it.
    /// It has a path constructor: its constructors are neither injective nor disjoint, ever.
    /// it picks among constructors that share a name.
    /// its fields, a path constructor's written dimensions among them
    /// its type as written; `None` for a dimension or a `[φ]` proof, where nothing is matched
    /// matches §7's work list, head first, stopping where antt's stops.
    /// matches §8.1: a column at which some row writes a tuple of `arity` is replaced by its components.
    /// No clause is left for a case that its own index equations have not ruled out: it is missing. No other variable is
    /// No sort of its declaration has an index or a path constructor: constructors are injective
    /// nodes still allowed
    /// one of those variables applied: no data type and no constructor form while it has no value
    /// parameters of the `mod _` blocks it stands in (whatever else those blocks declare means,
    /// parameters stand before those; from outside a `mod _` block that the sort is declared
    /// path type by a library's name, `x ≡ y`).
    /// patterns write. That the column IS of that sort rests on antt's type check of the patterns
    /// per body reached: the row's variables that are still variables there
    /// Per clause, by its body: the variables of its patterns that no match has determined. To a
    /// per field: its type is the constructor's own sort applied (a direct recursive field)
    /// reading does: "a case is missing" can no longer be said on this path, "impossible" still can.
    /// row's variables are known, so the `elim` expressions on them are read here, each as one more
    /// searched for an empty type.
    /// seen from the function, itself at these same parameters) and, for a `where`-bound function,
    /// some column's sort was read off its patterns ([`Walk::sort_named`])
    /// Sort `g` applied to `args`. Its indices are the last explicit arguments and its own
    /// The argument written `{name = e}` among `args`.
    /// the arguments, if it is a [`Def`] applied to exactly what its clause takes.
    /// the bodies of the absurd clauses met: each is a split of the function's own, or of an `elim`'s own, and no expression to be read by itself
    /// the bodies reached, once per leaf
    /// the bodies that the walk reached, once per leaf
    /// the case no clause covers, as a pattern row
    /// the cases of every `elim` of the arena, each as a constructor pattern, by the `elim`'s node
    /// the function's own scope, nothing bound
    /// the indices of its target.
    /// The names of its explicit arguments, on the left and under the λs that begin its body, and what stands beneath those.
    /// the places of its written type
    /// The scope of a function to which the variables `fixed` are bound outside it and fixed.
    /// The sort of the data type that the written type `ty` visibly is.
    /// the sorts of its declaration, in order, itself among them: those of a `mutual` block, or it alone
    /// The variables bound outside the function being read that nothing it does can refine: the
    /// the variables of the enclosing clauses that no match there has determined.
    /// the verdict rests on a sort read off the patterns, the column's type being unread
    /// The walk below column `j` being constructor `c` on `fields`: the rows that name another
    /// The walk with column `j` taken apart, one branch per constructor that fits.
    /// The written term `t`. `want` is the sort of the type it stands at, where that is visible:
    /// there on does this reading solve a variable.
    /// type, a module parameter applied
    /// unread, so a constructor left out of an indexed family stays undecided.
    /// visibly none of these, whatever is substituted: a universe, a cubical subtype, a record
    /// what came of each `elim` whose scrutinee's type was known where it was met
    /// what stands after `places`, itself perhaps a function type once read; `None` if it is not
    /// Where a column's type cannot be read: the one sort that has a constructor of every name its
    /// Whether it visibly takes a dimension, or ends in something other than its sort applied (a
    /// whether its clauses cover; `None` for `f = e`, which has no pattern
    /// Whether some value of the columns is matched by no row.
    /// whether the cases of each `elim` expression in its arena cover, by the expression's node
    /// Whether the cases of the `elim` at `node` cover `column`.
    /// Whether the clauses of the function `name` cover (`f = e` is one clause with no pattern).
    /// with one motive or none, and where the block cannot be told.
    after: Option<TmRef>,
    Applied(Var),
    AppliedVariable,
    Arg, ArgPat, Ast, Binder, BinderId, BinderKind, Case, GlobalId, Head, LamBinder, Pat, PatHead,
    body: TmRef,
    by_patterns: bool,
    ByName,
    cases: &'a BTreeMap<u32, Vec<(Pat, TmRef)>>,
    cells: Vec<Option<&'a Pat>>,
    clauses: &[Clause],
    Con(GlobalId, Vec<Term>),
    Covered,
    Covered,
    Cycle,
    Data(GlobalId, Vec<Term>, Vec<Term>),
    DeclarationNotFound,
    Definition,
    depth: u8,
    doubt: Option<Why>,
    elims.dedup_by_key(|(node, _)| *node);
    elims.sort_by_key(|(node, reading)| (node.0, rank(reading)));
    elims: Vec<(TmRef, Reading)>,
    EmptyHigherFamily,
    env: Rc<BTreeMap<BinderId, Term>>,
    Fixed,
    fixed: &[TokIx],
    fixed: Rc<BTreeSet<(FileId, BinderId)>>,
    FixedVariable,
    fn absurd_at(&self, st: &State, columns: &[Term], row: &Row<'a>) -> Option<usize> {
    fn bind(&mut self, name: Option<TokIx>, value: Term) {
    fn binder(&self, t: TokIx) -> BinderId {
    fn branch(
    fn clauses(&mut self, name: TokIx, clauses: &'a [Clause], mut tail: Tail) -> Verdict {
    fn con(&self, prog: &Program, c: GlobalId, args: &[Arg]) -> Term {
    fn constructor_without_a_case(
    fn cover(
    fn data(&self, prog: &Program, g: GlobalId, args: &[Arg]) -> Term {
    fn elim(&mut self, mut st: State, column: Term, node: TmRef, tail: &Rc<Tail>) -> Reading {
    fn fresh(&mut self, ty: Term) -> Term {
    fn instance(
    fn is_dimension(&self) -> bool {
    fn leaf(&mut self, st: State, columns: &[Term], row: &Row<'a>, tail: &Rc<Tail>) {
    fn named(&self, prog: &Program, name: &str, args: &[Arg], want: Option<GlobalId>) -> Term {
    fn new(home: &Rc<Home>, fixed: &[TokIx]) -> Scope {
    fn next(&mut self, prog: &Program, st: &mut State) -> Option<(Place, Term)> {
    fn no_clause_left(&self, st: State) -> Found {
    fn of(&self, home: &Rc<Home>) -> Scope {
    fn resolve(&self, t: &Term) -> Term {
    fn sort_named(&self, rows: &[Row<'a>], j: usize) -> Option<GlobalId> {
    fn sort_of(&self, prog: &Program, ty: Option<TmRef>) -> Option<GlobalId> {
    fn split(
    fn unfold(&self, prog: &Program, g: GlobalId, args: &[Arg], want: Option<GlobalId>) -> Term {
    fn unify(&mut self, prog: &Program, equations: impl Iterator<Item = (Term, Term)>) -> Fit {
    fn untuple(
    for node in (0..ast.len() as u32).map(TmRef) {
    for node in cases.keys().map(|n| TmRef(*n)) {
    free.retain(|(body, _)| reached.iter().filter(|b| *b == body).count() == 1);
    free: Vec<(TmRef, TokIx)>,
    from: Var,
    fuel: u32,
    Function(Rc<Scope>, TmRef),
    Higher,
    home: &'a Rc<Home>,
    home: &Rc<Home>,
    home: Rc<Home>,
    ImplicitIndex,
    ImplicitNotWritten,
    IndexNoConstructorForm,
    IndexNotPlain,
    Kept,
    let (ArgPat::Explicit(p) | ArgPat::Named(_, p)) = p;
    let (mut cells, mut places) = (Vec::new(), places.iter());
    let (mut free, reached) = (walk.free, walk.reached);
    let among = |parts: &mut dyn Iterator<Item = (&Term, bool)>| {
    let ast = &home.ast;
    let by_clauses = clauses
    let clauses = by_clauses.then_some(Reading {
    let mut cases = BTreeMap::new();
    let mut elims = walk.elims;
    let mut places = Vec::new();
    let mut walk = Walk {
    let nowhere = Rc::new(Tail {
    let rank = |r: &Reading| match r.verdict {
    let scope = Scope::new(home, fixed);
    let shown = show(prog, st, t);
    let verdict = walk.clauses(name, clauses, whole);
    let whole = Tail {
    loop {
    match a {
    match by_name {
    match st.resolve(t) {
    match t {
    match t {
    matches!(cell, Some(Pat::Con { .. }))
    matches!(p, Pat::Con { .. } | Pat::Tuple(_) | Pat::Record(..))
    Missing(Box<State>),
    Missing(String),
    Mixed,
    name: TokIx,
    NamedArgumentNotFound,
    Neither,
    No,
    No,
    Nothing,
    Numeral,
    OccursOtherwise,
    of_the_tree: Vec<TmRef>,
    Ok((cells, &[]))
    OtherTerm,
    Otherwise,
    OuterVariable,
    OverloadedConstructor,
    PartialApplication,
    PathConstructorTarget,
    pats: &'a [ArgPat],
    PatternAtDeterminedPlace,
    PatternAtNoDataType,
    PatternBeyondWrittenType,
    places: &[Place],
    places: VecDeque<Place>,
    Plain { alone: bool },
    Positional,
    Product(Rc<Scope>, Rc<[Binder]>),
    prog: &'a Program,
    prog: &Program,
    pub ast: Ast,
    pub block: Vec<GlobalId>,
    pub body: TmRef,
    pub by_patterns: bool,
    pub clauses: Option<Reading>,
    pub cons: BTreeMap<GlobalId, Con>,
    pub cons: Vec<GlobalId>,
    pub declared: BTreeMap<TokIx, GlobalId>,
    pub defs: BTreeMap<GlobalId, Def>,
    pub direct: Vec<bool>,
    pub elims: Vec<(TmRef, Reading)>,
    pub fields: Vec<Place>,
    pub file: FileId,
    pub fn is_path(&self, ends_in_its_sort: bool) -> bool {
    pub fn of(home: &Home, b: &Binder) -> Place {
    pub fn read(&self, prog: &Program, t: TmRef, want: Option<GlobalId>) -> Term {
    pub fn spelled(&self, t: TokIx) -> &str {
    pub fn under_its_binders(&self) -> Option<(Vec<TokIx>, TmRef)> {
    pub fn words(self) -> &'static str {
    pub free: Vec<(TmRef, TokIx)>,
    pub home: Rc<Home>,
    pub home: Rc<Home>,
    pub indices: Vec<Place>,
    pub name: Option<TokIx>,
    pub params: Vec<Place>,
    pub pats: Vec<ArgPat>,
    pub places: Vec<Place>,
    pub reached: Vec<TmRef>,
    pub shape: Shape,
    pub sort: GlobalId,
    pub sorts: BTreeMap<GlobalId, Sort>,
    pub spelled: Option<String>,
    pub src: String,
    pub table: GlobalTable,
    pub takes: Takes,
    pub target: TmRef,
    pub text: Rc<Text>,
    pub toks: Tokens,
    pub ty: Option<TmRef>,
    pub verdict: Verdict,
    reached: Vec<TmRef>,
    Readings {
    scope: Scope,
    scope: Scope,
    ScrutineeNotRead,
    Stuck(Why),
    Tm, TmRef,
    TooManyCases,
    TooManyUnfoldings,
    Tuple(Vec<Term>),
    TupleShape,
    ty: TmRef,
    types: Vec<Term>,
    Undecided(Why),
    Undecided(Why),
    unfoldings: Rc<Cell<u32>>,
    Unread(Why),
    values: Vec<Option<Term>>,
    Var(Var),
    VariableFromBeforeTheElim,
    written_in: &Text,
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
    });
    });
    };
    };
    };
    };
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[derive(Clone, Default)]
#[derive(Default)]
) -> Readings {
) -> Result<(Vec<Option<&'a Pat>>, &'a [ArgPat]), Why> {
// ------------------------------------------------------------------------------ index equations
// ------------------------------------------------------------------------------ the walk
// ------------------------------------------------------------------------------ what is read
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! ([`Walk::sort_named`]), and what rests on that is counted apart.
//! *absurd clause* is one whose whole body is `elim y [ ]`, `y` a variable of its own patterns. A
//! *tail* is a body `elim [ … ]`, which matches the function's next argument.
//! a `×` type or a function type ([`Scope::read`]), and everything else is [`Term::Unread`] with the
//! a definition of one clause whose patterns are all variables is replaced by its body. A written
//! and matches §7.2 (when a constructor cannot occur at the indices wanted). A case that no clause reaches
//! elsewhere has determined), matches §4.5 (which argument is split)
//! for each sort of a `mutual` block, s4 §4.10 ([`Walk::constructor_without_a_case`]). The walk over the pattern
//! matrix is Maranget's ("Warnings for pattern matching", JFP 2007, §3.1), asked of a row of
//! needs none only if its own index equations rule it out: no other argument is searched for an empty
//! never a guess; the one thing read where the type is unread is a column's sort
//! of a function, constructor or sort. The patterns are a matrix: a *row* per clause, a *column* per
//! pattern stands at), matches §8.1 (tuples are taken apart on the spot; a pattern at a place that a match
//! place that the patterns reach. A *leaf* is where some row has no constructor left to match. An
//! reason. A verdict that would rest on an unread term is [`Verdict::Undecided`] with that reason,
//! split of that argument with every case ruled out. And, for an `elim` with a motive
//! term is read as far as it is then visibly a variable, a constructor applied, a data type applied,
//! the data declarations it matches on. There is no type checker here and no evaluator but one step:
//! The deciding part: whether a function's clauses cover, from its patterns, its written type and
//! The rules are those of docs/elaborator/matches/: matches §4.1 (which argument place a
//! The words used below. A *sort* is a declared data type's name. A *place* is an argument position
//! type. Where one shows that a case is impossible, the text says so by an absurd clause, which is a
//! wildcards.
/// `elim [ … ]` goes on to match the next of them (a "tail" of further columns).
/// A definition that a type may be unfolded through: `f x̄ = e`, one clause, every pattern a variable.
/// A source text after scope checking: what its tokens spell, and the global each declaring token
/// A variable that the function's patterns range over: an argument, a constructor's field, a
/// A written term or type, as far as it can be seen without evaluating anything.
/// after them.
/// Append the pattern that `t` has become; at an implicit place only if it is more than a variable.
/// became.
/// bound further out and is unread: for a `where`-bound function, by the clause it belongs to, whose
/// comes to rest on that part is undecided.)
/// constructor of one plain sort declared alone, entered at a direct recursive field. (What an
/// Every name, every data declaration and every such definition of the texts read.
/// Everything read of one function.
/// How a pattern (or an argument) reaches an argument place.
/// One argument place of a function, a constructor or a data type.
/// One clause's patterns still to be met, one cell per column; `None` where nothing was written.
/// or an index equation has given it one.
/// outside instantiates.
/// own matches have determined it; for a data declaration, by a `mod _` block, which a use from
/// pattern reaches, and the patterns left over when the places run out.
/// Read the function `name : ty` with its `clauses`.
/// The first unread part of the resolved term `t`.
/// The patterns `pats` laid against `places` (matches §4.1): a cell per place up to the last one that a
/// The places that the written type `(x : A) → {y : B} → (i : 𝕀) → C [ … ]` binds, and what stands
/// The variables met so far on one path of the walk: each one's type, and its value once a split
/// tuple's component. An index into [`State`].
/// unread part holds cannot be seen: `x` then gets a value with an unread part, and whatever
/// What came of a constructor's index equations (matches §7).
/// What is left of the function's type: the places that no pattern has reached yet. A body
/// What matches §7 may conclude from two constructors of a sort standing against each other.
/// What the local variables of one arena stand for. One that is bound neither here nor in `fixed` is
/// Where one declaration group's terms live: its arena, and the text its tokens index.
/// Where variable `x` stands in the resolved term `t`; `direct`: every layer above `t` was a
/// Why the reading cannot decide. Each is counted on its own.
enum Fit {
enum Found {
enum Occurs {
fn align<'a>(
fn explicit(a: &Arg) -> Option<TmRef> {
fn is_con(cell: &Option<&Pat>) -> bool {
fn occurs(prog: &Program, x: Var, t: &Term, direct: bool) -> Occurs {
fn show(prog: &Program, st: &State, t: &Term) -> String {
fn show_at(prog: &Program, st: &State, by_name: Option<&Place>, t: &Term, out: &mut String) {
fn unread_in(t: &Term) -> Option<Why> {
impl Con {
impl Def {
impl Place {
impl Scope {
impl State {
impl Tail {
impl Text {
impl Why {
impl<'a> Walk<'a> {
impl<'a> Walk<'a> {
pub enum Shape {
pub enum Takes {
pub enum Term {
pub enum Verdict {
pub enum Why {
pub fn read_function(
pub fn refutable(p: &ArgPat) -> bool {
pub fn telescope(home: &Home, mut t: TmRef) -> (Vec<Place>, TmRef) {
pub struct Con {
pub struct Def {
pub struct Home {
pub struct Place {
pub struct Program {
pub struct Reading {
pub struct Readings {
pub struct Scope {
pub struct Sort {
pub struct State {
pub struct Text {
pub type Var = usize;
struct Row<'a> {
struct Tail {
struct Walk<'a> {
use antt_elab::ast::{
use antt_elab::scope::{Clause, ClauseLhs, FileId, GlobalKind, GlobalTable};
use antt_elab::token::{TokIx, Tokens};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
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
};
