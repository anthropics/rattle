



















































                                .any(|part| part == written)
                                .for_each(|open| open.local = true);
                                .iter_mut()
                                .split(antt_text::atoms::HOLE)
                                self.bind(*binder, after, false);
                                self.bind_as(BoundKind::Opened, Life::Form, item.local(), last);
                                self.leave(before, opened.as_ref().map_or(after, |o| o.field));
                                self.named(line.field, self.open.len());
                            (names.iter()).for_each(|&t| self.declare(t, self.last(*ty)));
                            ..
                            // (behind `as` the label binds nothing: only the `open` line names it)
                            alias,
                            all.push(None);
                            for item in list.flat_map(|list| &list.items) {
                            if let Some((_, binder)) = alias {
                            if let Some(line) = opened {
                            last
                            let (after, before) = (self.last(*ty), self.open.len());
                            let last = opened.as_ref().map_or(after, |line| line.last);
                            let list = opened.iter().flat_map(|line| &line.list);
                            name,
                            opened,
                            self.ahead.get_mut(t).expect("it came ahead").1 = false;
                            self.bind_as(BoundKind::Declared, Life::Form, *name, after);
                            self.expr(*ty);
                            self.expr(*ty);
                            self.last(*ty)
                            self.open[before..]
                            Some((opened.as_ref()).map_or(self.last(*ty), |line| line.last))
                            ty,
                            || own
                            }
                            }
                            }
                        // (a field is a variable to the fields after it)
                        // (in a `where` block)
                        _ => None,
                        cst::Binder::Cof { cof, .. } => _ = self.cof(cof),
                        cst::Binder::Typed(g) | cst::Binder::Implicit(g) => self.group(g, g.close),
                        cst::ConDecl::Con { names, ty, .. } => {
                        cst::ConDecl::Fixity(f) => *f.names.last().unwrap_or(&f.level),
                        cst::Dim::End(_) => {}
                        cst::Dim::Var(t) => self.named(*t, self.open.len()),
                        cst::FieldDecl::Field {
                        cst::FieldDecl::Field { ty, opened, .. } => {
                        cst::FieldDecl::Fixity(f) => *f.names.last().unwrap_or(&f.level),
                        false => self.bind_as(BoundKind::Opened, Life::Block, name, last),
                        for t in &self.came_ahead[came..] {
                        Implicit { .. } => {}
                        last
                        let around = std::mem::replace(&mut self.in_a_where, true);
                        let last = self.block(&block.items, block.kw);
                        let written = self.toks.text(self.src, *t);
                        MentionKind::Level,
                        Name(t) => all.push(named(t)),
                        name,
                        self.bind_as(BoundKind::Opened, Life::Block, leaf.local(), last);
                        self.bind_as(BoundKind::Variable, Life::Block, *name, body.kw);
                        self.in_a_where = around;
                        self.leave(above, self.last(*body));
                        self.mention(DO_BIND, self.toks.span(*arrow), MentionKind::Name, outside);
                        self.open.len(),
                        self.toks.span(*t),
                        true => self.declare(name, last),
                        Typed(group) => all.extend(group.names.iter().map(named)),
                        Underscore(_) | Tuple { .. } | Record { .. } | Annotated { .. } => {
                        written == own
                        }
                        }
                        }
                        }
                        }
                        } => {
                    !open.local && !is_level(self, open) && among > 0
                    (block.items.iter()).for_each(|&d| self.declared_ahead(d, *eq));
                    (u.applied.iter()).for_each(|applied| self.expr(applied.whole));
                    );
                    *close
                    .find_map(|field| match field {
                    .for_each(|e| self.pattern(e, after(*close), false));
                    .unwrap_or(record.fields.kw);
                    // (one item of the sequence, as [`Self::pattern`] reads the items of a pattern)
                    bound,
                    cst::ConDecl::Con { names, .. } => names.clone(),
                    cst::ConDecl::Fixity(_) => Vec::new(),
                    for leaf in u.leaves(false, false) {
                    g.close
                    hides,
                    if let cst::LamBinder::Name(name) | cst::LamBinder::Implicit { name, .. } = it {
                    if own.is_some_and(|own| {
                    last = match con {
                    last = match field {
                    let at = self.cst.expr_span(self.toks, *e);
                    let name = self.toks.text(self.src, *t);
                    let outside = self.open.len();
                    life: Life::Beyond,
                    local: false,
                    match b {
                    match binder {
                    match d {
                    match self.ahead.contains_key(&name) {
                    name,
                    None => self.last(*body),
                    None => self.leave_all_of(Life::Block, outside, last),
                    None => self.named(*arrow, self.open.len()),
                    return all;
                    self.bind(f.binder(), self.last(f.val), false);
                    self.cof(&face.cof);
                    self.cof(cof);
                    self.expr(case.body);
                    self.expr(f.val);
                    self.expr(face.body);
                    self.exprs(motives);
                    self.group(g, g.close);
                    self.leave(outside, self.last(case.body));
                    self.mention(
                    self.mention(DO_THEN, at, MentionKind::Name, outside);
                    self.named(*t, self.open.len())
                    self.pattern(case.lhs, self.last(case.lhs), true);
                    self.pattern_item(it, after, true);
                    Some(_) => self.leave(outside, last),
                    Some(block) => {
                    Some(outside) => {
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    })
                    }) =>
                    };
                    };
                (*kw, *last)
                (*kw, *names.last().unwrap_or(kw))
                (*kw, self.last(*list))
                (block.items.iter()).for_each(|&d| self.declared_ahead(d, block.kw));
                (data.kw, last)
                (fields.iter()).for_each(|f| self.pattern(f.val, after(*close), false));
                (fields.iter()).for_each(|f| self.pattern(f.val, after, in_case));
                (fields.iter()).for_each(|f| self.pattern(f.val, self.last(val), false));
                (first, last)
                (o.kw, last)
                (record.kw, last)
                (self.cst.expr_toks(*lhs).0, last)
                *body
                *close
                *open = true;
                *t
                ..
                ..
                ..
                ..
                ..
                .for_each(|open| open.life = life);
                .iter_mut()
                // (`(x → h)`, a field and its induction hypothesis: neither can be a constructor's name)
                // (a blank's token is no name)
                // (a function of a `where` block is the clause's own)
                // (a later bound may name it)
                // (A record is not recursive: its name is there once the declaration is.)
                // (the type reaches its constructors' types, and a constructor those after it)
                // (what the signature binds goes out of scope with the definition)
                // clauses and the functions after it.
                // Each function of the `where` block reaches the right side, which stands above the block. In the block it reaches its own
                [cst::Level::Var(t)] => self.bind(*t, after, false),
                _ => self.item(it),
                _ => self.pattern(*inner, after, in_case),
                _ => {
                again,
                binders.iter().for_each(|b| self.lam_binder(b, None));
                body,
                bound,
                bound.inspect(|it| self.level(&it.least));
                break;
                cap,
                cases,
                close,
                cst::Binder::Cof { cof, close, .. } => {
                cst::Binder::Typed(g) | cst::Binder::Implicit(g) => {
                cst::dim_tok(*s)
                cst::Level::Max(a, _, b) => todo.extend([&**b, &**a]),
                cst::Level::Num(_) => {}
                cst::Level::Plus(a, ..) | cst::Level::Paren { inner: a, .. } => todo.push(a),
                cst::Level::Var(t) => {
                cst::Level::Var(t) if self.toks.kind(*t) != TokKind::Name => {}
                Expr::Arrow { dom, cod, .. } => self.patterns(&[*dom, *cod], after, false),
                fields.iter().for_each(|f| self.expr(f.val));
                for b in binders {
                for binder in binders {
                for case in &cases.cases {
                for con in &data.cons.items {
                for d in [r, s] {
                for f in fields {
                for face in &sys.faces {
                for field in &record.fields.items {
                for it in again {
                for name in o.using.items.iter().map(|item| item.local()) {
                hides,
                if goes_on {
                if let Some((_, motives)) = motives {
                if let Some(block) = wh {
                if u.in_the_body {
                inner
                Item::Name(t)
                kw,
                kw,
                last
                last,
                let (above, came) = (self.open.len(), self.came_ahead.len());
                let (fields, mut last) = (self.open.len(), record.fields.kw);
                let (first, last) = u.span_tokens();
                let (last, others) = block.items.split_last().expect("a block has a statement");
                let (name, bound) = (self.toks.text(self.src, t), *bound);
                let [Item::Paren { inner, .. }] = items[..] else {
                let around = self.around_the_do.replace(outside);
                let bound = l.bounds.iter().find(|it| it.name == t);
                let cons = data.cons.items.iter().flat_map(of_a_line);
                let from = bound.and_then(|it| Some(it.parentheses?.1)).unwrap_or(t);
                let from = if l.bounds.is_empty() { l.close } else { from };
                let hides = self.innermost.insert(name, self.open.len());
                let last = match wh {
                let last = o.using.close;
                let last = self.block(&body.items, body.kw);
                let last = self.cof(body);
                let mut last = data.cons.kw;
                let of_a_line = |con: &cst::ConDecl| match con {
                let of_the_fields = (record.fields.items.iter().rev())
                let outside = self.open.len();
                let outside = self.open.len();
                levels,
                lhs, ty, val, body, ..
                life,
                line,
                local,
                m.binder = Some(b.at);
                match name {
                match self.around_the_do {
                motives,
                name,
                name,
                name,
                name,
                name, levels, ty, ..
                names,
                names.iter().for_each(|&t| self.definition_named(t));
                names.iter().for_each(|&t| self.definition_named(t));
                names.iter().for_each(|&t| self.definition_named(t));
                nearest = walk.open[place].hides;
                nearest(self, &|open, _| {
                None => self.innermost.remove(gone.name),
                others.iter().for_each(|s| self.stmt(s, true, outside));
                params,
                pat.parts()
                r,
                r, s, cap, tubes, ..
                r, s, line, body, ..
                rename,
                return last;
                return self.block(&block.items, block.kw);
                return self.decl(*inner, Some(from.unwrap_or(*kw)), before);
                return self.last(*ty);
                s,
                scrut,
                self.ahead.insert(t, (bound, true));
                self.around_the_do = around;
                self.bind(*name, *name, false);
                self.bind_as(BoundKind::Level, life, t, from);
                self.came_ahead.push(t);
                self.cof(a);
                self.cof(b)
                self.cof(inner);
                self.declare(*name, *last);
                self.declare(*name, self.last(*list));
                self.declare(*name, self.last(*ty));
                self.declare(data.name, data.cons.kw);
                self.declare(record.name, last);
                self.definition = Some((*name, outside));
                self.expr(*body);
                self.expr(*body);
                self.expr(*body);
                self.expr(*body);
                self.expr(*body);
                self.expr(*cap);
                self.expr(*cod);
                self.expr(*e)
                self.expr(*e);
                self.expr(*inner);
                self.expr(*list);
                self.expr(*of);
                self.expr(*ty);
                self.expr(*ty);
                self.expr(*val);
                self.expr(data.ty);
                self.expr(o.value);
                self.expr(record.ty);
                self.exprs(&[*r, *s, *cap]);
                self.exprs(&[*r, *s]);
                self.exprs(&[*r, *s]);
                self.exprs(elems)
                self.exprs(scrut.as_slice());
                self.lam_binder(binder, Some(self.last(*val)));
                self.leave(fields, of_the_fields);
                self.leave(outside, *close);
                self.leave(outside, last);
                self.leave(outside, last);
                self.left_side(*lhs);
                self.let_head(lhs, *ty, *val);
                self.level_params(&data.levels, Life::Form);
                self.level_params(&record.levels, Life::Form);
                self.level_params(levels, Life::Block);
                self.level_params(levels, Life::Form);
                self.mention(DO_BIND, self.toks.span(*arrow), MentionKind::Name, outside);
                self.named(*kw, outside);
                self.named(*op, self.open.len());
                self.named(*t, self.open.len());
                self.names_of_a_list(*open, *close);
                self.names_of_a_list(*open, *close);
                self.open.push(Open {
                self.params(&data.params, Life::Form);
                self.params(&record.params, Life::Form);
                self.params(params, Life::Block);
                self.patterns(elems, after(*close), false);
                self.patterns(elems, after, in_case)
                self.stands(from.unwrap_or(*kw), body.kw);
                self.stands(from.unwrap_or(*name), self.last(*ty));
                self.stmt(last, false, outside);
                self.tubes(tubes);
                self.tubes(tubes);
                self.under(line.name, line.body);
                self.under(line.name, line.body);
                Some(outer) => self.innermost.insert(gone.name, outer),
                std::iter::once(data.name).chain(cons).collect()
                tubes,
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
                })
                });
                };
                };
                };
            (b.kind, open.life, open.local) = (kind, life, kind == BoundKind::Variable);
            (self.decls).push(self.toks.span(first).join(self.toks.span(last)));
            .collect();
            .definition
            .filter(|open| open.life > life)
            .for_each(|it| self.pattern_item(it, after, in_case));
            .iter()
            .map(|(name, _)| self.toks.text(self.src, name));
            .map(|open| (open.name, open.bound, open.life, open.local))
            // (`_` binds nothing)
            // (`{x}` binds the implicit argument `x` under its own name)
            // (a label is in scope in the types of the later fields)
            // (a level's name means a level parameter, and nothing else does)
            // (a record's pattern: its labels bind nothing, its parts are patterns)
            // (as the scope checker looks: among the variables, and only then among what is declared and opened)
            // (It runs before its statement, and is walked where it stands: antt lifts it through nothing that binds, so the same names reach it at both
            // (its names stay in scope to the end of the sequence, where [`Self::expr`] takes them out)
            // (Outside a `do` block it is a tactic's list, and `←` a word of the call, given by itself as such words are. In a block it may be either:
            // (the scope checker takes none of these in such a block; the marks are gone through)
            // (the type stands under none of the pattern's names)
            // (with its constructors)
            // places. What it binds no text names.)
            // which names are tactics' depends on all that is in scope.)
            _ => BoundKind::Declared,
            _ => MentionKind::Name,
            _ => nearest(self, &|open, place| open.local && place < among).or_else(|| {
            _ => self.item(it),
            at,
            at: self.toks.span(t),
            binder,
            bound,
            cst.decl(d),
            cst::Cof::Eq(r, _, s) => {
            cst::Cof::Forall { kw, name, body, .. } => {
            cst::Cof::Joined(a, op, b) => {
            cst::Cof::Paren { inner, close, .. } => {
            cst::Cof::Var(t) => {
            cst::LamBinder::Annotated { pat, ty, close, .. } => {
            cst::LamBinder::Implicit {
            cst::LamBinder::Name(t) => self.bind(*t, after(*t), false),
            cst::LamBinder::Record { fields, close, .. } => {
            cst::LamBinder::Tuple { elems, close, .. } => {
            cst::LamBinder::Typed(g) => self.group(g, after(g.close)),
            cst::LamBinder::Underscore(_) => {}
            cst::LetLhs::Name(t) | cst::LetLhs::Instance(t) => self.bind(*t, self.last(val), false),
            cst::LetLhs::Record { fields, .. } => {
            cst::LetLhs::Tuple { elems, .. } => self.patterns(elems, self.last(val), false),
            cst::Stmt::Bind { binder, arrow, val } => {
            cst::Stmt::Expr(e) => {
            cst::Stmt::Let { lhs, ty, val, .. } => self.let_head(lhs, *ty, *val),
            d = *inner;
            Decl::Bundle {
            Decl::Data(data) => {
            Decl::Data(data) => {
            Decl::Def { .. } | Decl::Unfolding { .. } | Decl::Fixity(_) | Decl::Marked { .. }
            Decl::Def { lhs, eq, body, wh } => {
            Decl::Fixity(f) => (f.kw, *f.names.last().unwrap_or(&f.level)),
            Decl::Marked { .. }
            Decl::Marked { kw, inner, .. } => {
            Decl::Mod { kw, name } => (*kw, *name),
            Decl::Module {
            Decl::Mutual(block) => {
            Decl::Open(_) => BoundKind::Opened,
            Decl::Open(o) => o.using.items.iter().map(|item| item.local()).collect(),
            Decl::Open(o) => {
            Decl::Record(record) => {
            Decl::Ruleset { kw, name, list, .. } => {
            Decl::Sig {
            Decl::Sig { name, .. } => vec![*name],
            Decl::Unfolding { kw, names } => {
            Decl::Use(u) => {
            Expr::Arrow { dom, cod, .. } => self.exprs(&[*dom, *cod]),
            Expr::Do(block) => {
            Expr::Lam { binders, body, .. } => {
            Expr::Lam { binders, body, .. } => {
            Expr::Let {
            Expr::Let { .. }
            Expr::Pi { binders, cod, .. } => {
            Expr::Seq(items) => items.iter().for_each(|it| self.item(it)),
            Expr::Seq(items) => {
            Expr::Unfold { names, body, .. } => {
            for &t in &l.names {
            hides,
            if b.kind == BoundKind::Declared {
            if bound < self.found.bound.len() {
            if rooted { 0 } else { among },
            in_pattern,
            Item::Action { arrow, inner, .. } => {
            Item::Coe {
            Item::CofParen { cof, .. } | Item::CofBrack { cof, .. } => _ = self.cof(cof),
            Item::Com {
            Item::Elim {
            Item::Hcom {
            Item::HoleFilled { inner, .. } => self.exprs(inner.as_slice()),
            Item::InstancePun { name, .. } => self.bind(*name, after, false),
            Item::Levels { levels, .. } => levels.iter().for_each(|l| self.level(l)),
            Item::Levels { levels, .. } => match levels.as_slice() {
            Item::List { open, elems, close } => {
            Item::List { open, elems, close } => {
            Item::Name(t) => self.bind(*t, after, in_case),
            Item::Name(t) | Item::QName(t) => self.named(*t, self.open.len()),
            Item::NamedArg { val, .. } => self.pattern(*val, after, in_case),
            Item::Numeral(_)
            Item::Paren { inner, .. } => match cst.expr(*inner) {
            Item::Paren { inner: e, .. } | Item::Tail(e) | Item::NamedArg { val: e, .. } => {
            Item::RecordLit { fields, .. } => fields.iter().for_each(|f| self.expr(f.val)),
            Item::RecordLit { fields, .. } => {
            Item::RecordUpdate { of, fields, .. } => {
            Item::RecTy { fields, close, .. } => {
            Item::SigmaBinder { binder, .. } => self.group(binder, binder.close),
            Item::Sys(sys) => {
            Item::Tuple { elems, .. } => self.exprs(elems),
            Item::Tuple { elems, .. } => self.patterns(elems, after, in_case),
            Item::Type { level, .. } => self.level(level),
            kind,
            kind,
            kind: BoundKind::Variable,
            last = self.decl(d, None, last);
            last = Some(match b {
            let b = &self.found.bound[self.open[place].bound];
            let bound = self.found.bound.len();
            let from = self.open.len();
            let hides = self.innermost.insert(name, self.open.len());
            let mut nearest = walk.innermost.get(m.head()).copied();
            life: Life::Form,
            local: true,
            match gone.hides {
            match it {
            match l {
            MentionKind::Level => nearest(self, &|open, _| is_level(self, open)),
            name,
            name,
            name: name.to_string(),
            names,
            nearest
            nearest = self.open[place].hides;
            None => self.bind_as(BoundKind::Declared, Life::Beyond, t, after),
            return before;
            return self.expr(e);
            return self.expr(lhs);
            return TokIx::default();
            return;
            return;
            return;
            return;
            scope: Span::at(self.toks.span(after).end as usize),
            self.bind_as(kind, Life::Beyond, t, after);
            self.cof(&t.cof);
            self.definition_ends(before);
            self.expr(e);
            self.found.bound[gone.bound].scope.end = self.toks.span(last).end;
            self.leave_all_of(Life::Form, outside, last);
            self.mention(name, self.toks.span(at), MentionKind::Name, self.open.len());
            self.open.push(Open {
            self.open[from..]
            self.pattern(e, after, in_case);
            self.toks.span(t),
            self.under(t.name, t.body);
            Some((_, true)) => {}
            Some((bound, open)) => {
            TokKind::QName => MentionKind::Path { rooted },
            while let Some(place) = nearest.filter(|&place| !takes(&walk.open[place], place)) {
            | Decl::Bundle { .. } => Vec::new(),
            | Decl::Def { .. }
            | Decl::Fixity(_)
            | Decl::Mod { .. }
            | Decl::Module { .. }
            | Decl::Mutual(_)
            | Decl::Record(_)
            | Decl::Ruleset { .. }
            | Decl::Unfolding { .. }
            | Decl::Use(_)
            | Expr::Arrow { .. } => return all,
            | Expr::Do(_)
            | Expr::Pi { .. }
            | Expr::Unfold { .. }
            | Item::F(_) => {}
            | Item::Hole(_)
            | Item::I(_)
            | Item::InstancePun { .. }
            | Item::Proj(_)
            | Item::Syntax { .. }
            | Item::Text(_)
            | Item::Times(_)
            | Item::Underscore(_)
            |walk: &Self, open: &Open<'_>| walk.found.bound[open.bound].kind == BoundKind::Level;
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => self.bind(rename.map_or(*name, |(_, y)| y), after(*close), false),
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            }),
            });
            });
            },
            },
            };
        (group.names.iter()).for_each(|&t| self.bind(t, after, false));
        ) {
        );
        .ok_or_else(|| SyntaxError::too_deep(at, stack.bytes()))
        .ok_or_else(|| SyntaxError::too_deep(Span::new(0, src.len()), guests.stack.bytes()))
        // (`_` binds nothing; a numeral comes here as a field's label)
        // (a block may be empty)
        // (a definition's clauses follow its signature, with its `unfolding` line and fixity lines among them)
        // (by a loop: a chain of marks is as long as the text that writes it)
        // (no name holds a dot, escaped or not)
        // The nearest binder of the spelling that `takes` it.
        /// it is written after `package.`, which is no part of [`Mentioned::name`]: its first name is a library's, whatever the term binds
        ahead: Default::default(),
        ahead: Default::default(),
        around_the_do: None,
        around_the_do: None,
        came_ahead: Vec::new(),
        came_ahead: Vec::new(),
        cst,
        cst,
        decls: Vec::new(),
        decls: Vec::new(),
        definition: None,
        definition: None,
        for &d in items {
        for &e in es {
        for &e in es {
        for (name, at) in [(LIST_CONS, open), (LIST_NIL, close)] {
        for (name, bound, life, local) in stay {
        for b in binders {
        for gone in self.open.drain(outside..).rev() {
        for it in items {
        for t in &tubes.tubes {
        for t in names {
        found: TermNames::default(),
        found: TermNames::default(),
        if !matches!(
        if !matches!(self.toks.kind(t), TokKind::Name | TokKind::Numeral(_)) {
        if !self.in_a_where {
        if let (Some(b), Some(open)) = (self.found.bound.get_mut(before), self.open.last_mut()) {
        if let Some((_, outside)) = self.definition.take() {
        if let Some(l) = levels {
        if m.kind == (MentionKind::Path { rooted: true }) {
        if self.gives_out() {
        if self.gives_out() {
        if self.gives_out() {
        if self.gives_out() {
        in_a_where: false,
        in_a_where: false,
        innermost: TextMap::default(),
        innermost: TextMap::default(),
        items
        last
        last
        last
        let (cst, after) = (self.cst, self.last(lhs));
        let (cst, mut d) = (self.cst, d);
        let (cst, outside) = (self.cst, self.open.len());
        let (first, last) = match cst.decl(d) {
        let (name, binder) = (name.to_string(), None);
        let (name, bound) = (self.toks.text(self.src, t), self.found.bound.len());
        let after = |own: TokIx| after.unwrap_or(own);
        let around = self.definition.take();
        let before = self.found.bound.len();
        let cst = self.cst;
        let cst = self.cst;
        let cst = self.cst;
        let Dotted { rooted, names } = Dotted::at(self.src, self.toks, t);
        let Expr::Seq(items) = cst.expr(e) else {
        let Expr::Seq(items) = cst.expr(lhs) else {
        let hides = self.innermost.insert(name, self.open.len());
        let is_level =
        let kind = match cst.decl(d) {
        let kind = match self.toks.kind(t) {
        let lines = crate::span::LineMap::new(src);
        let m = self.found.mentioned.last_mut().expect("just made");
        let mut last = None;
        let mut last = opened_by;
        let mut m = Mentioned {
        let mut nearest = self.innermost.get(m.head()).copied();
        let mut todo = vec![l];
        let names: Vec<TokIx> = match cst.decl(d) {
        let nearest = match kind {
        let nearest = |walk: &Self, takes: &dyn Fn(&Open<'_>, usize) -> bool| {
        let outside = self.open.len();
        let outside = self.open.len();
        let own = self
        let stay: Vec<(&str, usize, Life, bool)> = (self.open[outside..].iter())
        let toks = crate::token::lex_stretch(src, at, syntax, &lines, guests)?;
        m.binder = nearest.map(|place| self.found.bound[self.open[place].bound].at);
        match b {
        match c {
        match cst.expr(e) {
        match it {
        match it {
        match lhs {
        match s {
        match self.ahead.get_mut(&t) {
        Ok(names_of(src, at, toks, guests.stack)?)
        open: Vec::new(),
        open: Vec::new(),
        return None;
        return None;
        rooted: bool,
        self.bind(name, name, false);
        self.bind(t, after, false);
        self.cst.expr_toks(e).1
        self.definition = around;
        self.definition_ends(last);
        self.expr(body);
        self.expr(group.ty);
        self.expr(val);
        self.exprs(ty.map(|(_, ty)| ty).as_slice());
        self.found.bound.push(Bound {
        self.found.mentioned.push(m);
        self.leave(outside, last);
        self.leave(outside, self.last(body));
        self.leave(outside, self.last(e));
        self.leave_all_of(Life::Form, outside, last);
        self.mention(
        self.name.split('.').next().unwrap_or(&self.name)
        self.named(t, 0);
        self.open.push(Open {
        self.stands(from.unwrap_or(first), last);
        self.too_deep
        self.too_deep |= self.stack.exhausted();
        src,
        src,
        stack,
        stack,
        term = match cst.expr(term) {
        toks,
        toks,
        too_deep: false,
        too_deep: false,
        while let Decl::Marked { inner, .. } = cst.decl(d) {
        while let Some(l) = todo.pop() {
        while let Some(place) = nearest {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        };
        };
        };
        };
        };
        };
    (src, toks, cst): (&str, &Tokens, &Cst),
    (src, toks, cst): (&str, &Tokens, &Cst),
    // (a group's type is read before its names are bound, and a `←`'s value before its binder)
    // (the header's `module` line is walked after the `use` lines below it)
    // (The lines of these tokens are not those of `src`, and a refusal of the layout's or the parser's may name a token's place by its
    // ---- declarations
    // line. So a refusal is made again over tokens that carry the lines of `src`, for which all of `src` is gone through.)
    /// ([`Bound::in_pattern`]).
    /// ([`BoundKind::Level`]).
    /// [`names_in_term`] lists the mentions that no binder takes.
    /// [`Self::bind`] of a name of this kind, which stays in scope so long.
    /// [`Self::leave`], but that the names which stay longer than `life` stay.
    /// [`Self::mention`] of the name at `t`, dotted or not.
    /// [`Self::named`] of a name that means something declared, whatever variables are in scope: a definition after `unfold` or on an `unfolding`
    /// ` (y : B x) → C` and that of `y` is ` → C`. Two scopes of a term's binders lie one inside the other, or apart.
    /// `(x y : A)`: `A` is read under none of the names, which come into scope after `after`.
    /// `lhs : ty = val`, whose names come into scope after `val`.
    /// `name. body`
    /// `{ℓ ℓ'}` after a declared name
    /// a `where` block.
    /// A binder of a λ, whose names come into scope after it; or of a `←`, where they do so after `after`.
    /// A clause's left side: the function of the definition in hand applied to patterns, in prefix or in operator form. Its own name, and the
    /// A declaration stands from the token `first` to the token `last`.
    /// A dotted name, `A.b.c`, whole: where the module ends in it only a look-up knows. Its first name is read as a name by itself is,
    /// a level parameter, `{ℓ}` after a declared name or `module _`. Only a level's name means it ([`MentionKind::Level`])
    /// A level's name, as in `Type ℓ`. It is looked up among the level parameters alone, and no term binds one: a declaration does
    /// A mention that only the first `among` of the binders in scope can take.
    /// A name that a declaration declares: a definition, a data type, a constructor, a record, a field, a set of lemmas, a function of
    /// a name that an `open` line brings
    /// A pattern, whose names come into scope after `after`. `in_case`: a name in it may turn out to be a constructor's
    /// A statement of a `do` block. `goes_on`: another comes after it. `outside`: how many binders are in scope where the block begins.
    /// A telescope of parameters, each of which reaches those after it. Gives back its last token, if it has any.
    /// A variable to the scope checker, which looks among variables first: so it hides a declared or an opened name of its spelling,
    /// a variable: of a λ, a Π, a `let`, a `←`, a pattern, a telescope
    /// All but the first `outside` of the binders in scope go out of it, after the token `last`.
    /// and after a variable the others are projections.
    /// as both bound and mentioned.
    /// beyond that too, where the block is a `module _`: what is declared in one is declared for what follows it
    /// binder already: it stays in scope, or comes back into it.
    /// binders of its own spelling alone
    /// block as its members.
    /// By a loop: a chain of `+ 1` can be longer than any stack is deep ([`cst::Level`]).
    /// case's left side. It ends where the form that binds the name ends. So in `(x : A) (y : B x) → C` the scope of `x` is
    /// declarations apart. A `module _` block is given as its header, from `module` to `where`, and then each declaration in it; a `mutual`
    /// for a file.
    /// for each spelling that is bound here, the place in `open` of its innermost binder: a mention costs a look-up, and passes over
    /// Gives back the formula's last token. To find it anew at each `∀` of a nest would cost the square of the nest's depth.
    /// has it for its [`Mentioned::binder`] means what the name means outside the case. So a host that must be sure treats such a name
    /// has no binder, and in `λ at. rw e at h` the second `at` has one. A host that must be sure looks at whether the term binds an
    /// how many binders are in scope where the innermost `do` block around the walk begins: there a nested action's `◌>>=◌` is looked up
    /// is given by itself, `+` and not `◌+◌`, and is matched to the term's binders by its own spelling alone: in `λ ⟨◌⟩ a. ⟨ a ⟩` the `⟨`
    /// is spelled like its [`Mentioned::head`]. `None`: the name is free in the term, and means whatever the scope around the term says.
    /// It begins where the name comes into scope: after its own group of binders, after the value of its `let` or `←`, after its
    /// its number in [`TermNames::bound`]
    /// last token.
    /// line, the record of an `open` line.
    /// number in [`TermNames::bound`], and whether it is in scope now.
    /// of the walk goes through one of them.
    /// One declaration. `from`: the first of the marks before it. `before`: the last token of the declaration before it. Gives back its
    /// One item of a pattern.
    /// One word. Which words are parts of operators, or words of a tactic's call, depends on all that is in scope. So each word of `a + b`
    /// only a reading of the term in that scope tells ([`crate::session::entry::Built::pattern_variables`] lists those that bind). If it does not bind, it is a mention, its `scope` says nothing, and a mention that
    /// operator's name ([`crate::fixity::is_operator_name`]).
    /// parts of that, are mentions; every other name is as in a case's left side.
    /// scope at a place is what has that place in its scope.
    /// the binders in scope, innermost last
    /// The declaration at hand declares the name at `t`, which comes into scope after `after`. If it was in scope ahead of that, it has its
    /// The declarations of the block that the token `opened_by` opens, or of the file. What outlives them is still in scope when this returns:
    /// The definition in hand, if there is one, ends after `last`: its level parameters go out of scope.
    /// The definition in hand: the name in its signature, and how many names were in scope before that. Its level parameters reach its clauses.
    /// The explicit binders of the λs with which the term begins, through parentheses: where each name is written ([`Bound::at`]), or `None` for `_` and for a pattern. Empty
    /// The name at `t` comes into scope after the token `after`. [`Self::leave`] says where its scope ends.
    /// The name stands in the left side of a case of an `elim`, where a constructor's name could stand. It binds unless the scope in which
    /// The name that is looked up where the mention stands: a path's first name, and otherwise the whole.
    /// The names that `d` declares or opens for the block that it stands in come into scope here, after `after`, ahead of `d` itself.
    /// The names that a host has to supply are among the free ones; so are the parts of operators and a tactic's words.
    /// The names that came into scope ahead of their declarations: those of a `mutual` block's members, and of a `where` block's. Each with its
    /// the place in [`Walk::open`] of the binder of the same spelling that it hides
    /// The stretch of the text in which the name means this binder, but for the scope of a binder of the same spelling inside it.
    /// the term is read makes it such a name, or a part of an operator, or a section of one (its name with only some of its holes kept):
    /// the walk has run out of stack, and has gone no further down since
    /// the walk stands in a `where` block, whose declarations are parts of their clause and are not listed
    /// those names, in the order in which they came
    /// to the end of the block that its declaration stands in: what a `module _` header binds, what an `open` line brings
    /// to the end of the form, or of the declaration, that binds it
    /// What `e` brings into scope goes out of it where `e` ends.
    /// What the file binds and mentions, as [`names_in_term`] gives it of a term. Each [`Bound::scope`] is a range of the file, so what is in
    /// where each declaration stands ([`FileNames::decls`])
    /// Where each declaration stands, in the order of the text, with its marks and its `where` block. A signature and each clause are
    /// Where the binder stands that the name means, if the term itself binds it ([`Bound::at`]): the nearest one around the mention that
    /// where the name is written
    /// Where the name is written. A name that a `do` block stands for is written nowhere: this is its `←`, or for `◌>>◌` the whole statement.
    /// Whether the stack has run out, here or earlier. [`Self::expr`], [`Self::pattern`] and [`Self::cof`] ask first of all, and every cycle
    /// whichever of the two came into scope later. (A field is one, for the fields after it.)
    /// whoever calls takes it out. Gives back the block's last token.
    ahead: crate::hash::Map<TokIx, (usize, bool)>,
    around_the_do: Option<usize>,
    at: Span,
    at: Span,
    Beyond,
    Block,
    bound: usize,
    came_ahead: Vec<TokIx>,
    cst: &'a Cst,
    Declared,
    decls.sort_by_key(|at| at.start);
    decls: Vec<Span>,
    definition: Option<(TokIx, usize)>,
    fn bind(&mut self, t: TokIx, after: TokIx, in_pattern: bool) {
    fn bind_as(&mut self, kind: BoundKind, life: Life, t: TokIx, after: TokIx) {
    fn block(&mut self, items: &[DeclId], opened_by: TokIx) -> TokIx {
    fn cof(&mut self, c: &cst::Cof) -> TokIx {
    fn decl(&mut self, d: DeclId, from: Option<TokIx>, before: TokIx) -> TokIx {
    fn declare(&mut self, t: TokIx, after: TokIx) {
    fn declared_ahead(&mut self, d: DeclId, after: TokIx) {
    fn definition_ends(&mut self, last: TokIx) {
    fn definition_named(&mut self, t: TokIx) {
    fn expr(&mut self, e: ExprId) {
    fn exprs(&mut self, es: &[ExprId]) {
    fn gives_out(&mut self) -> bool {
    fn group(&mut self, group: &cst::TypedBinder, after: TokIx) {
    fn item(&mut self, it: &Item) {
    fn lam_binder(&mut self, b: &cst::LamBinder, after: Option<TokIx>) {
    fn last(&self, e: ExprId) -> TokIx {
    fn leave(&mut self, outside: usize, last: TokIx) {
    fn leave_all_of(&mut self, life: Life, outside: usize, last: TokIx) {
    fn left_side(&mut self, lhs: ExprId) {
    fn let_head(&mut self, lhs: &cst::LetLhs, ty: Option<(TokIx, ExprId)>, val: ExprId) {
    fn level(&mut self, l: &cst::Level) {
    fn level_params(&mut self, levels: &Option<cst::LevelParams>, life: Life) {
    fn mention(&mut self, name: &str, at: Span, kind: MentionKind, among: usize) {
    fn named(&mut self, t: TokIx, among: usize) {
    fn names_of_a_list(&mut self, open: TokIx, close: TokIx) {
    fn params(&mut self, binders: &[cst::Binder], life: Life) -> Option<TokIx> {
    fn pattern(&mut self, e: ExprId, after: TokIx, in_case: bool) {
    fn pattern_item(&mut self, it: &Item, after: TokIx, in_case: bool) {
    fn patterns(&mut self, es: &[ExprId], after: TokIx, in_case: bool) {
    fn stands(&mut self, first: TokIx, last: TokIx) {
    fn stmt(&mut self, s: &cst::Stmt, goes_on: bool, outside: usize) {
    fn tubes(&mut self, tubes: &cst::Tubes) {
    fn under(&mut self, name: TokIx, body: ExprId) {
    Form,
    found.bound.sort_by_key(|b| b.at.start);
    found.leading = leading(toks, cst, term);
    found.mentioned.sort_by_key(|m| m.at.start);
    found: TermNames,
    guests: Guests<'_>,
    hides: Option<usize>,
    if walk.too_deep {
    if walk.too_deep {
    in_a_where: bool,
    innermost: TextMap<&'a str, usize>,
    let (cst, term) = crate::parse::parse_term(src, &toks, 0, stack)?;
    let (mut names, mut decls) = (walk.found, walk.decls);
    let cst = crate::parse::parse(src, &toks, guests.stack)?;
    let last = walk.block(&cst.file, TokIx::default());
    let mut all = Vec::new();
    let mut found = walk.found;
    let mut walk = Walk {
    let mut walk = Walk {
    let named = |t: &TokIx| (toks.kind(*t) == TokKind::Name).then(|| toks.span(*t));
    let toks = crate::layout::layout(src, crate::token::lex_with(src, guests)?)?;
    let toks = crate::layout::layout_term(src, toks)?;
    let toks = crate::plugin::tokens_in_term(src, at, syntax, guests)?;
    Level,
    Level,
    life: Life,
    local: bool,
    loop {
    Name,
    name: &'a str,
    names.bound.sort_by_key(|b| b.at.start);
    names.mentioned.sort_by_key(|m| m.at.start);
    names_in_expr((src, &toks, &cst), term, stack)
    names_in_parsed((src, &toks, &cst), guests.stack)
    names_of(src, at, toks, guests.stack).or_else(|_| {
    open: Vec<Open<'a>>,
    Opened,
    Path {
    pub at: Span,
    pub at: Span,
    pub binder: Option<Span>,
    pub bound: Vec<Bound>,
    pub decls: Vec<Span>,
    pub fn head(&self) -> &str {
    pub in_pattern: bool,
    pub kind: BoundKind,
    pub kind: MentionKind,
    pub leading: Vec<Option<Span>>,
    pub mentioned: Vec<Mentioned>,
    pub name: String,
    pub name: String,
    pub names: TermNames,
    pub scope: Span,
    Some(FileNames { decls, names })
    Some(found)
    src: &'a str,
    src: &str,
    src: &str,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    syntax: &[SyntaxImport],
    term: ExprId,
    toks: &'a Tokens,
    toks: Tokens,
    too_deep: bool,
    use cst::LamBinder::{Annotated, Implicit, Name, Record, Tuple, Typed, Underscore};
    Variable,
    walk.expr(term);
    walk.leave(0, last);
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    },
    };
    };
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
) -> Option<FileNames> {
) -> Option<TermNames> {
) -> Result<TermNames, Refusal> {
) -> Result<TermNames, SyntaxError> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! [`names_in_term`]. And the same of a whole file: [`names_in_file`].
//! `term_names::the_walk_of_a_file_and_the_scope_checker_agree` hold the two against each other. Each `match` here on a kind of tree names all the
//! brings each name into scope and takes it out again at the same points. It looks nothing up. Whoever changes what a form binds, or
//! how far, changes it in both places: the tests `term_names::the_walk_and_the_scope_checker_agree` and
//! The names that a term binds and mentions, read off its tree with no session, so with nothing at hand that says what a name means:
//! The walk goes through a term as the scope checker does (`Scoper::term`), and through a file's declarations likewise (`Scoper::file`), and
//! variants, or hands the rest to one that does, so that a new form does not compile until its names are decided.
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
/// ([`crate::plugin::uses_in_term_with`] lists the uses).
/// [`names_in_file`] of a file that is parsed already. `None`: it is nested too deep.
/// [`names_in_term`] of a term that is parsed already. `None`: it is nested too deep.
/// [`names_in_term`] of the term's tokens.
/// [`TermNames::leading`]
/// `guests` saying where their uses end. The term is lexed, laid out and parsed, and nothing is looked up: no session is needed. For a
/// A binder in scope.
/// A name that a term binds.
/// A name that a term mentions.
/// a record literal); a hole's name; comments and quoted texts; and all that stands in a use of `syntax`, which is its plug-in's to read
/// after `unfold`, which means a definition. And a `do` block mentions `◌>>=◌` at each `←`, and `◌>>◌` at each statement that is an
/// AHEAD OF ITS DECLARATION a name is in scope in two places. In a `mutual` block each signature's name, each data type and each constructor
/// All that [`names_in_term`] says of a term holds here of each term of the file. Beside variables a file binds level parameters, the names
/// antt's text. Each place is a range of `src`.
/// chooses; in the fields and indices of their own declaration or `mutual` block the name means an outer block's constructors, if any.
/// Each name is given in its canonical spelling, as [`Tokens::text`] gives it: `«in»` is `in`. [`crate::names::written`] writes it back into
/// expression with another statement after it: both mean what they mean where the block begins. A list `[ a, b ]` mentions `◌∷◌` at its
/// functions of that one's `mutual` block, whose scopes span it too. Of constructors that share a name the nearest is given, though the type
/// host that has to know which of its own names a term needs, and which it hides, before the term is built.
/// How long a name stays in scope.
/// In a clause's left side each name counts as in a case's ([`Bound::in_pattern`]), but for the function's own name and the parts of it, where a
/// last. (A record's field counts as a variable in the fields after it.) [`Mentioned::binder`] goes by that.
/// Left out: `_`, which binds nothing; a label, which is looked up in a type and not in the scope (`.f`, the `x` of `{x = e}`, a field of
/// lexed, laid out and parsed, and nothing is looked up: no session is needed, and no import is read. For a host that has to know
/// mention of it is free. So is a mention of what the `*` of a record's `open` line brings.
/// opening bracket and `[]` at its closing one.
/// reaches the whole block. And a function of a `where` block, or a name that is opened there, reaches its clause's right side, which stands above the block.
/// Refused: an `at` that is no range of `src`; what the lexer, the layout or the parser refuses, at its place and in its words; and a term
/// Refused: what the lexer, the layout or the parser refuses, and a file that is nested deeper than the stack of `guests` can follow.
/// scope spans. And in a `where` block the scope checker refuses the name of the function that the block stands under, and those of the other
/// signature stands before the clause; with none, those too.
/// Some mentions do not go by the nearest binder. A level's name and a path after `package.` have none ([`MentionKind`]). Nor has a name
/// spelling wherever both are in scope, whichever of them came later; among variables, and among the rest, the one whose scope begins
/// term the answer follows the text's shape: a name that one λ binds twice has two binders.
/// that is nested deeper than the stack of `guests` can follow. What only the scope checker refuses is not refused here, and of such a
/// that it declares, and those that its `open` lines bring ([`BoundKind`]). What a `use` line brings is bound nowhere in the file: a
/// the file is checked.
/// The names that the antt file `src` binds and mentions, with the plug-ins among `guests` saying where the uses of their syntax end. The file is
/// The names that the antt term written at `at`, a range of `src`, binds and mentions, with `syntax` in force and the plug-ins among
/// What [`names_in_file`] finds.
/// What [`names_in_term`] finds. Each list is in the order in which the names stand in the text.
/// What a named block binds ends with it, and is not seen again where the block is opened a second time.
/// What kind of name a [`Bound`] is. A term binds variables alone.
/// WHERE A SCOPE SAYS TOO MUCH, being one range. A `where` block's function does not reach the functions before it in the block, which its
/// WHICH BINDER A MENTION MEANS. The scope checker looks among the variables first. So a variable hides a declared or an opened name of its
/// which names are in scope at a place of a file, a use of its syntax say ([`crate::plugin::uses_in_file_with`] lists the uses), before
enum Life {
fn leading(toks: &Tokens, cst: &Cst, mut term: ExprId) -> Vec<Option<Span>> {
fn names_of(
impl Mentioned {
impl Walk<'_> {
pub enum BoundKind {
pub enum MentionKind {
pub fn names_in_file(src: &str, guests: Guests<'_>) -> Result<FileNames, SyntaxError> {
pub fn names_in_term(
pub struct Bound {
pub struct FileNames {
pub struct Mentioned {
pub struct TermNames {
pub(super) fn names_in_expr(
pub(super) fn names_in_parsed(
struct Open<'a> {
struct Walk<'a> {
use crate::cst::{self, Cst, Decl, DeclId, Expr, ExprId, Item};
use crate::error::SyntaxError;
use crate::hash::TextMap;
use crate::plugin::Refusal;
use crate::span::Span;
use crate::token::{Guests, SyntaxImport, TokIx, TokKind, Tokens};
use super::{DO_BIND, DO_THEN, Dotted, LIST_CONS, LIST_NIL};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
