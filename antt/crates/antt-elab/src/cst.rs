





















































































































                            ConDecl::Con { names, .. } => out.extend(names),
                            ConDecl::Fixity(_) => {}
                        alias: None,
                        body,
                        dot,
                        groups,
                        kw,
                        match con {
                        name,
                        None => continue,
                        path: *path,
                        public,
                        Some(split) => split,
                        syntax: false,
                        unfoldable,
                        }
                    "Paren",
                    "Paren",
                    ("dot", Field(dot)),
                    ("kw", Field(kw)),
                    ("name", Field(name)),
                    *inner,
                    .collect(),
                    .filter(|it| !it.glob(src, toks))
                    .map(|it| it.local())
                    // (the list is copied for each item but one, so that a chain of groups costs its length once)
                    [("open", Field(open)), inner, ("close", Field(close))],
                    [("open", Field(open)), inner, ("close", Field(close))],
                    alias,
                    alias: alias.map(|(_, a)| a),
                    body,
                    break last.map_or(x.fields.kw, |it| self.last_of_a_field(it));
                    Cof::Eq(..) | Cof::Var(_) => {}
                    Cof::Forall { body: a, .. } | Cof::Paren { inner: a, .. } => todo.push(a),
                    Cof::Forall { name, .. } if is(name) => return true,
                    Cof::Joined(a, _, b) => todo.extend([&**a, &**b]),
                    continue;
                    continue;
                    d = *inner;
                    done.push(Cof::Forall {
                    done.push(Cof::Joined(a, *op, b));
                    done.push(Cof::Paren { open, inner, close });
                    done.push(Level::Max(a, *max, b));
                    done.push(Level::Paren { open, inner, close });
                    done.push(Level::Plus(a, *plus, *n));
                    end,
                    for con in &data.cons.items {
                    groups,
                    inner.push(*path);
                    LamBinder::Implicit { open, .. }
                    LamBinder::Name(t) | LamBinder::Underscore(t) => *t,
                    LamBinder::Record { kw, .. } => *kw,
                    LamBinder::Typed(t) => t.open,
                    let (first, rest) = match items.split_first() {
                    let (kw, name, dot, body) = (*kw, *name, *dot, pop(&mut done));
                    let (open, inner, close) = (*open, pop(&mut done), *close);
                    let (open, inner, close) = (*open, pop(&mut done), *close);
                    let a = pop(&mut done);
                    let a = pop(&mut done);
                    let a = pop(&mut done);
                    let b = pop(&mut done);
                    let b = pop(&mut done);
                    let last = x.fields.items.last();
                    let mut inner = groups;
                    let to = if a_block { below } else { path };
                    levels.len() != declared.len() || !levels.iter().zip(declared).all(as_declared)
                    name: Some(name), ..
                    None => break x.cons.kw,
                    one(a);
                    one(a);
                    one(b);
                    one(b);
                    out,
                    out,
                    out.push(*name)
                    out.push(data.name);
                    out.push(UseLeaf {
                    path,
                    path: *path,
                    public || matches!(mark, Mark::Pub),
                    public,
                    Some(ConDecl::Con { ty, .. }) => break self.expr_toks(*ty).1,
                    Some(ConDecl::Fixity(f)) => break f.last(),
                    start: span.start,
                    syntax,
                    syntax: syntax.is_some(),
                    todo.extend([Up(c), Down(a)]);
                    todo.extend([Up(c), Down(b), Down(a)]);
                    todo.extend([Up(l), Down(a)]);
                    todo.push(std::mem::replace(&mut **c, Cof::Var(TokIx::default())));
                    todo.push(std::mem::replace(&mut **l, Level::Num(TokIx::default())));
                    unfoldable || matches!(mark, Mark::Unfoldable),
                    unfoldable,
                    work.extend(body.items.iter().map(|d| (*d, to, false)));
                    work.extend(body.items.iter().rev())
                    work.extend(body.items.iter().rev().map(|d| (false, false, *d)))
                    work.extend(rest.iter().rev().map(|i| (inner.clone(), self.item(*i))));
                    work.push((*inner, path, public || matches!(mark, Mark::Pub)));
                    work.push((inner, self.item(*first)));
                    | LamBinder::Annotated { open, .. } => *open,
                    | LamBinder::Tuple { open, .. }
                    }
                    })
                    });
                    };
                && (self.bounds.binary_search_by_key(name, |it| it.0)).is_err()
                (first, self.expr_toks(*val).1)
                (it.levels.as_ref()).is_none_or(|levels| {
                (opened.as_ref()).map_or_else(|| self.expr_toks(*ty).1, |line| line.last)
                )),
                );
                );
                ..
                ..
                .any(|f| matches!(f, FieldDecl::Field { name, .. } if is(*name))),
                .is_some_and(|it| brought.contains(it))
                ];
                _ => None,
                _ => self.declared_among(&[d]),
                _ => {}
                _ => {}
                alias,
                block.kw,
                body,
                body,
                Cof::Eq(..) | Cof::Var(_) => {}
                Cof::Forall { body: a, .. } | Cof::Paren { inner: a, .. } => one(a),
                Cof::Joined(a, _, b) => {
                d = self.decl(*inner);
                d = self.decl(*inner);
                Decl::Bundle { last, .. } => break *last,
                Decl::Data(data) => {
                Decl::Data(x) => match x.cons.items.last() {
                Decl::Def { .. }
                Decl::Def { body: e, .. }
                Decl::Def { wh: Some(b), .. } | Decl::Mutual(b) | Decl::Module { body: b, .. } => b,
                Decl::Fixity(f) => break f.last(),
                Decl::Marked { inner, .. } => work.push(*inner),
                Decl::Marked { inner, .. } => {
                Decl::Marked { inner, mark, .. } => {
                Decl::Marked { mark, inner, .. } => work.push((
                Decl::Mod { name, .. } => break *name,
                Decl::Module {
                Decl::Module { body, .. } => {
                Decl::Module { body, .. } | Decl::Mutual(body) => {
                Decl::Module { body, .. } | Decl::Mutual(body) => {
                Decl::Module { name, .. } => Vec::from_iter(*name),
                Decl::Mutual(_) => Vec::new(),
                Decl::Mutual(b) => work.extend(b.items.iter().rev().map(|d| (false, false, *d))),
                Decl::Open(it) => it.using.items.iter().map(UsingItem::local).collect(),
                Decl::Open(o) => break o.using.close,
                Decl::Record(record) => out.push(record.name),
                Decl::Record(x) => {
                Decl::Sig { name, .. } | Decl::Ruleset { name, .. } | Decl::Bundle { name, .. } => {
                Decl::Unfolding { kw, names } => break *names.last().unwrap_or(kw),
                Decl::Use(it) => (it.leaves(false, false).iter())
                Decl::Use(u) => break u.span_tokens().1,
                Decl::Use(u) => Some(u),
                deep::record(
                deep::record(
                deep::record(out, "Forall", fields);
                deep::tuple(out, "Joined", [Tree(&**a), Field(op), Tree(&**b)])
                deep::tuple(out, "Plus", [Tree(&**a), Field(plus), Field(n)])
                dot,
                Down(c @ (Cof::Forall { body: a, .. } | Cof::Paren { inner: a, .. })) => {
                Down(c @ Cof::Joined(a, _, b)) => {
                Down(Cof::Eq(r, eq, s)) => done.push(Cof::Eq(*r, *eq, *s)),
                Down(Cof::Var(x)) => done.push(Cof::Var(*x)),
                Down(l @ (Level::Plus(a, ..) | Level::Paren { inner: a, .. })) => {
                Down(l @ Level::Max(a, _, b)) => todo.extend([Up(l), Down(b), Down(a)]),
                Down(Level::Num(n)) => done.push(Level::Num(*n)),
                Down(Level::Var(x)) => done.push(Level::Var(*x)),
                end += 1;
                end += segment.len() as u32;
                if !matches!(**c, Cof::Eq(..) | Cof::Var(_)) {
                if !matches!(**l, Level::Num(_) | Level::Var(_)) {
                in_the_header: true,
                in_the_header: true,
                is(&d.name) || d.params.iter().any(binder) || d.cons.items.iter().any(con)
                is(name)
                is(rename.as_ref().map_or(name, |(_, variable)| variable))
                kw,
                let body = ("body", Tree(&**body));
                let fields = [
                let first = match binder {
                let inner = ("inner", Tree(&**inner));
                let inner = ("inner", Tree(&**inner));
                let kind = (a_block, public, k > 0 && !brought);
                let last = toks.text(src, at).rsplit('.').next().unwrap_or_default();
                let name = [&*paths[path], last, if brought { " " } else { "" }].concat();
                Level::Max(a, _, b) => todo.extend([&**a, b]),
                Level::Max(a, _, b) => {
                Level::Num(_) => {}
                Level::Num(_) | Level::Var(_) => {}
                Level::Plus(a, ..) | Level::Paren { inner: a, .. } => one(a),
                Level::Plus(it, ..) | Level::Paren { inner: it, .. } => todo.push(it),
                Level::Var(_) => return false,
                levels: Some(it), ..
                line if line.is_of_the_header() => f(public, unfoldable, line),
                marks.0 |= matches!(mark, Mark::Pub);
                marks.1 |= matches!(mark, Mark::Unfoldable);
                match c {
                name,
                name,
                None => break block.kw,
                out.extend((path > 0 || a_block || kind.2).then(|| (at, name.into(), kind)));
                out.extend(u.leaves(public, unfoldable));
                out.push((*name, public));
                out.push(Span {
                path,
                paths.extend(a_block.then(|| format!("{name}.")));
                self.item_toks(&items[0]).0,
                self.item_toks(items.last().expect("nonempty")).1,
                self.stmt_toks(block.items.last().expect("nonempty")).1,
                Some(inner) => d = *inner,
                syntax,
                Up(Cof::Eq(..) | Cof::Var(_)) => unreachable!("a leaf has no way up"),
                Up(Cof::Forall { kw, name, dot, .. }) => {
                Up(Cof::Joined(_, op, _)) => {
                Up(Cof::Paren { open, close, .. }) => {
                Up(Level::Max(_, max, _)) => {
                Up(Level::Num(_) | Level::Var(_)) => unreachable!("a leaf has no way up"),
                Up(Level::Paren { open, close, .. }) => {
                Up(Level::Plus(_, plus, n)) => {
                UseTree::Group { path, items, .. } => {
                UseTree::Group { path, items, .. } if empty_groups && items.is_empty() => {
                UseTree::Leaf {
                UseTree::Leaf { .. } if empty_groups => {}
                | Decl::Fixity(_)
                | Decl::Mod { .. }
                | Decl::Open(_) => {}
                | Decl::Ruleset { list: e, .. } => break self.expr_toks(*e).1,
                | Decl::Sig { ty: e, .. }
                | Decl::Unfolding { .. }
                | Decl::Use(_)
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } => out.push(*name),
                } => out.push(UseLeaf {
                })
                }),
                });
                },
                };
            (first.0..=last.0).any(|t| is(&TokIx(t)))
            (line.applied.as_ref().filter(|it| it.rest.is_none())).is_some_and(|it| {
            (self.applied.iter()).fold(last, |last, it| last.max(it.close)),
            (text(line.tree.span_tokens().0).split('.').next())
            (tree, _) => tree.span_tokens().1,
            (UseTree::Leaf { alias: None, .. }, Some(used)) => TokIx(used.0 + 1),
            ),
            ),
            .collect();
            .filter_map(|d| match d {
            .map(|d| (false, false, *d))
            .take_while(|d| d.is_of_the_header())
            // (as written: no escape holds a dot)
            _ => &[],
            _ => false,
            _ => false,
            _ => false,
            _ => matches!(self, Decl::Mod { .. }),
            _ => None,
            _ => None,
            adopted: Adopted::default(),
            AnnotatedPat::Record { fields, .. } => (&[], fields),
            AnnotatedPat::Tuple { elems, .. } => (elems, &[]),
            Binder::Cof { cof: c, .. } => cof(c),
            Binder::Typed(b) | Binder::Implicit(b) => typed(b),
            bounds: self.bounds.clone(),
            Cof::Eq(_, _, b) => break dim_tok(*b),
            Cof::Eq(a, _, _) => break dim_tok(*a),
            Cof::Eq(r, eq, s) => deep::tuple(out, "Eq", [Field(r), Field(eq), Field(s)]),
            Cof::Forall {
            Cof::Forall { kw, .. } => break *kw,
            Cof::Joined(_, _, b) | Cof::Forall { body: b, .. } => last = b,
            Cof::Joined(a, _, _) => first = a,
            Cof::Joined(a, op, b) => {
            Cof::Paren { close, .. } => break *close,
            Cof::Paren { open, .. } => break *open,
            Cof::Paren { open, inner, close } => {
            Cof::Var(t) => break *t,
            Cof::Var(t) => break *t,
            Cof::Var(x) => deep::tuple(out, "Var", [Field(x)]),
            ConDecl::Con { names, .. } => names.iter().any(is),
            ConDecl::Fixity(_) => false,
            d
            d = *inner;
            Decl::Data(d) => {
            Decl::Data(x) => x.kw,
            Decl::Def { lhs, .. } => holds(lhs),
            Decl::Def { lhs, .. } => self.expr_toks(*lhs).0,
            Decl::Fixity(f) => f.kw,
            Decl::Module {
            Decl::Module {
            Decl::Module { kw, .. }
            Decl::Module { params, .. } => params.iter().any(binder),
            Decl::Mutual(b) => b.kw,
            Decl::Open(o) => o.kw,
            Decl::Open(open) => open.using.items.iter().any(|i| is(&i.local())),
            Decl::Record(r) => is(&r.name) || r.params.iter().any(binder),
            Decl::Record(record) => (record.fields.items.iter())
            Decl::Record(x) => x.kw,
            Decl::Sig { name, .. } => *name,
            Decl::Sig { name, .. } | Decl::Ruleset { name, .. } | Decl::Bundle { name, .. } => {
            Decl::Use(line) => !line.in_the_body,
            Decl::Use(line) if !d.is_of_the_header() => Some(line.leaves(false, false)),
            Decl::Use(u) => u.kw,
            decls: self.decls.clone(),
            Down(&'a Cof),
            Down(&'a Level),
            ends: self.ends.clone(),
            Expr::Arrow { dom, cod, .. } => (self.expr_toks(*dom).0, self.expr_toks(*cod).1),
            Expr::Do(block) => (
            Expr::Do(block) => block.items.iter().any(stmt),
            Expr::Lam { binders, .. } => binders.iter().any(lam),
            Expr::Lam { kw, body, .. }
            Expr::Let { lhs, .. } => let_lhs(lhs),
            Expr::Pi { binders, .. } => binders.iter().any(binder),
            Expr::Pi { binders, cod, .. } => (binder_toks(&binders[0]).0, self.expr_toks(*cod).1),
            Expr::Seq(items) => (
            Expr::Seq(items) => items.iter().any(item),
            Expr::Unfold { .. } | Expr::Arrow { .. } => false,
            exprs: self.exprs.clone(),
            false
            false => Vec::new(),
            FieldDecl::Field { ty, opened, .. } => {
            FieldDecl::Fixity(f) => f.last(),
            file: self.file.clone(),
            for (k, at) in names.into_iter().enumerate() {
            for segment in span.text(src).split('.') {
            if let Decl::Mod { name, .. } = d {
            if let Decl::Use(u) = d {
            Item::Coe { kw, body, .. } => (*kw, self.expr_toks(*body).1),
            Item::Coe { line, .. } => is(&line.name),
            Item::CofParen { cof: c, .. } | Item::CofBrack { cof: c, .. } => cof(c),
            Item::Com { line, tubes, .. } => is(&line.name) || tube(tubes),
            Item::Elim { cases, .. } => cases.cases.iter().any(|c| holds(&c.lhs)),
            Item::Elim { kw, cases, .. } => (*kw, cases.close),
            Item::Hcom { kw, tubes, .. } | Item::Com { kw, tubes, .. } => (*kw, tubes.close),
            Item::Hcom { tubes, .. } => tube(tubes),
            Item::HoleFilled { open, close, .. }
            Item::Name(t)
            Item::RecordLit { kw, close, .. }
            Item::RecTy { fields, .. } => fields.iter().any(|f| is(&f.binder())),
            Item::SigmaBinder { binder, .. } => typed(binder),
            Item::SigmaBinder { binder, times } => (binder.open, *times),
            Item::Sys(sys) => sys.faces.iter().any(|f| cof(&f.cof)),
            Item::Tail(e) => self.expr_toks(*e),
            Item::Type { kw, level } => (*kw, level_toks(level).1),
            LamBinder::Annotated { pat, .. } => pat.parts().any(|e| holds(&e)),
            LamBinder::Implicit { name, rename, .. } => {
            LamBinder::Name(t) => is(t),
            LamBinder::Record { fields, .. } => fields.iter().any(|f| holds(&f.val)),
            LamBinder::Tuple { elems, .. } => elems.iter().any(holds),
            LamBinder::Typed(b) => typed(b),
            LamBinder::Underscore(_) => false,
            leaves.filter(move |leaf| may_pass(line, leaf))
            let (decl, below) = (self.decl(d), paths.len());
            let (first, last) = self.expr_toks(*e);
            let (mut d, mut marks) = (self.decl(*d), (false, false));
            let a_block = matches!(decl, Decl::Module { name: Some(_), .. });
            let block = match self.decl(d) {
            let brought = matches!(decl, Decl::Open(_) | Decl::Use(_));
            let Decl::Use(line) = d else { return None };
            let goes_on = leaf.groups.len() > 1 || text(leaf.path).contains('.');
            let kind = toks.kind(TokIx(k));
            let leaves = line.leaves(false, false).into_iter();
            let mut d = self.decl(*d);
            let mut end = span.start;
            let mut one = |c: &mut Box<Cof>| {
            let mut one = |l: &mut Box<Level>| {
            let mut todo = vec![c];
            let names = match decl {
            let span = toks.span(*t);
            let two_dots = line.applied.as_ref().is_some_and(|it| it.rest.is_some());
            LetLhs::Name(t) | LetLhs::Instance(t) => is(t),
            LetLhs::Record { fields, .. } => fields.iter().any(|f| holds(&f.val)),
            LetLhs::Tuple { elems, .. } => elems.iter().any(holds),
            Level::Max(_, _, b) => last = b,
            Level::Max(a, max, b) => deep::tuple(out, "Max", [Tree(&**a), Field(max), Tree(&**b)]),
            Level::Num(n) => deep::tuple(out, "Num", [Field(n)]),
            Level::Num(t) | Level::Var(t) => break *t,
            Level::Num(t) | Level::Var(t) | Level::Plus(_, _, t) => break *t,
            Level::Paren { close, .. } => break *close,
            Level::Paren { open, .. } => break *open,
            Level::Paren { open, inner, close } => {
            Level::Plus(a, _, _) | Level::Max(a, _, _) => first = a,
            Level::Plus(a, plus, n) => {
            Level::Var(x) => deep::tuple(out, "Var", [Field(x)]),
            match block.items.last() {
            match c {
            match decl {
            match l {
            match level {
            match self.decl(d) {
            match self.decl(d) {
            match step {
            match step {
            match tree {
            matches!(l, Level::Var(t) if text(*t) == text(*name))
            moves(line) || through(line) || (two_dots && goes_on && !leaf.groups.is_empty())
            open != 0 || !crate::token::ends_the_look_for_a_use(kind) && kind != TokKind::Rw(Rw::As)
            open += i32::from(kind.opens_bracket()) - i32::from(kind.closes_bracket());
            return Vec::new();
            self.decl(d),
            self.kw,
            self.uses().into_iter().filter_map(last).collect();
            Some((marks.0, marks.1, line))
            Some(Decl::Module {
            Stmt::Bind { binder, .. } => lam(binder),
            Stmt::Bind { binder, val, .. } => {
            Stmt::Expr(_) => false,
            Stmt::Expr(e) => self.expr_toks(*e),
            Stmt::Let { kw, val, .. } => (*kw, self.expr_toks(*val).1),
            Stmt::Let { lhs, .. } => let_lhs(lhs),
            take(&mut c, &mut todo);
            take(&mut l, &mut todo);
            trees.append(&mut tree.adopted.0.take());
            true => self.ends((false, false), true),
            Up(&'a Cof),
            Up(&'a Level),
            UseTree::Group { path, close, .. } => (*path, *close),
            UseTree::Leaf {
            while let Decl::Marked { inner, .. } = d {
            while let Decl::Marked { mark, inner, .. } = d {
            while let Some(c) = todo.pop() {
            | Decl::Bundle { kw, .. }
            | Decl::Marked { kw, .. }
            | Decl::Mod { kw, .. } => *kw,
            | Decl::Ruleset { kw, .. }
            | Decl::Unfolding { kw, .. }
            | Expr::Let { kw, body, .. }
            | Expr::Unfold { kw, body, .. } => (*kw, self.expr_toks(*body).1),
            | Item::Action { open, close, .. }
            | Item::CofBrack { open, close, .. }
            | Item::CofParen { open, close, .. }
            | Item::F(t) => (*t, *t),
            | Item::Hole(t)
            | Item::I(t)
            | Item::InstancePun { open, close, .. }
            | Item::Levels { open, close, .. }
            | Item::List { open, close, .. }
            | Item::NamedArg { open, close, .. }
            | Item::Numeral(t)
            | Item::Paren { open, close, .. }
            | Item::Proj(t)
            | Item::QName(t)
            | Item::RecordUpdate { kw, close, .. }
            | Item::RecTy { kw, close, .. } => (*kw, *close),
            | Item::Syntax { open, close, .. }
            | Item::Sys(Sys { open, close, .. }) => (*open, *close),
            | Item::Text(t)
            | Item::Times(t)
            | Item::Tuple { open, close, .. }
            | Item::Underscore(t)
            |it: &Item| matches!(it, Item::Action { open, .. } if first <= *open && *open <= last);
            |it: &UseTree| matches!(it, UseTree::Group { items, .. } if items.is_empty());
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => (syntax.unwrap_or(*path), alias.map_or(*path, |(_, a)| a)),
            } => Some(((*name)?, body.items.iter().filter_map(line).collect())),
            } => {
            })
            })
            }) => &it.names[..],
            };
            };
            };
            };
        &mut self.decls[d.0 as usize]
        &self.below[i.0 as usize]
        &self.decls[d.0 as usize]
        &self.exprs
        &self.exprs[e.0 as usize]
        (
        (parts.map(|t| toks.text(src, *t)).collect::<Vec<_>>()).join(".")
        (places.get(segments.wrapping_sub(1)).copied()).unwrap_or(toks.span(self.path))
        (self.decls.iter()).any(|d| match d {
        (self.exprs.iter()).any(|x| matches!(x, Expr::Seq(items) if items.iter().any(within)))
        (self.file.iter().map(unmarked))
        (self.open.0 + 1..=self.close.0).all(|k| {
        (self.use_lines()).any(|line| line.applied.as_ref().is_some_and(|it| it.rest.is_some()))
        )
        )
        *self.names.last().unwrap_or(&self.level)
        // (a loop and not recursion: blocks nest as deep as the text does)
        // (a worklist: blocks nest as deep as the text likes)
        // (a worklist: blocks nest as deep as the text likes)
        // (by a loop: a formula can be deeper than the stack)
        // (one iterator for either variant: the slice that the other one would fill stays empty)
        // (one with a bound is passed as its join with that)
        // (the `*` of `from a.b use *` is placed at the path's token)
        /// `as d`: the keyword and the alias
        /// `as` and the name that binds the field in the later fields' types; with none the label binds it
        /// `None`: the header's line. Its `body.kw` is its `where`, or the token of the layout that ends it
        /// `pub`, if the field is marked
        /// `X`, which `underscore` is too
        /// a `Name` or `QName` token
        /// a `Name` or `QName` token
        /// it has a name and no parameters, holds `use` lines alone, and only such blocks stand between it and the header
        /// of a named block that is opened again: the names of its parameters, but for a first group in braces, which is `levels`
        /// of the header's line, the name behind `mod`
        /// the `open` line under the field, if it has one
        /// the word `syntax` before the name
        again: Vec<LamBinder>,
        alias: Option<(TokIx, TokIx)>,
        alias: Option<(TokIx, TokIx)>,
        arrow: TokIx,
        arrow: TokIx,
        arrow: TokIx,
        arrow: TokIx,
        assert_eq!(self.adopted.0.len(), 0, "it is copied before it adopts");
        binder: LamBinder,
        binder: TypedBinder,
        Binder::Cof { open, close, .. } => (*open, *close),
        Binder::Typed(t) | Binder::Implicit(t) => (t.open, t.close),
        binders: Vec<Binder>,
        binders: Vec<LamBinder>,
        body: Block<DeclId>,
        body: Box<Cof>,
        body: ExprId,
        body: ExprId,
        body: ExprId,
        body: ExprId,
        body: ExprId,
        body: TokIx,
        cap: ExprId,
        cap: ExprId,
        cases: Cases,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        close: TokIx,
        cod: ExprId,
        cod: ExprId,
        cof: Cof,
        cof: Cof,
        cof_toks(self)
        colon: TokIx,
        colon: TokIx,
        colon: TokIx,
        colon: TokIx,
        crate::token::behind_package(src, toks.span(*first))
        Cst {
        cst.expr_toks(self.whole).0
        DeclId(self.decls.len() as u32 - 1)
        deep::write(f, self, |c, out| match c {
        deep::write(f, self, |l, out| match l {
        Dim::End(t) | Dim::Var(t) => t,
        dom: ExprId,
        done.pop().expect("the root's copy")
        done.pop().expect("the root's copy")
        dot: TokIx,
        dot: TokIx,
        dot: TokIx,
        elems.iter().copied().chain(fields.iter().map(|f| f.val))
        elems: Vec<ExprId>,
        elems: Vec<ExprId>,
        elems: Vec<ExprId>,
        elems: Vec<ExprId>,
        elems: Vec<ExprId>,
        enum Step<'a> {
        enum Step<'a> {
        eq: TokIx,
        eq: TokIx,
        eq: TokIx,
        eq: TokIx,
        eq: TokIx,
        eq: TokIx,
        ExprId(self.exprs.len() as u32 - 1)
        fields: Vec<RecField>,
        fields: Vec<RecField>,
        fields: Vec<RecField>,
        fields: Vec<RecField>,
        fields: Vec<RecField>,
        fields: Vec<RecField>,
        fn take(c: &mut Cof, todo: &mut Vec<Cof>) {
        fn take(l: &mut Level, todo: &mut Vec<Level>) {
        for t in self.groups.iter().chain([&self.path]) {
        if !self.use_lines().any(moves) && !self.takes_anothers_parameters() {
        in_kw: TokIx,
        in_kw: TokIx,
        in_the_header: bool,
        inner: Box<Cof>,
        inner: Box<Level>,
        inner: DeclId,
        inner: ExprId,
        inner: ExprId,
        inner: Option<ExprId>,
        items: Vec<UseIx>,
        kw: TokIx,
        kw: TokIx,
        kw: TokIx,
        kw: TokIx,
        kw: TokIx,
        kw: TokIx,
        kw: TokIx,
        kw: TokIx,
        kw: TokIx,
        kw: TokIx,
        kw: TokIx,
        kw: TokIx,
        kw: TokIx,
        kw: TokIx,
        kw: TokIx,
        kw: TokIx,
        kw: TokIx,
        kw: TokIx,
        kw: TokIx,
        kw: TokIx,
        kw: TokIx,
        kw: TokIx,
        last.is_the_module_line().then_some(last)
        last: TokIx,
        leaves.map(|it| it.path).collect()
        let (a, b) = self.expr_toks(e);
        let (a, b) = self.toks();
        let (elems, fields): (&[ExprId], &[RecField]) = match self {
        let (first, last) = self.expr_toks(e);
        let (mut out, mut paths) = (Vec::new(), vec![String::new()]);
        let (mut todo, mut done) = (vec![Down(self)], Vec::new());
        let (mut todo, mut done) = (vec![Down(self)], Vec::new());
        let as_declared = |(l, name): (&Level, &TokIx)| {
        let binder = |b: &Binder| match b {
        let brought: crate::hash::TextSet<&str> =
        let cof = |c: &Cof| {
        let con = |c: &ConDecl| match c {
        let decl = |d: &Decl| match d {
        let declared = match self.module_line() {
        let ends = self.ends_of(&e);
        let expr = |e: &Expr| match e {
        let first = self.groups.first().unwrap_or(&self.path);
        let holds = |e: &ExprId| {
        let is = |t: &TokIx| is(*t);
        let is_empty =
        let item = |it: &Item| match it {
        let lam = |b: &LamBinder| match b {
        let last = match (&self.tree, self.from) {
        let last = self.decl(*self.file.last()?);
        let last = |leaf: UseLeaf| text(leaf.local()).rsplit('.').next();
        let leaves = self.use_lines().flat_map(|line| {
        let let_lhs = |lhs: &LetLhs| match lhs {
        let line = |d: &DeclId| {
        let lines = self.decls.iter().filter_map(|d| match d {
        let may_pass = |line: &UseDecl, leaf: &UseLeaf| {
        let moves = |line: &UseDecl| {
        let mut open = 0;
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut todo = Vec::from_iter(self.levels.iter().flatten());
        let mut todo = Vec::new();
        let mut todo = Vec::new();
        let mut trees = self.0.take();
        let mut work = Vec::from_iter(self.file.iter().map(|d| (*d, 0, false)));
        let mut work: Vec<(bool, bool, DeclId)> = (self.file.iter().rev())
        let mut work: Vec<(Vec<TokIx>, &UseTree)> = vec![(Vec::new(), &self.tree)];
        let mut work: Vec<DeclId> = all.iter().rev().copied().collect();
        let parts = self.groups.iter().chain([&self.path]);
        let places = self.places(src, toks);
        let pop = |done: &mut Vec<Cof>| Box::new(done.pop().expect("a child's copy"));
        let pop = |done: &mut Vec<Level>| Box::new(done.pop().expect("a child's copy"));
        let stmt = |s: &Stmt| match s {
        let text = |t: TokIx| toks.text(src, t);
        let through = |line: &UseDecl| {
        let tube = |ts: &Tubes| ts.tubes.iter().any(|t| is(&t.name) || cof(&t.cof));
        let typed = |b: &TypedBinder| b.names.iter().any(is);
        let unmarked = |d: &DeclId| {
        let used = toks.kind(TokIx(self.path.0 + 1)) == TokKind::Rw(Rw::Use);
        let within =
        level: Level,
        levels: Option<LevelParams>,
        levels: Option<LevelParams>,
        levels: Vec<Level>,
        lhs: ExprId,
        lhs: LetLhs,
        lhs: LetLhs,
        line: Line,
        line: Line,
        lines.flatten().collect()
        list: ExprId,
        loop {
        mark: Mark,
        match e {
        match first {
        match first {
        match it {
        match item {
        match last {
        match last {
        match s {
        match self {
        match self {
        match self.below.iter().chain([&self.tree]).any(is_empty) {
        match self.decl(d) {
        matches!(
        matches!(self, Decl::Module { underscore, .. } if underscore.is_none())
        motives: Option<(TokIx, Vec<ExprId>)>,
        name: Option<TokIx>,
        name: TokIx,
        name: TokIx,
        name: TokIx,
        name: TokIx,
        name: TokIx,
        name: TokIx,
        name: TokIx,
        name: TokIx,
        name: TokIx,
        names: Vec<TokIx>,
        names: Vec<TokIx>,
        names: Vec<TokIx>,
        names: Vec<TokIx>,
        of: ExprId,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        open: TokIx,
        opened: Option<FieldOpen>,
        out
        out
        out
        out
        out
        out
        out.extend(self.star_apart(src, toks).map(|_| toks.span(self.path)));
        out.sort();
        own: Option<TokIx>,
        params: Vec<Binder>,
        pat: AnnotatedPat,
        path: TokIx,
        path: TokIx,
        public: Option<TokIx>,
        r: ExprId,
        r: ExprId,
        r: ExprId,
        rename: Option<(TokIx, TokIx)>,
        s: ExprId,
        s: ExprId,
        s: ExprId,
        scrut: Option<ExprId>,
        self.adopted.0.push(tree)
        self.alias.map_or(self.name, |(_, b)| b)
        self.alias.map_or(self.name, |(_, name)| name)
        self.alias.unwrap_or(self.path)
        self.declared_among(&self.file)
        self.decls.push(d);
        self.each_header_line(|public, _, d| {
        self.each_header_line(|public, unfoldable, d| {
        self.ends((public, unfoldable), false)
        self.ends.push(ends);
        self.ends[e.0 as usize]
        self.exprs.iter().any(expr) || self.decls.iter().any(decl)
        self.exprs.push(e);
        self.levels.is_some()
        Some(TokIx(self.path.0 + 2)).filter(|star| used && toks.written(src, *star) == "*")
        syntax: Option<TokIx>,
        take(self, &mut todo);
        take(self, &mut todo);
        times: TokIx,
        toks.span(a).join(toks.span(b))
        toks.span(a).join(toks.span(b))
        toks.written(src, self.path).ends_with(".*") || self.star_apart(src, toks).is_some()
        tubes: Tubes,
        tubes: Tubes,
        ty: ExprId,
        ty: ExprId,
        ty: ExprId,
        ty: ExprId,
        ty: Option<(TokIx, ExprId)>,
        ty: Option<(TokIx, ExprId)>,
        underscore: Option<TokIx>,
        use Step::{Down, Up};
        use Step::{Down, Up};
        val: ExprId,
        val: ExprId,
        val: ExprId,
        val: ExprId,
        Vec::from_iter(self.decls.iter().filter_map(|d| match d {
        wh: Option<Block<DeclId>>,
        while let Decl::Marked { inner, .. } = self.decl(d) {
        while let Some((d, path, public)) = work.pop() {
        while let Some((groups, tree)) = work.pop() {
        while let Some((public, unfoldable, d)) = work.pop() {
        while let Some(d) = work.pop() {
        while let Some(level) = todo.pop() {
        while let Some(mut c) = todo.pop() {
        while let Some(mut l) = todo.pop() {
        while let Some(mut tree) = trees.pop() {
        while let Some(step) = todo.pop() {
        while let Some(step) = todo.pop() {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        }))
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
    #[allow(clippy::type_complexity)]
    (first, last)
    (first, last)
    /// ([`UseDecl::item`]). (So no tree holds a tree, and a line whose groups nest deep is freed, copied and shown
    /// (docs/packaging.md §3.2).
    /// [`Self::declares`], of a block.
    /// [`UseLeaf::place_of`] for every beginning of the whole path, the shortest first.
    /// `"…"`
    /// `( φ )` — parenthesized, and its top level has `=`, or two names before a dot, as in `∀ i. φ`
    /// `((p , q) : A)` or `(record { x = p } : A)`: a tuple pattern or a record's, with its type
    /// `(e , … , e)`, two or more components
    /// `(e)`
    /// `(p , q , …)` — a tuple pattern, components as expressions
    /// `(x y : A) ×` — the dependent Σ binder; `times` is the `×` token
    /// `(x y : A)`
    /// `(x y : A)`
    /// `(← e)` — a nested action: `e` is run just before the statement of the `do` block that this stands in, and this is what it gives. (As the list of a
    /// `.f` / `.k`, right behind a term in parentheses, a use of a plug-in's syntax or another projection: they are one atom
    /// `?` or `?name`
    /// `[ e , … , e ]`, one or more elements
    /// `[ φ ]` — a bracket group that is neither system nor list: the type of a cofibration's proofs
    /// `[ φ ↦ e | … ]` — restriction after an item, a partial element standing first
    /// `[φ]`
    /// `_`
    /// `A → B` with `A` a sequence.
    /// `a.b.c`, `a.b.c as d`, `a.b.*`; inside a group also `syntax ⟦◌⟧` and `syntax ⟦◌⟧ as ⟪◌⟫` (`crate::plugin`)
    /// `a.b.{tree, …}`: every path inside goes on from `a.b`. On a `from` line `dot` and `open` are its `use`, and `close` is its last token
    /// `abbrev`: what `D` declares unfolds wherever all that its own `unfolding` line names does; with no such
    /// `axiom`: `D` is a signature, and what it declares has that type and no body
    /// `b ← e`: `b` is one binder of a λ
    /// `binder+ → e` — Π over typed, implicit and cofibration binders. An `𝕀`-only telescope
    /// `coe r s (i. A) a`, and `fcoe` and `tcoe` in the same shape: `kw` is the word
    /// `com r s (i. A) a [tubes]`
    /// `c₁ c₂ : T`
    /// `do` and its block of statements: at least one, the last of them an expression
    /// `e`
    /// `elim [cases]`, `elim e [cases]`, `elim e as P̄ [cases]`
    /// `f = e` or a clause `f p̄ = e`, with an optional `where` block
    /// `f {ℓ̄} : A` — the level parameters, if any, are the brace group of bare names between
    /// `h ≥ ℓ`, in the order of `names`
    /// `hcom r s a [tubes]`
    /// `instance x`: the name
    /// `instance`: `D` is a signature, and what it declares may fill an omitted `⦃x⦄`. It is no reserved word
    /// `let lhs (: A)? = e`, with no `in`: it holds for the statements after it
    /// `let lhs (: A)? = e₁ in e₂`
    /// `m >>= λ a. e`. It reaches as far right as it can, so it is the last item of its sequence, but for a `do` block that a line further left has ended
    /// `mod B`: this module has the child `B`
    /// `module _ {ℓ̄} Γ where` or `mod X {ℓ̄} Γ where`; or the header's line `module {ℓ̄} Γ` or `mod M {ℓ̄} Γ where`, whose body is every declaration of the file ([`Cst::module_line`])
    /// `mutual` or `module _` block
    /// `pattern`, in front of `abbrev`: the name that `D` declares may head a pattern. It is no reserved word
    /// `pub`: whoever can name the module can name what `D` declares or brings in
    /// `record r { f = e; … }`: `r` with the written fields given anew. `of` is one token, or one bracket group with its projections
    /// `record { f : A; … }`: a record type with no name, at least one field. In each field `eq` is the `:` and `val` the type
    /// `record { f = e; … }`. With no field it is also the record type that has none: the type that is expected tells
    /// `record { x = p; y = q }`, as [`LamBinder::Record`]
    /// `record { x = p; y = q }`: a record's pattern, each field's `val` a pattern as an expression
    /// `ruleset S = L`: `L` is a rewriting form's list (one entry, or a tuple of entries, each perhaps marked `←`)
    /// `rw (← e) t`: the tree does not tell the two apart. (It goes through the whole tree once, and not down `e`: an expression's tokens lie together.)
    /// `Type ℓ`
    /// `unfold g h in e`
    /// `unfoldable`.
    /// `unfoldable`: whoever can name what `D` declares or brings in may unfold it
    /// `unfolding f g`, a line of its own: directly under a definition's signature, above its clauses, or first in a
    /// `unfolding K = (f, g)`: a name for unfolding `f` and `g`. One name needs no parentheses.
    /// `use (a.b {ℓ̄}).{…}`: the module at the tree's root is applied
    /// `{! e !}` or `{! !}`
    /// `{x = e}` or `⦃x = e⦄` — an implicit argument by name (in patterns, `{x = p}`)
    /// `{x y : A}` or `⦃x y : A⦄`
    /// `{x}` or `{x = y}`, or either in `⦃ ⦄`
    /// `{ℓ, …}` — level arguments (in patterns, `{x}` is an implicit pun: reinterpreted)
    /// `λ b̄. e`
    /// `φ ∧ ψ` or `φ ∨ ψ`, nested to the right: which, and so the grouping, the scope checker finds by the name
    /// `ℓ + n`
    /// `ℓ ⊔ ℓ'`
    /// `∀ i. φ`, by whatever name
    /// `⦃x⦄`: a pattern, `⦃x = x⦄`
    /// `𝔽`
    /// `𝕀`
    /// A `use` or `mod` line of the header.
    /// a `λ`, a `let` or a `do` block written without parentheses after other items: `f x λ y. e`,
    /// a cofibration variable
    /// A copy of a tree that has adopted nothing. (`clone` goes down into what was adopted, by a recursion.)
    /// a declaration with a mark in front of it: `pub D`, `unfoldable D`, `abbrev D`, `axiom D`
    /// a level parameter's name; or a blank, `_` or `?ℓ3`, whose token is no name
    /// A pattern is kept as an expression, so every token of a clause's left side, a case's pattern or a tuple pattern counts.
    /// a span is a lookup, not a walk down the right spine of nested binders
    /// a use of imported syntax, `⟦ … ⟧`: the opener, the raw body, the closer (`crate::plugin`)
    /// all of it as an application, with the path at its head
    /// An application sequence: one or more items whose operator structure is not yet known.
    /// as [`LamBinder::Record`]
    /// as [`LamBinder::Tuple`]
    /// Call `f` on every `use` and `mod` of the file in source order, with whether it is marked `pub` and
    /// counts, except a `use` line's, which is in scope everywhere, and a record's field, which only the later fields see.
    /// Does a record that the tree declares have a field for whose name `is` holds?
    /// Does the tree somewhere bind a variable, or declare a name, for which `is` holds? Every binder and declaration of a term's name
    /// ends of its sub-expressions (all already in the arena).
    /// every [`LevelBound`] of the text, by its name, in the order of the text
    /// Every `mod` line in the file, found where [`Cst::uses`] looks: the child's name, and whether the line is
    /// Every expression node, in the order pushed (children before parents).
    /// First and last token of a node about to be pushed, from its own tokens and the recorded
    /// First and last token of a statement.
    /// First and last token of an expression. O(1): recorded when the node was pushed.
    /// First and last token of the formula.
    /// in a record type, `as` and the name that binds the field in the later fields' types; with none the label binds it
    /// In a record type, the token that binds the field.
    /// in braces, `a.b.{*}`, and behind a dot there escaped, `a.{b.«*»}`. On a `from` line it is escaped, and `from a.b use *` is the glob.
    /// Its parts, each a pattern as an expression, in the order written: a tuple's components, or the values of a record's fields.
    /// Keep `tree` for as long as this one.
    /// line, everywhere
    /// marked `pub`.
    /// node refers to is pushed before it and none is changed afterward, so this is final and
    /// none: `*`
    /// of a line that begins with `from`, its `use`
    /// own part.)
    /// private so that [`Cst::push_expr`] is the only way in: `ends` is kept in step with it
    /// reported, by the loader and by the scope checker alike. (With more segments than the path has: the leaf's
    /// segment, from that token's start to that segment's end. It is where a module named by such a beginning is
    /// some leaf brings, in a file with such a line or with `..`. Behind `(a.b ..)`, those that go on through a name of `a.b`, which may stand for a module that is applied.
    /// tactic's call or of a `ruleset` it is one entry with the mark `←`: only the scope checker knows which names are tactics'.)
    /// text as it is written, as [`UseLeaf::rooted`] is: the leaf's own part ends in a dot and a bare `*`. An item that is itself named `*` is written
    /// The `*` of `from a.b use *`. (The path's token spells `a.b.*`.)
    /// the `*`, or the list's last token
    /// the `..` of `(a.b ..)`, which stands alone behind the path; `levels` is then an empty list
    /// the built-in `×`
    /// the fields that lead to it, outermost first: `f` and `g` for the `a` of `f.{g.{a}}` and of `f.g.a`
    /// the first and last token of `exprs[i]`, recorded when it was pushed — every node a
    /// The first token of a declaration, or of the marks in front of it.
    /// The formula's source span.
    /// The groups whose braces are empty, each as a leaf with the group's path and no marks.
    /// The header's `module` line. The parser puts it last among the file's items.
    /// the label: a name, or a numeral in plain digits. In a record type it binds its field in the later fields' types
    /// The last token of a declaration, or of the blocks inside it.
    /// The last token of an item of a record's body.
    /// The leaf's whole path as written: the groups' paths and its own, joined by dots.
    /// The leaves of every `use` line of the file, in source order (the parser takes such a line in the header alone):
    /// The leaves of the `use` lines that stand among the declarations.
    /// The leaves, or with `empty_groups` the empty groups instead.
    /// the levels, if nothing else is given
    /// the line is marked `pub`, `unfoldable`
    /// the line stands among the declarations, and is no line of the header
    /// The line's first and last tokens, its marks left out.
    /// The line's leaves in written order. (By a worklist: groups nest as deep as the text likes.)
    /// The module's path.
    /// the name and the colon, as on `data`/`record`/`module` heads
    /// The name this item brings into scope unqualified.
    /// The named blocks whose lines the loader reads with the header: each one's name, and its lines with their marks, `pub` and `unfoldable`.
    /// The names that the file's declarations give the module, each by its token: at the top level (of a named block its name), in a `module _` body or in a `mutual` block. A definition's, a data type's
    /// the names that the line brings, those in groups too, in written order: at least one
    /// the numeral `0` or `1` (which one, the token says)
    /// the parentheses round it, unless it is the only parameter
    /// the paths of the groups around the leaf, outermost first
    /// The paths' tokens of the leaves whose names may pass levels: their line gives a module other levels than just those of the `module` line, or one with a bound, or their path begins with a name that
    /// The source span of an expression (first to last token).
    /// The token that spells the name which the leaf brings in, or ends with it: the alias, or else the path.
    /// The tree at that place among those inside the line's groups.
    /// The tree's first and last tokens.
    /// the trees adopted since the file was parsed ([`Cst::adopt`])
    /// the trees that stand inside the line's groups, at whatever depth: a group's `items` are places in this list
    /// What named blocks declare or bring by name, and of the text's other names the blocks' and the constructors', in order.
    /// what the loader goes by before anything is scoped
    /// where no parentheses are written, this and `close` are the first and the last token of what would stand in them
    /// Where the beginning of the whole path that has `segments` segments ends: in the token that holds its last
    /// where the outer braces are not written, this is `kw`, and `close` is the list's last token
    /// Whether `d` is such a block.
    /// Whether a line of the header has the form `use (a.b ..)`.
    /// Whether an [`Item::Action`], `(← t)`, stands in `e`, at any depth, under binders too. That is a nested action, or the one-entry list of a tactic's call,
    /// Whether it gives nothing but numbers, as levels.
    /// Whether its arguments can stand between `from` and `use`, and before `as`.
    /// Whether the leaf is a glob, `a.b.*`: it brings every name that the file may see of the module `a.b`. That is asked of the
    /// Whether the leaf's line has `package.` before its first path, so that the whole path begins at the libraries ([`crate::token::behind_package`]).
    /// whose codomain ends in a restriction is the extension type; that is decided later.
    /// with its constructors', a record's and a `ruleset`'s. Not what a `use`, `mod` or `open` line brings.
    /// without recursion.)
    Abbreviation,
    Action {
    adopted: Adopted,
    Annotated {
    Arrow {
    Axiom,
    Bind {
    Bundle {
    Coe {
    Cof { open: TokIx, cof: Cof, close: TokIx },
    CofBrack {
    CofParen {
    Com {
    Con {
    Data(DataDecl),
    Def {
    Do(Block<Stmt>),
    Elim {
    End(TokIx),
    ends: Vec<(TokIx, TokIx)>,
    Eq(Dim, TokIx, Dim),
    Expr(ExprId),
    exprs: Vec<Expr>,
    F(TokIx),
    Field {
    Fixity(Fixity),
    Fixity(Fixity),
    Fixity(Fixity),
    fn clone(&self) -> Cof {
    fn clone(&self) -> Level {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn ends(&self, (public, unfoldable): (bool, bool), empty_groups: bool) -> Vec<UseLeaf> {
    fn ends_of(&self, e: &Expr) -> (TokIx, TokIx) {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn last(&self) -> TokIx {
    Forall {
    Group {
    Hcom {
    Hole(TokIx),
    HoleFilled {
    I(TokIx),
    Implicit {
    Implicit(TypedBinder),
    Instance(TokIx),
    Instance,
    InstancePun {
    Joined(Box<Cof>, TokIx, Box<Cof>),
    Lam {
    Leaf {
    Left,
    let (mut first, mut last) = (c, c);
    let (mut first, mut last) = (l, l);
    let first = loop {
    let first = loop {
    let last = loop {
    let last = loop {
    Let {
    Let {
    Levels {
    List {
    Marked {
    match b {
    match d {
    Max(Box<Level>, TokIx, Box<Level>),
    Mod {
    Module {
    Mutual(Block<DeclId>),
    Name(TokIx),
    Name(TokIx),
    Name(TokIx),
    NamedArg {
    Non,
    Num(TokIx),
    Numeral(TokIx),
    Open(OpenDecl),
    Paren {
    Paren {
    Paren {
    Pattern,
    Pi {
    Piece::{Field, Tree},
    Plus(Box<Level>, TokIx, TokIx),
    Proj(TokIx),
    pub alias: Option<(TokIx, TokIx)>,
    pub alias: Option<(TokIx, TokIx)>,
    pub alias: Option<TokIx>,
    pub applied: Option<Applied>,
    pub assoc: Assoc,
    pub below: Vec<UseTree>,
    pub body: ExprId,
    pub body: ExprId,
    pub body: ExprId,
    pub body: ExprId,
    pub bounds: Vec<(TokIx, Level)>,
    pub bounds: Vec<LevelBound>,
    pub cases: Vec<Case>,
    pub close: TokIx,
    pub close: TokIx,
    pub close: TokIx,
    pub close: TokIx,
    pub close: TokIx,
    pub close: TokIx,
    pub close: TokIx,
    pub close: TokIx,
    pub close: TokIx,
    pub cof: Cof,
    pub cof: Cof,
    pub colon: TokIx,
    pub colon: TokIx,
    pub colon: TokIx,
    pub cons: Block<ConDecl>,
    pub decls: Vec<Decl>,
    pub dot: TokIx,
    pub dot: TokIx,
    pub eq: TokIx,
    pub faces: Vec<Face>,
    pub field: TokIx,
    pub field: TokIx,
    pub fields: Block<FieldDecl>,
    pub file: Vec<DeclId>,
    pub fn binder(&self) -> TokIx {
    pub fn blocks_of_the_header(&self) -> Vec<(TokIx, Vec<(bool, bool, &UseDecl)>)> {
    pub fn decl(&self, d: DeclId) -> &Decl {
    pub fn declares(&self) -> Vec<TokIx> {
    pub fn expr(&self, e: ExprId) -> &Expr {
    pub fn expr_span(&self, toks: &Tokens, e: ExprId) -> Span {
    pub fn expr_toks(&self, e: ExprId) -> (TokIx, TokIx) {
    pub fn exprs(&self) -> &[Expr] {
    pub fn first_of_a_decl(&self, d: DeclId) -> TokIx {
    pub fn glob(&self, src: &str, toks: &Tokens) -> bool {
    pub fn head(&self, cst: &Cst) -> TokIx {
    pub fn holds_an_action(&self, e: ExprId) -> bool {
    pub fn is_of_the_header(&self) -> bool {
    pub fn is_the_module_line(&self) -> bool {
    pub fn item(&self, i: UseIx) -> &UseTree {
    pub fn item_toks(&self, it: &Item) -> (TokIx, TokIx) {
    pub fn last_of_a_decl(&self, mut d: DeclId) -> TokIx {
    pub fn last_of_a_field(&self, item: &FieldDecl) -> TokIx {
    pub fn leaves(&self, public: bool, unfoldable: bool) -> Vec<UseLeaf> {
    pub fn local(&self) -> TokIx {
    pub fn local(&self) -> TokIx {
    pub fn mods(&self) -> Vec<(TokIx, bool)> {
    pub fn module_line(&self) -> Option<&Decl> {
    pub fn parts(&self) -> impl Iterator<Item = ExprId> + '_ {
    pub fn place_of(&self, src: &str, toks: &Tokens, segments: usize) -> Span {
    pub fn places(&self, src: &str, toks: &Tokens) -> Vec<Span> {
    pub fn push_decl(&mut self, d: Decl) -> DeclId {
    pub fn push_expr(&mut self, e: Expr) -> ExprId {
    pub fn rooted(&self, src: &str, toks: &Tokens) -> bool {
    pub fn span(&self, toks: &Tokens) -> Span {
    pub fn span_tokens(&self) -> (TokIx, TokIx) {
    pub fn span_tokens(&self) -> (TokIx, TokIx) {
    pub fn stmt_toks(&self, s: &Stmt) -> (TokIx, TokIx) {
    pub fn toks(&self) -> (TokIx, TokIx) {
    pub fn uses(&self) -> Vec<UseLeaf> {
    pub fn uses_in_the_body(&self) -> Vec<UseLeaf> {
    pub fn whole(&self, src: &str, toks: &Tokens) -> String {
    pub from: Option<TokIx>,
    pub groups: Vec<FieldGroup>,
    pub groups: Vec<TokIx>,
    pub in_the_body: bool,
    pub items: Vec<T>,
    pub items: Vec<UsingItem>,
    pub kw: TokIx,
    pub kw: TokIx,
    pub kw: TokIx,
    pub kw: TokIx,
    pub kw: TokIx,
    pub kw: TokIx,
    pub kw: TokIx,
    pub kw: TokIx,
    pub last: TokIx,
    pub least: Level,
    pub level: TokIx,
    pub levels: Option<LevelParams>,
    pub levels: Option<LevelParams>,
    pub levels: Option<Vec<Level>>,
    pub lhs: ExprId,
    pub list: Option<UsingList>,
    pub mapsto: TokIx,
    pub mapsto: TokIx,
    pub mapsto: TokIx,
    pub name: TokIx,
    pub name: TokIx,
    pub name: TokIx,
    pub name: TokIx,
    pub name: TokIx,
    pub name: TokIx,
    pub name: TokIx,
    pub names: Vec<TokIx>,
    pub names: Vec<TokIx>,
    pub names: Vec<TokIx>,
    pub open: TokIx,
    pub open: TokIx,
    pub open: TokIx,
    pub open: TokIx,
    pub open: TokIx,
    pub open: TokIx,
    pub open: TokIx,
    pub open: TokIx,
    pub open: TokIx,
    pub params: Vec<Binder>,
    pub params: Vec<Binder>,
    pub parentheses: Option<(TokIx, TokIx)>,
    pub path: TokIx,
    pub public: bool,
    pub public: Option<TokIx>,
    pub rest: Option<TokIx>,
    pub syntax: bool,
    pub tree: UseTree,
    pub tubes: Vec<Tube>,
    pub ty: ExprId,
    pub ty: ExprId,
    pub ty: ExprId,
    pub under: std::sync::Arc<[TokIx]>,
    pub unfoldable: bool,
    pub using: UsingList,
    pub val: ExprId,
    pub value: ExprId,
    pub whole: ExprId,
    pub(crate) fn adopt(&self, tree: Cst) -> &Cst {
    pub(crate) fn binds(&self, is: impl Fn(TokIx) -> bool) -> bool {
    pub(crate) fn copy_as_parsed(&self) -> Cst {
    pub(crate) fn decl_mut(&mut self, d: DeclId) -> &mut Decl {
    pub(crate) fn declared_among(&self, all: &[DeclId]) -> Vec<TokIx> {
    pub(crate) fn declared_in_blocks(&self, src: &str, toks: &Tokens) -> Vec<InABlock> {
    pub(crate) fn each_header_line<'c>(&'c self, mut f: impl FnMut(bool, bool, &'c Decl)) {
    pub(crate) fn empty_groups(&self) -> Vec<UseLeaf> {
    pub(crate) fn fits_a_from_line(&self, toks: &Tokens) -> bool {
    pub(crate) fn has_a_field(&self, is: impl Fn(TokIx) -> bool) -> bool {
    pub(crate) fn is_scanned(&self, mut d: DeclId) -> bool {
    pub(crate) fn leaves_that_may_pass(&self, src: &str, toks: &Tokens) -> Vec<TokIx> {
    pub(crate) fn names_nothing(&self) -> bool {
    pub(crate) fn star_apart(&self, src: &str, toks: &Tokens) -> Option<TokIx> {
    pub(crate) fn takes_anothers_parameters(&self) -> bool {
    pub(crate) fn use_lines(&self) -> impl Iterator<Item = &UseDecl> {
    Pub,
    QName(TokIx),
    Record {
    Record {
    Record {
    Record(RecordDecl),
    RecordLit {
    RecordUpdate {
    RecTy {
    Right,
    Ruleset {
    self,
    Seq(Vec<Item>),
    Sig {
    SigmaBinder {
    Syntax {
    Sys(Sys),
    Tail(ExprId),
    Text(TokIx),
    Times(TokIx),
    Tuple {
    Tuple {
    Tuple {
    Tuple {
    Type {
    Typed(TypedBinder),
    Typed(TypedBinder),
    Underscore(TokIx),
    Underscore(TokIx),
    Unfold {
    Unfoldable,
    Unfolding {
    Use(UseDecl),
    Var(TokIx),
    Var(TokIx),
    Var(TokIx),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    },
    },
    },
    },
    },
    };
    };
    };
    };
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, Default)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
// ---------------------------------------------------------------------------- declarations
// ----------------------------------------------------------------------------- expressions
// ------------------------------------------------------------------------------- imports
// --------------------------------------------------------------------------------- spans
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! [`ExprId`] and [`DeclId`]; leaves are token indices into the laid-out [`Tokens`], so every
//! application sequences left *unresolved* — `a + b * c` is the item list `[a, +, b, *, c]`
//! Concrete syntax (spec §1.2 phase 3): declarations, binders and bracketing structure, with
//! is interpreted: patterns are expressions to be reinterpreted, brace groups are classified
//! node knows its span and the formatter can find the trivia around any token. Nothing here
//! only by the punctuation inside them, and numerals are not yet levels or endpoints.
//! until fixity resolution (§2.4), which needs the scope. Nodes live in two arenas indexed by
/// (`parse::level_plus`), so it can be longer than any stack is deep. Whatever else nests was followed by
/// (docs/surface-syntax.md §2.2 "record", open). The type of `t` says which record's they are.
/// `(i. A)`
/// `(x y : A)` or `{x y : A}`: names (possibly `_`) sharing one type, with its brackets.
/// `a` or `a as b`: the field's own name and the unqualified name it gets here.
/// `c p̄ ↦ e` — the left side is an expression, reinterpreted as a pattern later.
/// `f.{…}`: its items are fields of the field `f`.
/// `from a.b use c, d` has the tree of `use a.b.{c, d}`, and `from a.b use *` that of `use a.b.*`.
/// `name ≥ least`, among [`LevelParams`].
/// `open f use *` or `open f use` and a list, perhaps marked `pub`: the line under the field `f` of a record's body.
/// `open t use {a [as b], f.{…}, …}`: names, to the end of the block, for the listed fields of the record value `t`
/// `use tree` (docs/packaging.md §1): each leaf of the tree brings ONE name into the module's table, the
/// `use {a, b as c, f.d, f.{…}}`, the list of an `open` line.
/// `{ℓ ℓ'}`: level parameter names — after a data type's, record's, module's or definition's name,
/// `φ ↦ j. u`
/// A layout block: the keyword that opened it and its items.
/// A name: where, behind the names of its blocks (`X.f`; with a blank behind it if a line brings it), and whether it is a block's, is `pub`, is a constructor's.
/// A parsed file: the arenas, and the top-level block in order.
/// A place in [`UseDecl::below`].
/// before the colon (or the parameters).
/// Copied by a loop, as [`Level`] is.
/// Copied by a loop, for the reason that it is freed by one (below): the derived `Clone` recurses.
/// First and last token of a formula; two walks down its outer spines, as [`level_toks`].
/// First and last token of a level expression. Two walks down its outer spines, not a
/// Freed by a loop, as [`Level`] is.
/// Freed by a loop, whichever tree adopted which. (The scope checker has one tree adopt them all.)
/// Freed by a loop. A `+` chain `ℓ + m + n …` is the grammar's one left recursion, read by a loop
/// last segment of its path or its alias. But for a glob, `a.b.*` ([`UseLeaf::glob`]).
/// One element of an application sequence.
/// One leaf of a `use` line, with what stands around it.
/// One statement of a `do` block.
/// parsed only then, into a tree of its own, which has to live as long.
/// Printed by a loop, as [`Level`] is.
/// Printed by a loop, for the same reason ([`deep`]).
/// recursion: asked for at arbitrary depth (an error's location), of a `+` chain a loop built.
/// the file's tree shared for as long as it runs; a term that a plug-in finds inside a raw body is
/// The parentheses of `(a.b {ℓ̄} t̄)`, and what stands in them.
/// the parser from the top of its stack, and the tree may be let go of far lower, or on a smaller one.
/// The pattern of a [`LamBinder::Annotated`].
/// Trees kept beside a file's through a shared reference, for as long as it. The scope checker holds
/// What stands in front of a [`Decl::Marked`].
/// Π/telescope binders.
impl AnnotatedPat {
impl Applied {
impl Clone for Cof {
impl Clone for Level {
impl Cof {
impl Cst {
impl Cst {
impl Cst {
impl Cst {
impl Cst {
impl Decl {
impl Drop for Adopted {
impl Drop for Cof {
impl Drop for Level {
impl Fixity {
impl fmt::Debug for Cof {
impl fmt::Debug for Level {
impl RecField {
impl UseDecl {
impl UseLeaf {
impl UseTree {
impl UsingItem {
pub enum AnnotatedPat {
pub enum Assoc {
pub enum Binder {
pub enum Cof {
pub enum ConDecl {
pub enum Decl {
pub enum Dim {
pub enum Expr {
pub enum FieldDecl {
pub enum Item {
pub enum LamBinder {
pub enum LetLhs {
pub enum Level {
pub enum Mark {
pub enum Stmt {
pub enum UseTree {
pub fn binder_toks(b: &Binder) -> (TokIx, TokIx) {
pub fn cof_toks(c: &Cof) -> (TokIx, TokIx) {
pub fn dim_tok(d: Dim) -> TokIx {
pub fn level_toks(l: &Level) -> (TokIx, TokIx) {
pub struct Applied {
pub struct Block<T> {
pub struct Case {
pub struct Cases {
pub struct Cst {
pub struct DataDecl {
pub struct DeclId(pub u32);
pub struct ExprId(pub u32);
pub struct Face {
pub struct FieldGroup {
pub struct FieldOpen {
pub struct Fixity {
pub struct LevelBound {
pub struct LevelParams {
pub struct Line {
pub struct OpenDecl {
pub struct RecField {
pub struct RecordDecl {
pub struct Sys {
pub struct Tube {
pub struct Tubes {
pub struct TypedBinder {
pub struct UseDecl {
pub struct UseIx(pub u32);
pub struct UseLeaf {
pub struct UsingItem {
pub struct UsingList {
pub(crate) type InABlock = (TokIx, Box<str>, (bool, bool, bool));
struct Adopted(crate::appended::Appended<Cst>);
use crate::deep::{
use crate::span::Span;
use crate::token::{Rw, TokIx, TokKind, Tokens};
use std::fmt;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
