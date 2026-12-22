



































































































































































































































































































                                "a binder of kind `Cof` whose type is no `[φ]` (`Group::prf` makes one; another type takes the kind `Explicit`)",
                                "a named binder of kind `Cof` (a `[φ]` binds no name: `Bind::Domain`)",
                                "an implicit binder with no name (`Bind::Domain` of kind `Implicit` or `Instance`)",
                                limit: self.max_depth,
                                of: Nested::Terms,
                            "`Bind::Again` (the `y` of `(x y : A)`) with no named binder before it",
                            "the module's `mod … where` line is listed after another block: list it first",
                            ),
                            ),
                            ),
                            at,
                            at,
                            at,
                            at,
                            kind,
                            marker: None,
                            MisuseKind::TooDeep {
                            MisuseKind::WrongShape(
                            MisuseKind::WrongShape(
                            MisuseKind::WrongShape(
                            name: name.tok(),
                            name: Some(name.tok()),
                            repeats: true,
                            repeats: true,
                            ty,
                            ty,
                            },
                        "a node was placed that was made before the plug-in was called for this use",
                        "a where-function's group was not made with the same `NameRef`s for its level names as the group of the clause it stands in",
                        ),
                        ),
                        );
                        );
                        );
                        );
                        at,
                        at,
                        at,
                        false => MisuseKind::OtherEntry,
                        field: label(field, instance),
                        kind,
                        kind,
                        labels: None,
                        labels: Some(labels),
                        let (kind, ty) = (prev.kind, prev.ty);
                        let ty = *ty;
                        limit: WHERE_DEPTH_LIMIT,
                        marker: None,
                        marker: Some(marker),
                        MisuseKind::WrongShape(
                        MisuseKind::WrongShape("`LamBind::TypedAgain` (the `y` of `λ (x y : A)`) with no typed binder before it"),
                        MisuseKind::WrongShape("a constructor with no candidates"),
                        name: name.tok(),
                        name: name.tok(),
                        name: None,
                        name: Some(name.tok()),
                        of: Nested::WhereBlocks,
                        out.push(Binder {
                        out.push(LamBinder::Typed {
                        parts,
                        parts: ps.into_iter().map(|p| p.p).collect(),
                        repeats: false,
                        repeats: false,
                        repeats: false,
                        self.bad(
                        self.bad(
                        self.bad(
                        self.bad(
                        self.names_a_binder(name, kind, at);
                        self.sound(p.poisoned, at);
                        self.sound(p.poisoned, at);
                        true => MisuseKind::WrongShape(
                        ty,
                        ty,
                        ty,
                        ty,
                        ty,
                        });
                        });
                    "`set_abstract`, `set_unfoldable`, `unfold` or `no_unfolding_help` was called on a group that does not declare a function",
                    "`set_abstract`, `set_unfoldable`, `unfold` or `no_unfolding_help` was called on a where-function's group: a where-function unfolds what its enclosing function unfolds (call `unfold` on that function's group), and it is neither abstract nor `unfoldable`, since nothing outside that function can name it; nor does it get unfolding help of its own",
                    "`set_abstract`, `set_unfoldable`, `unfold` or `no_unfolding_help` was called on an axiom's group: an axiom has no body, so nothing unfolds it and it unfolds nothing",
                    "a cofibration, level or pattern made by a group that already held a misuse",
                    "a function with no clause (an axiom is closed by `Group::axiom`)",
                    "a module header made with enclosing modules: give each group of the body every block",
                    "a plug-in ({plugin}), called for the use of its syntax at bytes {}..{} of the text, left this group in the place of the one that antt lent it, so this group cannot be closed and the front end must begin a new one: a bug in the plug-in, not in the front end",
                    "a record's field or an implicit binder needs a written or a given name (`Var::named`, `Var::given`): text finds these by their spelling, and a generated name has none",
                    "a where-function's group was made with module blocks: the group of the clause it stands in lists them",
                    "clauses, constructor lines, fields or opened names were given to a group whose closer does not take them",
                    "module_header was called on a group made by Builder::group: make a header's group with Builder::module_group, which gives the block its number",
                    "only a call of a tactic has a set of its own, and one at most",
                    ),
                    ),
                    ),
                    ),
                    );
                    ..
                    // (an implicit argument is given, matched and inferred by its name; in a
                    // (made by a group of another builder, it may be deeper than this one allows)
                    // (the elaborator reads the domain's own sort, and would take this one for an
                    // argument without a word)
                    // group's node comes first)
                    // ordinary argument without a word; after `take`, whose refusal of another
                    // signature's telescope the elaborator would take this one for an explicit
                    _ => self.bad(
                    _ => self.bad(
                    args,
                    ast.push(refusal.span, Tm::Refused(Box::new(refusal.clone()))),
                    ast.push(Span::at(span.end as usize), hole.clone()),
                    at,
                    at,
                    at: Span::default(),
                    below = below.max(d);
                    below = below.max(d);
                    below = below.max(d);
                    below = below.max(d);
                    below = below.max(d);
                    below = below.max(d);
                    below = below.max(fields.depth());
                    below = below.max(fields.depth());
                    below = below.max(ps.iter().map(|p| p.depth).max().unwrap_or(0));
                    below = below.max(ps.iter().map(|p| p.depth).max().unwrap_or(0));
                    caller: std::panic::Location::caller(),
                    f,
                    false => MisuseKind::OtherGroup,
                    field: field.tok(),
                    for p in &ps {
                    for p in &ps {
                    head_parts,
                    if kind == BinderKind::Cof && !proof {
                    if kind == BinderKind::Cof {
                    if kind.is_implicit() {
                    if p.depth > self.max_depth {
                    kind: match inside {
                    let (a, d) = self.take(a, at);
                    let (labels, parts) = self.labeled_parts(fields, at);
                    let (labels, ps) = self.labeled_parts(fields, at);
                    let (ty, d) = self.take(ty, at);
                    let (ty, d) = self.take(ty, at);
                    let (ty, d) = self.take(ty, at);
                    let (ty, d) = self.take(ty, at);
                    let (ty, d) = self.take(ty, at);
                    let proof = self.sort_of(&ty) == NodeSort::Prf;
                    limit: self.max_depth,
                    limit: WHERE_DEPTH_LIMIT,
                    MisuseKind::TooDeep {
                    MisuseKind::WrongShape(
                    name_at,
                    of,
                    of: Nested::Terms,
                    of: Nested::WhereBlocks,
                    options,
                    out.push(Binder {
                    out.push(Binder {
                    out.push(LamBinder::Annotated {
                    out.push(LamBinder::Annotated {
                    out.push(LamBinder::Anon(x.0.tok()));
                    out.push(LamBinder::Implicit {
                    out.push(LamBinder::Name(x.tok()));
                    out.push(LamBinder::Record(labels, ps));
                    out.push(LamBinder::Tuple(ps.into_iter().map(|p| p.p).collect()));
                    out.push(LamBinder::Typed {
                    own,
                    p: ast::ArgPat::Explicit(ast::Pat::Var(_) | ast::Pat::Anon(_)),
                    pats: pats.into_iter().map(|p| p.p).collect(),
                    self.at.start, self.at.end
                    self.bad(
                    self.bad(MisuseKind::WrongShape("level arguments with no level"), at);
                    self.named(name, at);
                    self.named(x, at);
                    self.names_a_binder(name, kind, at);
                    self.sound(p.poisoned, at);
                    self.sound(p.poisoned, at);
                    self.two_or_more(ps.len(), at);
                    self.two_or_more(ps.len(), at);
                    shape,
                    Some(a)
                    Some(LamBinder::Typed { ty, .. }) => {
                    Some(prev) if prev.name.is_some() => {
                    std::mem::take(&mut where_),
                    tactic,
                    true => MisuseKind::WrongShape(
                    Vec::new(),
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
                    });
                    });
                    });
                    });
                    },
                    },
                "`derives_nothing` was called on a member of a `mutual` block: say it of the block",
                "`mutual_with` was given something to say of unfolding for a block that holds a data declaration; only functions have bodies to unfold: use `mutual`",
                "`mutual_with` was told that the block is an axiom or an instance: close an axiom by `Group::axiom`, and mark a member by `Group::set_instance`",
                "`mutual` blocks do not nest: a member of this one is itself a `mutual` block; give the outer block the inner one's members",
                "`set_abstract`, `set_unfoldable`, `unfold` or `no_unfolding_help` was called on a member of a `mutual` block: a block unfolds as a whole, so say it of the block (`mutual_with`); a block gets no unfolding help",
                "a `mod _` block, a `where`-function or a member of a `mutual` block was put together with something that a builder of another entry made (another `Entry`, another module that a plug-in fills, or another recording session): make all of them with builders of one entry".to_string()
                "a member of this `mutual` block is an axiom: an axiom stands by itself, so submit it before the block",
                "a node made in another group was placed in this one".to_string()
                "it is nested deeper than {limit} levels, more than the checker's stack can follow"
                "the members of a mutual block list different module blocks: build a block's header once and give it to every group of its body",
                "this builder has no number left for a `mod _` block: {NUMBERS_FOR_BLOCKS}"
                &c.pats[..],
                (Arg::Explicit(a), d)
                (Arg::Levels(ls.into_iter().map(|l| l.0.l).collect()), d)
                (Arg::Named(label(n, false), a), d)
                (Arg::Named(label(n, true), a), d)
                (Some(r), d)
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                );
                );
                );
                .bytes()
                .max(c.pats.iter().map(|p| p.depth).max().unwrap_or(0));
                .max(d)
                .saturating_sub(antt_terms::StackBudget::MARGIN);
                [ArgPat {
                ahead: None,
                args,
                args,
                args: out,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                b.ty.0 += shift;
                below = below.max(d);
                below = below.max(d);
                below = d;
                below = fields.depth();
                below = ps.iter().map(|p| p.depth).max().unwrap_or(0);
                Bind::Again { name } => match out.last() {
                Bind::Domain { kind, ty, marker } => {
                Bind::Named { name, kind, ty } => {
                binders,
                body,
                body,
                body,
                body,
                body,
                break;
                caller: std::panic::Location::caller(),
                cap,
                cases: out,
                ClauseLhs::Patterns {
                clauses,
                clauses,
                clauses: Vec::new(),
                cof: f.cof.0.c,
                cof: t.cof.0.c,
                cof_span: f.at,
                cof_span: t.at,
                con: pat_head(c.con),
                con: pat_head(con),
                con_span: c.at,
                cons,
                contents,
                defines: None,
                defines: Some(name.into().0),
                depth: 0,
                depth: 0,
                dim: parts.dim.tok(),
                dim: parts.dim.tok(),
                dim: t.dim.tok(),
                entry: self.entry,
                false => (
                false => self.node(place, Tm::Lam(rest, under), depth - 1).at,
                field_binders,
                field_fixities,
                field_opened,
                field_public,
                fields,
                fixities,
                for p in &pats {
                for p in &ps {
                Head::Con(cs)
                Head::ProjOf {
                id,
                if cs.is_empty() {
                if ls.is_empty() {
                kind,
                kind,
                LamBind::AnnotatedRecord(fields, ty) => {
                LamBind::AnnotatedTuple(ps, ty) => {
                LamBind::Anon(x) => {
                LamBind::Implicit { field, name } | LamBind::Instance { field, name } => {
                LamBind::Name(x) => {
                LamBind::Record(fields) => {
                LamBind::Tuple(ps) => {
                LamBind::Typed { name, ty } => {
                LamBind::TypedAgain { name } => match out.last() {
                let (a, d) = self.take(a, at);
                let (a, d) = self.take(a, at);
                let (a, d) = self.take(a, at);
                let (labels, ps) = self.labeled_parts(fields, at);
                let (of, d) = self.take(of, at);
                let (r, d) = self.take(c, at);
                let (s, d) = self.take(s, at);
                let (t, d) = self.take(t, at);
                let d = ls.iter().map(|l| l.0.depth).max().unwrap_or(0);
                let own = Some(set);
                let poisoned = ls.iter().any(|l| l.0.poisoned);
                let what = "a case with no constructor: it must come after the first case, and hold one variable or blank";
                let with = Tm::Tactic {
                LetPat::Arguments(x.tok())
                LetPat::Instance(x.tok())
                LetPat::Name(x.tok())
                LetPat::Record(labels, ps)
                LetPat::Tuple(ps.into_iter().map(|p| p.p).collect())
                lhs,
                limit,
                limit,
                line,
                line,
                list,
                match here {
                misuse = Some(Misuse {
                MisuseKind::TooDeep {
                MisuseKind::TooDeep {
                MisuseKind::WrongShape(
                MisuseKind::WrongShape(
                MisuseKind::WrongShape(
                MisuseKind::WrongShape(
                MisuseKind::WrongShape(
                MisuseKind::WrongShape(
                MisuseKind::WrongShape(
                MisuseKind::WrongShape(
                MisuseKind::WrongShape(
                MisuseKind::WrongShape(
                MisuseKind::WrongShape(
                MisuseKind::WrongShape("`unfold … in` with nothing to unfold"),
                MisuseKind::WrongShape("a constructor line with no name"),
                MisuseKind::WrongShape("a constructor with no candidates"),
                MisuseKind::WrongShape("a hole with both a name and contents"),
                MisuseKind::WrongShape("a numeral that is not one or more decimal digits"),
                MisuseKind::WrongShape("a product of fewer than two components"),
                MisuseKind::WrongShape("a tuple, or a tuple pattern, of fewer than two components: give one component as itself"),
                MisuseKind::WrongShape("a written `_` where a named binder is said"),
                MisuseKind::WrongShape("an `elim` with a motive and nothing that it eliminates: build `λ x. elim x as M […]`"),
                MisuseKind::WrongShape("an axiom with a clause: an axiom has a type and no body"),
                MisuseKind::WrongShape("an extension type with no dimension"),
                MisuseKind::WrongShape("an implicit component of a product"),
                motives,
                name: name.into().0,
                name: name.into().0,
                name: name.into().0,
                name: name.map(|n| n.tok()),
                name: name.tok(),
                name: name.tok(),
                name: name.tok(),
                name_at,
                name_at,
                NameRef::of_name_tok(tok)
                NameRef::of_underscore_tok(tok)
                names,
                names,
                names,
                nlevels,
                None => None,
                of: Nested::Terms,
                of: Nested::WhereBlocks,
                op,
                openee,
                openee,
                options,
                options,
                own: None,
                own: None,
                p: TuplePat::Tuple(Vec::new()),
                p: TuplePat::Tuple(Vec::new()),
                params,
                params,
                parts,
                pats: c.pats.into_iter().map(|p| p.p).collect(),
                pats: out,
                plugin: plugin.into(),
                poisoned: true,
                poisoned: true,
                public,
                r,
                r,
                record,
                record,
                return made;
                return write!(
                s,
                s,
                scrut,
                self.ast.replace(call.at, with);
                self.bad(
                self.bad(
                self.bad(MisuseKind::OtherEntry, at);
                self.bad(MisuseKind::WrongShape(what), c.at);
                self.named(x, at);
                self.named(x, at);
                self.named(x, at);
                self.opened.push(one.clone());
                self.sound(p.poisoned, c.at);
                self.sound(poisoned, at);
                self.two_or_more(ps.len(), at);
                shape,
                shape,
                Some(a) => {
                Some(s)
                Some(t)
                span,
                span: at,
                table: PhantomData,
                table: PhantomData,
                table: PhantomData,
                tactic,
                tactic,
                tele: self.ast,
                true => (
                true => under,
                tubes,
                ty,
                ty,
                ty,
                ty,
                ty,
                where_,
                }
                }
                }
                }
                }
                }
                }
                }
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
                },
                },
                },
                },
                };
                }]
            !self.limited || self.lent,
            "" => "0",
            "a named binder is not a written underscore"
            "a reference past the depth vector: call raw_synced after lending the arena"
            "the front end built a malformed tree"
            "the raw doors are for the unlimited budget, and for a group that is lent to the scope checker"
            "the tree the front end built cannot be checked"
            "{lead}{place}: {what} (the call at {}:{})",
            && let first @ 1.. = binders.iter().take_while(implicit).count()
            && let Some(k) = line.names.iter().position(|n| n.name == name.tok())
            (body, depth) = self.take(made, at);
            (r.0 as usize) < self.depth.len(),
            (tm, d)
            (Tm::Head(Head::Placeholder), 1)
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            );
            );
            );
            );
            );
            );
            );
            );
            );
            );
            );
            );
            );
            );
            );
            );
            );
            );
            );
            );
            );
            );
            );
            );
            );
            );
            *opened = Some(crate::scope::FieldLine {
            *public = false;
            ..Builder::nth(stack, 0, Identity::new())
            ..Sealing::default()
            ..Sealing::default()
            ..self
            ..self
            ..self
            ..self
            .collect();
            .map(|(which, n)| (u32::try_from(which).unwrap_or(u32::MAX), n))
            .map(|group| Built::from_builder(group, Some(entry)))
            // (`f = e`, which is what a text with no pattern gives)
            // (a level of a where-function's group is a number into these names, and the function is
            // (made by a group of another builder, whose budget may be unlimited, it may nest
            // (the front end built nothing amiss, the call is antt's own, and the place is the use's)
            // `where` blocks deeper than this one allows)
            // elaborated under its clause's)
            0 => (0, FIRST),
            1..128 => (FIRST + (nth - 1) * LATER, FIRST + nth * LATER),
            _ = self.entry.0.1.set(bounds.unwrap_or_default());
            _ => &mut [],
            _ => (u32::MAX - 1, u32::MAX),
            _ => NodeSort::Other,
            _ => self.bad(
            a.poisoned || b.poisoned,
            a.poisoned || b.poisoned,
            a_hosts: false,
            a_hosts: false,
            a_hosts: self.a_hosts,
            a_hosts: true,
            above.push((place, binders));
            ahead: None,
            Argument::Explicit(a) => {
            Argument::Instance(n, a) => {
            Argument::Levels(ls) => {
            Argument::Named(n, a) => {
            ast,
            ast,
            ast: Ast::default(),
            ast: self.ast,
            ast::Cof::And(Box::new(a.c), Box::new(b.c)),
            ast::Cof::Forall(i.tok(), Box::new(body.c)),
            ast::Cof::Or(Box::new(a.c), Box::new(b.c)),
            ast::Level::Max(Box::new(a.0.l), Box::new(b.0.l)),
            at,
            at,
            at,
            at,
            at,
            at,
            at,
            at,
            at,
            at: r,
            at: r,
            at: Span::default(),
            at: Span::default(),
            at: Span::default(),
            at: Span::default(),
            at: Span::default(),
            at: Span::default(),
            at: Span::default(),
            at: Span::default(),
            axiom: true,
            below = below
            below = below.max(d).max(f.cof.0.depth);
            below = below.max(d).max(t.cof.0.depth);
            below = below.max(d);
            below,
            below,
            below.max(dm),
            binds.push(Bind::Named { name, kind, ty });
            body = match rest.is_empty() {
            body,
            body.poisoned,
            bundle: true,
            caller: std::panic::Location::caller(),
            caller: std::panic::Location::caller(),
            caller: std::panic::Location::caller(),
            caller: std::panic::Location::caller(),
            caller: std::panic::Location::caller(),
            caller: std::panic::Location::caller(),
            caller: std::panic::Location::caller(),
            caller: std::panic::Location::caller(),
            Clause {
            clauses: Vec::new(),
            clauses: Vec::new(),
            cons: Vec::new(),
            cons: Vec::new(),
            contents,
            d => d,
            d,
            d.max(dt),
            d1.max(d2).max(d3).max(d4),
            d1.max(d2).max(d3).max(d4),
            d1.max(d2).max(d3).max(d4).max(d5),
            defines: None,
            defines: Some(name.into().0),
            depth = self.depth[body.0 as usize];
            depth,
            depth,
            depth,
            depth,
            depth,
            depth,
            depth,
            depth,
            depth,
            depth,
            depth,
            depth: 0,
            depth: 0,
            depth: 0,
            depth: 0,
            depth: 0,
            depth: 0,
            depth: 1,
            depth: p.depth,
            depth: p.depth,
            depth: Vec::new(),
            end,
            entry,
            entry,
            entry,
            entry: self.entry.clone(),
            entry: self.entry.clone(),
            f,
            false => ast::Pat::Var(x.tok()),
            false => TuplePat::Name(x.tok()),
            false,
            field: n.field.tok(),
            field_binders: [&self.field_binders[..], &[last]].concat(),
            field_binders: Vec::new(),
            field_binders: Vec::new(),
            field_fixities: [&self.field_fixities[..], &[None]].concat(),
            field_fixities: Vec::new(),
            field_fixities: Vec::new(),
            field_opened: [&self.field_opened[..], &[None]].concat(),
            field_opened: Vec::new(),
            field_opened: Vec::new(),
            field_public: [&self.field_public[..], &[false]].concat(),
            field_public: Vec::new(),
            field_public: Vec::new(),
            fields: [&self.fields[..], &[(last, refused)]].concat(),
            fields: Vec::new(),
            fields: Vec::new(),
            fixities: self.fixities,
            fixities: Vec::new(),
            fixities: Vec::new(),
            fixities: Vec::new(),
            floor: 0,
            floor: 0,
            for b in &mut binders {
            for p in &c.pats {
            format!(" at {} of its text", self.at.in_words())
            from_outside,
            g.bad(MisuseKind::NoNumberLeft, Span::default());
            g.bad(MisuseKind::WrongShape(what), Span::default());
            group,
            group,
            hoisted: Vec::new(),
            hoisted: Vec::new(),
            hoisted: Vec::new(),
            id,
            id: BinderId::at(site),
            id: names.toks().binder_id(name.tok()),
            id: names.toks().binder_id(tok),
            id: self.id,
            if !self.opened.contains(one) {
            if c.con == PatHead::Rest && (out.is_empty() || !a_name) {
            if m.entry != self.entry || inside {
            if out.is_empty() {
            if self.limited && w.depth > WHERE_DEPTH_LIMIT {
            if w.entry != self.entry {
            if w.group.levels != self.levels {
            instance: self.sealing.instance,
            kind,
            kind,
            kind: MisuseKind::OtherEntry,
            kind: MisuseKind::WrongShape(
            kind: MisuseKind::WrongShape(
            kind: MisuseKind::WrongShape(
            kind: MisuseKind::WrongShape(
            kind: MisuseKind::WrongShape(
            kind: MisuseKind::WrongShape(
            kind: MisuseKind::WrongShape(
            labels.push(label.tok());
            lent: false,
            lent: false,
            let (body, d) = self.take(c.body, at);
            let (body, d) = self.take(f.body, at);
            let (body, d) = self.take(t.body, at);
            let (body, where_) = match span == at {
            let (e, d) = self.take(e, at);
            let (mut binders, under, place) = (binders.clone(), *under, self.ast.span(body));
            let (under, below) = self.take(made, place);
            let a_name = matches!(
            let bounds = self.ast.levels_at_least(nlevels as usize);
            let fixities = vec![None; names.len()];
            let inside = m.id == ModuleId::OF_THE_LINE && !mods.is_empty();
            let instance = matches!(b, LamBind::Instance { .. });
            let kind = BinderKind::Explicit;
            let last = out.split_off(out.iter().rposition(opens).unwrap_or(0));
            let made = self.node(at, Tm::Lam(last, body), below.max(depth));
            let mut binders = m.binders.clone();
            let names = std::mem::take(&mut self.to_open);
            let r = self.ast.push(at, Tm::Head(Head::Placeholder));
            let rest = binders.split_off(first);
            let room = stack
            let shift = ast.graft(&m.tele);
            let what = "`level_at_least` was called for a level parameter of a block around the group: call it on the block's header";
            let what = "`set_private` or `fixity` was called on a module header's group: mark the groups of its body private instead, and leave a parameter's fixity out";
            let what = "a bundle takes calls of `unfold`, and no clause or mark";
            let what = "a constructor's pattern with no constructor";
            let what = "a second `mod … where` line for the whole module: an entry has one; make it once, and give it to each group under it";
            let why = "a private field was opened publicly";
            LetBind::Arguments(x) => {
            LetBind::Instance(x) => {
            LetBind::Name(x) => {
            LetBind::Record(fields) => {
            LetBind::Tuple(ps) => {
            levels: levels.iter().map(|n| n.tok()).collect(),
            levels: self.levels,
            levels: self.levels.clone(),
            levels: Vec::new(),
            lhs,
            Lhs::Alias => ClauseLhs::Alias,
            Lhs::Patterns { pats, .. } if pats.is_empty() => ClauseLhs::Alias,
            Lhs::Patterns { pats, head_parts } => {
            limited: false,
            limited: self.limited,
            limited: stack.is_limited(),
            line.fixities[k] = Some(fixity);
            made = self.node(place, Tm::Lam(binders, under), below);
            match b {
            match b {
            max_depth,
            max_depth: 0,
            max_depth: self.max_depth,
            misuse,
            misuse: None,
            MisuseKind::LeftByPlugin {
            MisuseKind::LeftByPlugin { plugin } => {
            MisuseKind::NoNumberLeft => format!(
            MisuseKind::OtherEntry => {
            MisuseKind::OtherGroup => {
            MisuseKind::TooDeep {
            MisuseKind::TooDeep {
            MisuseKind::TooDeep { .. } | MisuseKind::NoNumberLeft
            MisuseKind::WrongShape(why) => (*why).to_string(),
            mods.push((m.id, binders, m.nlevels));
            module_id: None,
            module_id: None,
            modules: mods,
            modules: self.modules,
            modules: self.modules.clone(),
            modules: Vec::new(),
            name,
            name,
            name: if underscore {
            name: n.name.tok(),
            name: name_of_it,
            name: NameRef::of_name_tok(tok),
            name: NameRef::of_name_tok(tok),
            name: self.name.of_any_table(),
            names,
            names: names.iter().map(|n| n.tok()).collect(),
            names: Vec::new(),
            next_module: first,
            None => (None, 0),
            None => None,
            None => None,
            None => Ok(Module {
            of: self.own.clone(),
            of: self.own.clone(),
            opaque: true,
            opaque: true,
            opened: self.opened,
            opened: self.opened.clone(),
            opened: Vec::new(),
            opened: Vec::new(),
            openee,
            openee,
            OpHead::Con(cs) => {
            OpHead::Global(g) => Head::global(g),
            OpHead::GlobalAt(g, passes) => Head::Global(g, passes),
            OpHead::Local(x) => Head::Local(x.id),
            OpHead::ProjOf { of, field } => {
            OpHead::Sibling(n) => Head::Sibling(n.tok()),
            OpHead::Where(n) => Head::Where(n.tok()),
            out.push(ast::Case {
            out.push(ast::Face {
            out.push(ast::Tube {
            out.push(e);
            out.push(match a {
            out.push(p.p);
            out.push(p.p);
            out.push(p.p);
            own: Identity::new(),
            own: Identity::new(),
            p,
            p,
            p: ast::ArgPat::Explicit(p.p),
            p: ast::ArgPat::Named(label, p.p),
            p: ast::Pat::Anon(x.0.tok()),
            p: ast::Pat::Con {
            p: ast::Pat::Hyp(x.tok(), h.tok()),
            p: ast::Pat::Record(at, Labels { written, rest }, ps),
            p: ast::Pat::Tuple(out),
            p: ast::Pat::Tuple(Vec::new()),
            p: TuplePat::Anon(x.0.tok()),
            p: TuplePat::Record(labels, ps),
            p: TuplePat::Tuple(out),
            params: head.params.clone(),
            passes,
            poisoned |= p.poisoned;
            poisoned |= p.poisoned;
            poisoned |= p.poisoned;
            poisoned,
            poisoned,
            poisoned,
            poisoned,
            poisoned,
            poisoned,
            poisoned: false,
            poisoned: false,
            poisoned: false,
            poisoned: false,
            poisoned: false,
            poisoned: p.poisoned,
            poisoned: p.poisoned,
            poisoned: true,
            private,
            private,
            private,
            private,
            private,
            private,
            private,
            private: false,
            private: false,
            private: true,
            record: None,
            record: None,
            return (r, 0);
            return Cof::nothing();
            return Cof::nothing();
            return Cof::nothing();
            return Err(m);
            return Err(self.misuse.expect("just recorded"));
            return Level::nothing();
            return Level::nothing();
            return NodeSort::Other;
            return Pat::nothing();
            return Pat::nothing();
            return Pat::nothing();
            return self.dim(Dim::ZERO, at);
            return Some(Cof::of(ast::Cof::Var(*x), 0, false));
            return TuplePattern {
            return TuplePattern {
            return;
            return;
            return;
            return;
            return;
            return;
            ScopedKind::Data(DataDecl {
            ScopedKind::Function {
            ScopedKind::Function {
            ScopedKind::Function {
            ScopedKind::Open {
            ScopedKind::Open {
            ScopedKind::Open { names, .. } => names,
            ScopedKind::Record(RecordDecl {
            ScopedKind::Ruleset {
            sealing: Sealing::default(),
            sealing: Sealing::default(),
            sealing: Sealing::default(),
            sealing: self.sealing,
            self.ast.made_for_no_text(made.at.0 as usize);
            self.ast.meant_from_outside(n.at);
            self.ast.span(n.at)
            self.ast.take_cof(r)?,
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(
            self.bad(MisuseKind::WrongShape("a function type with no binder"), at);
            self.bad(MisuseKind::WrongShape("a function with no clause"), at);
            self.bad(MisuseKind::WrongShape("a λ with no binder"), at);
            self.bad(MisuseKind::WrongShape("an `open` with an empty list"), at);
            self.bad(MisuseKind::WrongShape(what), at);
            self.bad(MisuseKind::WrongShape(what), at);
            self.bad(MisuseKind::WrongShape(what), at);
            self.bad(MisuseKind::WrongShape(what), at);
            self.bad(MisuseKind::WrongShape(why), at);
            self.caller.file(),
            self.caller.line()
            self.depth.push(0);
            self.depth[r.0 as usize],
            self.kind,
            self.misuse = Some(Misuse {
            self.named(name, at);
            self.named(x, at);
            self.next_module += 1;
            self.no_blank(label, at);
            self.sound(f.cof.0.poisoned, f.at);
            self.sound(p.poisoned, at);
            self.sound(t.cof.0.poisoned, t.at);
            Some(c) => {
            Some(m) => Err(m),
            Some(s) => {
            Some(t) => {
            sort,
            span: at,
            Span::default()
            std::mem::take(&mut self.field_fixities),
            std::mem::take(&mut self.field_public),
            std::mem::take(&mut self.fields),
            std::sync::Arc<crate::scope::Told>,
            String::new()
            table: PhantomData,
            table: PhantomData,
            table: PhantomData,
            table: PhantomData,
            table: PhantomData,
            table: PhantomData,
            table: PhantomData,
            table: PhantomData,
            table: PhantomData,
            table: PhantomData,
            table: PhantomData,
            table: PhantomData,
            table: PhantomData,
            table: PhantomData,
            table: PhantomData,
            table: PhantomData,
            table: PhantomData,
            table: PhantomData,
            table: PhantomData,
            Tm::Coe {
            Tm::Com {
            Tm::Elim {
            Tm::Ext(dims.into_iter().map(Var::tok).collect(), ty, fs),
            Tm::F => NodeSort::Cofibrations,
            Tm::Hcom { r, s, cap, tubes },
            Tm::Head(Head::Hole {
            Tm::I => NodeSort::Interval,
            Tm::OpApp {
            Tm::Prf(_) => NodeSort::Prf,
            Tm::Tactic {
            Tm::Tactic {
            to_open: Vec::new(),
            to_open: Vec::new(),
            true => ast::Pat::Anon(x.tok()),
            true => TuplePat::Anon(x.tok()),
            true,
            true,
            ty,
            ty: head.ty,
            u32::MAX
            u32::try_from(room / DEPTH_BYTES).unwrap_or(u32::MAX)
            under: under.clone(),
            unfoldable: true,
            unfolding,
            Vec<crate::scope::OpenedHere>,
            where_,
            where_.push(w.group);
            where_depth = where_depth.max(w.depth);
            where_depth: 0,
            where_depth: 0,
            which,
            x.name.is_underscore(),
            || !self.to_open.is_empty();
            || (closing != Closing::Data && !self.cons.is_empty())
            || (closing != Closing::Record && !self.fields.is_empty())
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => format!(
            } => format!("`where` blocks nest deeper than {limit} levels in one another"),
            } => {
            } else {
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
            },
            },
            },
            };
            };
            };
            };
        "internal error in antt's scope checker (it misused the surface builder): {m}; this is a bug in antt, not in the file being checked: please report this with the file"
        #[cfg(antt_second_reading)]
        && members.iter().any(|m| blocks(m) != blocks(first))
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
        &mut self.ast
        &self,
        &self,
        &self.ast
        &self.entry
        &self.entry
        &self.group
        &self.levels
        &self.own
        (!self.id.is_generated() && !self.name.is_underscore()).then_some(self.name)
        (at, mut where_, refusal): (Span, Vec<Scoped>, &crate::scope::ScopeError),
        (fields.iter()).for_each(|(name, _)| self.no_label(*name, true, at));
        (from_outside, passes): (bool, ast::Passes),
        (Labels { written, rest }, parts)
        (last, refusal): (TokIx, &crate::scope::ScopeError),
        (n.at, self.depth[n.at.0 as usize])
        (name, ty, nodes): (TokIx, TmRef, u32),
        (names.into_iter().zip(values).collect(), below)
        (out, below)
        (out, below)
        (out, below)
        (out, below)
        (self.0.0[1].load(std::sync::atomic::Ordering::Relaxed)).checked_sub(1)
        (self.entry == *entry).then(|| self.modules.iter().map(|(id, ..)| *id).collect())
        (self.field_opened.iter().flatten()).any(|line| line.names.iter().any(|n| is(n.name)))
        (self.id, self.nlevels, self.binders.len() as u32)
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        ) {
        ))
        ),
        );
        );
        );
        );
        );
        *self = group;
        ..sealing
        .map(|group| WhereFunction {
        // (`elim e as M […]` and `elim […]` are texts; `elim as M […]` is none)
        // (`where` blocks nest through other and larger frames than terms do (the session's checks
        // (A component's name is a binder and no label: components are projected by `.0`, `.1`. So it may be generated.)
        // (a module's telescope passed the limit when it was built)
        // (a product has no implicit components; the elaborator would not look at the kind)
        // (an unlimited budget bounds nothing, this cap included: antt's own front end, which
        // (no closure: `#[track_caller]` does not pass through one)
        // (no closure: `#[track_caller]` does not pass through one)
        // (no closure: `#[track_caller]` does not pass through one)
        // (once the group holds a misuse nothing is nested further: its closer will refuse it)
        // level: a flat cap far below what any of them could exhaust, and far above any program)
        // of a group, the elaborator's handling of a helper's group), none of them measured per
        // probes the stack as it goes, has no such cap)
        [std::sync::atomic::AtomicU32; 2],
        all: Vec<GlobalId>,
        anchor: Span,
        anchor: Span,
        ArgPat {
        ArgPat {
        args: Vec<Node>,
        args: Vec<Node>,
        args: Vec<Option<Node>>,
        assert!(
        assert!(
        assert!(n.of == self.own, "a node of another group");
        ast.set_tree(self.entry.next_arena());
        ast: Ast::default(),
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        Blank(x)
        Blank(x)
        Builder {
        Builder {
        Builder {
        by: &str,
        by: &str,
        call
        cases: Vec<Case<'t>>,
        Cof(Box::new(CofParts { c, depth, poisoned }), PhantomData)
        Cof::of(
        Cof::of(
        Cof::of(
        Cof::of(ast::Cof::Eq(ast::Dim::Zero, ast::Dim::Zero), 0, true)
        Cof::of(ast::Cof::Eq(r.0, s.0), 0, false)
        Cof::of(ast::Cof::Var(x.id), 0, false)
        crate::ast::Passes::by([step])
        crate::second_reading::begin_with_idle_nodes(&mut ast);
        d
        debug_assert!(
        Declaring(n.tok(), PhantomData)
        Declaring(n.tok(), PhantomData)
        Dim(ast::Dim::Var(i.id), PhantomData)
        e: Node,
        f.write_str("Identity(())")
        fields: Vec<(NameRef<'t>, Node)>,
        fixities: Vec::new(),
        fixity: Option<Fixity>,
        for (_, p) in &pattern.fields {
        for (label, name, ty) in fields {
        for (place, binders) in above.into_iter().rev() {
        for a in args {
        for b in binds {
        for b in binds {
        for c in cases {
        for e in es {
        for f in faces {
        for m in modules {
        for one in &lent.0 {
        for p in pats {
        for p in ps {
        for p in ps {
        for t in tubes {
        for w in wheres {
        g
        g
        g
        g.module_id = (g.module_id).map(|it| ModuleId(it.0 + antt_tree::rows::Block::NAMED));
        g.module_id = Some(ModuleId(self.next_module));
        g.module_id = Some(ModuleId::OF_THE_LINE);
        group
        Group {
        Group {
        group.ast.forget_what_was_dropped(roots, self.a_hosts);
        group.lent = false;
        group.lent = true;
        group.raw_synced();
        head: &RecordHead,
        head_parts: Vec<Span>,
        hint: &crate::names::Name,
        Identity(Default::default())
        Identity::new()
        if !here || n.at.0 < self.floor {
        if !self.clauses.is_empty() {
        if !self.clauses.is_empty() || self.sealing != Sealing::default() {
        if !self.modules.is_empty() {
        if !self.modules.is_empty() {
        if (self.entry.0.0[1].compare_exchange(0, line, Relaxed, Relaxed)).is_err() {
        if binds.is_empty() {
        if binds.is_empty() {
        if binds.iter().any(implicit) {
        if binds.len() < 2 {
        if candidates.is_empty() {
        if closing != Closing::Function && self.sealing != Sealing::default() {
        if components < 2 {
        if con == PatHead::Rest {
        if d > self.max_depth {
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        if dims.is_empty() {
        if id == ModuleId::OF_THE_LINE {
        if k < self.modules.iter().map(|it| it.2).sum() {
        if kind == BinderKind::Instance {
        if label && x.id.is_generated() {
        if let Some(m) = self.misuse {
        if let Some(opened) = self.field_opened.last_mut() {
        if let Some(public) = self.field_public.last_mut() {
        if let Some(Some(line)) = self.field_opened.last_mut()
        if let Tm::Head(Head::Local(x)) = self.ast.get(r) {
        if marks.any(|(opened, public)| opened.as_ref().is_some_and(|line| line.public) && !public)
        if n.of != self.own || n.at.0 as usize >= self.depth.len() {
        if n.of == self.own && (n.at.0 as usize) < self.depth.len() {
        if name.is_some() && contents.is_some() {
        if name.is_underscore() {
        if names.is_empty() {
        if names.is_empty() {
        if poisoned {
        if scrut.is_none() && !motives.is_empty() {
        if self.clauses.is_empty() {
        if self.clauses.is_empty() {
        if self.limited && depth > WHERE_DEPTH_LIMIT {
        if self.misuse.is_none() {
        if self.misuse.is_some() {
        if self.misuse.is_some() {
        if self.misuse.is_some() {
        if self.misuse.is_some() {
        if self.misuse.is_some() {
        if self.misuse.is_some() {
        if self.misuse.is_some() {
        if self.misuse.is_some() {
        if self.misuse.is_some() {
        if self.misuse.is_some() {
        if self.misuse.is_some() {
        if self.misuse.is_some() {
        if self.misuse.is_some() {
        if self.misuse.is_some() {
        if self.misuse.is_some() {
        if self.misuse.is_some() || self.sealing.unfolding.iter().any(|(_, had)| *had == g) {
        if self.next_module + 1 == self.end {
        if self.private || !self.fixities.is_empty() {
        if self.sealing.speaks_of_a_body() {
        if self.sealing.speaks_of_a_body() {
        if stray {
        if unfolding.is_empty() {
        if whole {
        instance,
        k: u32,
        kind: BinderKind,
        kind: BinderKind,
        kind: ScopedKind::Mutual(members.into_iter().map(Built::into_scoped).collect()),
        l.0.l
        label: crate::token::TokIx,
        label: NameRef<'t>,
        left: Vec<(ClauseLhs, Span)>,
        lent: (
        let ((mut body, mut depth), mut above) = (self.take(parts.body, at), Vec::new());
        let (a, b) = (*a.0, *b.0);
        let (a, b) = (*a.0, *b.0);
        let (a, da) = self.take(a, at);
        let (a, da) = self.take(a, at);
        let (a, da) = self.take(a, at);
        let (arg, da) = match arg {
        let (args, d) = self.take_all(args, at);
        let (b, db) = self.take(b, at);
        let (b, db) = self.take(b, at);
        let (b, db) = self.take(b, at);
        let (binders, _) = self.binders(params, at);
        let (body, _) = self.take(body, at);
        let (body, below) = self.take(body, at);
        let (body, d4) = self.take(parts.body, at);
        let (body, db) = self.take(parts.body, at);
        let (bs, d) = self.binders(binds, at);
        let (bs, d) = self.binders(binds, at);
        let (bs, d) = self.binders(binds, at);
        let (c, dc) = self.take(c, at);
        let (c, dc) = self.take(c, at);
        let (c, dc) = self.take(c, at);
        let (cap, d3) = self.take(parts.cap, at);
        let (cap, d4) = self.take(parts.cap, at);
        let (cod, dc) = self.take(cod, at);
        let (contents, below) = match contents {
        let (d, dd) = self.take(d, at);
        let (e, d) = self.take(e, at);
        let (e, d) = self.take(e, at);
        let (e, d) = self.take(e, at);
        let (e, d) = self.take(e, at);
        let (e, d) = self.take(e, at);
        let (e, d) = self.take(e, at);
        let (es, d) = self.take_all(es, at);
        let (f, df) = self.take(f, at);
        let (fields, below) = self.take_fields(fields, at);
        let (fields, below) = self.take_fields(fields, at);
        let (fields, field_fixities, field_public) = (
        let (first, end) = match nth {
        let (fs, d) = self.faces(faces, at);
        let (fs, d) = self.faces(faces, at);
        let (fs, d) = self.faces(faces, at);
        let (labels, ps) = pattern.apart();
        let (line, d3) = self.take(parts.line, at);
        let (line, d3) = self.take(parts.line, at);
        let (list, _) = self.take(list, at);
        let (motives, dm) = self.take_all(motives, at);
        let (mut binds, mut labels) = (Vec::with_capacity(fields.len()), Vec::new());
        let (mut body, mut depth) = self.take(body, at);
        let (name, clauses, private) = (name.tok(), Vec::new(), self.private);
        let (name_of_it, contents) = (None, None);
        let (names, values): (Vec<_>, _) = fields.into_iter().map(|(n, e)| (n.tok(), e)).unzip();
        let (of, d) = self.take(of, at);
        let (openee, _) = self.take(openee, at);
        let (openee, _) = self.take(openee, at);
        let (openee, _) = self.take(value, at);
        let (openee, _) = self.take(value, at);
        let (params, _) = self.binders(params, at);
        let (params, _) = self.binders(params, at);
        let (private, field_opened) = (self.private, std::mem::take(&mut self.field_opened));
        let (r, d1) = self.take(parts.from, at);
        let (r, d1) = self.take(parts.from, at);
        let (r, d1) = self.take(parts.from, at);
        let (s, d2) = self.take(parts.to, at);
        let (s, d2) = self.take(parts.to, at);
        let (s, d2) = self.take(parts.to, at);
        let (tm, d) = if self.misuse.is_some() {
        let (tubes, d4) = self.tubes(parts.tubes, at);
        let (tubes, d5) = self.tubes(parts.tubes, at);
        let (ty, _) = self.take(ty, at);
        let (ty, _) = self.take(ty, at);
        let (ty, _) = self.take(ty, at);
        let (ty, _) = self.take(ty, at);
        let (ty, _) = self.take(ty, at);
        let (ty, _) = self.take(ty, at);
        let (ty, _) = self.take(ty, at);
        let (ty, _) = self.take(ty, at);
        let (ty, dt) = self.take(ty, at);
        let (ty, dt) = self.take(ty, at);
        let (val, dv) = self.take(parts.value, at);
        let (values, below) = self.take_all(values, at);
        let (written, parts) = self.fields.into_iter().map(|(l, p)| (l.tok(), p.p)).unzip();
        let (written, ps) = fields.into_iter().map(|(l, p)| (l.tok(), p.p)).unzip();
        let [a, b, c, d] = parts;
        let [a, b, c] = parts;
        let [a, b, c] = parts;
        let at = refusal.span;
        let at = refusal.span;
        let at = self.place(&list);
        let at = self.place(&n);
        let at = self.place(&openee);
        let at = self.place(&openee);
        let at = self.place(&ty);
        let at = self.place(&ty);
        let at = self.place(&ty);
        let at = self.place(&ty);
        let at = self.place(&ty);
        let at = self.place(&ty);
        let at = self.place(&ty);
        let at = self.place(&value);
        let at = self.place(&value);
        let below = da.max(db).max(dc).max(dd);
        let below = da.max(db).max(dc);
        let below = da.max(db).max(dc);
        let body = *body.0;
        let body = self.refused(refusal);
        let clause = |(lhs, span): (ClauseLhs, Span)| {
        let clauses = left.into_iter().map(clause).collect();
        let clauses = std::mem::take(&mut self.clauses);
        let clauses = std::mem::take(&mut self.clauses);
        let cons = std::mem::take(&mut self.cons);
        let d = below.saturating_add(1);
        let d = self.deeper(below, at);
        let depth = self.deeper(a.0.depth.max(b.0.depth), at);
        let depth = self.deeper(a.0.depth.max(b.0.depth), at);
        let depth = self.deeper(a.0.depth.max(b.0.depth), at);
        let depth = self.deeper(body.0.depth, at);
        let depth = self.deeper(fields.iter().map(|f| f.1.depth).max().unwrap_or(0), at);
        let depth = self.deeper(l.0.depth, at);
        let depth = self.deeper(pats.iter().map(|p| p.depth).max().unwrap_or(0), at);
        let depth = self.deeper(pattern.depth(), at);
        let depth = self.deeper(ps.iter().map(|p| p.depth).max().unwrap_or(0), at);
        let depth = self.deeper(ps.iter().map(|p| p.depth).max().unwrap_or(0), at);
        let depth = self.where_depth.saturating_add(1);
        let depth = vec![0; ast.len()];
        let digits = match digits.trim_start_matches('0') {
        let earlier = Vec::from_iter((0..k).map(|j| Level::param(LevelParam(j), 0)));
        let entry = self.entry.clone();
        let entry = self.entry.clone();
        let entry = self.entry.clone();
        let field_binders = std::mem::take(&mut self.field_binders);
        let fields = fields.into_iter().map(|(x, ty)| (x.name, x, ty));
        let from = self.depth.len() as u32;
        let head = self.record_head(params, ty);
        let here = n.of == self.own && (n.at.0 as usize) < self.depth.len();
        let hole = Tm::Head(Head::Hole {
        let hollow = Group {
        let implicit = |b: &Bind<'t>| matches!(b, Bind::Named { kind, .. } if kind.is_implicit());
        let implicit = |it: &&LamBinder| matches!(it, LamBinder::Implicit { .. });
        let it = ast::DerivedFor {
        let kind = ScopedKind::Open {
        let kind = ScopedKind::Open {
        let kind = ScopedKind::Record(RecordDecl {
        let lead = if matches!(
        let lhs = match lhs {
        let line = levels.len() as u32 + 1;
        let line = self.field_opened.last_mut().and_then(Option::as_mut);
        let made = self.0.0[0].try_update(Relaxed, Relaxed, |made| Some(made.saturating_add(1)));
        let max_depth = if stack.is_limited() {
        let mut ast = Ast::default();
        let mut ast = self.ast.up_to(nodes as usize);
        let mut ast = self.ast.up_to(self.nodes() as usize);
        let mut below = 0;
        let mut below = 0;
        let mut below = 0;
        let mut below = 0;
        let mut below = 0;
        let mut below = 0;
        let mut below = 0;
        let mut below = 0;
        let mut binders = self.modules.iter().flat_map(|block| &block.1);
        let mut g = self.group(levels, &[]);
        let mut g = self.group(levels, &[]);
        let mut g = self.module_group(levels);
        let mut group = Scoped {
        let mut group = std::mem::replace(self, hollow);
        let mut made = self.let_(parts, at);
        let mut marks = self.field_opened.iter().zip(&self.field_public);
        let mut misuse = None;
        let mut mods = Vec::with_capacity(modules.len());
        let mut out = Vec::with_capacity(args.len());
        let mut out = Vec::with_capacity(cases.len());
        let mut out = Vec::with_capacity(es.len());
        let mut out = Vec::with_capacity(faces.len());
        let mut out = Vec::with_capacity(pats.len());
        let mut out = Vec::with_capacity(ps.len());
        let mut out = Vec::with_capacity(ps.len());
        let mut out = Vec::with_capacity(tubes.len());
        let mut out: Vec<Binder> = Vec::with_capacity(binds.len());
        let mut out: Vec<LamBinder> = Vec::with_capacity(binds.len());
        let mut part = Scoped {
        let mut poisoned = false;
        let mut poisoned = false;
        let mut poisoned = false;
        let mut where_ = Vec::with_capacity(wheres.len());
        let mut where_depth = self.where_depth;
        let n = names.given(name, by, anchor)?;
        let n = names.name(name, at)?;
        let n = names.underscore(at)?;
        let n = self.constructor_ref(all, at);
        let names = self.opened_names(&[], at);
        let names = self.opened_names(names, at);
        let names = self.opened_names(names, at);
        let names = std::mem::take(&mut self.to_open);
        let nlevels = self.levels.len() as u32;
        let nothing = self.record_lit(Vec::new(), at);
        let of = self.own.clone();
        let op = match op {
        let opens = |it: &LamBinder| !matches!(it, LamBinder::Typed { repeats: true, .. });
        let options = (options.into_iter())
        let p = match x.name.is_underscore() {
        let p = match x.name.is_underscore() {
        let pat = match parts.pat {
        let place = if self.at == Span::default() {
        let poisoned = a.0.poisoned || b.0.poisoned;
        let poisoned = fields.iter().any(|f| f.1.poisoned);
        let poisoned = pattern.fields.iter().any(|f| f.1.poisoned);
        let private = self.private;
        let private = self.private;
        let private = self.private;
        let private = self.private;
        let private = self.private;
        let private = self.private;
        let r = self.ast.push(at, tm);
        let r = self.ast.push(span, tm);
        let r = self.raw_ref(n);
        let record = record.into();
        let record = record.into();
        let RecordPattern { fields, rest } = pattern;
        let refused = ast.push(refusal.span, Tm::Refused(Box::new(refusal.clone())));
        let rest = false;
        let rest = self.rest;
        let roots = group.roots();
        let roots = part.roots();
        let scrut = match scrut {
        let set = self.global(set, at).at;
        let shape = u32::try_from(shape).unwrap_or(u32::MAX);
        let Some(id) = self.module_id else {
        let step = antt_text::show::Step::Let(self.id.packed(), parameters.0);
        let stray = (closing != Closing::Function && !self.clauses.is_empty())
        let tok = names.generated_binder(hint, by, anchor)?;
        let ty = match parts.ty {
        let ty = self.placeholder(at);
        let under: std::sync::Arc<[TokIx]> = under.iter().map(|field| field.tok()).collect();
        let unfolding = each_once(unfolding);
        let unfolding = std::mem::take(&mut self.sealing.unfolding);
        let what = match &self.kind {
        Level(Box::new(LevelParts { l, depth, poisoned }))
        Level::of(
        Level::of(ast::Level::Blank, 0, false)
        Level::of(ast::Level::Num(0), 0, true)
        Level::of(ast::Level::Num(n), 0, false)
        Level::of(ast::Level::Param(k), 0, false)
        Level::of(ast::Level::Plus(Box::new(l.0.l), n), depth, l.0.poisoned)
        levels: levels.iter().map(|n| n.tok()).collect(),
        line.expect("the last field is opened")
        loop {
        m.scoped().modules.iter().map(|(id, _, _)| *id).collect()
        made
        made.unwrap_or(u32::MAX).saturating_add(1)
        marker: Span,
        match &mut self.group.kind {
        match self.ast.get(call.at).clone() {
        match self.ast.get(n.at) {
        match self.misuse {
        Module {
        modules: Vec::new(),
        motives: Vec<Node>,
        mut self,
        mut self,
        mut self,
        mut self,
        mut self,
        mut self,
        mut self,
        mut self,
        mut self,
        n
        n.at
        n.of == self.own && from <= n.at.0 && (n.at.0 as usize) < self.depth.len()
        name: &crate::names::Name,
        name: &crate::names::Name,
        name: impl Into<Declaring<'t>>,
        name: impl Into<Declaring<'t>>,
        name: impl Into<Declaring<'t>>,
        name: impl Into<Declaring<'t>>,
        name: NameRef<'t>,
        name: NameRef<'t>,
        name: NameRef<'t>,
        name: TokIx,
        name: Var<'t>,
        name: Var<'t>,
        name_at: Span,
        name_at: Span,
        names
        names: &[Opened<'t>],
        names: &[Opened<'t>],
        names: &mut NameTable<'_, 't>,
        names: &mut NameTable<'_, 't>,
        names: &mut NameTable<'_, 't>,
        names: &mut NameTable<'_, 't>,
        names: Vec<(BinderId, String)>,
        Node {
        Node {
        Ok(Blank(Var::of(names, n)))
        Ok(group)
        Ok(Var {
        Ok(Var::of(names, n))
        Ok(Var::of(names, n))
        op: OpHead<'t>,
        Opened { field: name, name }
        opened: Vec::new(),
        openee: Node,
        openee: Node,
        options: Vec<(usize, u64)>,
        params: Vec<Bind<'t>>,
        params: Vec<Bind<'t>>,
        part
        part.ast.forget_what_was_dropped(roots, self.a_hosts);
        parts.body = Node { at: body, of };
        parts: Vec<Span>,
        Pat {
        Pat {
        Pat {
        Pat {
        Pat {
        Pat {
        Pat {
        PatHead::Con(cs) => ast::PatHead::Con(cs),
        PatHead::Def(g) => ast::PatHead::Def(g),
        PatHead::Rest => ast::PatHead::Rest,
        PatHead::Sibling(n) => ast::PatHead::Sibling(n.tok()),
        pats: Vec<ArgPat<'t>>,
        pattern.apart()
        private,
        r
        record: impl Into<Option<GlobalId>>,
        record: impl Into<Option<GlobalId>>,
        RecordHead { params, ty, at }
        RecordHead { params, ty, at }: RecordHead,
        RecordPattern { fields, rest }
        return Err(Misuse {
        return Err(Misuse {
        return Err(Misuse {
        return Err(Misuse {
        return Err(Misuse {
        return Err(Misuse {
        return Err(Misuse {
        return Err(Misuse {
        scrut: Option<Node>,
        sealing: Sealing::default(),
        self
        self.0
        self.0.1.get().cloned().unwrap_or_default()
        self.0.l.as_a_bound(&earlier).is_some()
        self.a_part(ast, kind)
        self.a_part(ast, ScopedKind::Function { name, ty, clauses })
        self.arguments(nothing, name)
        self.ast.bound_level(k, least.0.l);
        self.ast.len() as u32
        self.ast.made(from, by);
        self.ast.made_for_no_text(from as usize);
        self.ast.note(said);
        self.ast.read_for_a_host(term, names, lent);
        self.ast.set_instances_told(told);
        self.ast.stands_for_a_block(r, at);
        self.ast.truncate(from as usize);
        self.at.0
        self.bad(
        self.binders.iter().map(|b| b.name)
        self.built(
        self.built(
        self.built(
        self.built(
        self.built(
        self.built(
        self.built(
        self.built(kind, private)
        self.built(ScopedKind::Function { name, ty, clauses }, private)
        self.clause(Lhs::Alias, body, Vec::new(), at);
        self.clauses.clear();
        self.clauses.push(Clause {
        self.coercion(Coercion::Coe, parts, at)
        self.coercion(Coercion::Formal, parts, at)
        self.coercion(Coercion::Total, parts, at)
        self.cons.push(ConDecl {
        self.depth.push(0);
        self.depth.push(d);
        self.depth.resize(self.ast.len(), 0);
        self.depth.truncate(from as usize);
        self.derived_at(sort, which, (false, Default::default()), at)
        self.derived_at(sort, which, (true, Default::default()), at)
        self.faces(faces, at).0
        self.field_binders.push(name.tok());
        self.field_decl_as(name.name, name, ty, fixity);
        self.field_fixities.push(fixity);
        self.field_opened.push(None);
        self.field_public.push(true);
        self.fields.iter().map(|f| f.1.depth).max().unwrap_or(0)
        self.fields.push((label.tok(), ty));
        self.finish(
        self.finish(kind, private)
        self.finish(kind, true).map(|group| WhereFunction {
        self.fixities.push((name.tok(), f));
        self.group.fixities = fixities;
        self.hoisted.clear();
        self.hoisted.push((x, at));
        self.id
        self.id
        self.made_for_no_text(from);
        self.misuse.as_ref()
        self.misuse.is_some()
        self.misuse.take()
        self.name.tok()
        self.named(i, at);
        self.named(name, at);
        self.no_blank(label, at);
        self.no_blank(x.name, at);
        self.no_label(name, true, self.place(&ty));
        self.no_label(x, kind.is_implicit(), at);
        self.node(
        self.node(
        self.node(
        self.node(
        self.node(
        self.node(
        self.node(
        self.node(
        self.node(at, Tm::App(f, arg), df.max(da))
        self.node(at, Tm::Back(e), d)
        self.node(at, Tm::Cof(cof.0.c), cof.0.depth)
        self.node(at, Tm::Dim(d.0), 0)
        self.node(at, Tm::F, 0)
        self.node(at, Tm::Head(Head::Con(candidates)), 0)
        self.node(at, Tm::Head(Head::Derived(it.into())), 0)
        self.node(at, Tm::Head(Head::FromOutside(g)), 0)
        self.node(at, Tm::Head(Head::global(g)), 0)
        self.node(at, Tm::Head(Head::Global(g, passes)), 0)
        self.node(at, Tm::Head(Head::Local(x.id)), 0)
        self.node(at, Tm::Head(Head::Placeholder), 0)
        self.node(at, Tm::Head(Head::Sibling(member.into().0)), 0)
        self.node(at, Tm::Head(Head::Where(f.into().0)), 0)
        self.node(at, Tm::I, 0)
        self.node(at, Tm::InS(e), d)
        self.node(at, Tm::Let { pat, ty, val, body }, below.max(dv).max(db))
        self.node(at, Tm::Numeral(digits.into()), 0)
        self.node(at, Tm::Numeral(n.to_string().into()), 0)
        self.node(at, Tm::OutS(e), d)
        self.node(at, Tm::Pi(bs, cod), d.max(dc))
        self.node(at, Tm::Prf(cof.0.c), cof.0.depth)
        self.node(at, Tm::Proj(e, field.tok()), d)
        self.node(at, Tm::ProjN(e, k, crate::ast::Label(Some(label))), d)
        self.node(at, Tm::ProjN(e, k, crate::ast::Label::default()), d)
        self.node(at, Tm::RecordLit(fields), below)
        self.node(at, Tm::RecordUpdate(of, fields), below.max(d))
        self.node(at, Tm::RecTy(bs, labels), d)
        self.node(at, Tm::Refused(Box::new(refusal)), 0)
        self.node(at, Tm::Sub(ty, fs), d.max(dt))
        self.node(at, Tm::Sys(fs), d)
        self.node(at, Tm::Text(antt_text::quoted::write(text).into()), 0)
        self.node(at, Tm::Times(bs), d)
        self.node(at, Tm::Tuple(es), d)
        self.node(at, Tm::Type(level.0.l), level.0.depth)
        self.node(at, Tm::Unfold(unfolding, body), below)
        self.node(at, Tm::V([a, b, c, d]), below)
        self.node(at, Tm::Vin([a, b, c]), below)
        self.node(at, Tm::Vproj([a, b, c]), below)
        self.only(Closing::Data, at);
        self.only(Closing::Function, at);
        self.only(Closing::Function, at);
        self.only(Closing::Function, at);
        self.only(Closing::Function, at);
        self.only(Closing::Other, at);
        self.only(Closing::Other, at);
        self.only(Closing::Other, at);
        self.only(Closing::Other, at);
        self.only(Closing::Record, at);
        self.opened = opened;
        self.opens_under(&[], last);
        self.private = true;
        self.raw_door();
        self.raw_door();
        self.raw_door();
        self.record_type_as(fields.collect(), at)
        self.record_under(name, head)
        self.sealing = Sealing {
        self.sealing = Sealing {
        self.sealing.instance |= self.misuse.is_none();
        self.sealing.no_help |= self.misuse.is_none();
        self.sealing.opaque |= self.misuse.is_none();
        self.sealing.pattern
        self.sealing.pattern |= self.misuse.is_none();
        self.sealing.unfoldable |= self.misuse.is_none();
        self.sealing.unfolding.push((at, g));
        self.sound(cof.0.poisoned, at);
        self.sound(cof.0.poisoned, at);
        self.sound(l.0.poisoned, at);
        self.sound(least.0.poisoned, at);
        self.sound(level.0.poisoned, at);
        self.tactic_with(tactic, shape, name_at, args, Vec::new(), at)
        self.take(n, at).0
        self.take(n, at).0
        self.to_open.extend(names.iter().map(|n| OpenedName {
        self.two_or_more(es.len(), at);
        self.two_or_more(ps.len(), at);
        self.two_or_more(ps.len(), at);
        self.where_depth = where_depth;
        Self::labeled(label(field, false), p)
        Self::labeled(label(field, true), p)
        shape: usize,
        shape: usize,
        Some(binders.position(|b| b.name == Some(var.tok()))? as u32)
        Some(Cof::of(
        sort: GlobalId,
        std::mem::replace(&mut self.floor, floor)
        std::mem::take(&mut self.hoisted)
        std::sync::Arc::ptr_eq(&self.0, &other.0)
        std::sync::OnceLock<antt_text::copy::LevelBounds>,
        tactic: GlobalId,
        tactic: GlobalId,
        term: (u32, Span, bool),
        tok: name.tok(),
        TuplePattern {
        TuplePattern {
        TuplePattern {
        TuplePattern {
        ty: Node,
        ty: Node,
        ty: Node,
        ty: Node,
        ty: Node,
        ty: Node,
        ty: Node,
        unfolding: each_once(sealing.unfolding),
        use antt_terms::level::{Level, LevelParam};
        use std::sync::atomic::Ordering::Relaxed;
        use std::sync::atomic::Ordering::Relaxed;
        value: Node,
        value: Node,
        Var {
        Var {
        Var {
        Var {
        Var { name, id }
        WhereFunction {
        which: Derived,
        while let Tm::Lam(binders, under) = self.ast.get(body)
        whole: bool,
        write!(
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
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        })
        })
        })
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
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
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
    #[cfg(test)]
    #[cfg(test)]
    #[cfg(test)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    )
    ) -> (Vec<(crate::token::TokIx, TmRef)>, u32) {
    ) -> Node {
    ) -> Node {
    ) -> Node {
    ) -> Node {
    ) -> Node {
    ) -> Node {
    ) -> Node {
    ) -> Result<Blank<'t>, crate::names::NameRefused> {
    ) -> Result<Built<'t>, Misuse> {
    ) -> Result<Built<'t>, Misuse> {
    ) -> Result<Built<'t>, Misuse> {
    ) -> Result<Built<'t>, Misuse> {
    ) -> Result<Built<'t>, Misuse> {
    ) -> Result<Built<'t>, Misuse> {
    ) -> Result<Built<'t>, Misuse> {
    ) -> Result<Var<'t>, crate::names::NameRefused> {
    ) -> Result<Var<'t>, crate::names::NameRefused> {
    ) -> Result<Var<'t>, crate::names::NameRefused> {
    ) -> Result<WhereFunction<'t>, Misuse> {
    ) -> Result<WhereFunction<'t>, Misuse> {
    ) -> Scoped {
    ) -> Scoped {
    ) {
    ) {
    )>,
    // (the block is its members' entry's; one of no member is nobody's)
    // (This former, `lam`, `let_` and `tuple_tuple` are never inlined: a front end calls them
    // ---------------------------------------------------------------- formers that bind
    // ---------------------------------------------------------------- formers that bind nothing
    // ---------------------------------------------------------------- leaves
    // ---------------------------------------------------------------- levels, cofibrations
    // ---------------------------------------------------------------- patterns
    // ---------------------------------------------------------------- the group
    // from the function it descends a nested term in, whose frame is paid once per level.)
    ///
    ///
    ///
    ///     builder.group(&[level], &[&block]);
    ///     let (level, theirs) = (own.name(&x_name, at).unwrap(), other.name(&x_name, at).unwrap());
    ///     let (mut own, mut other) = (NameTable::new("x", a), NameTable::new("x", b));
    ///     let (mut own, other) = (NameTable::new("x", a), NameTable::new("x", b));
    ///     let block = header.module_header(Vec::new(), at).unwrap();
    ///     let header = RecordingSession::on_stack(stack).builder().module_group(&[theirs]);
    ///     let mut builder = RecordingSession::on_stack(stack).builder();
    ///     let name = own.name(&x_name, Span::new(0, 1)).unwrap();
    ///     Var::of(&other, name);
    /// #     assert!(builder.group(&[level], &[&block]).misuse().is_none());
    /// #     let (level, theirs) = (own.name(&x_name, at).unwrap(), other.name(&x_name, at).unwrap());
    /// #     let (mut own, mut other) = (NameTable::new("x", a), NameTable::new("x", b));
    /// #     let (mut own, other) = (NameTable::new("x", a), NameTable::new("x", b));
    /// #     let block = header.module_header(Vec::new(), at).unwrap();
    /// #     let mut builder = RecordingSession::on_stack(stack).builder();
    /// #     let name = own.name(&x_name, Span::new(0, 1)).unwrap();
    /// # branded(|a| branded(|b| {
    /// # branded(|a| branded(|b| {
    /// # let (at, stack) = (Span::new(0, 1), antt_terms::StackBudget::UNLIMITED);
    /// # let (at, stack) = (Span::new(0, 1), antt_terms::StackBudget::UNLIMITED);
    /// # let x_name = antt_elab::names::Name::atom("x").unwrap();
    /// # let x_name = antt_elab::names::Name::atom("x").unwrap();
    /// # let x_name = antt_elab::names::Name::atom("x").unwrap();
    /// # let x_name = antt_elab::names::Name::atom("x").unwrap();
    /// # use antt_elab::session::entry::testing::RecordingSession;
    /// # use antt_elab::session::entry::testing::RecordingSession;
    /// # use antt_elab::{build::Blank, names::{NameTable, branded}, span::Span};
    /// # use antt_elab::{build::Var, names::{NameTable, branded}, span::Span};
    /// # use antt_elab::{build::Var, names::{NameTable, branded}, span::Span};
    /// # use antt_elab::{names::{NameTable, branded}, span::Span};
    /// # use antt_elab::{names::{NameTable, branded}, span::Span};
    /// # use antt_elab::{names::{NameTable, branded}, span::Span};
    /// # }));
    /// # }));
    /// ([`crate::names::Origin::Generated`]): `hint` is
    /// ([`crate::plugin::Scope::generated`]), having the file's tokens and no [`NameTable`].
    /// ([`crate::plugin::Scope::group`]), and found this one in its place when the plug-in
    /// ([`crate::session::axioms_of`]). It stands by itself: no member of a `mutual` block, no `where`-bound function. A group
    /// ([`crate::session::entry::Entry::parameters_of`]), applied to `t̄`.
    /// ([`crate::token::Tokens::binder_id`]): what antt's own scope checker makes for a plug-in
    /// ([`NameTable::given`], then [`Var::of`]); `by` and `anchor` are as for [`Var::generated`].
    /// ([`NameTable::is_a_place`]).
    /// ([`NameTable::name`] takes nothing else); a named hole's name likewise goes without its `?`.
    /// (for a generated binder, a `NameRef` over its token: [`Var::name`] never hands it out)
    /// (No check reads the text there.) A use of a written `_` ([`Blank::var`]) is refused when the group is submitted: nothing can mention one.
    /// (tests) [`NameRef::of_any_table`].
    /// (tests) [`NameRef::of_any_table`].
    /// (tests) [`NameRef::of_any_table`].
    /// (tests) [`NameRef::of_any_table`].
    /// (tests) [`NameRef::of_any_table`]. Nothing is hoisted in the group that comes back.
    /// [`Ast::made_for_no_text`] of the nodes made since the group had `from`.
    /// [`Ast::note`] of the group's arena.
    /// [`Ast::read_for_a_host`]. What is `lent` to the term also serves the prints that stand in no such term.
    /// [`Builder::module_group`]; one made by [`Builder::group`] is refused): its parameters, which
    /// [`crate::plugin::Plugin::describe`], and [`Misuse::at`] is the use that it was called for
    /// [`Group::constructor_ref`] of a text's name, which may be the module's whole path.
    /// [`Group::derived`], meant as other modules see it, as [`Group::global_from_outside`] means an item: inside the `module _` blocks that `sort` was
    /// [`Group::finish`] for a closer that gives a [`Built`], which is its group's entry's.
    /// [`Group::global`] for an item of the module that this group belongs to, meant as other modules see it: inside the `module _` blocks
    /// [`Group::global`] of an item to which `passes` is given for the parameters of its module's `module` line, before any that are written.
    /// [`Group::numeral`] for a number that the host holds as an integer: the node that `numeral` makes of its decimal digits. Every `n` is accepted. For a number above
    /// [`Group::open_record`] for a value that is to be elaborated once and not at each use: besides the
    /// [`Group::open_record`] in the `where` block of a clause, to be given to [`Group::clause`] among the block's functions. The elaborator checks the value where it reads the block.
    /// [`Group::opens_under`]
    /// [`Group::raw_synced`] first if the arena was lent.
    /// [`Group::raw_take`] for a caller with no place of its own at hand: a misuse is said at the
    /// [`Group::set_abstract`]; on a function that unfolds everywhere already (neither that nor [`Group::unfold`] was
    /// [`Group::tactic`], for a call that gives options ([`crate::tactic::Opt`]): for each, in the order in which the call is to be written, which of the
    /// [`OpHead::Where`] and an opened field's name.)
    /// [`Scoped::opened`], which the scope checker reads off its text.
    /// [`Self::let_`], below the implicit and instance binders of the λs with which `b` begins, since they can't stand under a `let`. For the `let` of [`Var::gives`].
    /// [`Self::proj_n`], for antt's scope checker: the token `label` wrote `k`.
    /// [`WHERE_DEPTH_LIMIT`]. The one refusal that can be the front end's USER's doing
    /// `"…"`: the quoted text that spells `text`. Any text can be spelled (`antt_text::quoted::write`).
    /// `(a : A) × B × …`: flat, two components or more, the last a binder like the others, none
    /// `(e , e' , …)`: two components or more.
    /// `(e).f`. `field` is the name without its dot, minted at the place of the bare name
    /// `(e).k`
    /// `(p , q , …)` at an argument or field of a `×` type.
    /// `(p , q , …)` inside an irrefutable tuple pattern.
    /// `(x : A) … → B`
    /// `(x : A)` / `{x : A}` / `⦃x : A⦄`: never `Cof`
    /// `(x → h)`: a recursive field and its hypothesis.
    /// `(ī : 𝕀) → A [sys]`: the extension type.
    /// `(φ)`: a cofibration where a term stands.
    /// `0`
    /// `1`
    /// `?` / `?name` / `{! e !}`. A hole has a name or contents, and not both: no text writes that.
    /// `[φ]` standing as a type.
    /// `[φ]`: the binder is a proof of a cofibration
    /// `_`
    /// `_`
    /// `_` where a term stands.
    /// ```
    /// ```
    /// ```
    /// ```
    /// ```
    /// ```
    /// ```
    /// ```
    /// ```
    /// ```compile_fail,E0521
    /// ```compile_fail,E0521
    /// ```compile_fail,E0624
    /// `A [ φ ↦ u | … ]`: the cubical subtype.
    /// `A →`, an unnamed `×` component, `[φ] →`: binds nothing, is never `Implicit` or `Instance`, and is `Cof` only at a `[φ]`. `marker` is
    /// `anchor` is the place that messages about it point at, in the front end's text or a ticket. Refused unless `anchor` is such a place
    /// `antt info` it is a variable that cannot be written there, and it hides no written variable
    /// `at`: where its name stands.
    /// `call`, a call of a tactic, with `set` as the set that the tactic names for itself ([`crate::tactic::Tactic::its_own_set`]).
    /// `coe r s (i. A) a`
    /// `com r s (i. A) a [ φ ↦ j. u | … ]`
    /// `elim e with motives [ cases ]` (a function's clauses are sugar for one).
    /// `f = e`
    /// `f as x : A`: [`Group::field_decl`], with the variable that binds the field in the later fields' types apart from its label. The fixity is the label's.
    /// `f e`
    /// `f e`, `f {x = e}`, `f ⦃x = e⦄` or `f {ℓ, …}`: one argument at a time. Each call nests one level over its
    /// `f p̄ = e`: one pattern per argument place, and the places of `f`'s name parts. The head goes
    /// `fcoe r s (i. X p̄ ē) a`: between the indices of a data type (spec §4.8)
    /// `g` comes with where an error about it is reported, and is what [`Group::unfold`] takes. There is one at least; one that is given twice stands once, as a text names each once.
    /// `g`'s own or stands below it. `at`: where an error about it is reported, a place of the text. For the same groups
    /// `g`: a `pub use` without `unfoldable` clears it, and that rule binds only texts.) The session
    /// `Global`, with arguments for its module's `module` line ([`Group::global_at`])
    /// `hcom r s a [ φ ↦ j. u | … ]`
    /// `Implicit`.
    /// `in_s e`
    /// `let (p , q)`: the components of an irrefutable tuple pattern
    /// `let instance x`
    /// `let p : A = e in b`
    /// `let record { x = p ; y = q }`: each field's label as written, and its part
    /// `let x` (a name: antt's `let` takes no `_`)
    /// `mutual` block. A group that holds a misuse is left as it is.
    /// `Other`, and the former it is then given to refuses it.)
    /// `out_s e`
    /// `r = s`
    /// `record r { f = e ; … }`: the value `of`, with these fields given anew.
    /// `record { f : A ; g : B f }`: a record type with no name. Each field's name is its label, so it is written or given, and binds the field in
    /// `record { f = e ; … }`: each field's name as written, and its value.
    /// `record { f as x : A ; g as y : B x }`: [`Group::record_type`], each field with its label and, apart from it, the variable that binds the field in the types of the later ones.
    /// `record { x = p ; y = q }` at an argument or field of a record type: each field's label as written, and its part.
    /// `record { x = p ; y = q }` inside an irrefutable pattern: each field's label as written, and its part.
    /// `tcoe r s (i. X p̄) a`: along the parameters of a data type that has indices (spec §4.8)
    /// `Type ℓ`
    /// `t̄`. A name passes them by `Step::Terms` of the definition's id, in groups that stand in this group's blocks.
    /// `u128::MAX`, pass its digits to `numeral`.
    /// `unfold ḡ in e` (spec §4.15): `e` is elaborated with each `g` unfolded, and the whole equals `e` only where they unfold. Each
    /// `unfoldable` where it is declared. ([`crate::scope::Import::unfold`] can be false on a row even where a host may unfold
    /// `unfolding g` under the signature: the body of the function that this group declares, and not its type, is
    /// `V r A B e`: the parts in the order written.
    /// `vin r a b`: the parts in the order written.
    /// `vproj r v e`: the parts in the order written.
    /// `where` blocks in one another
    /// `where`-bound function is always private. A group that holds a misuse is not marked.
    /// `where`-bound functions in order. A `where`-bound function may mention (`where_ref`) only
    /// `x` is a name, not a written `_` (which has formers of its own: [`Blank`]).
    /// `x` may name a telescope's binder of the kind `kind`. An instance binder is no `_`, since its argument could not be given.
    /// `{x = e}`
    /// `{x = p}` (for the pun `{x}`, the field's occurrence is also the variable's).
    /// `{x}` or `{x = y}`: the implicit's name and the variable bound (the same occurrence for a pun)
    /// `{ℓ, …}`
    /// `λ ((p , q) : A)`: [`LamBind::Tuple`] with its type
    /// `λ (p , q)`: the components of an irrefutable tuple pattern
    /// `λ (record { x = p } : A)`: [`LamBind::Record`] with its type
    /// `λ (x : A)`
    /// `λ _`
    /// `λ b̄. body`: the binders left to right, the first outermost. Each binder, or group with one type, gets a node of its own, so that it can wait by itself.
    /// `λ record { x = p ; y = q }`: each field's label as written, and its part
    /// `λ x`
    /// `φ ∧ ψ`
    /// `φ ∨ ψ`
    /// `ℓ + n`. (Sum a written chain `ℓ + m + n` yourself, into one node: the chain is flat text
    /// `ℓ ⊔ ℓ'`
    /// `← e`: an entry of a tactic's list, taken the other way.
    /// `∀ i. φ`
    /// `⦃x = e⦄`
    /// `⦃x = p⦄` (and the pun `⦃x⦄`, as in [`ArgPat::named`]).
    /// `⦃x⦄` or `⦃x = y⦄`, likewise
    /// `𝔽`
    /// `𝔽`: the binder is a cofibration variable
    /// `𝕀`
    /// `𝕀`: the binder is an interval variable
    /// a `module _` block, a `where`-function or a member of a `mutual` block that a builder of
    /// a `where`-bound function of the clause it stands in
    /// A `where`-bound function of the clause this stands in, by the `NameRef` that declares it under
    /// a `where`-bound function's takes its clause's group's level names, the very same `NameRef`s
    /// A block whose names are another table's does not compile:
    /// A builder whose entry is its own, shared with no other builder. antt's own scope checker makes
    /// A call of a tactic ([`crate::tactic`]): the tactic's row, which of its shapes the call has, where its name stands (`at` if
    /// A cofibration variable.
    /// A cofibration, level or pattern a poisoned group made stands for nothing: placing it is a
    /// A constructor applied to patterns; `at` is where its name stands.
    /// a constructor of the group being built, by the occurrence that declares it
    /// A copy of the function `name : ty`, whose group had `nodes` when `ty` was made, with the left sides `left`. The clause at `at` has the block `where_`, and a refusal for
    /// A copy of the record with the fields so far, and one more, `last`, whose type is a refusal.
    /// A definition the elaborator derives for data sort `sort`.
    /// a definition, at one pattern for each of its explicit arguments: the pattern is what its call computes to
    /// A definition, sort, record or projection function already admitted. (Not a constructor: the
    /// A fixity for a name that the group declares or, as an `open`, brings: once, and by that `NameRef`. A field's goes to [`Group::field_decl`], and that of a name in a
    /// A group that is cut from this one.
    /// A level argument `{ℓ}`, for the operator resolver, which places the application.
    /// A level that is left to inference, as antt's text writes `_`. In a declaration's own sort it is the join of the levels of what the type holds.
    /// a member of the group being built, by the occurrence that declares it
    /// A member of this group that is not admitted yet (the function in its own clauses, a sibling
    /// a misuse too
    /// a misuse too
    /// a misuse too
    /// a misuse too
    /// a misuse too
    /// a misuse: an axiom has no body for them to speak of.
    /// A new binder named `name` that stands in no text but that text may cite by its spelling
    /// A new binder whose name stands in no text and that no text names
    /// A new group, with its level parameter names (the enclosing modules' first, in order, then
    /// A new node over children of the given greatest depth.
    /// A new occurrence of `name` at `at`, as a binder ([`NameTable::name`] then [`Var::of`]).
    /// A new owner's: equal to its own clones and to nothing else.
    /// A node made by a former, as the raw reference the operator resolver still takes (and the one
    /// a node made in another group
    /// A number by which a front end can keep a table of its nodes: two that it has made in one group have different numbers. A plug-in keeps such a table
    /// A number for the next arena that is made under this entry ([`Ast::tree`]), counted from 1: no other arena of the entry has it, whichever of
    /// A numeral.
    /// A pattern at an explicit argument place.
    /// a placeholder stands in for it).
    /// A plug-in cannot keep `x` in itself between calls of [`crate::plugin::Plugin::build`]: `build` is
    /// A raw reference into this group's arena as a node a former can take. Two calls with one
    /// a shape the scoped tree does not have (what is wrong, in words)
    /// a share of the identity of the group that it was made in
    /// A system standing alone: a partial element.
    /// A tuple, or a tuple pattern, has two components or more: `(e)` is `e` in brackets, and `()` is no text.
    /// A use of the variable `x`, at `at`: the place of the name as the front end's text has it.
    /// A variable known by its id alone (the replay test makes a use from the id the scope
    /// A variable. Given a written `_` ([`Blank::var`]), the same as [`Pat::anon`].
    /// A variable. Given a written `_` ([`Blank::var`]), the same as [`TuplePattern::anon`].
    /// A written `_` at `at`: the front end's text has a `_` there. This is the one way by which a front end comes by one. The name table's own function is
    /// admitted constructors so named (the session checks them as it does [`Group::constructor_ref`]'s)
    /// After [`Group::raw_ast`] was lent: the depth vector is the arena's length again.
    /// again with more definitions unfolded to find a line that cures it: its report has no `unfolding_help` and no note of it. Nor does it run it again
    /// against a type (antt's own text writes the two alike). For the number alone: [`Group::numeral`].
    /// all. `at` is the whole clause, left side and body (for a front end whose clauses do not
    /// an admitted definition (not a constructor: [`Group::global`])
    /// An interval expression where a term stands. `Dim::ZERO` and `Dim::ONE` are read as ends of the
    /// An interval variable.
    /// an opened name as an operator: the field (by its occurrence in the `open`'s list)
    /// An opened name where a term stands is this, of the opened value built again at the use.
    /// An operator application: its head, the place of each name part as written, and one argument
    /// an operator that is a local variable (a module parameter, a record field)
    /// An overloaded constructor name: every constructor so named in scope, in any order (the session checks that
    /// an overloaded constructor: every constructor so named in scope ([`Group::constructor_ref`])
    /// anchor may stand in each other's scope. No text names it: to a goal, a message or
    /// and not others of the same spelling ([`Group::clause`] compares them), and NO blocks (its
    /// and nothing older: a node of this group that it kept from an earlier use is not placed.
    /// and that this is `record`, if one is given. The list has at least one name; a failure is
    /// another ([`Module`]).
    /// another entry made (another [`crate::session::entry::Entry`], another module that a plug-in
    /// Anything but one or more ASCII digits is a misuse.
    /// anything else: a term variable
    /// argument, and again only where matching forces it; the session refuses any other. For a group closed by [`Group::function`], outside a `mutual` block, that is not abstract.
    /// As [`Builder::module_group`], for a named block, whose number says so ([`ModuleId::is_named`]).
    /// As [`Builder::module_group`], for the `module` line: the block to whose parameters a `use` line gives arguments. It has a number of its own. An entry has at most one, however many modules it
    /// as [`Group::set_abstract`]. A definition that the line has already is not added again: a text names each once. Nothing is added to a group that holds a misuse.
    /// asks, and hoists it again after taking its own.
    /// before deciding which former takes it.
    /// blank. Call it in rising order of `k`.
    /// block that a builder of another entry made is a misuse, and nothing of it is copied.
    /// block, call it on each member that is private, or pass `private` to [`mutual`] for them all. A
    /// body is given each enclosing block), and the block is given its NUMBER at this call.
    /// branded(|a| assert!(Blank::at(&mut NameTable::new("_", a), Span::new(0, 1)).is_ok()));
    /// branded(|a| branded(|b| {
    /// branded(|a| branded(|b| {
    /// branded(|a| NameTable::new("_", a).underscore(Span::new(0, 1)).is_ok());
    /// builds into the group share it. One that asks for a term inside another's takes the list before it
    /// built again there ([`Group::proj`], [`OpHead::ProjOf`]).
    /// by `&mut` shows afterward whether the group in place is still the one that was lent.
    /// called) the session that admits the group refuses it. A group that holds a misuse is left as it is.
    /// called, as its fault, and the misuse comes off once no plug-in is at work in the group any
    /// check, the group admits `value` as a private definition `name`, with the type that it synthesizes, closed over the
    /// checker wrote; `name` is not read for a use).
    /// checker's own builder has it, where no depth is ever compared, and for a group that a front end
    /// clause's group lists them); a module header's is made by [`Builder::module_group`]. The groups of one block are submitted one after
    /// Close the group as `unfolding K = (f, g)`, over what [`Group::unfold`] was given: whoever can name `K` may unfold all of that by it. It is no term.
    /// Close the group as a `ruleset S = L`: nothing is admitted; the session reads the members off `list`, which is
    /// Close the group as a `where`-bound function of a clause, to be given to [`Group::clause`].
    /// Close the group as a data declaration: its name, parameters, the type after the colon, and
    /// Close the group as a function: its signature's name and type, and the clauses given so far.
    /// Close the group as a record declaration.
    /// Close the group as an `open t use {…}`: nothing is admitted; the session checks that the value is of a record type which has the fields,
    /// Close the group as an AXIOM (in antt's own text `axiom name : ty`): a name and its type, with no clause.
    /// Close the group as the header of a `module _` block (a group made by
    /// closer is given ([`Group::open_record`], [`Group::open_value`]).
    /// closers hold whoever calls them meanwhile, a plug-in say, to the bounds that they hold the front
    /// Closes the group as the definition `name` that lists what `use (M t̄)` gives to `M`. `value`: the definition that takes `M`'s parameters ([`crate::session::entry::Entry::parameters_of`]), applied to
    /// Closes the group as the definition that takes the parameters of the module's line ([`Builder::module_line`]), under which the group stands, so that other modules can give it terms. `name` is generated
    /// cofibration or pattern in them: call it with blocks only where there is stack for that. A
    /// constructor too.)
    /// declared in it takes their level parameters and parameters as arguments. Outside those blocks the two elaborate alike; write [`Group::derived`] there.
    /// declared record. The field must be public if `public` is said. With no field given yet, nothing happens.
    /// does not close it. (A misuse that it holds already stays in the place of this one.)
    /// does.
    /// Each call gives another binder, whatever the hint and the anchor: two of one hint at one
    /// each is a constructor's row, and that no two are of one data type; the elaborator picks by the
    /// elaborated with `g` unfolded. `g` is a definition (one that unfolds everywhere already is idle here, and no error; so is an axiom, even another module's, which a text may not name here) that a text
    /// elsewhere it cannot be named, and no value of the record can be made. In antt's own text that is a field
    /// end to. [`Group::returned`] undoes it.
    /// every group of the block's body is then given ([`Builder::group`]), and how many level
    /// everywhere if `public`. In antt's own text that is `open f use *` or `pub open f use *` under the field. antt refuses the record unless the field's type is a
    /// expected the elaborator refuses it (`TypeMismatch`). For an end of the interval: [`Group::dim`].
    /// expected where it stands. It is always a number, `"0"` and `"1"` too: where a dimension is
    /// field's `open` list to [`Group::listed_name_has`]. The session refuses any other. Nothing is added to a group that holds a misuse.
    /// fills, another recording session)
    /// fixity the body declared for it, if any. Nothing is added to a group that holds a misuse,
    /// for one call: antt's scope checker drops the nodes of a function whose clause it refuses, and their numbers are given out again.
    /// For the same groups as [`Group::set_abstract`]. A group that holds a misuse is left as it is.
    /// From now on place no node with a number below `floor`; returns what the floor was. While a
    /// from the hint `module`.
    /// function is unfolded in its own module and the modules below it alone. For the same groups as
    /// function unfolds everywhere unless this is called.) For a group closed by [`Group::function`], outside a
    /// function, so `f e₁ … eₙ` is n levels deep (as in antt's own tree); a run of projections
    /// given the level names the header itself declares and NO enclosing blocks (every group of the
    /// gives: read BEFORE the node is moved into its binder. (A node of another group answers
    /// group's `module _` blocks like any definition. It unfolds everywhere. Each opened name is then a projection of
    /// has lent to the scope checker, which probes the stack itself as it descends the text.
    /// header, the same for every clause (nothing reads them but the session's check that they are
    /// holds, and a group lists it first. The module takes these levels from this call on, whether or not a group comes to stand under the line.
    /// how deep `where` blocks nest in it, itself included
    /// how deep `where` blocks nest under this group's clauses
    /// How many level parameters the entry's `module` line has, if a builder has begun it.
    /// How many nodes the group has, and [`Ast::made`] of those made since it had `from`.
    /// If `label` is true, `x`'s name is also a label, found by its spelling (`.f`, `{x = e}`) in a
    /// implicit binder, which text finds by their spelling ([`MisuseKind::WrongShape`]).
    /// in as places, never as a node: in antt's own files they are where this clause writes the
    /// in it. What is written through the raw doors is not counted as nesting: the parser and the
    /// in this group's place might unfold: one of the same module or of a module above it, or one that is marked
    /// including a misuse that this call finds.
    /// interval where a dimension is expected, and as the numbers 0 and 1 where a term is checked
    /// is reported
    /// it ends in `..`
    /// it is read back). Call [`Group::raw_synced`] after anything that may have pushed.
    /// it stands in no text), and an argument for each place of the shape that is no word, in order. An argument at a list's
    /// Its id in the scoped tree.
    /// Its names are private to the module and the modules below it. (In antt's own text that is a declaration
    /// Its number, and how many levels and terms it binds.
    /// its own; none may be `+` or `⊔`, the signs of level expressions: [`crate::session::entry::Entry::submit`]
    /// its right side. For each other right side stands a hole of no width, which leaves no goal.
    /// its stack allows ([`DEPTH_BYTES`]), or `where` blocks in one another past
    /// its written `_`) in the file's own token stream and `site` its place, which is its identity.
    /// later one has none: its every `module _` block is a misuse.
    /// Leave the variable `x` with the group for whoever will bind it, with a place of the caller's choosing.
    /// let header = builder.module_group(&[level]);
    /// level of a nested term.
    /// likewise.
    /// made by a group that already held a misuse: it stands for nothing, and placing it anywhere is
    /// made by a group that already held a misuse: it stands for nothing, and placing it anywhere is
    /// made by a group that already held a misuse: it stands for nothing, and placing it anywhere is
    /// made by a group that already held a misuse: it stands for nothing, and placing it anywhere is
    /// made by a group that already held a misuse: it stands for nothing, and placing it anywhere is
    /// Make its group with no module blocks: the group of the clause it stands in lists them.
    /// Marked `instance`: what this group declares may fill an omitted `⦃x⦄`. For a function, an axiom, a member of a `mutual` block or a `where`-bound function.
    /// Marked `pattern`: the name of the function that this group declares may head a pattern. Its call must compute to constructors and tuples that hold each explicit
    /// Marked `unfoldable`: whoever can name the function that this group declares may unfold it. Without this, an abstract
    /// means nothing in this arena, and `take` refuses it next).
    /// misuse here too (it belongs to no group, so it can reach a clean one).
    /// misuse otherwise, which the group's public closer returns).
    /// misuse's place. From inside the block a name that the block declares is mentioned WITHOUT
    /// misuse, including a misuse that this call finds: neither the clause nor its `where`-bound functions.
    /// more (`Scoper::syntax_use`). A host then goes on with its group. The scope checker lets its group go. The group has
    /// name; a front end whose clauses do not repeat the head gives the places in the function's
    /// Names of an `open`'s list that stand in groups: in `f.{g.{x}}`, `x` is under `f` and `g`. They come in the order of the calls, before the names that the
    /// nested deeper than the checker can follow: terms, patterns, cofibrations or levels past what
    /// No advice is wanted. If the function that this group declares is refused, antt does not run it
    /// no constructor: a later case of an `elim`, with one pattern, a variable or a blank, for what the cases above it leave
    /// no node with a lower number is placed ([`Group::raise_floor`]); 0 except while a plug-in is at work
    /// node's own place. Never inlined: it is reached from functions whose frame is paid once per
    /// not marked `pub`. With no field given yet, nothing happens.
    /// NOT marked `pub`; here, where a group is data, a group is public unless this is called.) For a `mutual`
    /// not public, so that nothing is DECLARED by a `_`:
    /// occurrence that declares it. Every mention is made from the SAME `NameRef`, the declaring
    /// occurrence's: a mention binds nothing, and the elaborator finds the member by that
    /// occurrence. (Likewise [`Group::where_ref`], [`PatHead::Sibling`], [`OpHead::Sibling`],
    /// of a mutual block, a sort or an earlier constructor in a constructor's type), by the
    /// Of an `open` line: its list.
    /// Of an `open` line: the fixities that its names have got.
    /// of the same spelling. A tactic under it does take it as a hypothesis. It cannot be a record's field or an
    /// One clause of the function this group declares, after the ones before it; its
    /// One constructor line of the data declaration this group declares: several names sharing one
    /// one entry or a tuple of two entries or more, each a top-level name, perhaps under the marker `←` ([`Group::back`]).
    /// One field of the record this group declares (its type binds the earlier fields), with the
    /// one for each text that it reads, and the crate's tests make them.
    /// One level more than `below`, refused past the limit.
    /// one past the last block number that it may give
    /// overwrite the scope checker makes). It goes through the public formers' own check that the node is this group's (a
    /// own stretch, since its errors are reported there. Nothing is added to a group that holds a
    /// parameters it declares: the level names this group was made with. `at` is where the header stands, for a
    /// per hole of its pattern, left to right (`None` for a hole a section leaves open).
    /// per node of `ast`, how deep it nests
    /// place is one entry or a [`Group::tuple`] of two entries or more, each perhaps a [`Group::back`]. (The session checks that the row is a
    /// places, [`NameTable::is_a_place`], and the key of the group's record, which holds where a host put each thing)
    /// plug-in builds the term for one use of its syntax, it places what was made since it was called
    /// projected from the opened value, which is built again at this use, every node of it at
    /// Push a node as the scope checker made it. (Its depth is not computed, and is written as 0: the
    /// Put back what [`Group::lent`] took.
    /// raw doors, and leave a hollow one, which is another group: no node of the lent one is placed
    /// reference give two nodes: "placed once" is not checked across this door. Call
    /// Refused if it is private or has a fixity. Its types may name the levels of this block and of those around it.
    /// rejects such a group) and the enclosing `module _` blocks, outermost first. Two groups are made otherwise:
    /// repeat the head, from the clause's first pattern to the end of its body): each clause its
    /// reported under the first. Each opened name is then resolved at each use as a projection of the opened value,
    /// restriction itself: each face's binders are recorded and its body taken, as [`Group::sys`]
    /// returned. It is the plug-in's bug and not the front end's. `plugin` is that plug-in's
    /// scope checker probe the stack themselves as they descend the text. The group's formers and
    /// scope checker's in-place writes (one overwrite; a transient pattern's payload moved out when
    /// session checks it is below the group's level names.
    /// session refuses a group that mentions one so. [`Group::constructor_ref`] is for those, a path
    /// stands is the projection itself: [`Group::proj`] of the rebuilt value.)
    /// table the call does not compile.
    /// tactic's options it is, counted from 0, and the number. (The session checks that the tactic has each, and that none is given twice.)
    /// tactic's, that it has the shape, and that the arguments are as many as the shape takes.)
    /// Take the group out of `self` to lend it to antt's scope checker, which writes through the
    /// Take what [`Group::hoist`] was given since the last call of this, in that order. What nobody has
    /// taken nothing since it held the misuse.
    /// taken when the group is closed is dropped. The list is the group's: the host and every plug-in that
    /// terms, patterns, cofibrations or levels
    /// Text that the scope checker refused, to stand as a probe's contents ([`Tm::Refused`]).
    /// that admits the group refuses any other. A plug-in's group is also held to what it may cite: `g` is `pub`, or the group's module is
    /// that can be longer than any stack, and antt's scope checker folds it the same way.)
    /// that clause.
    /// that definition ([`Group::global`], with the id that the group's submission gives for `name`).
    /// that it was declared in it takes their level parameters and parameters as arguments, where [`Group::global`] stands for the item at the blocks' own
    /// that was given a clause, or on which [`Group::set_abstract`], [`Group::set_unfoldable`] or [`Group::unfold`] was called, is
    /// The `_` a binder of antt's own scope checker is: `x` was made by [`Var::of_tok`] from a
    /// The `_` a token of antt's own lexer is (the replay test).
    /// The `module _` blocks that the group was begun in, outermost first, if a builder of `entry` made it.
    /// The `nth` builder of `entry`, counted from 0, for groups that will be checked on a thread with
    /// The `open` line under the last field so far.
    /// the `y` of `(x y : A)`: it shares the type of the binder before it
    /// the `y` of `λ (x y : A)`
    /// the `→` of `A →` (also of `[φ] →`), the `[` of a `[φ]` in a telescope, and for a `×` component the `×` after it,
    /// The arena itself, for the operator resolver (which is lent it for a whole sequence) and the
    /// The arena, to read what was built.
    /// The binder it is, for [`Bind::Named`], which takes a name or a `_` (`(_ : A) → B`).
    /// The block's number ([`Builder::module_group`] gave it).
    /// the block's number, for a group begun as a module header ([`Builder::module_group`])
    /// The blocks' telescopes are copied into the group, by a recursion as deep as the deepest level,
    /// The bounds on those; empty until the line's header is closed.
    /// the builder has no number left for a `module _` block: a limit of antt's
    /// The clauses so far are dropped, with their nodes, which are those since the group had `from`. The scope checker's refusal of one is the function's body.
    /// the constructor lines given so far.
    /// the entry that made it
    /// The entry that made it.
    /// the entry whose builder made it
    /// The entry whose builder made it.
    /// the entry whose builder made its group
    /// the entry whose builder made its header's group
    /// the entry's builders made that. (The 2³²nd arena and all after it share the last number.)
    /// The faces of a restriction `A [ φ ↦ u | … ]`, for the operator resolver, which places the
    /// The field given last ([`Group::field_decl`]) is private to the record's module and the modules below it:
    /// The field given last, `f`, is opened: where the record has no field `x`, `r.x` means `r.f.x`, in the record's module and the modules below it, and
    /// the field's name in its record
    /// The fields of a record's pattern as the tree holds them: the labels, and the parts.
    /// The first half of [`Group::record`].
    /// The first misuse, if any.
    /// The first misuse, taken off the group: what a plug-in did to the group is reported where it was
    /// The function that this group declares is ABSTRACT (spec §4.14): it equals its body only where a declaration
    /// The group of a `module _` block's HEADER, to be closed by [`Group::module_header`]: it is
    /// The group's level names as it was begun with them.
    /// The k-th level parameter in scope (the enclosing modules' first, then the group's); the
    /// the last component taking the `×` before it; it is only where an error about this binder
    /// The level parameter number `k`, one of the group's own, is at least `least`, as in `{h ≥ ℓ + 1}`: it means its join with `least`. `least` names earlier parameters alone, and has no
    /// The list of an `open` as the scoped tree holds it, with `last` at its end.
    /// The name `name`, which the list of the field opened last brings, has a fixity of its own, which goes with it to whoever opens the record. If that list has no such name, nothing happens.
    /// the name that the field gets where the `open` stands: the same occurrence where there is no `as`
    /// The names given to [`Group::opens_under`] since the last such call are the line's list, `open f use {…}`: then those alone come through.
    /// The node `r` as a cofibration, if it is one or is a variable. The node is not to be placed afterward.
    /// The numeral written with the decimal `digits` (leading zeros are dropped), read by the type
    /// The occurrence it was made from; `None` for a generated binder, which has none, and for a written `_`, which names nothing.
    /// the ones before it in `wheres`, and itself as a `sibling`; the clause's body may mention them
    /// The parts a closer does not take must not have been given.
    /// the place of the use, as antt's scope checker places them. (An opened name where a TERM
    /// The plug-in that describes itself as `plugin` left this group in the place of the one that it
    /// The raw doors compute no depth. So they are for a group under the unlimited budget, as the scope
    /// The reference a node will be placed as, without placing it: to read the node in the arena
    /// The reference a placed node becomes, with its depth (a node of another group is a misuse;
    /// The second half of [`Group::record`].
    /// The session that admits the group checks the type as it checks any signature, and admits the name by it alone. Nothing
    /// The tokens that name its parameters, in the parameters' order; `None` for a parameter without a name.
    /// the types of the later fields. With no field it is the unit type. The labels `0`, `1`, … are said by [`Group::times`].
    /// The variable a binder of antt's own scope checker is: `tok` is the binder's name token (or
    /// The variable bound by the occurrence `name` of its name. (For a written `_`: [`Blank::at`].) `names` is the table that `name` was minted in: with another
    /// the variable of [`Var::gives`], which is used in no other way
    /// The variable whose name is the token `tok`, which stands in no text and has the id `id`
    /// these parameters, at a recursive call too: antt gives them itself (docs/elaborator/s4 §4.12).
    /// this is not the group that the front end made: antt lent that one to a plug-in
    /// this stack budget. An unlimited budget bounds nothing. The first 128 have block numbers. A
    /// to add advice to the refusal of a tactic that found no proof or met a bound of its own, unless one is of an `rw` that found no occurrence of its endpoint. The verdict and the errors' codes are the same. Use it for a group that no author edits: the runs can cost more than the refusal itself.
    /// type checked against).
    /// type, where binders have no id. So it must be written or given.
    /// type. Nothing is added to a group that holds a misuse, including a misuse that this call finds.
    /// unfolds it. (In antt's own text that is every definition NOT marked `abbrev`; here, where a group is data, a
    /// unfolds it. Its report has the status `axiom`, the run's verdict is at best `accepted:with-axioms`, and the run lists it
    /// Var::of(&own, name);
    /// variables. Outside those blocks the two elaborate alike; write [`Group::global`] there, which a tactic's list also knows.
    /// vector is kept the arena's length.)
    /// was lent for the use at `at`: it holds a misuse from now on, so that a host that is handed it
    /// what [`Group::hoist`] was given and [`Group::hoisted`] has not taken
    /// What [`Self::coe`], [`Self::fcoe`] and [`Self::tcoe`] make, by its `kind`.
    /// What `use M t̄` gives, for terms that name a group's variables. The variable is bound around each use by a `let` ([`LetBind::Arguments`], [`Group::let_below_implicits`]), whose value is `parameters`, the definition that takes `M`'s
    /// What a cofibration former gives once its group holds a misuse: it stands for nothing.
    /// What a level former gives once its group holds a misuse: it stands for nothing.
    /// What a pattern former gives once the group holds a misuse: nothing is nested further.
    /// what antt shows for it, `by` names who made it (a noun phrase: "Rattle's plug-in"), and
    /// What tells it from every other group. A share that is kept over a call that is lent the group
    /// what tells it from every other group: each of its nodes holds a share
    /// Where `n` stands in the front end's text (nowhere, for a node of another group: its number
    /// where the constructor's name stands
    /// Whether [`Group::set_pattern`] has marked it.
    /// Whether `n` is a node of this group, made since it had `from` nodes.
    /// whether a front end builds with it
    /// Whether a node is `𝕀`, `𝔽` or a `[φ]`, the three types that decide what kind of binder it
    /// Whether an `open` line under one of the fields so far lists a name of which `is` holds.
    /// whether antt's scope checker has it on loan from a front end ([`Group::lent`])
    /// Whether it is called must go by the module's identity alone, since a refusal can be kept under that.
    /// Whether it may be the bound of the parameter number `k` ([`Group::level_at_least`]).
    /// whether its builder's stack budget is a limited one (the `where` cap holds only then)
    /// whether the stack budget it was made with is a limited one
    /// Which parameter of the blocks around the group `var` is, from the first of the outermost.
    /// With a block of the same builder and table it does:
    /// With its own it does:
    /// written `_` token.
    /// written for every `'t`, so `&self` can hold nothing that has `'t` in its type.
    /// }));
    /// }));
    a_hosts: bool,
    a_hosts: bool,
    Again { name: Var<'t> },
    Alias,
    AnnotatedRecord(RecordPattern<'t>, Node),
    AnnotatedTuple(Vec<TuplePattern<'t>>, Node),
    Anon(Blank<'t>),
    ArgLabel {
    Arguments(Var<'t>),
    ast: Ast,
    at: Span,
    at: TmRef,
    binders: Vec<Binder>,
    block.sealing = Sealing {
    c: ast::Cof,
    Clause, ClauseLhs, ConDecl, DataDecl, ModuleId, OpenedName, RecordDecl, Scoped, ScopedKind,
    clauses: Vec<Clause>,
    Cofibrations,
    Con(Vec<GlobalId>),
    Con(Vec<GlobalId>),
    cons: Vec<ConDecl>,
    Data,
    Def(GlobalId),
    depth: u32,
    depth: u32,
    depth: u32,
    depth: u32,
    depth: u32,
    depth: u32,
    depth: Vec<u32>,
    Domain {
    end: u32,
    entry: Identity,
    entry: Identity,
    entry: Identity,
    entry: Identity,
    Explicit(Node),
    field_binders: Vec<TokIx>,
    field_fixities: Vec<Option<Fixity>>,
    field_opened: Vec<Option<crate::scope::FieldLine>>,
    field_public: Vec<bool>,
    fields: Vec<(TokIx, TmRef)>,
    fixities: Vec<(TokIx, Fixity)>,
    floor: u32,
    fn a_part(&self, ast: Ast, kind: ScopedKind) -> Scoped {
    fn apart(self) -> (Labels, Vec<TuplePat>) {
    fn bad(&mut self, kind: MisuseKind, at: Span) {
    fn binders(&mut self, binds: Vec<Bind<'t>>, at: Span) -> (Vec<Binder>, u32) {
    fn built(self, kind: ScopedKind, private: bool) -> Result<Built<'t>, Misuse> {
    fn deeper(&mut self, below: u32, at: Span) -> u32 {
    fn default() -> Identity {
    fn depth(&self) -> u32 {
    fn eq(&self, other: &Identity) -> bool {
    fn faces(&mut self, faces: Vec<Face<'t>>, at: Span) -> (Vec<ast::Face>, u32) {
    fn finish(self, kind: ScopedKind, private: bool) -> Result<Scoped, Misuse> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn from(fields: Vec<(NameRef<'t>, P)>) -> RecordPattern<'t, P> {
    fn from(n: GeneratedRef<'t>) -> Declaring<'t> {
    fn from(n: NameRef<'t>) -> Declaring<'t> {
    fn from(name: NameRef<'t>) -> Opened<'t> {
    fn labeled(label: ArgLabel, p: Pat<'t>) -> ArgPat<'t> {
    fn labeled_parts(&mut self, pattern: RecordPattern<'t>, at: Span) -> (Labels, Vec<TuplePat>) {
    fn named(&mut self, x: Var<'t>, at: Span) {
    fn names_a_binder(&mut self, x: Var<'t>, kind: BinderKind, at: Span) {
    fn next_arena(&self) -> u32 {
    fn no_blank(&mut self, name: NameRef<'t>, at: Span) {
    fn no_label(&mut self, x: Var<'t>, label: bool, at: Span) {
    fn node(&mut self, at: Span, tm: Tm, below: u32) -> Node {
    fn nothing() -> Cof<'t> {
    fn nothing() -> Level {
    fn nothing() -> Pat<'t> {
    fn of(c: ast::Cof, depth: u32, poisoned: bool) -> Cof<'t> {
    fn of(l: ast::Level, depth: u32, poisoned: bool) -> Level {
    fn only(&mut self, closing: Closing, at: Span) {
    fn opened_names(&mut self, last: &[Opened<'t>], at: Span) -> Vec<OpenedName> {
    fn place(&self, n: &Node) -> Span {
    fn raw_door(&self) {
    fn sound(&mut self, poisoned: bool, at: Span) {
    fn take(&mut self, n: Node, at: Span) -> (TmRef, u32) {
    fn take_all(&mut self, es: Vec<Node>, at: Span) -> (Vec<TmRef>, u32) {
    fn take_fields(
    fn tubes(&mut self, tubes: Vec<Tube<'t>>, at: Span) -> (Vec<ast::Tube>, u32) {
    fn two_or_more(&mut self, components: usize, at: Span) {
    Function,
    Global(GlobalId),
    GlobalAt(GlobalId, ast::Passes),
    group: Scoped,
    Head, Labels, LamBinder, LetPat, Tm, TmRef, TuplePat,
    hoisted: Vec<(Var<'t>, Span)>,
    id: BinderId,
    id: ModuleId,
    if (members.iter()).any(|m| m.scoped().sealing.speaks_of_a_body()) {
    if (members.iter()).any(|m| matches!(m.scoped().kind, ScopedKind::Mutual(_))) {
    if let Some(first) = members.first()
    if members.iter().any(|m| m.entry() != entry.as_ref()) {
    if members.iter().any(|m| m.scoped().ast.derives_nothing()) {
    if members.iter().any(|m| m.scoped().sealing.axiom) {
    if sealing != Sealing::default() && !members.iter().all(functions) {
    if sealing.axiom || sealing.instance || sealing.bundle {
    Implicit { field: NameRef<'t>, name: Var<'t> },
    Instance { field: NameRef<'t>, name: Var<'t> },
    Instance(NameRef<'t>, Node),
    Instance(Var<'t>),
    Interval,
    l: ast::Level,
    LeftByPlugin { plugin: Box<str> },
    lent: bool,
    let block = Scoped {
    let blocks = |m: &Built<'t>| -> Vec<ModuleId> {
    let entry = members.first().and_then(Built::entry).cloned();
    let entry = members.first().and_then(Built::entry).cloned();
    let functions = |m: &Built<'t>| matches!(m.scoped().kind, ScopedKind::Function { .. });
    let mut block = mutual(levels, members, private)?.into_scoped();
    let mut had = crate::hash::Set::new();
    Levels(Vec<Level>),
    levels: &[NameRef<'t>],
    levels: &[NameRef<'t>],
    levels: Vec<TokIx>,
    limited: bool,
    limited: bool,
    Local(Var<'t>),
    match h {
    max_depth: u32,
    max_depth: u32,
    members: Vec<Built<'t>>,
    members: Vec<Built<'t>>,
    misuse: Option<Misuse>,
    module_id: Option<ModuleId>,
    modules: Vec<(ModuleId, Vec<Binder>, u32)>,
    Name(Var<'t>),
    Name(Var<'t>),
    name: NameRef<'t>,
    Named {
    Named(NameRef<'t>, Node),
    next_module: u32,
    nlevels: u32,
    NoNumberLeft,
    of: Identity,
    Ok(Built::from_builder(block, entry))
    Ok(Built::from_builder(block, entry))
    opened: Vec<crate::scope::OpenedHere>,
    Other,
    Other,
    OtherEntry,
    OtherGroup,
    own: Identity,
    p: ast::ArgPat,
    p: ast::Pat,
    p: TuplePat,
    panic!(
    params: Vec<Binder>,
    Patterns {
    poisoned: bool,
    poisoned: bool,
    poisoned: bool,
    poisoned: bool,
    poisoned: bool,
    Prf,
    private: bool,
    private: bool,
    private: bool,
    ProjOf { of: Node, field: NameRef<'t> },
    pub at: Span,
    pub at: Span,
    pub at: Span,
    pub at: Span,
    pub body: Node,
    pub body: Node,
    pub body: Node,
    pub body: Node,
    pub body: Node,
    pub caller: &'static std::panic::Location<'static>,
    pub cap: Node,
    pub cap: Node,
    pub cof: Cof<'t>,
    pub cof: Cof<'t>,
    pub con: PatHead<'t>,
    pub const ONE: Dim<'t> = Dim(ast::Dim::One, PhantomData);
    pub const ZERO: Dim<'t> = Dim(ast::Dim::Zero, PhantomData);
    pub dim: Var<'t>,
    pub dim: Var<'t>,
    pub dim: Var<'t>,
    pub field: NameRef<'t>,
    pub fields: Vec<(NameRef<'t>, P)>,
    pub fn anon(x: Blank<'t>) -> Pat<'t> {
    pub fn anon(x: Blank<'t>) -> TuplePattern<'t> {
    pub fn app(&mut self, f: Node, arg: Argument<'t>, at: Span) -> Node {
    pub fn arguments(
    pub fn at(
    pub fn axiom(mut self, name: impl Into<Declaring<'t>>, ty: Node) -> Result<Built<'t>, Misuse> {
    pub fn back(&mut self, e: Node, at: Span) -> Node {
    pub fn blank() -> Level {
    pub fn bundle(mut self, name: NameRef<'t>, at: Span) -> Result<Built<'t>, Misuse> {
    pub fn clause(&mut self, lhs: Lhs<'t>, body: Node, wheres: Vec<WhereFunction<'t>>, at: Span) {
    pub fn coe(&mut self, parts: Coe<'t>, at: Span) -> Node {
    pub fn cof(&mut self, cof: Cof<'t>, at: Span) -> Node {
    pub fn cof_and(&mut self, a: Cof<'t>, b: Cof<'t>, at: Span) -> Cof<'t> {
    pub fn cof_forall(&mut self, i: Var<'t>, body: Cof<'t>, at: Span) -> Cof<'t> {
    pub fn cof_or(&mut self, a: Cof<'t>, b: Cof<'t>, at: Span) -> Cof<'t> {
    pub fn cofibrations(&mut self, at: Span) -> Node {
    pub fn com(&mut self, parts: Com<'t>, at: Span) -> Node {
    pub fn constructor_decl(&mut self, names: &[NameRef<'t>], ty: Node) {
    pub fn constructor_ref(&mut self, candidates: Vec<GlobalId>, at: Span) -> Node {
    pub fn data(
    pub fn derived(&mut self, sort: GlobalId, which: Derived, at: Span) -> Node {
    pub fn derived_from_outside(&mut self, sort: GlobalId, which: Derived, at: Span) -> Node {
    pub fn dim(&mut self, d: Dim<'t>, at: Span) -> Node {
    pub fn elim(
    pub fn eq(r: Dim<'t>, s: Dim<'t>) -> Cof<'t> {
    pub fn explicit(p: Pat<'t>) -> ArgPat<'t> {
    pub fn ext(&mut self, dims: Vec<Var<'t>>, ty: Node, faces: Vec<Face<'t>>, at: Span) -> Node {
    pub fn fcoe(&mut self, parts: Coe<'t>, at: Span) -> Node {
    pub fn field_decl(&mut self, name: Var<'t>, ty: Node, fixity: Option<Fixity>) {
    pub fn field_decl_as(
    pub fn fixity(&mut self, name: NameRef<'t>, f: Fixity) {
    pub fn function(
    pub fn generated(
    pub fn given(
    pub fn gives(self, parameters: GlobalId) -> crate::ast::Passes {
    pub fn global(&mut self, g: GlobalId, at: Span) -> Node {
    pub fn global_at(&mut self, g: GlobalId, passes: ast::Passes, at: Span) -> Node {
    pub fn global_from_outside(&mut self, g: GlobalId, at: Span) -> Node {
    pub fn group(&mut self, levels: &[NameRef<'t>], modules: &[&Module<'t>]) -> Group<'t> {
    pub fn hcom(&mut self, parts: Hcom<'t>, at: Span) -> Node {
    pub fn hoist(&mut self, x: Var<'t>, at: Span) {
    pub fn hoisted(&mut self) -> Vec<(Var<'t>, Span)> {
    pub fn hole(&mut self, name: Option<NameRef<'t>>, contents: Option<Node>, at: Span) -> Node {
    pub fn hyp(x: Var<'t>, h: Var<'t>) -> Pat<'t> {
    pub fn id(self) -> BinderId {
    pub fn in_s(&mut self, e: Node, at: Span) -> Node {
    pub fn instance(field: NameRef<'t>, p: Pat<'t>) -> ArgPat<'t> {
    pub fn interval(&mut self, at: Span) -> Node {
    pub fn lam(&mut self, binds: Vec<LamBind<'t>>, body: Node, at: Span) -> Node {
    pub fn last_field_is_opened(&mut self, public: bool) {
    pub fn last_field_is_private(&mut self) {
    pub fn let_(&mut self, parts: Let<'t>, at: Span) -> Node {
    pub fn let_below_implicits(&mut self, mut parts: Let<'t>, at: Span) -> Node {
    pub fn level_at_least(&mut self, k: u32, least: Level, at: Span) {
    pub fn level_max(&mut self, a: Level, b: Level, at: Span) -> Level {
    pub fn level_plus(&mut self, l: Level, n: u64, at: Span) -> Level {
    pub fn listed_name_has(&mut self, name: NameRef<'t>, fixity: Fixity) {
    pub fn local(&mut self, x: Var<'t>, at: Span) -> Node {
    pub fn misuse(&self) -> Option<&Misuse> {
    pub fn module_group(&mut self, levels: &[NameRef<'t>]) -> Group<'t> {
    pub fn module_header(mut self, params: Vec<Bind<'t>>, at: Span) -> Result<Module<'t>, Misuse> {
    pub fn module_line(&mut self, levels: &[NameRef<'t>]) -> Group<'t> {
    pub fn name(self) -> Option<NameRef<'t>> {
    pub fn name(x: Var<'t>) -> TuplePattern<'t> {
    pub fn named(
    pub fn named(field: NameRef<'t>, p: Pat<'t>) -> ArgPat<'t> {
    pub fn no_unfolding_help(&mut self) {
    pub fn num(n: u32) -> Level {
    pub fn number(&self) -> u32 {
    pub fn numeral(&mut self, digits: &str, at: Span) -> Node {
    pub fn numeral_of(&mut self, n: u128, at: Span) -> Node {
    pub fn of(names: &NameTable<'_, 't>, name: NameRef<'t>) -> Var<'t> {
    pub fn op_app(
    pub fn open_record(
    pub fn open_value(
    pub fn opens_under(&mut self, under: &[NameRef<'t>], names: &[Opened<'t>]) {
    pub fn out_s(&mut self, e: Node, at: Span) -> Node {
    pub fn param(k: u32) -> Level {
    pub fn parameters(mut self, name: GeneratedRef<'t>, at: Span) -> Result<Built<'t>, Misuse> {
    pub fn pat_con(&mut self, con: PatHead<'t>, pats: Vec<ArgPat<'t>>, at: Span) -> Pat<'t> {
    pub fn pat_record(&mut self, pattern: RecordPattern<'t, Pat<'t>>, at: Span) -> Pat<'t> {
    pub fn pat_tuple(&mut self, ps: Vec<Pat<'t>>, at: Span) -> Pat<'t> {
    pub fn pi(&mut self, binds: Vec<Bind<'t>>, cod: Node, at: Span) -> Node {
    pub fn placeholder(&mut self, at: Span) -> Node {
    pub fn prf(&mut self, cof: Cof<'t>, at: Span) -> Node {
    pub fn proj(&mut self, e: Node, field: NameRef<'t>, at: Span) -> Node {
    pub fn proj_n(&mut self, e: Node, k: u32, at: Span) -> Node {
    pub fn record(
    pub fn record_lit(&mut self, fields: Vec<(NameRef<'t>, Node)>, at: Span) -> Node {
    pub fn record_type(&mut self, fields: Vec<(Var<'t>, Node)>, at: Span) -> Node {
    pub fn record_type_as(&mut self, fields: Vec<(NameRef<'t>, Var<'t>, Node)>, at: Span) -> Node {
    pub fn record_update(&mut self, of: Node, fields: Vec<(NameRef<'t>, Node)>, at: Span) -> Node {
    pub fn ruleset(mut self, name: NameRef<'t>, list: Node) -> Result<Built<'t>, Misuse> {
    pub fn set_abstract(&mut self) {
    pub fn set_instance(&mut self) {
    pub fn set_pattern(&mut self) {
    pub fn set_private(&mut self) {
    pub fn set_unfoldable(&mut self) {
    pub fn sibling(&mut self, member: impl Into<Declaring<'t>>, at: Span) -> Node {
    pub fn sub(&mut self, ty: Node, faces: Vec<Face<'t>>, at: Span) -> Node {
    pub fn sys(&mut self, faces: Vec<Face<'t>>, at: Span) -> Node {
    pub fn tactic(
    pub fn tactic_with(
    pub fn tcoe(&mut self, parts: Coe<'t>, at: Span) -> Node {
    pub fn text(&mut self, text: &str, at: Span) -> Node {
    pub fn times(&mut self, binds: Vec<Bind<'t>>, at: Span) -> Node {
    pub fn tuple(&mut self, es: Vec<Node>, at: Span) -> Node {
    pub fn tuple_record(&mut self, pattern: RecordPattern<'t>, at: Span) -> TuplePattern<'t> {
    pub fn tuple_tuple(&mut self, ps: Vec<TuplePattern<'t>>, at: Span) -> TuplePattern<'t> {
    pub fn unfold(&mut self, g: GlobalId, at: Span) {
    pub fn unfold_in(&mut self, unfolding: Vec<(Span, GlobalId)>, body: Node, at: Span) -> Node {
    pub fn universe(&mut self, level: Level, at: Span) -> Node {
    pub fn v(&mut self, parts: [Node; 4], at: Span) -> Node {
    pub fn var(i: Var<'t>) -> Dim<'t> {
    pub fn var(self) -> Var<'t> {
    pub fn var(x: Var<'t>) -> Cof<'t> {
    pub fn var(x: Var<'t>) -> Pat<'t> {
    pub fn vin(&mut self, parts: [Node; 3], at: Span) -> Node {
    pub fn vproj(&mut self, parts: [Node; 3], at: Span) -> Node {
    pub fn where_function(
    pub fn where_ref(&mut self, f: impl Into<Declaring<'t>>, at: Span) -> Node {
    pub fn with_its_own_set(&mut self, call: Node, set: GlobalId, at: Span) -> Node {
    pub from: Node,
    pub from: Node,
    pub from: Node,
    pub kind: MisuseKind,
    pub line: Node,
    pub line: Node,
    pub name: NameRef<'t>,
    pub pat: LetBind<'t>,
    pub pats: Vec<ArgPat<'t>>,
    pub rest: bool,
    pub to: Node,
    pub to: Node,
    pub to: Node,
    pub tubes: Vec<Tube<'t>>,
    pub tubes: Vec<Tube<'t>>,
    pub ty: Option<Node>,
    pub value: Node,
    pub(crate) fn alone(stack: antt_terms::StackBudget) -> Builder<'t> {
    pub(crate) fn blocks_for(&self, entry: &Identity) -> Option<Vec<ModuleId>> {
    pub(crate) fn bounds_of_the_line(&self) -> antt_text::copy::LevelBounds {
    pub(crate) fn can_be_a_bound(&self, k: u32) -> bool {
    pub(crate) fn coercion(&mut self, kind: Coercion, parts: Coe<'t>, at: Span) -> Node {
    pub(crate) fn constructor_written(
    pub(crate) fn counted(&self) -> (ModuleId, u32, u32) {
    pub(crate) fn cut(
    pub(crate) fn derived_at(
    pub(crate) fn entry(&self) -> &Identity {
    pub(crate) fn entry(&self) -> &Identity {
    pub(crate) fn for_test(name: NameRef<'t>, id: BinderId) -> Var<'t> {
    pub(crate) fn for_test(x: Var<'t>) -> Blank<'t> {
    pub(crate) fn id(&self) -> ModuleId {
    pub(crate) fn is_a_pattern(&self) -> bool {
    pub(crate) fn is_misused(&self) -> bool {
    pub(crate) fn last_line(&mut self) -> &mut crate::scope::FieldLine {
    pub(crate) fn left_by_a_plugin(&mut self, plugin: &str, at: Span) {
    pub(crate) fn lent(&mut self) -> Group<'t> {
    pub(crate) fn levels_of_the_line(&self) -> Option<u32> {
    pub(crate) fn listed(&mut self) -> &mut [OpenedName] {
    pub(crate) fn lists(&self, is: impl Fn(TokIx) -> bool) -> bool {
    pub(crate) fn made(&mut self, from: u32, by: crate::ast::Maker) {
    pub(crate) fn made_for_no_text(&mut self, from: u32) {
    pub(crate) fn made_since(&self, n: &Node, from: u32) -> bool {
    pub(crate) fn named_group(&mut self, levels: &[NameRef<'t>]) -> Group<'t> {
    pub(crate) fn new() -> Identity {
    pub(crate) fn nodes(&self) -> u32 {
    pub(crate) fn note(&mut self, said: Vec<crate::scope::PatternRead>) {
    pub(crate) fn nth(stack: antt_terms::StackBudget, nth: u32, entry: Identity) -> Builder<'t> {
    pub(crate) fn of_any_table<'u>(self) -> Builder<'u> {
    pub(crate) fn of_any_table<'u>(self) -> Group<'u> {
    pub(crate) fn of_any_table<'u>(self) -> Module<'u> {
    pub(crate) fn of_any_table<'u>(self) -> Var<'u> {
    pub(crate) fn of_any_table<'u>(self) -> WhereFunction<'u> {
    pub(crate) fn of_tok(tok: TokIx, underscore: bool, site: Span) -> Var<'t> {
    pub(crate) fn of_underscore(x: Var<'t>) -> Blank<'t> {
    pub(crate) fn open_in_a_where_block(
    pub(crate) fn own(&self) -> &Identity {
    pub(crate) fn parameter(&self, var: Var<'t>) -> Option<u32> {
    pub(crate) fn parameter_names(&self) -> impl Iterator<Item = Option<TokIx>> + '_ {
    pub(crate) fn proj_n_written(
    pub(crate) fn raise_floor(&mut self, floor: u32) -> u32 {
    pub(crate) fn raw_ast(&mut self) -> &mut Ast {
    pub(crate) fn raw_ast_ref(&self) -> &Ast {
    pub(crate) fn raw_cof(&mut self, r: TmRef) -> Option<Cof<'t>> {
    pub(crate) fn raw_faces(&mut self, faces: Vec<Face<'t>>, at: Span) -> Vec<ast::Face> {
    pub(crate) fn raw_level(&mut self, l: Level, at: Span) -> ast::Level {
    pub(crate) fn raw_levels(&self) -> &[TokIx] {
    pub(crate) fn raw_node(&mut self, r: TmRef) -> Node {
    pub(crate) fn raw_push(&mut self, span: Span, tm: ast::Tm) -> TmRef {
    pub(crate) fn raw_ref(&self, n: &Node) -> TmRef {
    pub(crate) fn raw_synced(&mut self) {
    pub(crate) fn raw_take(&mut self, n: Node, at: Span) -> TmRef {
    pub(crate) fn raw_take_here(&mut self, n: Node) -> TmRef {
    pub(crate) fn read_for_a_host(
    pub(crate) fn record_head(&mut self, params: Vec<Bind<'t>>, ty: Node) -> RecordHead {
    pub(crate) fn record_so_far(
    pub(crate) fn record_under(
    pub(crate) fn refused(&mut self, refusal: crate::scope::ScopeError) -> Node {
    pub(crate) fn refused_for_a_body(&mut self, from: u32, refusal: crate::scope::ScopeError) {
    pub(crate) fn returned(&mut self, mut group: Group<'t>) {
    pub(crate) fn scoped(&self) -> &Scoped {
    pub(crate) fn set_instances_told(&mut self, told: Vec<ast::InstanceTold>) {
    pub(crate) fn set_opened(&mut self, opened: Vec<crate::scope::OpenedHere>) {
    pub(crate) fn sort_of(&self, n: &Node) -> NodeSort {
    pub(crate) fn stands_for_a_block(&mut self, n: &Node, at: Span) {
    pub(crate) fn take_misuse(&mut self) -> Option<Misuse> {
    pub(crate) fn tok(self) -> TokIx {
    pub(crate) fn unwritten(tok: TokIx, id: BinderId) -> Var<'t> {
    pub(crate) fn with_fixities(mut self, fixities: Vec<(TokIx, Fixity)>) -> Self {
    Record(RecordPattern<'t>),
    Record(RecordPattern<'t>),
    Record,
    Rest,
    Sealing,
    sealing: Sealing,
    sealing: Sealing,
    self, Arg, ArgLabel, Ast, Binder, BinderId, BinderKind, Coercion, Derived, Fixity, GlobalId,
    Sibling(NameRef<'t>),
    Sibling(NameRef<'t>),
    std::sync::Arc<(
    table: Mark<'t>,
    table: Mark<'t>,
    table: Mark<'t>,
    table: Mark<'t>,
    table: Mark<'t>,
    table: Mark<'t>,
    tele: Ast,
    Terms,
    to_open: Vec<OpenedName>,
    TooDeep { limit: u32, of: Nested },
    Tuple(Vec<TuplePattern<'t>>),
    Tuple(Vec<TuplePattern<'t>>),
    ty: TmRef,
    Typed { name: Var<'t>, ty: Node },
    TypedAgain { name: Var<'t> },
    unfolding
    unfolding.retain(|(_, g)| had.insert(*g));
    Where(NameRef<'t>),
    where_depth: u32,
    WhereBlocks,
    WrongShape(&'static str),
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
    }
    }
    }
    }
    }
    }
    }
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
    };
    };
    };
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[cold]
#[derive(Clone)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[derive(Debug, Clone, PartialEq, Eq)]
#[derive(Debug, Clone, PartialEq, Eq)]
#[derive(Debug, PartialEq, Eq)]
#[must_use = "a module header no group is given stands around nothing"]
#[must_use = "a node that is placed nowhere is not part of the group"]
#[must_use = "a where-function that no clause takes is not part of the group"]
#[must_use]
#[must_use]
#[must_use]
#[must_use]
#[must_use]
#[non_exhaustive]
#[non_exhaustive]
#[track_caller]
#[track_caller]
#[track_caller]
) -> Result<Built<'t>, Misuse> {
) -> Result<Built<'t>, Misuse> {
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!
//!
//!
//!
//!
//!
//!
//!
//!
//!
//!
//!     // (a former borrows the group: make a child first, `let f = g.local(..); g.app(f, ..)`)
//!     g.clause(Lhs::Alias, id, Vec::new(), place_of_clause);
//!     let body = g.local(x, place_of_use);                      // a use, made before the λ around it
//!     let built = g.function(name, ty)?;                        // a closer gives a Built
//!     let id = g.lam(vec![LamBind::Name(x)], body, place_of_lambda);
//!     let mut b = entry.builder();                              // one serves the whole entry
//!     let mut entry = Entry::open(module, &import_lines, &mut resolver, options)?;
//!     let mut g = b.group(&[], &[]);                            // one per declaration group
//!     let mut names = NameTable::new(source, brand);            // the front end's own text
//!     let out = entry.submit(&names, &built);                   // checked, then elaborated
//!     let x = Var::named(&mut names, &Name::atom("x")?, place_of_binder)?; // a binder: one occurrence of a name
//!     Ok(entry.finish(&names))                                  // nothing with a `'t` leaves the call
//!   (`crates/antt-terms/src/stack.rs`); a front end that enters here has probed nothing. Nearly
//!   `(x y : A)` shares its group's type, [`Bind::Again`].)
//!   all walkers over a scoped tree probe too or are loops, but they would refuse later, without
//!   checker refuse too deep a text as they descend it, probing the stack
//!   checker's making, so where a front end has the choice, the shapes said on each former are
//!   closer does not take them). Nothing compares a group with the tree antt's scope checker
//!   elaborated as the tree it is. The elaborator has so far been run only on trees of the scope
//!   is made and one past the limit is refused ([`DEPTH_BYTES`]).
//!   its group's identity). Spans are keys in the elaborator (goals, holes under `--allow-holes`),
//!   many arguments as a form takes; a repeated binder after a typed one; a `_` where one is
//!   said; no clauses, constructor lines or fields given to a group whose
//!   so one node standing at two places would be wrong, whatever its variables mean
//!   the place of the misuse. So every node, pattern, cofibration and level knows its depth as it
//!   the safe ones;
//!   there. (The one sharing the scoped tree has is made for the front end: the `y` of
//!   would make of the same program: a tree the formers and the session's check accept is
//! ([`crate::elab::error::ElabErrorKind`]), the place, and the other fields of the reports. The words
//! ([`crate::names::Brand`]), and so have the builder, the group and the entry. So a program that hands one
//! ([`Group::lam`], [`Group::pi`] …), in any order, bottom-up or top-down (the names a clause's
//! ([`Var::named`]), mentions it ([`Group::local`]) and binds it with the former that binds
//! - a node is placed ONCE, in the group it was made in ([`Node`] is move-only and holds a share of
//! - nothing nests deeper than the checking thread's stack can follow. antt's parser and scope
//! - the shapes the scoped tree's own comments require (a product of two components or more; as
//! ```
//! ```ignore
//! `at` is the stretch of the front end's text the whole form occupies, first token to last,
//! `Entry::field`, `Entry::member`, and `Submitted::minted` for what an earlier group declared. Imports are not
//! `Submitted::refused` says why), with the other facts about the session's tables.
//! `TooDeep` and `NoNumberLeft`, `Scope` otherwise), so that later groups can still mention those names.
//! A `GlobalId` comes from the session: the export sets of `Entry::prelude` and `Entry::import`,
//! A name that the front end makes up as it translates stands in no text: a variable for a hoisted
//! A scoped term names a local variable by its binder's id ([`BinderId`]): the place where the
//! a word on who made it and an anchor for messages. No text names one (`crate::names`).
//! an entry makes a builder, and it gives each a run of block numbers of its own. So within one
//! and a nesting that mean something to that entry alone, so only a builder, a group or a call of
//! And no builder can know that a front end looked up the RIGHT binder for a name of its source:
//! and once a group holds a misuse it takes nothing more, beginning with the call that was refused:
//! antt then elaborates and checks another tree than the front end meant.
//! are no part of the interface, and may change with any version. What changes in the rest is
//! are TEXT, for a person to read. What stands in backticks there is antt's own syntax, or a term
//! as antt prints it. (But for one thing: where antt says which term it has set aside, "?2 stands
//! as antt's parser does ([`MisuseKind::TooDeep`]). After a closer's `Err` nothing of the group
//! at the one place.) A name that binds an instance, in `⦃ ⦄` or by `let instance`, must do so at each of its binders in the group, or the group is refused.
//! binder and [`NameTable::generated`] a name to declare a function by, each from a hint to show,
//! binder's name is written in the front end's own text, or, for a name that the front end
//! builder.
//! builders in the entry. It numbers the `module _` blocks, whose numbers go into cache keys. Only
//! built under three clauses is three declarations, and each needs a [`NameRef`] of its own, minted
//! by each clause's pattern. (Not so a DECLARED name: a `where`-function that is written once and
//! declaration, such as a clause or a fixity, is dropped. antt relies on this where a group is gone
//! encloses it, and the rule on binding again (above), is one walk over the finished group, made by
//! entry no two blocks that can be closed have one number, whoever built them.
//! every node that a former makes in it is a placeholder, and what is given to it for its
//! exists: a front end that goes on hands the session `Entry::submit_refused` with the names the
//! fills has one to itself), a recording session of a front end's tests, or one text that antt's own
//! flat cap of their own: [`WHERE_DEPTH_LIMIT`]), and a front end should say so in its own words
//! for `…`", "the term `…`, whose type antt has not confirmed …", it quotes THE FRONT END'S TEXT at that
//! front end's text and the Rust file and line of the offending call; the first one sticks, no
//! generated, that name's number. So a use means the enclosing binder of that id, and there is
//! group would have declared and a `ScopeError` at the misuse's place (kind `ResourceLimit` for
//! group, a `module _` block, a `where`-function and a `Built`. These hold global ids, block numbers
//! group. A host then goes on with its group ([`crate::session::entry::Entry::term`]). The
//! groups: the import lines go to `Entry::open`; `using` lists, renames and aliases only settle
//! has an identity too. An entry is a [`crate::session::entry::Entry`] (each module that a plug-in
//! later former nests anything further, and the closer returns it; [`Group::misuse`] shows it
//! left in the place of the lent one is not gone on with: [`MisuseKind::LeftByPlugin`].)
//! let finished = branded(|brand| {                             // one call per name table
//! lists every check; a group that fails is refused whole, nothing of it admitted, and
//! live binders, no marks, no order in which things must be made. A front end mints a name at its place
//! No global state: the one counter lives in the [`Builder`] the front end owns, and the count of
//! node's span.) So a name that a module declares has the module's name before it. And a
//! not by a number. Every group has an identity of its own, and each node made in it holds a share
//! NOT told apart: a `GlobalId`. It is a number that is copied freely, holds no share and has no `'t`. The
//! nothing to keep in step while a term is built: no stack of
//! numbers; `tests::build::a_clauses_binders_may_be_numbered_in_any_order`):
//! of that: a node is placed in that group and in no other ([`MisuseKind::OtherGroup`]). Every entry
//! of them something of another table does not compile. The entry is opened, and all
//! of this made, inside the call of [`crate::names::branded`] that the table's brand comes from. Where in the
//! on with after a plug-in has misused it. The misuse is reported as the plug-in's and taken off the
//! One occurrence of a name may bind more than once, where neither binder stands in the other's
//! patterns bind too: the compiler of matches reads them in the patterns' order, whatever their
//! placeholders are left in the group, and antt hands on no node that mentions one. (A group that a plug-in
//! recorded separately.
//! remedy ("write `[φ] → …` without a binder name") is spelled as antt's text would spell it, which
//! scope checker reads. Its builders hold shares, and so does what they make that is handed on: a
//! scope: a parameter written once is bound by the signature's Π and again, from the same [`Var`],
//! see to that. A name, a variable and whatever is made of them have their table's `'t` in their types
//! session checks only that it is a row of its own table, so it reads one from another entry as its own.
//! sooner):
//! submitted). It makes no difference whether the other group or entry still lives.
//! subterm, the λ of a generated term, a helper declaration. [`Var::generated`] makes such a
//! text a name stands does not matter: before or after its scope, before or after another binder's name.
//! that [`crate::session::entry::Entry::submit`] takes.
//! that entry takes them ([`MisuseKind::OtherEntry`]; `Submitted::refused` where a `Built` is
//! The first two are bugs in the front end and never its user's mistake. The last can be the
//! the front end's user may have no way to write. (An error can hold that remedy separately, as its advice,
//! The ids of one group come from ONE table over ONE text, or two binders could share an id. The types
//! the session asks only that it lie in the text or be a ticket of the table.
//! the session when the group is submitted (`session/entry.rs` `check_group`, whose doc comment
//! The surface builder: how a front end that is not antt's parser makes the declaration groups
//! USER's doing, a program nested too deep (`where` blocks in one another included, which have a
//! What a call is refused for does not stay in the group. A placeholder stands for a refused node,
//! What comes back in words is antt's. A message, a note, and a goal's context, type and boundary
//! What it does NOT check is scoping: that every variable mentioned is bound by a binder that
//! What the builder holds a front end to as nodes are made ([`Misuse`], kept with the place in the
//! which a front end may leave out.) What a program can go by is the kind
//! Which group or entry a handle belongs to is told by an `Identity` (below),
//! which spelling denotes what is the front end's scoping, or antt's scoping service over this
//! which spelling denotes which id, which is part of resolving names, whoever does that. A node's
//! without parentheses that only group; or, for what stands in no text, a ticket (`NameTable::place`). Errors are reported there, and
//! })?;
///
///
///
///
///
///     let (mut own, mut other) = (NameTable::new("x", a), NameTable::new("x", b));
///     let _ = (g.local(x, at), g.local(y, at));
///     let mut g = RecordingSession::on_stack(stack).builder().group(&[], &[]);
///     let x = Var::named(&mut own, &x_name, at).unwrap();
///     let y = Var::named(&mut other, &x_name, at).unwrap();
/// #     let (mut own, mut other) = (NameTable::new("x", a), NameTable::new("x", b));
/// #     let _ = (g.local(x, at), g.local(y, at));
/// #     let mut g = RecordingSession::on_stack(stack).builder().group(&[], &[]);
/// #     let x = Var::named(&mut own, &x_name, at).unwrap();
/// # branded(|a| branded(|b| {
/// # let (at, stack) = (Span::new(0, 1), antt_terms::StackBudget::UNLIMITED);
/// # let (at, stack) = (Span::new(0, 1), antt_terms::StackBudget::UNLIMITED);
/// # let x_name = antt_elab::names::Name::atom("x").unwrap();
/// # let x_name = antt_elab::names::Name::atom("x").unwrap();
/// # use antt_elab::session::entry::testing::RecordingSession;
/// # use antt_elab::session::entry::testing::RecordingSession;
/// # use antt_elab::{build::Var, names::{NameTable, branded}, span::Span};
/// # use antt_elab::{build::Var, names::{NameTable, branded}, span::Span};
/// # }));
/// ([`Group::set_unfoldable`]); `sealing.unfolding`, what its bodies unfold ([`Group::unfold`]). With [`Sealing::default`] it is
/// (`impl Into<Declaring>`).
/// (with a given compiler and flags).
/// [`Blank::at`]; [`Blank::var`] gives it to a telescope, which takes either a name or a `_`.
/// [`crate::session::entry::testing::RecordingSession::builder`]), with the stack budget the module
/// [`Group::where_function`], [`Group::sibling`] and [`Group::where_ref`] take either
/// [`mutual`] of functions, with what the block says of unfolding (spec §4.14). A block unfolds as a whole, so this is said of the
/// [`mutual`]: the block unfolds everywhere. Also refused if it says anything and a member is a data declaration, which has no body.
/// `(stack - StackBudget::MARGIN) / DEPTH_BYTES` levels: 261,888 on the 1 GiB thread of a check.
/// ```
/// ```
/// ```
/// ```compile_fail,E0521
/// `coe r s (i. A) a`; the parts of `fcoe` and `tcoe` too
/// `com r s (i. A) a [ φ ↦ j. u | … ]`
/// `crates/antt-terms/src/value.rs`). The owner holds a share, and so does everything made for it
/// `hcom r s a [ φ ↦ j. u | … ]`
/// `let p : A = e in b`: fields, so that the value and the body cannot be swapped unseen.
/// `module _` blocks (a `mutual` block declares none of its own); the wrapper lists no `module _`
/// `record { x = p ; y = q }` as a pattern: each field's label as written, with its part.
/// `φ ↦ e`; `at` is the formula's own place.
/// `φ ↦ j. u`
/// a [`Builder`] and begins and ends every group through it, still writes a node straight into a
/// A `mutual` block of functions and data declarations, each closed by its own closer with the
/// A `where`-bound function of a clause, closed ([`Group::where_function`]). (From a text also an `open` line of the block.)
/// A binder, or a mention of one: the occurrence of its name that binds it, or a name generated for
/// A clause's left side.
/// A cofibration, with its depth. One pointer wide, so that a front end recursing over a nested
/// A field that is opened under its own name.
/// A front end's bug: what it did, where in its source it was building, and the Rust call.
/// A new owner's, so that a type that holds one can derive `Default`.
/// A pattern in an argument place.
/// A pattern, with its depth.
/// A record's parameters and type, placed in its group, and where the type stands.
/// A term of the group being built. Move-only: it is placed once.
/// A universe level as written, with its depth. One pointer wide, as [`Cof`] is.
/// A written `_`: a binder that takes a slot and that nothing can mention. Made by
/// address: what was kept from an owner that is gone is still told from every owner there is. Two
/// after a group outside it or under other blocks than before.
/// An argument of an application.
/// An interval expression.
/// An irrefutable tuple pattern of a λ or a `let`. Its parts are names, `_`, tuples and records' patterns only, as
/// antt's own scope checker numbers blocks the same way.
/// are BEGUN ([`Builder::module_group`]), from 0 in an entry's first builder, whatever other groups
/// are equal when they are shares of one cell. `Debug` prints neither the address nor what the cell holds.
/// are made between and whether or not a header is then closed: the number goes into cache keys, and
/// are temporary: the scope checker is being moved onto the public formers one kind of node at a
/// At `opt-level` 3 no frame was measured.
/// block and of no member: `sealing.opaque`, the block is abstract ([`Group::set_abstract`]); `sealing.unfoldable`
/// block: the session refuses such a block
/// blocks itself: each member does.
/// bounds how deep blocks nest in one another.
/// bounds nothing). A flat cap: they nest through larger frames than terms do, unmeasured per
/// branded(|a| branded(|b| {
/// budget as it descends or is a loop (`tools/recursion-audit`, whose list names the exceptions).
/// builder's is kept for the blocks that it begins past the others, which never close.
/// builders of one entry give one number to a block that can be closed.
/// divided by the shallowest nest that overflowed it and by the deepest that did not
/// entry, and a text is too short for as many blocks (under 2 GiB). The last number of a
/// error of antt's, never the checked file's fault.
/// every group of the block's body. Those groups are submitted one after another: the session refuses one that enters the block again,
/// formula keeps small stack frames.
/// group's arena ("raw": without the public formers' checks) or hands one on as a reference. They
/// How deep `where` blocks may nest in one another under a LIMITED stack budget (an unlimited one
/// How many block numbers an entry's first builder has: a quarter of all. One builder serves a whole
/// How many each later builder has.
/// identity, as the kernel tells its sessions apart (`SessionToken` in
/// in antt's surface; a front end whose language writes more there refuses the rest itself, as
/// is checked under, a share of the entry's identity and a run of block numbers of its own: no two
/// it. Made from the [`NameRef`] of that occurrence, or by [`Var::generated`]; every use of the
/// its user's mistake.
/// let y = Var::named(&mut own, &x_name, at).unwrap();
/// level, and no program comes near it.
/// limited stack budget the builder refuses nesting past
/// member's for all), if builders of two entries made them, or if a member is itself a `mutual`
/// mentions it: an occurrence in the text, or a name generated for it. [`Group::function`],
/// One binder of a λ.
/// One binder of a Π telescope or a `×` chain.
/// One builder serves a whole entry. `module _` blocks are numbered in the order their header groups
/// One case of an `elim`: `c p̄ ↦ body`.
/// One declaration group being built: its arena and what its closer will need. A node that is placed nowhere is ignored. All its names are names of
/// One name of an `open`'s list: `f`, or `f as h`.
/// one table. A former that is given a name of a second table does not compile:
/// Only [`crate::session::entry::Entry::builder`] makes one (for a front end's tests,
/// others' names mentioned as siblings. `levels` are the level parameter names of the enclosing
/// place of the misuse. It is not what keeps a walker from overflowing the stack: each checks the
/// Refused if two members list different `module _` blocks (the session reads the first
/// Stack set aside per level of nesting for the walkers that recurse over a scoped tree. Under a
/// that can outlive it. While a share lives the cell is not freed, so no later owner is given its
/// The cell of an ENTRY's identity counts the arenas that the entry's builders have made ([`Identity::next_arena`]), and holds the number of levels of the `module` line plus one, or 0 until a builder begins it, and their bounds.
/// The constructor a pattern matches.
/// The definitions of an `unfolding` line or an `unfold … in`, each at its first place: a text that names one twice is refused.
/// The head of an operator application.
/// The name that a function or a `where`-function is declared by, and by which its own group
/// The parameters of an enclosing `module _` block, built once ([`Group::module_header`]) and given to
/// THE SCOPE CHECKER'S DOORS: crate-private methods by which antt's own scope checker, which owns
/// The six walkers below are those that runs met under the default step limit, measured before any of
/// them checked the stack or became a loop. The constant is nearly twice what the hungriest of them took
/// time, and the doors go when nothing uses them. A group they
/// variable is made from the same `Var`.
/// What `let` binds.
/// What a binder's type is, as far as the binder's kind depends on it ([`Group::sort_of`]).
/// What a closer makes of a group; the parts given for another kind are a misuse.
/// What a front end did wrong.
/// What a walker would refuse later the bound refuses early: where the tree is made, and with the
/// What antt's own scope checker says when a former it called refused something: an internal
/// What mints groups: whose they are, the module-block numbers, and the depth a group may nest to.
/// What nests too deep.
/// What tells one group, or one entry, from every other: a share of a heap cell whose ADDRESS is the
/// when it is submitted, but only after walks that go down it by recursion, and nothing else
/// With both names of one table it does:
/// without optimization, and some six times what it took at `opt-level` 1. The table has bytes of stack a level: a stack's size
/// wrote to is closed by a public closer (`function`, `data`, `record`, `module_header` …).
/// | `GroupKey::tm`, `operators`, `operands`, `incr/key.rs` | operators, through the second operand | 1,190 to 1,340 | not measured |
/// | `GroupKey::tm`, `restrictions`, `faces`, `incr/key.rs` | restrictions, through a face's body | 1,190 to 1,340 | not measured |
/// | `irrefutable`, `clauses/equations.rs` | tuple patterns in an `elim` case | 1,530 to 1,790 | 353 to 447 |
/// | `memo_wanted`'s `build`, `clauses/lower.rs` | constructor patterns | 1,340 to 1,530 | 559 to 599 |
/// | `Row::constrain`, `clauses/problem.rs` | tuple patterns in a clause | 1,790 to 1,950 | 336 to 407 |
/// | `spell`, `clauses/scan.rs` | a recursive call's argument | 2,150 to 2,240 | 645 to 699 |
/// | the walker | what nests | `opt-level` 0 | `opt-level` 1 |
/// |---|---|---|---|
/// }));
const FIRST: u32 = 1 << 30;
const LATER: u32 = 1 << 23;
enum Closing {
fn each_once(mut unfolding: Vec<(Span, GlobalId)>) -> Vec<(Span, GlobalId)> {
fn label(name: NameRef<'_>, instance: bool) -> ArgLabel {
fn pat_head(h: PatHead<'_>) -> ast::PatHead {
impl Builder<'_> {
impl Default for Identity {
impl Eq for Identity {}
impl Group<'_> {
impl Identity {
impl Level {
impl Module<'_> {
impl Module<'_> {
impl Node {
impl PartialEq for Identity {
impl RecordPattern<'_> {
impl std::error::Error for Misuse {}
impl std::fmt::Debug for Identity {
impl std::fmt::Display for Misuse {
impl WhereFunction<'_> {
impl WhereFunction<'_> {
impl<'t, P> From<Vec<(NameRef<'t>, P)>> for RecordPattern<'t, P> {
impl<'t> ArgPat<'t> {
impl<'t> Blank<'t> {
impl<'t> Builder<'t> {
impl<'t> Cof<'t> {
impl<'t> Dim<'t> {
impl<'t> From<GeneratedRef<'t>> for Declaring<'t> {
impl<'t> From<NameRef<'t>> for Declaring<'t> {
impl<'t> From<NameRef<'t>> for Opened<'t> {
impl<'t> Group<'t> {
impl<'t> Group<'t> {
impl<'t> Pat<'t> {
impl<'t> TuplePattern<'t> {
impl<'t> Var<'t> {
pub const DEPTH_BYTES: usize = 4096;
pub const WHERE_DEPTH_LIMIT: u32 = 1_000;
pub enum Argument<'t> {
pub enum Bind<'t> {
pub enum LamBind<'t> {
pub enum LetBind<'t> {
pub enum Lhs<'t> {
pub enum MisuseKind {
pub enum Nested {
pub enum OpHead<'t> {
pub enum PatHead<'t> {
pub fn mutual<'t>(
pub fn mutual_with<'t>(
pub struct ArgPat<'t> {
pub struct Blank<'t>(Var<'t>);
pub struct Builder<'t> {
pub struct Case<'t> {
pub struct Coe<'t> {
pub struct Cof<'t>(Box<CofParts>, Mark<'t>);
pub struct Com<'t> {
pub struct Declaring<'t>(TokIx, Mark<'t>);
pub struct Dim<'t>(ast::Dim, Mark<'t>);
pub struct Face<'t> {
pub struct Group<'t> {
pub struct Hcom<'t> {
pub struct Let<'t> {
pub struct Level(Box<LevelParts>);
pub struct Misuse {
pub struct Module<'t> {
pub struct Node {
pub struct Opened<'t> {
pub struct Pat<'t> {
pub struct RecordPattern<'t, P = TuplePattern<'t>> {
pub struct Tube<'t> {
pub struct TuplePattern<'t> {
pub struct Var<'t> {
pub struct WhereFunction<'t> {
pub(crate) const NUMBERS_FOR_BLOCKS: &str = "an entry's first builder numbers 2³⁰ − 1 blocks, each of the next 127 numbers 2²³ − 1, and a later one none; one builder serves a whole entry";
pub(crate) enum NodeSort {
pub(crate) fn scope_checker_misused_the_builder(m: &Misuse) -> ! {
pub(crate) struct Identity(
pub(crate) struct RecordHead {
struct CofParts {
struct LevelParts {
use crate::ast::{
use crate::names::{GeneratedRef, Mark, NameRef, NameTable};
use crate::scope::{
use crate::session::entry::Built;
use crate::span::Span;
use crate::token::TokIx;
use std::marker::PhantomData;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
