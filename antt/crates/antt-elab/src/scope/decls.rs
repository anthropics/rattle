














































                                            constructor: s.named_at(n),
                                        crate::matter::scope::Finding::DeclaredTwiceInAMutualBlock {
                                        }
                                    again,
                                    constructor: s.named_at(n),
                                    explicit_before,
                                    function: s.named_at(*name),
                                    function: s.named_at(*name),
                                    function: s.named_at(*name),
                                    kind,
                                    name: s.named_at(*name),
                                    return self.finds_cold(self.span(n), |s| {
                                    });
                                _ => break,
                                crate::matter::scope::Finding::ConstructorDeclaredTwice {
                                crate::matter::scope::Finding::DeclaredAlreadyInThisBlock {
                                crate::matter::scope::Finding::WhereFunctionDeclaresLevels {
                                cst::Decl::Def { .. } => clauses.push(decls[j]),
                                cst::Decl::Fixity(_) => {}
                                found = Some(BoundSo {
                                if self.lookup_pending(self.text(n)).is_some() {
                                let (text, at) = (Some(s.text(*name)), s.span(*name));
                                let again = found.is_some();
                                let x = s.push_local(text, *name, at, LocalKind::Term, false);
                                name: s.named_at(*name),
                                name: Self::name_spelling(name),
                                s.bind_tok(*binder, LocalKind::Term)?
                                s.check_no_name_part(*name)?;
                                s.labels_before_as.push((*name, *binder));
                                s.locals.last_takes_fixity();
                                self.check_fresh(n, true)?;
                                self.push_pending(n, ResKind::Con);
                                x
                                }
                                }
                                }
                                }
                                });
                                });
                                });
                            ..
                            .bind_top(spelled, Visible::Where(*name), &mut self.ops)
                            .is_err()
                            // the binding occurrence was recorded as Field; bind without a second row, with
                            // the field-block fixity (if any) in force for the later fields
                            alias,
                            continue;
                            crate::matter::scope::Finding::ClauseOfAWhereBlockBeforeItsSignature
                            crate::matter::scope::Finding::FieldNamedLikeAParameterOfItsRecord {
                            crate::matter::scope::Finding::FixityOfNoFieldOfTheRecord {
                            crate::matter::scope::Finding::NotForAWhereBlock
                            explicit_before |= !kind.is_implicit();
                            field: s.named_at(*twice),
                            for &n in names {
                            function: s.named_at(*name),
                            grp!(s).last_field_is_private();
                            if self.text(n) == name {
                            j += 1;
                            let below = (&all[fields.len() + 1..], &mut words);
                            let line = (line, *name, public.is_some());
                            let list = opened.as_ref().and_then(|o| o.list.as_ref());
                            match cst.decl(decls[j]) {
                            member: s.item_by_its_own_name(*g),
                            name,
                            None => {
                            of_a_module: l.module_param,
                            opened,
                            return s.finds_cold(s.span(n), |s| {
                            return self.finds_cold(self.span(*name), |s| crate::matter::scope::Finding::WhereFunctionNamedLikeAMemberOfTheGroup {
                            return self.finds_cold(self.span(*name), |s| crate::matter::scope::Finding::WhereFunctionNamedLikeTheFunctionAbove {
                            return self.finds_cold(self.span(*name), |s| {
                            return self.finds_cold(self.span(*name), |s| {
                            s.check_fresh(n, true)?;
                            s.field_open(admit, line, (rd.name, &head), below)?;
                            s.push_pending(n, ResKind::Con);
                            s.scoped(|s| s.term(*ty))
                            set: s.named_at(name),
                            Some((_, binder)) => {
                            Some((alias.map_or(*name, |(_, name)| name), *ty, list))
                            tb.names.iter().any(|&t| s.text(t) == s.text(*name))
                            to_mark,
                            ty,
                            unreachable!("not asked for")
                            what: crate::matter::scope::NotInAMutualBlock::Bundle,
                            what: crate::matter::scope::NotInAMutualBlock::Module,
                            what: crate::matter::scope::NotInAMutualBlock::Mutual,
                            what: crate::matter::scope::NotInAMutualBlock::Open,
                            what: crate::matter::scope::NotInAMutualBlock::Record,
                            what: crate::matter::scope::NotInAMutualBlock::Ruleset,
                            what: crate::matter::scope::NotInAMutualBlock::Use,
                            || self.frames.nearest_is_of_the_module(first))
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
                        "refused with its `mod _` block, whose header was refused: see `{}`",
                        "refused with its block `{}`, whose first line was refused",
                        && !self.a_plugin_was_at_fault
                        && (self.frames.innermost(first).is_none()
                        && refusal.kind == ScopeErrorKind::Scope
                        && self.lookup_pending(first).is_none()
                        && self.use_at_fault.is_none() =>
                        &crate::matter::scope::SharesTheTelescope::FieldOfARecord,
                        (line.listed().iter_mut().zip(told)).for_each(|(n, told)| n.ahead = told);
                        (self.around.last_mut().expect("its clause").above).push(g);
                        (self.around.last_mut().expect("its clause").above).push(line);
                        (std::slice::from_ref(g), ToMarkPublic::TheMember)
                        *name,
                        ..
                        .collect();
                        .map(|&n| crate::names::NameRef::of_name_tok(n))
                        // (the name of what is hidden here, by this block or by one it stands in, stays taken)
                        // fresh in the block (`check_fresh` above), so never refused
                        _ => None,
                        above,
                        alias,
                        con_names.push(n);
                        crate::matter::scope::Finding::FieldStandsTwiceInARecordType {
                        crate::matter::scope::Finding::NotForAMutualBlock {
                        crate::matter::scope::Finding::NotForAMutualBlock {
                        crate::matter::scope::Finding::NotForAMutualBlock {
                        crate::matter::scope::Finding::NotForAMutualBlock {
                        crate::matter::scope::Finding::NotForAMutualBlock {
                        crate::matter::scope::Finding::NotForAMutualBlock {
                        crate::matter::scope::Finding::NotForAMutualBlock {
                        crate::matter::scope::Finding::PublicRulesetWithAPrivateMember {
                        crate::matter::scope::Finding::WhereFunctionNamedLikeAVariable {
                        crate::names::shown(&self.text(first))
                        crate::names::shown(&self.text(name))
                        cst::Binder::Cof { .. } => false,
                        cst::Binder::Typed(tb) | cst::Binder::Implicit(tb) => {
                        cst::FieldDecl::Field {
                        fields.push(*name);
                        first_at: s.span(*first),
                        for &n in &typed.names {
                        grp!(s).field_decl_as(label, x, t, fixity);
                        if !s.in_mutual {
                        if !spelled.insert(s.text(n)) {
                        if (self.frames)
                        if hidden == Some(Hidden::OwnWhere) {
                        if hidden.is_some() || self.lookup_pending(self.text(*name)).is_some() {
                        if let cst::ConDecl::Con { names, .. } = c {
                        if let Some(line) = opened {
                        if levels.is_some() {
                        if public.is_none() {
                        indices.push(*a);
                        k += 1;
                        k = j;
                        let (cst::Binder::Typed(typed) | cst::Binder::Implicit(typed)) = b else {
                        let fields = self.fields_in_a_clause(admit, o, line.scoped())?;
                        let fixity = s.frames.fixity(frame, s.text(*name));
                        let g = self.where_function(header, &clauses, admit)?;
                        let header = (*name, *ty, marks.instance.is_some());
                        let hidden = self.hidden.why(self.text(*name));
                        let kind = self.kind_opened_by(typed.open);
                        let label = crate::names::NameRef::of_name_tok(*name);
                        let line = line.with_fixities(self.fixities_for(&names));
                        let mut clauses = Vec::new();
                        let mut j = k + 1;
                        let names: Vec<_> = o.using.items.iter().map(|it| it.local()).collect();
                        let OpenLine::OfAClause(mut line, value) = self.open_line(o, true)? else {
                        let spelled = self.text(*name).to_string();
                        let t = cst.expr_toks(*lhs).0;
                        let t = s.term(*ty)?;
                        let t = self.cst_decl_tok(decls[k]);
                        let told = self.told_ahead(&o.using, &fields);
                        let x = match alias {
                        lhs,
                        ModuleId(id.0 + antt_tree::rows::Block::NAMED),
                        name,
                        name, levels, ty, ..
                        name: s.named_at(*tok),
                        name: s.named_at(n),
                        name: s.named_at(n),
                        of,
                        opened,
                        parameter: s.named_at(n),
                        public,
                        return s.finds_cold(s.span(*name), |s| {
                        return s.finds_cold(s.span(*tok), |_| {
                        return self.finds_cold(self.span(t), |_| {
                        return self.finds_cold(self.span(t), |_| {
                        s.before_in_scope(names, crate::matter::scope::OwnPart::Type, |s| {
                        s.check_usable(*name)?;
                        s.record_binding(*name, ResKind::Field);
                        s.record_binding(n, ResKind::Con);
                        self.add_fixity(f)?;
                        self.arguments_show_nothing_private((scoped.ast.span(entry), line), name)?;
                        self.bind_opened(&o.using, &value, fields);
                        self.builder.named_group(&header_names),
                        self.check_fresh(*name, false)?;
                        span,
                        ty,
                        while j < decls.len() {
                        {
                        || grp!(s).lists(|listed| s.toks.text(s.src, listed) == name);
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        }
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
                        });
                        });
                        });
                        });
                        })?;
                        };
                        };
                        };
                    && (top.names.contains_key(name) || self.brought_late(name))
                    && let Err(e) = s.add_fixity(f)
                    && let Some((_, l)) = self.lookup_local(self.text(*name))
                    && matches!(self.path_begins(Dotted::plain(&m.name)), Begins::Nothing)
                    && met.insert(word.to_string())
                    && self.frames.join_the_file()
                    (self.frames).declare_fixity(text.into(), line.0, line.1, &mut self.ops)
                    (self.locals.len(), self.levels.len(), self.frames.len()) == (0, 0, FILE + 1)
                    (self.pattern_mode, self.skip_fresh) = (modes.1, modes.2);
                    (words.lent).extend(parts_of(&name).chain([&*name]).map(String::from));
                    ),
                    ),
                    ),
                    )?;
                    *f
                    *then
                    ..Frame::default()
                    .any(|l| l.op_fixity && l.name.as_deref() == Some(name.as_str()))
                    .borrow_mut()
                    .collect();
                    .filter_map(|f| match f {
                    .insert(module.to_string());
                    .stepped_into
                    // (a listed name may have its line; what `*` brings has the fixity that it came with)
                    // (nor like the record's own parameter: one telescope, distinct names)
                    // (the parts below would lack its lines)
                    // (what stands behind the refusal was not read)
                    // its constructors too: every member sees all of the block's constructors
                    _ => (&[], ToMarkPublic::TheMember),
                    _ => entry,
                    _ => {
                    _ if let Some(name) = named => format!(
                    at,
                    break;
                    break;
                    clippy::disallowed_methods,
                    continue;
                    crate::matter::scope::Finding::FixityOfAParameterOfAnEnclosingBlock {
                    crate::matter::scope::Finding::FixityOfNoOperator {
                    crate::matter::scope::Finding::FixityOfWhatIsNotDeclaredHere {
                    crate::matter::scope::Finding::FixityTwiceInABlock {
                    cst::Decl::Def { lhs, .. } => {
                    cst::Decl::Fixity(_) => k += 1,
                    cst::Decl::Open(o) => {
                    cst::Decl::Sig {
                    explicit_before = true;
                    Finding::FixityOfWhatTheBlockDoesNotDeclare { name: name() },
                    for &n in names {
                    for b in binders {
                    for c in &dd.cons.items {
                    for line in passes.rows().map(GlobalId) {
                    goes_on = None;
                    grp!(s).constructor_decl(&names, ty);
                    grp!(self).refused_for_a_body(from, refusal);
                    head_parts,
                    if !opened && !fields.iter().any(|f| s.text(*f) == name) {
                    if let Arg::Explicit(a) | Arg::Named(_, a) = arg {
                    if let cst::ConDecl::Fixity(f) = c {
                    if let cst::FieldDecl::Field {
                    if may_stand
                    if rd.params.iter().any(|b| match b {
                    in_a_where_block: false,
                    in_a_where_block: true,
                    inner.extend(group);
                    let (group, row) = self.make_the_parameters(admit, ("module", true), at)?;
                    let above = Vec::new();
                    let Around { lhs, above, .. } = s.around.pop().expect("pushed");
                    let because = "refused with its block's `unfolding` line";
                    let body = (None, body);
                    let name = field.labels.concat();
                    let name = name();
                    let names: Vec<_> = (names.iter())
                    let opened = s.toks.generated(*tok).is_some()
                    let read = s.where_block(fname, &b.items, pattern_top, admit);
                    let rows = s.resolutions.len();
                    let ty =
                    let word = toks.text(src, t);
                    locals_base: s.locals.len(),
                    module: None,
                    name: s.named_at(name),
                    name: s.named_at(name),
                    None => "refused with its `mod _` block, whose header was refused".to_string(),
                    None => (id, self.builder.module_group(&header_names)),
                    Ok((s.telescope(&dd.params)?, s.scoped(|s| s.term(dd.ty))?))
                    Ok((s.telescope(&rd.params)?, s.scoped(|s| s.term(rd.ty))?))
                    out.push(self.built_arg_pat(p, at)?);
                    pats: out,
                    read.map(|()| (lhs, above))?
                    reason = "the id is of a row that the scope check of the list has looked at"
                    return Err(e);
                    return Err(e);
                    return Ok(inner);
                    return s.finds_cold(s.span(*twice), |s| {
                    return self.finds(at, Finding::FixityOfAModuleBlockDeclaredOutside { name });
                    return self.finds_cold(scoped.ast.span(entry), |s| {
                    return self.finds_cold(self.span(*kw), |_| {
                    return self.finds_cold(self.span(*kw), |_| {
                    return self.finds_cold(self.span(*kw), |_| {
                    return self.finds_cold(self.span(*name), |s| {
                    return self.finds_cold(self.span(b.kw), |_| {
                    return self.finds_cold(self.span(o.kw), |_| {
                    return self.finds_cold(self.span(rd.kw), |_| {
                    return self.finds_cold(self.span(u.kw), |_| {
                    s.around.push(Around {
                    s.check_not_module_param(
                    s.expr_scoped(ty)
                    s.expr_scoped(ty)
                    s.frames.last().expect("frame").fixities.sorted().collect();
                    s.frames.pop(&mut s.ops);
                    s.shares_names_outside_the_boundary(&ty, rows);
                    self.check_fresh(dd.name, false)?;
                    self.check_fresh_definition(*name)?;
                    self.errors.push(e);
                    self.errors.push(e.clone());
                    self.errors.push(e.clone());
                    self.frames.truncate(before.0, &mut self.ops);
                    self.lend(field, value.0, line.last);
                    self.levels.truncate(modes.0);
                    self.lookup_local(first).is_none()
                    self.made_rows.push(row);
                    self.may_miss_more(Some(name), clauses, &refusal);
                    self.push_pending(*name, ResKind::Def);
                    self.push_pending(dd.name, ResKind::Sort);
                    self.restates(brought, (fixity, n))?;
                    self.skip_module_body(admit, &mut vec![], body, Some(e), because)?;
                    self.truncate_locals(before.1);
                    self.truncate_pending(before.2);
                    self.uses.unread.set(true);
                    Some(_) => (
                    Some(first) => format!(
                    Some(Some(word).filter(|it| *it == toks.span(t).text(src)))
                    Tm::Back(e) => *e,
                    Tm::Head(Head::Con(sharing)) => (sharing, ToMarkPublic::ItsDataType),
                    Tm::Head(Head::Global(g, _)) => {
                    todo.extend(args.iter().flatten().chain(&indices));
                    todo.extend(binders.iter().map(|b| b.ty));
                    todo.extend(indices);
                    token::Rw::Eq | token::Rw::Record | token::Rw::RBrack | token::Rw::Underscore,
                    ty = *cod;
                    ty = *cod;
                    ty = inner;
                    unreachable!("the parser takes it in the file's header only")
                    words.unknown.push((word.into(), last));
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
                    } = f
                    } => {
                    })
                    }) {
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
                "a group's level names are not the ones in scope where it closes"
                "a group's level names are not the ones in scope where it closes"
                "a group's level names are not the ones in scope where it closes"
                "a group's level names are not the ones in scope where it closes"
                "is declared twice above that header",
                "the header of a `mod _` block around it",
                #[expect(
                && (self.frames.lines()).all(|it| it.imports.denotes(word).is_none())
                &crate::matter::scope::SharesTheTelescope::ParameterOfADataDeclaration,
                &crate::matter::scope::SharesTheTelescope::ParameterOfAnInnerBlock,
                &crate::matter::scope::SharesTheTelescope::ParameterOfARecord,
                &dd.params,
                &mut s.ops,
                &mut self,
                &mut self,
                &rd.params,
                (_, None) => {
                (b.items.iter()).any(|d| matches!(cst.decl(*d), cst::Decl::Open(_)))
                (Err(e), _) => self.errors.push(e),
                (names.iter()).for_each(|at| self.joins_those_of_its_name(*at));
                (self.frames).declare_fixity(name.into(), own, at, &mut self.ops);
                (tb.names.first()).map_or(Span::default(), |&t| self.span(t))
                ) => None,
                ),
                )]
                *words = Some(found?);
                ..Frame::default()
                .all(|it| self.is_known(it))
                .any(|l| l.op_fixity && l.name.as_deref() == Some(name));
                .extract_if(rows.., |row| places.contains(&row.occurrence))
                .flat_map(|at| sites.iter().map(move |it| (at, it)))
                .flatten()
                .for_each(drop);
                .iter()
                .iter()
                .words_that_lead(e)
                // (a constructor is `pub` as its data type is, and has no mark of its own)
                // (a note, and no error: the header writes an operator that a refused `open` would have brought)
                // (each of these paths is walked again where it is read, and what it finds missing is noted then)
                // (handed back if no declaration took it: then it stays the loose error just
                // (it may be the one that the header brought, which a line may repeat)
                // (lines of the header wait for it)
                // (the variables that it has bound stay in scope for the right side)
                // a note naming it, and the enclosing block goes on
                // of its own for that)
                // recorded, reported on its own; a note goes, and the block that declares nothing has an error
                // the block cannot be scoped: its first declaration carries the error, the others
                _ => break,
                _ => continue,
                _ => return found,
                _ => Some(None),
                _ => vec![*list],
                _ => {}
                _ => {}
                _ if !declared && self.is_no_line(line.1) => continue,
                _ if !declared => self.finds(
                _ if handed_on => Ok(()),
                _: &mut GlobalTable,
                _: &Scoped,
                _: Toks<'_>,
                ArgPat::Explicit(_) | ArgPat::Named(_, Pat::Anon(_)) => None,
                ArgPat::Named(label, _) => Some(label.tok),
                assoc: f.assoc,
                at => (around.map(|it| it.0)).filter(|_| self.frames[at].shared.contains_key(text)),
                b::Lhs::Patterns {
                below = self.line_of_a_block(body)?;
                ClauseLhs::Alias => &[],
                ClauseLhs::Patterns { pats, .. } => &pats[..],
                continue;
                continue;
                crate::matter::scope::Finding::DeclaredButNotDefined {
                crate::matter::scope::Finding::DeclaredButNotDefined {
                cst::Decl::Bundle { kw, .. } => {
                cst::Decl::Data(dd) => {
                cst::Decl::Mod { .. } => {
                cst::Decl::Module { kw, .. } => {
                cst::Decl::Mutual(b) => {
                cst::Decl::Open(o) => {
                cst::Decl::Record(rd) => {
                cst::Decl::Ruleset { kw, .. } => {
                cst::Decl::Sig { name, .. } => {
                cst::Decl::Use(u) => {
                cst::Expr::Arrow { cod, .. } => {
                cst::Expr::Pi { binders, cod, .. } => {
                cst::Expr::Seq(items) if let [cst::Item::Paren { inner, .. }] = items[..] => {
                Err(m) => crate::build::scope_checker_misused_the_builder(&m),
                Err(refusal)
                Err(refusal) if s.goes_on_past(&refusal) => ClauseLhs::Alias,
                false => g.function(name, ty),
                false => Hidden::SiblingsWhere,
                false => s.expr(*body),
                ffx.sort_by_key(|(_, (_, t))| *t);
                field: s.named_at(field),
                fields
                FILE => self.shared_fixity(text),
                first,
                for (name, (_, tok)) in ffx {
                for c in &dd.cons.items {
                for f in &rd.fields.items {
                for field in lent {
                for p in pats {
                Frame {
                g.raw_levels(),
                g.raw_levels(),
                g.raw_levels(),
                g.raw_levels(),
                g.set_instance();
                globals: &mut GlobalTable,
                grp!(self).last_line().ahead = told;
                grp!(self).listed_name_has(crate::names::NameRef::of_name_tok(name), own);
                if !(bound.contains(word) || self.is_taken(word))
                if !params.is_empty() {
                if e.kind != ScopeErrorKind::NotChecked {
                if let cst::ConDecl::Con { names, ty, .. } = c {
                if let cst::Decl::Sig { name, .. } = cst.decl(self.marks(d).1)
                if let cst::FieldDecl::Field { name, .. } = fl {
                if let cst::FieldDecl::Fixity(f) = fl
                if let Err(e) = line.map(|it| below = it) {
                if let Err(e) = self.collect_fixities(d) {
                if let Some(brought) = self.shared_fixity(&name)
                if let Some(g) = (named.iter()).find(|g| !self.is_pub(**g) && !by_its_type(**g)) {
                if let Some(twice) = fields.iter().find(|f| !labels.insert(s.text(**f))) {
                if let Tm::Head(Head::Global(_, passes)) = scoped.ast.get(entry) {
                if self.in_mutual || !self.waiting_lines.is_empty() {
                inner
                inner.extend(self.parameters_of_the_block(body, admit)?);
                inner.extend(self.read_the_lines_that_waited(admit)?);
                its.labels = pats.iter().filter_map(label).collect();
                labels: Vec::new(),
                labels: Vec::new(),
                let (marks, inner) = self.marks(decls[k]);
                let (mut fields, mut words) = (Vec::new(), None);
                let (named, to_mark): (&[GlobalId], _) = match scoped.ast.get(entry) {
                let _ = self.skip_module_body(admit, &mut vec![params], body, Some(e), &because)?;
                let all: Vec<_> = (rd.fields.items.iter())
                let at = the_files.map_or(self.frames.top(), |_| FILE);
                let base = s.locals.len();
                let because = match body.iter().find_map(|&d| self.first_named(d)) {
                let body = (named, body);
                let by_its_type = |g| said.data_type_of(g).is_some_and(|it| self.is_pub(it));
                let entry = match scoped.ast.get(entry) {
                let fields = fields.into_iter().flatten();
                let fields = self.fields_behind(admit, head, line.last);
                let fields = self.fields_behind(admit, head, operator);
                let first = |all: &FieldsOpened| all.first().and_then(|f| f.row);
                let found = self.words_of(below);
                let frame = s.frames.len() - 1;
                let id = ModuleId(self.next_module - 1);
                let in_a_probe = std::mem::replace(&mut self.in_a_probe, true);
                let lent = fields.filter(|f| self.may_be_lent(&f.labels.concat(), words));
                let lent: Vec<_> = lent.collect();
                let line = self.line_of_a_block(body);
                let mut ffx: Vec<(&String, &(Fixity, TokIx))> =
                let mut labels: TextSet<&str> = TextSet::default();
                let mut out = Vec::with_capacity(pats.len());
                let names = grp!(self).last_line().names.iter_mut();
                let said = self.globals.looks().as_its_table_says();
                let signature = matches!(cst.decl(inner), cst::Decl::Sig { .. });
                let table = table.as_ref().ok()?;
                let told = (fields.as_ref()).map(|all| (self.span(line.last), first(all)));
                let told = self.told_ahead(list, &fields);
                let word = m.head();
                level,
                lhs => lhs?,
                listed = true;
                locals_base,
                ls.iter()
                match cst.decl(if signature { inner } else { decls[k] }) {
                match named {
                module: None,
                ModuleId::OF_THE_LINE,
                Name if toks.kind(TokIx(t.0 + 1)) == Rw(token::Rw::Eq) => None,
                Name | QName | Rw(token::Rw::LBrack) => {
                name,
                name,
                names.zip(told).for_each(|(n, told)| n.ahead = told);
                None => (lhs, Vec::new()),
                None => Ok(()),
                None => {
                None if around.is_some() => {
                Numeral(_) | BigNumeral | Text => None,
                Ok(())
                Ok(())
                Ok(Vec::new())
                Ok(w) => w,
                params,
                ProjName | ProjNum(_) | LParen | RParen | LBrace | RBrace | LInstance
                read => read?,
                return None;
                return Ok(Vec::new());
                return self.finds_cold(self.span(*tok), |s| {
                return self.finds_cold(self.span(n), |s| {
                return self.finds_cold(self.span(n), |s| {
                return self.finds_cold(self.span(n), |s| {
                Rw(
                s.before_in_scope(&[dd.name], crate::matter::scope::OwnPart::Header, |s| {
                s.before_in_scope(&[rd.name], crate::matter::scope::OwnPart::Header, |s| {
                s.check_distinct(base, &crate::matter::scope::BindsTogether::Record)?;
                s.push_pending(dd.name, ResKind::Sort);
                s.uses.unread.set(true);
                self.0.fields_ahead(toks, globals, so_far)
                self.asked
                self.before_in_scope(&[name], crate::matter::scope::OwnPart::Signature, |s| {
                self.before_in_scope(&[name], crate::matter::scope::OwnPart::Signature, |s| {
                self.builder.module_line(&header_names),
                self.collect_fixities(d)?;
                self.frames.cover(at, self.opened_by(body));
                self.frames.pop(&mut self.ops);
                self.in_a_probe = in_a_probe;
                self.in_the_body = true;
                self.levels.as_slice(),
                self.levels.as_slice(),
                self.levels.as_slice(),
                self.levels.as_slice(),
                self.levels.truncate(levels_base);
                self.named_block_begins();
                self.named_block_ends(true);
                self.next_module += 1;
                self.noted_by_a_telescope.push(noted);
                self.record(*at, *site, kind);
                self.truncate_locals(locals_base);
                self_pop_where_frame(s);
                Semi | Comma | VOpen | VSep | VClose => None,
                so_far: &Scoped,
                Some((first, _)) => {
                Some((table.module.as_str(), self.asked.all_of(table)))
                Some(b) => {
                Some(brought) => self.restates(brought, line),
                Tm::App(f, arg) => {
                Tm::Ext(_, of, _) | Tm::Sub(of, _) => *of,
                Tm::Head(head) => (head, vec![ast!(self).span(node)], ResKind::Con),
                Tm::Head(head) if is_a(self, ResKind::Sort, head).is_some() => {
                Tm::OpApp { op, args, .. } if is_a(self, ResKind::Sort, op).is_some() => {
                Tm::OpApp { op, parts, .. } => (op, parts.clone(), ResKind::OperatorPart),
                Tm::Pi(binders, then) => {
                Tm::Tuple(entries) => entries.clone(),
                toks: Toks<'_>,
                true => g.axiom(name, ty),
                true => Hidden::OwnWhere,
                true => s.right_side(*body),
                ty,
                ty,
                unreachable!("a clause is a Def")
                use crate::matter::scope::ToMarkPublic;
                words.binds(&b.name, last);
                words.binds(self.text(name), last);
                words.syntax.get_or_insert(last);
                {
                {
                {
                {
                {
                | RInstance => None,
                || !top.operators.contains(name)
                || self.brought_late(name)
                || self.is_no_line(*tok);
                || self.pending.named(name).next().is_some()
                || words.is_below(words.parts.get(word))
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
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
                });
                });
                })?;
                })?;
                })?;
                })?;
                },
                };
                };
                };
            !words.lent.contains(word) && self.is_taken(word)
            "the builder counts blocks as this pass does"
            "the members of one block were given the same module blocks, and none is a block",
            && !meets(name)
            && !parts_of(name).any(|part| meets(part) || words.is_below(words.bound.get(part)))
            && !self.in_mutual
            && !self.is_named(name)
            && (self.is_used(word)).unwrap_or_else(|| !atoms::has_a_hole(word) || read())
            && let Some(first) = self.names_one_declared_twice(recorded)
            && let Tm::Head(head) = scoped.ast.get(*list)
            && self
            && self.names_may_be_lent.is_none()
            && self.refusals_are_untold()
            && self.words_that_lead(e).all(|word| word.is_some());
            &mut self.ops,
            (here.into_iter().chain(around.flatten())).filter(|_| layers::takes_a_fixity(name));
            (s.lookup_pending(name)?.kind == kind).then_some(name)
            (self.frames).share((scope, name), fixity, &mut self.ops);
            (self.frames.below(word)).is_some_and(|by| self.frames[by.2].block.is_some())
            (self.pending).remove_if(|p| p.tok == outer || p.kind == ResKind::Def, &mut self.ops);
            (self.resolutions)
            (words.unknown).retain(|(word, last)| *last <= below.len() && is_free(word));
            ) -> Option<FieldsOpened> {
            ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
            ),
            );
            );
            );
            );
            );
            );
            )?;
            )?;
            )?;
            *head = Head::Con(others);
            ..named.map_or_else(Frame::default, |it| self.frame_of_a_named_block(it))
            .any(|it| Self::came_late(&self.frames, it.0, name))
            .bind_top(name.clone(), Visible::Opened(k), &mut self.ops))
            .collect()
            .collect();
            .collect();
            .cst
            .expr(list)
            .expr_span(self.toks, *lhs)
            .filter_map(move |t| match toks.kind(t) {
            .filter_map(|&t| self.frames.fixity(here, self.text(t)).map(|f| (t, f)))
            .filter_map(|(_, table)| {
            .frames
            .iter()
            .join(cst.expr_span(self.toks, *body));
            .map(TokIx)
            .map(|m| crate::session::entry::Built::from_builder(m, Some(entry.clone())))
            .module_header(params, at)
            .ruleset(crate::names::NameRef::of_name_tok(name), list?)
            .unwrap_or_else(|m| crate::build::scope_checker_misused_the_builder(&m))
            .unwrap_or_else(|m| crate::build::scope_checker_misused_the_builder(&m));
            // (`record_decl`; an `open` hands them on); a mutual block collects its own when its
            // (a bad fixity line is recorded and skipped, as `block` does)
            // (an operator parameter below this frame's base belongs to an enclosing block — or, under
            // (records are not recursive); fixities among the fields hold for the body
            // (the fields were bound for one another's types only)
            // (the parser reads one atom)
            // `module _`, a `where` block, a record body) may use the operator but not declare
            // a `where` or record frame, to the block that frame stands in, which counts as enclosing
            // a local (a pattern variable of this or an enclosing clause, a module parameter)
            // a parameter of an ENCLOSING `module _` block takes its fixity in the block that
            // a record's field fixities are declared in its body and recorded with the fields
            // binds it, among that block's declarations — a block nested inside (an inner
            // block's fixity lines are read, so that a fixity for it is not answered instead
            // each field's type binds the earlier fields; the record itself is not in scope
            // here — and is never one this block re-bound: `check_not_module_param`, `where_block`)
            // it grafted ([`Self::new_group`]) — so its names mean what they meant at the header,
            // its fixity: one place per name (s2 refinement (6)); said where it is written
            // its parameters enter scope for the body, and each group below is begun with a copy of
            // members are walked as a block
            // the fields' went in with the fields above (an `open` gives them to its names)
            // the function is visible (pending) in its own clauses, not in its signature
            // the record's own fixity (if its name is an operator) lives in the enclosing block;
            // the sort is in scope in its constructors' types (in a mutual block it already is)
            // the telescope is scoped here, once, into an arena of its own (the header's group):
            // whatever the body goes on to declare
            // would shadow the where-bound name everywhere it could be used — said before the
            _ => false,
            _ => Ok(()),
            _ => s.scoped(|s| s.term(list)),
            _ => Some(vec![FieldOpened::default(); list.items.len()]),
            _ => top,
            _ => unreachable!("the parser admits only a numeral as a fixity level"),
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            ast!(self).children(node, &mut todo);
            ClauseLhs::Alias => b::Lhs::Alias,
            ClauseLhs::Patterns { pats, head_parts } => {
            crate::matter::scope::Finding::RecordOfAnOpenedFieldIsNotTold
            cst::Decl::Data(dd) => dd.kw,
            cst::Decl::Data(dd) => {
            cst::Decl::Def { lhs, .. } => self.cst.expr_toks(*lhs).0,
            cst::Decl::Def { wh: Some(b), .. } => {
            cst::Decl::Fixity(f) => f.kw,
            cst::Decl::Fixity(f) => self.add_fixity(f),
            cst::Decl::Mod { kw, .. } => *kw,
            cst::Decl::Module { kw, .. }
            cst::Decl::Mutual(b) => b.kw,
            cst::Decl::Open(o) => o.kw,
            cst::Decl::Record(rd) => rd.kw,
            cst::Decl::Sig { name, .. } => *name,
            cst::Decl::Use(u) => u.kw,
            cst::Expr::Seq(items) if items.len() == 1 => s.tactic_list(&items[0], &mut [].iter()),
            ends_in = match ast!(self).get(ends_in) {
            Err(e) => {
            Err(m) => crate::build::scope_checker_misused_the_builder(&m),
            field,
            fn admit(
            fn fields_ahead(
            for &d in decls {
            for &d in decls {
            for (at, site) in places
            for b in names.bound {
            for c in &dd.cons.items {
            for d in named.map_or_else(|| body.to_vec(), |it| self.all_the_parts(it)) {
            for entry in entries {
            for fl in &rd.fields.items {
            for fl in &rd.fields.items {
            for m in (names.mentioned.iter()).filter(|m| m.binder.is_none() && m.kind != rooted) {
            for name in listed.map(cst::UsingItem::local).chain([field]) {
            Frame {
            grp!(self).fixity(crate::names::NameRef::of_name_tok(t), f);
            head,
            header_group = self.end_group(outer);
            id,
            if !(self.noted_by_a_telescope.iter()).any(|p| p.said == noted.said) {
            if !declared && !param {
            if !fixity::is_operator_name(&name) {
            if !seen.insert(node) {
            if (from.0..=to.0).any(|t| self.toks.kind(TokIx(t)) == TokKind::SyntaxOpen) {
            if (table.names_for(file).iter()).any(|i| i.global == g && i.public) {
            if first {
            if instance {
            if is_param(&self.locals[..locals_base]) {
            if let cst::ConDecl::Con { names, .. } = c {
            if let Some((_, first)) = (self.frames.last().expect("a frame").fixities).get(&name) {
            if let Some(at) = the_files {
            if let Some(its) = s.signatures.last_mut() {
            if let Some(own) = self.frames.fixity(self.frames.len() - 1, self.text(name)) {
            if named.is_none() {
            if named.is_some() {
            if r.is_err() {
            if s.lookup_pending(s.text(dd.name)).is_none() {
            if self.frames.fixity(top, name).is_none() {
            if the_files.is_none() && named.is_none() {
            if wh.is_some() {
            if words.is_below(words.syntax.as_ref()) || !words.unknown.is_empty() {
            if words.is_none() {
            inner.extend(self.block_decls(below, admit, false)?);
            labels: Vec::new(),
            let (_, inner) = self.unwrap_private(d);
            let (from, to) = self.cst.expr_toks(ty);
            let (head, places, kind) = match &mut tm {
            let (lhs, where_) = match wh {
            let (own, at) = *own.get_or_insert((it, at));
            let (params, ty) =
            let (params, ty) =
            let (text, at) = (self.text(line.1), self.span(line.1));
            let _ = self.skip_module_body(admit, &mut vec![params], body, None, &because)?;
            let around = self.frames[self.frames.top()].fixities.get(text).copied();
            let because = self.not_checked_for(
            let before = (self.frames.len(), self.locals.len(), self.pending.len());
            let before = self.names_may_be_lent.take();
            let body = (named, body);
            let body_t = match s.known.is_some() && wh.is_none() && s.around.is_empty() {
            let cst::Decl::Def { lhs, body, .. } = cst.decl(self.unwrap_private(c).1) else {
            let declared = frame.names.contains_key(name)
            let entries = match scoped.ast.get(*list) {
            let fields_base = s.frames.last().expect("frame").locals_base;
            let fixity = (own.map(|it| it.0), [true, false]);
            let fixity = Fixity {
            let from = grp!(self).nodes();
            let handed_on = further.any(|it| it.fixities.get(text) == Some(&line));
            let head = grp!(s).record_head(params, ty);
            let Head::Sibling(tok) = head else {
            let header_group = self.end_group(outer);
            let is_free = |word: &str| words.lent.contains(word) || !self.is_taken(word);
            let is_param = |ls: &[Local<'t>]| {
            let its = |l: &Local<'t>| l.module_param && l.name.as_ref() == Some(name);
            let known = |it| self.is_used(it) != Some(false);
            let label = |p: &ArgPat| match p {
            let lhs = match s.clause_lhs(fname, *lhs) {
            let listed = list.iter().flat_map(|list| &list.items);
            let locals_base = self.frames.last().expect("a frame").locals_base;
            let modes = (self.levels.len(), self.pattern_mode, self.skip_fresh);
            let mut con_names = Vec::new();
            let mut further = self.frames[self.frames.scope()..].iter();
            let mut inner = Vec::new();
            let mut k = 0;
            let mut named = vec![dd.name];
            let mut spelled: TextSet<&str> = TextSet::default();
            let mut tm = ast!(self).get(node).clone();
            let n = self.group_mut().placeholder(span);
            let name = crate::names::NameRef::of_name_tok(name);
            let name = name.local();
            let name = s.text(*tok);
            let name = self.text(n).to_string();
            let name = || Self::name_spelling(text);
            let names = names.ok_or_else(|| self.too_deep(self.span(field)))?;
            let names = term_names::names_in_expr(text, ty, self.stack);
            let of = (name, ty_t, grp!(self).nodes());
            let others = is_a(self, ResKind::Con, head).and_then(|it| self.frames.constructors(it));
            let outer = self.begin_group(header_group);
            let outer = self.begin_group(header_group);
            let param = self.locals[frame.locals_base..]
            let pats = match &lhs {
            let pattern_top = s.locals.len();
            let pushed = self.push_levels(levels);
            let r = (|| {
            let read = read.map_err(|e| self.or_for_a_refused_leaf(e));
            let read = self.clauses((name, ty_t, from), clauses, admit);
            let read = self.clauses(of, clauses, admit);
            let refused = match shared {
            let refused = self.restates(it, (own, at)).err().filter(|e| !told(e));
            let root = first == antt_text::show::ROOT_WORD;
            let rooted = term_names::MentionKind::Path { rooted: true };
            let shared = match self.frames.scope() {
            let sites = self.con_sites(&others);
            let Some(Visible::Cons(others)) = others.map(|it| it.it.into_owned()) else {
            let span = (cst.expr_span(self.toks, *lhs)).join(cst.expr_span(self.toks, *body));
            let span = self.cst.expr_span(self.toks, e);
            let stays = |word: &&str| match word.split_once('.') {
            let tele = self.telescope_as(params, true);
            let tele = tele?;
            let text = (self.src, self.toks, self.cst);
            let told = |e: &ScopeError| self.errors.iter().any(|it| it.span == e.span);
            let ty = g.raw_node(ty);
            let ty = g.raw_node(ty);
            let ty_t =
            let ty_t =
            let why = match p.tok == outer {
            let words = Vec::from_iter(self.words_that_lead(e).flatten().filter(stays));
            let words = words.as_mut().expect("found");
            locals_base,
            match (refused, around) {
            match cst.decl(inner) {
            match g.where_function(crate::names::NameRef::of_name_tok(name), ty) {
            match read {
            match self.cst.expr(ty) {
            module.id(),
            module: Some(id),
            name: label,
            named.extend(&con_names);
            named.inspect(|it| self.first_line_is_refused(*it));
            None => self.section_ends(inner.is_ok()).and(inner),
            None => Span::default(),
            None => {
            of_a_clause: false,
            Ok((header_group, tele))
            Ok((params, ty))
            Ok((self.scoped(|s| s.clause_lhs(name, *lhs))?, span))
            Ok(b) => b.into_scoped(),
            Ok(h) => h,
            Ok(head)
            Ok(inner)
            Ok(ty_t)
            Ok(ty_t)
            projs: Vec::new(),
            pushed?;
            r?;
            read?;
            return !self.private_globals.contains(&g);
            return known(LIST_NIL) && known(LIST_CONS);
            return None;
            return Ok(());
            return Ok(self.placed(n, span));
            return Ok(Vec::new());
            return Ok(Vec::new());
            return read() || !root && self.lookup_local(first).is_some();
            return self.finds_cold(self.span(mark), |s| Finding::PublicOpenOfAPrivateField {
            return self.finds_cold(self.span(name), |s| {
            return self.finds_cold(self.span(name), |s| {
            return true;
            s.check_params_not_module_params(
            s.check_params_not_module_params(
            s.file_clause(lhs, body_t?, where_, span)
            s.file_fixities(&[rd.name]);
            s.file_fixities(&named);
            s.frames.pop(&mut s.ops);
            s.frames.push(
            s.hidden.push(s.text(rd.name).to_string(), Hidden::Fields);
            s.hidden.truncate(s.hidden.len() - 1);
            s.names_may_be_lent = None;
            s.push_levels(dd.levels.as_ref())?;
            s.push_levels(rd.levels.as_ref())?;
            s.record_binding(dd.name, ResKind::Sort);
            s.record_binding(rd.name, ResKind::Record);
            s.truncate_locals(fields_base);
            self.blocks_unfold.0.truncate(unfolded_around);
            self.bound.by_a_star = true;
            self.check_fixities_bound()
            self.check_params_not_module_params(
            self.check_usable(n)?;
            self.errors.extend(refused);
            self.errors.push(e);
            self.file_fixities(&[name]);
            self.file_fixities(&[name]);
            self.frames.declare_fixity(name, fixity, n, &mut self.ops);
            self.frames.is_declared_in_the_sections(name);
            self.frames.pop(&mut self.ops);
            self.frames.pop(&mut self.ops);
            self.group_mut().raw_ast().replace(node, tm);
            self.hidden.push(p.name.clone(), why);
            self.keep_the_header(name, module, [locals_base, levels_base, unfolded_around]);
            self.known.as_mut().expect("asked").extend(words);
            self.last_listed = Some((scoped.ast.span(*list), head.clone()));
            self.levels.truncate(levels_base);
            self.locals[top.locals_base..].iter().any(its)
            self.names_may_be_lent = before.or(star.then_some(not_told));
            self.passed_over = true;
            self.push_levels(levels)?;
            self.push_pending(name, ResKind::Def);
            self.push_pending(name, ResKind::Lifted);
            self.record_binding(name, ResKind::Def);
            self.record_binding(name, ResKind::Lifted);
            self.refused_a_line = true;
            self.signatures.pop();
            self.signatures.pop();
            self.signatures.push(InHand {
            self.signatures.push(InHand {
            self.truncate_locals(locals_base);
            self.truncate_pending(pend);
            self.uses.unread.set(true);
            Self::closed(g.data(crate::names::NameRef::of_name_tok(dd.name), params, ty))
            Self::closed(g.record_under(crate::names::NameRef::of_name_tok(rd.name), head))
            Self::closed(match axiom {
            Self::list_for(grp!(self), list);
            Some(_) => (
            Some(_) => {
            Some(cst::Binder::Cof { open, .. }) => self.span(*open),
            Some(cst::Binder::Typed(tb) | cst::Binder::Implicit(tb)) => {
            Some(it) if it.own && it.at == scope => self.frames.holder(scope, name),
            Some(operator) if !below.is_empty() => {
            TokKind::Numeral(n) => n,
            unreachable!("a clause is a Def")
            untyped: false,
            Visible::Cons(all) | Visible::Ambiguous(all) => all,
            Visible::Global(g) => std::slice::from_ref(g),
            Visible::Global(g) if matches!(all.get(*g).kind, GlobalKind::Tactic(..)) => &[],
            Visible::Where(_) | Visible::Opened(_) => &[],
            while k < decls.len() {
            word == name || atoms::atoms(word).any(|w| parts_of(name).any(|part| part == w))
            words.left = below.len();
            written: None,
            {
            | cst::Decl::Bundle { kw, .. }
            | cst::Decl::Marked { kw, .. }
            | cst::Decl::Ruleset { kw, .. } => *kw,
            | cst::Decl::Unfolding { kw, .. }
            || (self.frames.means(word)).is_some_and(|it| !it.own || !hidden())
            || self.hidden.why(word).is_some()
            || self.level_index(word).is_some()
            || self.lookup_pending(word).is_some()
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            })();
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
        (a_part.is_err() || self.uses.parts.borrow().contains(word))
        (axiom, may_stand): (bool, bool),
        (below, words): (&[FieldBelow<'_>], &mut Option<WordsBelow>),
        (first.0..=last.0)
        (levels, params, the_files): (Option<&cst::LevelParams>, &'a [cst::Binder], Option<Span>),
        (line, field, public): (&cst::FieldOpen, TokIx, bool),
        (name, head): (TokIx, &b::RecordHead),
        (name, levels, ty): (TokIx, Option<&cst::LevelParams>, ExprId),
        (name, ty, instance): (TokIx, ExprId, bool),
        (named, body): (Option<TokIx>, &'a [DeclId]),
        (named, body, mut below): (Option<TokIx>, &'a [DeclId], &'a [DeclId]),
        (params, the_files): (&'a [cst::Binder], Option<Span>),
        (self
        (self.frames).cover(self.frames.top(), self.opened_by(decls));
        (self.frames.outward().filter(|it| any || it.0 == top))
        (self.instances_above).extend(self.instances_told(place));
        (self.opened[first..].iter_mut()).for_each(|name| name.of_a_clause = true);
        (words.is_below(words.syntax.as_ref()) || words.unknown.iter().any(meant))
        );
        );
        );
        .expect("not taken");
        // (each table that says so is at hand because a line names its module: a use of that line, [`Scoper::unused_leaves`])
        // (if no group under it was offered, nobody is told of its own: the group after the block has nothing to do with that)
        // (It goes through the rows of all the tables, and all of them are written down as gone through: in what order it comes to them is
        // (or the table in which its name was found, to which rows that denote modules may have led)
        // (the elaborator tells an editor which fields the list names, whether or not the session was asked)
        // (where a misuse of the builder in the header would be said: at its first parameter)
        // `where` blocks nest clause → where_block → where_function → clause without `term`
        // A `pub` set has only `pub` members: whoever can name the set can then write its list in its place, and no note
        // a header that names a definition which a block around it declares twice: every declaration of the block
        // each member carries its own fixities and module blocks; the wrapper has none of its own
        // gives it as the header's group is begun)
        // hide the enclosing function, and the other functions of its `mutual` block, while its where block is scoped (D10)
        // inside a mutual block the sort and constructors stay pending for the siblings
        // inside the block — the telescope's later parameters included — and none further out answers
        // names a lemma that they cannot write.
        // nothing that a cached file may turn on.)
        // the block takes its number here, whether or not its header is then made (the builder
        // the block's frame opens, and the body's fixity declarations are collected into it, BEFORE
        // the telescope is read: a fixity the block declares for an operator-named parameter holds
        // would hold a copy of it, so none of them is checked, and the block around it goes on
        [locals_base, levels_base, unfolded_around, noted_around]: [usize; 4],
        admit: &mut dyn Admit,
        admit: &mut dyn Admit,
        admit: &mut dyn Admit,
        admit: &mut dyn Admit,
        admit: &mut dyn Admit,
        admit: &mut dyn Admit,
        admit: &mut dyn Admit,
        admit: &mut dyn Admit,
        admit: &mut dyn Admit,
        admit: &mut dyn Admit,
        all.is_some_and(|it| it.iter().any(|it| it.0 == tok))
        at: Span,
        at: TokIx,
        body: TmRef,
        clauses: &[DeclId],
        clauses: &[DeclId],
        clauses: &[DeclId],
        clauses: &[DeclId],
        clippy::disallowed_methods,
        debug_assert_eq!(
        decls: &'a [DeclId],
        decls: &'a [DeclId],
        fields
        fixities.sort_by_key(|(_, (_, t))| *t);
        for &d in decls {
        for &n in &f.names {
        for (&(field, ty, list), last) in below.iter().rev().zip(1..) {
        for (line, declared) in left {
        for (module, table) in &tables {
        for (name, (_, tok)) in fixities {
        for (t, f) in self.fixities_for(names) {
        for c in &dd.cons.items {
        for it in Vec::from_iter(all.filter_map(|it| self.frames.fixity_of(&it, name))) {
        for name in line.list.iter().flat_map(|list| &list.items) {
        for noted in self.patterns_read.drain(..).filter(|p| p.always) {
        for p in &hidden {
        g.clause(lhs, body, wheres, at);
        grp!(self).last_field_is_opened(line.public.is_some());
        head: (TokIx, &b::RecordHead),
        header
        header: crate::build::Group<'t>,
        if !self.homes.contains_key(&file) {
        if !self.in_mutual {
        if clauses.is_empty() && !axiom {
        if clauses.is_empty() {
        if clauses.len() < 2 || self.reads_on || !self.opens_in_a_clause.get_or_init(in_the_text) {
        if fields.is_none() {
        if file == self.file {
        if first {
        if header.is_ok()
        if let (false, ScopedKind::Ruleset { list, .. }) = (private, &scoped.kind) {
        if let (Some(mark), false) = (line.public, public) {
        if let ScopedKind::Ruleset { list, .. } = &scoped.kind
        if let Some((first, _)) = word.split_once('.') {
        if let Some(Err(e)) = named.map(|it| self.check_the_name_of_a_block(it)) {
        if let Some(list) = &line.list {
        if let Some(name) = goes_on {
        if plain
        if plain && before == (self.refusals_passed.len(), self.calls_read) {
        if r.is_err() {
        if word == "[" {
        impl Admit for Defer<'_> {
        inner
        left.sort_by_key(|it| it.0.1);
        let (cst, fname) = (self.cst, of.0);
        let (f, named) = (&self.frames[scope], scope > FILE);
        let (first, last) = self.cst.expr_toks(e);
        let (header_group, binds) = match header {
        let (id, mut header_group) = match the_files {
        let (items, spellings) = (self.uses.items.borrow(), self.uses.spellings.borrow());
        let (locals_base, levels_base) = (self.locals.len(), self.levels.len());
        let (mut ends_in, mut todo) = (grp!(self).raw_ref(ty), Vec::new());
        let (mut found, mut explicit_before) = (None, false);
        let (mut goes_on, first) = (named, named.is_some_and(|it| !self.is_a_later_part(it)));
        let (mut words, mut met) = (WordsBelow::default(), TextSet::default());
        let (name, field, fixity) = (found.labels.concat(), found.row, self.fixity_of(&found));
        let (patterns_read, rebound) = (self.patterns_read.clone(), self.rebound.len());
        let (rows, first) = (self.resolutions.len(), self.opened.len());
        let (scope, top) = (self.frames.scope(), self.frames.top());
        let (toks, globals) = (self.toks_view(), self.globals.for_the_session());
        let (toks, src, (first, last)) = (self.toks, self.src, self.cst.expr_toks(e));
        let (unfolded_around, mut below) = (self.blocks_unfold.0.len(), body);
        let a_part = self.operator_parts.binary_search_by(|it| (**it).cmp(word));
        let all =
        let all = self.frames[self.frames.scope()].below.get(self.text(tok));
        let all = self.globals.looks().for_words_and_the_editor();
        let any = top == FILE || self.frames[top].module == Some(ModuleId::OF_THE_LINE);
        let around = first.then(|| self.frames.constructors_around(scope, name));
        let at = match written.first() {
        let at = self.span(line.field);
        let bases = [locals_base, levels_base, unfolded_around, noted_around];
        let before = (self.refusals_passed.len(), self.calls_read);
        let bodies = (named, body, below);
        let body = g.raw_node(body);
        let bound = (below.iter().map(|it| it.0)).chain(listed.map(cst::UsingItem::local));
        let bound: TextSet<&str> = bound.map(|name| self.text(name)).collect();
        let brought = (self.frames.lines().rev()).find_map(|it| it.imports.denotes(name));
        let brought = match brought? {
        let built = g
        let cst = self.cst;
        let cst = self.cst;
        let cst = self.cst;
        let cst = self.cst;
        let cst::Decl::Def { lhs, body, wh, .. } = cst.decl(self.unwrap_private(d).1) else {
        let dies = |name: &String| {
        let entry = self.builder.entry();
        let fields = admit.fields_ahead(toks, globals, &so_far);
        let fields = match self.operator_with_no_fixity(list) {
        let file = self.globals.file_of(g);
        let first = !f.names.contains_key(name) && !f.lines.bring(name) && named;
        let frame = Frame {
        let frame = self.frames.last().expect("a frame");
        let from = match &here {
        let g = grp!(self);
        let g = self.end_group(outer);
        let g = self.end_group(outer);
        let g = self.end_group(outer);
        let g = self.new_group(dd.levels.as_ref(), true);
        let g = self.new_group(levels, true);
        let g = self.new_group(None, false);
        let g = self.new_group(None, true);
        let g = self.new_group(rd.levels.as_ref(), true);
        let header = (|| -> SResult<(crate::build::Group<'t>, Vec<Bind<'t>>)> {
        let header_names = self.level_names(levels, false);
        let here = self.frames.constructors(name);
        let here = self.frames.len() - 1;
        let hidden =
        let hidden = || {
        let hidden_before = self.hidden.len();
        let in_the_text = || cst.decls.iter().any(opens);
        let inner = (|| -> SResult<_> {
        let inner = match named {
        let is_a = |s: &Self, kind, head: &Head| {
        let k = self.opened.len() as u32;
        let label = self.given_for_an_open(&name, self.span(star));
        let last = self.given_for_an_open("ahead", self.span(at));
        let left = (top.fixities.sorted()).filter(|it| whole && !dies(it.0));
        let left_sides = self.left_sides(of.0, clauses);
        let level = match self.toks.kind(f.level) {
        let levels_base = self.levels.len();
        let levels_base = self.levels.len();
        let levels_base = self.levels.len();
        let lhs = match lhs {
        let list = self.before_in_scope(&[name], crate::matter::scope::OwnPart::List, |s| match s
        let listed = (below.iter().filter_map(|it| it.2)).flat_map(|list| &list.items);
        let meant = |(word, _): &(String, _)| {
        let meets = |word: &str| {
        let members = (members.into_iter())
        let members = members?;
        let members = self.block_members(decls, &mut Defer(admit));
        let module = self.header_closed(header_group, binds, params);
        let module = self.modules.pop().expect("pushed");
        let mut fixities: Vec<(&String, &(Fixity, TokIx))> = frame.fixities.sorted().collect();
        let mut g = self.end_group(outer);
        let mut g = self.end_group(outer);
        let mut indices = Vec::new();
        let mut left = Vec::from_iter(left.map(|it| (*it.1, top.operators.contains(it.0))));
        let mut lines = self.frames[scope..=from].iter().rev();
        let mut listed = false;
        let mut own = lines.find_map(|it| it.fixities.get(name).copied());
        let mut seen = crate::hash::Set::new();
        let mut so_far = grp!(self).record_so_far(name, head, (last, &not_told));
        let name = self.text(at);
        let names = self.level_names(None, true);
        let not_told = not_told.expect_err("a refusal");
        let not_told = self.finds_cold::<()>(self.span(at), |_| {
        let noted = (self.resolutions.len(), self.if_unused.len());
        let noted_around = self.noted_by_a_telescope.len();
        let opens = |d: &cst::Decl| match d {
        let outer = self.aside.pop().expect("pushed");
        let outer = self.begin_group(g);
        let outer = self.begin_group(g);
        let outer = self.begin_group(g);
        let outer = self.begin_group(g);
        let outer = self.begin_group(g);
        let pend = self.pending.len();
        let pend = self.pending.len();
        let pend = self.pending.len();
        let pend = self.pending.len();
        let place = self.modules.len() as u32;
        let plain = (cfg!(test) || last.0 - first.0 >= 48)
        let r = (|| -> SResult<()> {
        let r = (|| -> SResult<TmRef> {
        let r = (|| -> SResult<TmRef> {
        let r = r.map(|(params, ty)| {
        let r = r.map(|head| {
        let r = r.map(|ty| {
        let r = r.map(|ty| {
        let r = self.block(decls, admit);
        let r = self.scoped(|s| {
        let r = self.scoped(|s| {
        let read = clauses.iter().map(|&c| {
        let read = clauses.iter().try_for_each(|&c| self.clause(of, c, admit));
        let read = read.collect();
        let read = self.expr(e)?;
        let read = || self.known.as_ref().is_some_and(|it| it.contains(word));
        let recorded = self.written_so_far();
        let scoped = built.into_scoped();
        let Some(list) = &line.list else {
        let span = cst
        let star = self.text(at) == "*";
        let tables: Vec<(&str, GoneThrough<'_, '_>)> = (self.available.sorted())
        let top = self.frames.last().expect("pushed");
        let top = self.frames.top();
        let used = !brought.is_empty() && brought.iter().all(|g| items.contains(g));
        let value = (OpenedHead::Local(self.locals.len() - 1), Vec::new());
        let was = std::mem::replace(&mut self.in_mutual, true);
        let was = std::mem::replace(&mut self.skip_fresh, true);
        let wrapper = crate::build::mutual(&names, members, false).expect(
        lhs: ClauseLhs,
        listed || self.asked.found_pub.borrow().contains(&g)
        locals_base: usize,
        loop {
        loop {
        match built {
        match cst.decl(self.unwrap_private(d).1) {
        match self.cst.decl(d) {
        module: crate::build::Module<'t>,
        name: TokIx,
        names
        of: (TokIx, TmRef, u32),
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(read)
        Ok(scoped)
        Ok(words)
        Ok(wrapper.into_scoped())
        outer: TokIx,
        params: Vec<Bind<'t>>,
        r
        r
        r
        r
        r
        r
        rd: &'a cst::RecordDecl,
        read
        reason = "the reading ahead keeps no marks, and the check looks at the same row"
        self.a_star_was_told |= star && fields.is_some();
        self.aside.push(outer);
        self.bind_opened(list, &value, fields);
        self.blocks_unfold.0.truncate(unfolded_around);
        self.blocks_unfold.1 = self.blocks_unfold.1.min(unfolded_around);
        self.body_of_a_block(module, (params, the_files), bodies, bases, admit)
        self.bring_fixity(fixity, name, label);
        self.check_fresh(dd.name, false)?;
        self.check_fresh(name, false)?;
        self.check_fresh(rd.name, false)?;
        self.frames.pop(&mut self.ops);
        self.frames.push(
        self.frames.push(frame, &mut self.ops);
        self.hidden.truncate(hidden_before);
        self.if_unused.truncate(noted.1);
        self.in_force = Default::default();
        self.in_force = Default::default();
        self.in_mutual = was;
        self.instances_above.retain(|it| it.0 < place);
        self.is_named(word) || self.ops_at(self.locals.len()).is_part(word)
        self.join_those_of_their_names(dd);
        self.left_sides.pop();
        self.left_sides.push(left_sides);
        self.levels.truncate(levels_base);
        self.levels.truncate(levels_base);
        self.levels.truncate(levels_base);
        self.levels.truncate(levels_base);
        self.lookup_local(word).is_some()
        self.may_be_opened(list, true)?;
        self.modules.push(module);
        self.noted_by_a_telescope.truncate(noted_around);
        self.opened.push(Opened {
        self.patterns_read = patterns_read;
        self.pending.extend(hidden, &mut self.ops);
        self.probe(span)?;
        self.rebound.truncate(rebound);
        self.record(at, self.site(self.span(field)), ResKind::Field);
        self.record_binding(name, ResKind::Ruleset);
        self.resolutions.truncate(noted.0);
        self.resolutions.truncate(rows);
        self.scoped(|s| {
        self.skip_fresh = was;
        self.truncate_locals(locals_base);
        self.truncate_pending(pend);
        self.truncate_pending(pend);
        self.truncate_pending(pend);
        so_far.private = self.in_private;
        Some(read)
        Some(used && spellings.contains(name))
        struct Defer<'s>(&'s mut dyn Admit);
        use crate::matter::scope::Finding;
        use crate::matter::scope::Finding;
        use TokKind::*;
        wheres: Vec<b::WhereFunction<'t>>,
        while let Some(node) = todo.pop() {
        written: &[cst::Binder],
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
        })
        })();
        })();
        })();
        })();
        })();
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
    #[expect(
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    ) -> crate::build::Module<'t> {
    ) -> Option<FieldsOpened> {
    ) -> Option<SResult<LeftSides>> {
    ) -> SResult<()> {
    ) -> SResult<()> {
    ) -> SResult<()> {
    ) -> SResult<()> {
    ) -> SResult<b::WhereFunction<'t>> {
    ) -> SResult<Scoped> {
    ) -> SResult<Scoped> {
    ) -> SResult<Vec<Scoped>> {
    ) -> SResult<Vec<Scoped>> {
    ) -> SResult<Vec<Scoped>> {
    )]
    // (Out of line because the frame of `block_decls` is what one more `module _` block costs. Inlined into the closure that calls it, this function keeps that closure out of
    // ---- data and records
    // ---- functions
    // ---- modules
    // `block_decls`, whose frame then grows by 64 bytes: docs/elaborator/messages-as-data.md, section 6.)
    /// [`Self::expr`], or a placeholder for a right side that binds nothing and has only words that are known. A dotted name and a section are known once they have been read in such a
    /// [`Self::fixities_for`] filed into the current group, for a public closer to read.
    /// [`Self::is_named`], or an operator in scope has `word` for a part.
    /// `block` without the freshness checks that `mutual` already made for its signatures/sorts.
    /// `mod` line, is not asked, as `pub use` does not ask it of a name.
    /// `ruleset S = L` or `instances S = L`, at the top level of a file or of a `module _` block: the list is scoped like any expression, in a
    /// `where` block the parser reads neither, and in a `mutual` block [`Self::mutual`] refuses both.)
    /// A `module _` block's header group closed by the builder's public closer. Never inlined: its
    /// A `mutual` block: its signatures, sorts and (as they are reached) constructors are visible
    /// A clause's `where` block: fixities, `open` lines, signatures and clauses only. Each function group is
    /// A short one is just read, which costs less than these tests. (The unit tests' texts are short.)
    /// A where-bound function: scoped like a top-level one, into its own arena, with the
    /// and so do the fixities of that and of its parameters.
    /// At the end of a block, every fixity declared in it names something declared in it or a
    /// binder of that name, which shadows the others).
    /// Binds the name under which `found` comes, a field behind the opened field `head`.
    /// block (D10), nor is a group in its own signature. Leaves the block's frame pushed (the
    /// bodies check their field fixities themselves (`record_decl`).
    /// clause's pattern variables (and the module telescopes below them) as its leading locals.
    /// constructors that the nearest block binding it holds under it, if it holds constructors. Boundaries and patterns keep it. `rows`: where the resolution table's rows for `ty` begin.
    /// fields after the line, each with its name; `words`: [`Self::words_of`], once it is made. The names that it brings are bound for those: a list's as those of any `open`, and those of `*` where nothing else has them.
    /// group of its own. A `module _` block's set is bound in the block around, as a definition is. (In a
    /// groups after it and to the right-hand side; the enclosing function is not visible in the
    /// How the telescope of a signature, `(x y : A) → {B : T} → C → …`, binds `name`, if it does (the last
    /// In the fields and indices of `ty`, a constructor's type, no constructor of this declaration or its `mutual` block can stand. So such a name means the
    /// locals must not be in the frame that every level of nested blocks pays.
    /// module's, which has no file among the session's) is. Whether that module can itself be named from outside, by its
    /// name of another module's file: some module that this file may name, or that one passes on, lists it as `pub`. Any other name (a built-in
    /// naming an ENCLOSING module's parameter was refused when written (`add_fixity`); record
    /// Never inlined: `clause`'s frame is paid once per level of nested `where` blocks.
    /// One clause, filed into the current group (its function's) by the builder's `clause`.
    /// parameter of the `module _` whose body it is (spec §3.1; s2 refinement (6)). A fixity
    /// right side, with no refusal and no call of a tactic, and with nothing in their way that may go out of scope.
    /// right-hand side is scoped under it); the caller pops it. The members go to [`Around::above`].
    /// scoped over the clause's pattern variables and becomes visible — as `Head::Where` — to the
    /// The `open` line under the field `field`, which has just been given to the group and bound. `head`: the record's name, parameters and type. `below`: the types of the
    /// The block whose header is `module`, and whose frame is open. `below`: its body below the `unfolding` line, if that has been read.
    /// The body of a `mod _` block has been read, to its end if `whole`: then the fixities of what it declares join the block around. What its `open` and `use` lines brought leaves with it,
    /// the builder's pattern formers. Its one error is the deep-nesting refusal of a pattern.
    /// The clause from parts already scoped: its patterns, already read back, are made again by
    /// The clauses of the function [`Around::of`].
    /// The constructor at `at` is about to be declared. Constructors that share a name have one fixity; two lines of one scope are held to each other where a `mod _` block ends.
    /// The fields that the `open` line under the last field so far brings, asked of the session, which is given the record up to there. `at`: the `*`, or a listed operator.
    /// The fixities of a group's names, to travel with them.
    /// The left sides of several `clauses`, read ahead of their turn, if [`Self::fields_in_a_clause`] may want them. What that reading notes is dropped.
    /// The words of `e` whose reading can lead somewhere: its names but for labels, and the brackets of lists. `None`: a token that may bind a name or open other syntax, or a name with an escape.
    /// to every member as `Head::Sibling`; nothing in it is admitted until the whole block is.
    /// What a public closer of the builder gave; its misuse is reported as antt's internal error.
    /// What the fields `below` the first `open f use *` write. It serves the later lines too, since what is in scope here stays so.
    /// Whether `*` brings `name`: the text below may write it, and it moves the reading of no word that is in scope or bound below, but for what another `*` has brought.
    /// Whether `g` is `pub`, as `pub use` asks it of a name that it hands on. A name that this file declares: it is marked so. A
    /// Whether a fixity stands at `tok` for no line: a constructor has it from those with which it shares its name.
    /// Whether a line of the innermost block has brought `name`; for the file, also one of its header that was read late.
    /// Whether reading `word` here would note nothing new ([`Self::passing_over_what_is_known`]).
    /// Whether something in scope, or being declared, is called `word`.
    /// Whether the name and what a line brings under it are noted as used. Never of a tactic: a call reads the path of its own set. `None`: no line brings it.
    fn block_members(
    fn brought_late(&self, name: &str) -> bool {
    fn clause(&mut self, of: (TokIx, TmRef, u32), d: DeclId, admit: &mut dyn Admit) -> SResult<()> {
    fn clauses(
    fn closed(built: Result<crate::session::entry::Built<'t>, crate::build::Misuse>) -> Scoped {
    fn field_open(
    fn fields_behind(
    fn file_clause(
    fn file_fixities(&mut self, names: &[TokIx]) {
    fn fixities_for(&self, names: &[TokIx]) -> Vec<(TokIx, Fixity)> {
    fn header_closed(
    fn is_known(&self, word: &str) -> bool {
    fn is_named(&self, word: &str) -> bool {
    fn is_no_line(&self, tok: TokIx) -> bool {
    fn is_pub(&self, g: GlobalId) -> bool {
    fn is_taken(&self, word: &str) -> bool {
    fn is_used(&self, name: &str) -> Option<bool> {
    fn lend(&mut self, found: FieldOpened, head: OpenedHead, star: TokIx) {
    fn may_be_lent(&self, name: &str, words: &WordsBelow) -> bool {
    fn right_side(&mut self, e: ExprId) -> SResult<TmRef> {
    fn section_ends(&mut self, whole: bool) -> SResult<()> {
    fn shares_names_outside_the_boundary(&mut self, ty: &Node, rows: usize) {
    fn where_block(
    fn where_function(
    fn words_of(&self, below: &[FieldBelow<'_>]) -> SResult<WordsBelow> {
    fn words_that_lead(&self, e: ExprId) -> impl Iterator<Item = Option<&'a str>> + use<'a, 't> {
    pub(super) fn add_fixity(&mut self, f: &cst::Fixity) -> SResult<()> {
    pub(super) fn body_of_a_block(
    pub(super) fn bound_by_telescope(&self, mut ty: ExprId, name: &str) -> Option<BoundSo> {
    pub(super) fn check_fixities_bound(&self) -> SResult<()> {
    pub(super) fn collect_fixities(&mut self, d: DeclId) -> SResult<()> {
    pub(super) fn cst_decl_tok(&self, d: DeclId) -> TokIx {
    pub(super) fn data(&mut self, dd: &'a cst::DataDecl) -> SResult<Scoped> {
    pub(super) fn function(
    pub(super) fn join_those_of_their_names(&mut self, dd: &cst::DataDecl) {
    pub(super) fn joins_those_of_its_name(&mut self, at: TokIx) {
    pub(super) fn left_sides(
    pub(super) fn module(
    pub(super) fn mutual(&mut self, decls: &'a [DeclId], admit: &mut dyn Admit) -> SResult<Scoped> {
    pub(super) fn record_decl(
    pub(super) fn ruleset(&mut self, name: TokIx, list: ExprId, private: bool) -> SResult<Scoped> {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
//! Fixities, `module _` blocks, functions, rulesets, data types, records and `mutual` blocks.
impl<'a, 't> Scoper<'a, 't> {
use crate::token;
use super::*;
}
