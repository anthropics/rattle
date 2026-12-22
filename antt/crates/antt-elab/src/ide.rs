













































































































                                ..
                                ..
                                binder: cst::LamBinder::Typed(tb),
                                lhs: cst::LetLhs::Name(n) | cst::LetLhs::Instance(n),
                                ty: Some((_, ty)),
                            (cst.expr_toks(it.lhs).0, it.mapsto),
                            ..
                            .for_each(|line| d.push_str(&format!("{line}\n")));
                            .iter()
                            .to_owned(),
                            _ => {}
                            alias: Some((_, binder)),
                            cst::Stmt::Bind {
                            cst::Stmt::Let {
                            end(it.body),
                            g.boundary.iter().map(crate::report::face_text).collect();
                            it.mapsto,
                            kw, ty, eq, val, ..
                            one((*kw, ty.map_or(*eq, |it| it.0)), last(*val), end(id));
                            one(of_a_lambda(binder).0, last(*val), end(id));
                            self.annotate(*binder, *ty);
                            self.typed(tb);
                            ty,
                            types.extend(ty.map(|it| it.1));
                            } => self.annotate(*n, *ty),
                            } => self.typed(tb),
                        "`_`" => format!("`{name}` is this `_`"),
                        "a hole" => format!("`{name}` is this hole"),
                        "checking this text decided the value of a `_` the message shows"
                        "this `_` was given the value the message shows".to_owned(),
                        (&module, &mut *found),
                        (at, site)
                        (supplied.built.is_some()).then_some(DefSite::Built { module, name })
                        );
                        *by,
                        *placeholder,
                        _ => format!("`{name}` is {describe}, introduced here"),
                        all.text.push_str(antt_text::print::CUT_MARKER);
                        all[at].of_a_signature = true;
                        asked,
                        at.end += by;
                        at.start += by;
                        d.push_str(&format!("boundary {}\n", faces.join(" | ")));
                        d.push_str(&format!("given {phi}\n"));
                        d.push_str(&format!("unfolding {}\n", g.unfolding.join(" ")));
                        held.zip(project.as_ref()),
                        if let cst::FieldDecl::Field {
                        if let cst::LamBinder::Typed(tb) = b {
                        import: None,
                        import: None,
                        let (module, name) = (child.clone(), None);
                        let faces: Vec<String> =
                        lines_of(g)
                        match s {
                        name,
                        name: path.display().to_string(),
                        one(
                        one((it.name, it.eq), last(it.val), toks.span(*close).end);
                        one((it.name, it.name), it.dot, end(it.body));
                        one((it.open, it.colon), it.close, end(id));
                        path: path.display().to_string(),
                        path: path.display().to_string(),
                        self.item(it);
                        Stmt::Bind { binder, val, .. } => {
                        Stmt::Expr(_) => {}
                        Stmt::Let {
                        text,
                        {
                        || aside.iter().any(lost)
                        || e.span.start == d.span.start && lacking.iter().any(follows))
                        || lacks_a_clause && e.span.start == d.span.start
                        }
                        }
                        }
                        }
                        }
                        } = f
                        } => {
                    "\nthe term in the hole does not fit: {}",
                    "\n{} {}",
                    "is analyzed against the signatures of {standing} of them, can't use what depends on the others"
                    && (in_what_lacks(e.span)
                    (own.clone(), Some(there).filter(|t| t.text != own.text))
                    (Span { start, end }, ())
                    )
                    );
                    );
                    ..
                    .and_then(|g| self.built_items.get(&g)?.declared.as_ref());
                    .and_then(|plugin| plugin.place(&child, stated, &session::Placed::Nowhere))
                    .and_then(|p| p.refusal.as_ref())
                    .chain(crate::report::lines_beside_the_context(g))
                    .collect()
                    .expect("a span is entered with its first reading");
                    .filter(|(path, sum)| !crate::interface::still_has(path, sum))
                    .filter(|(s, _)| s.start <= offset && offset < s.end.max(s.start + 1))
                    .item
                    .map(|(path, _)| antt_ide::ReadFile::Module {
                    .map(|(path, at)| in_file(&path, at))
                    .map_or_else(Vec::new, |r| places(&r.related)),
                    .min_by_key(|(s, _)| s.end - s.start);
                    .next()
                    .or_else(|| {
                    // (`cut` speaks of the text's end: a reading that is cut and is not the last says so in words)
                    // (a written `_` and a hole are said to be that; an inferred thing is described)
                    // (also what a built module declares and the kernel holds nothing of, such as a tactic)
                    1 => format!("module {}, which this file's imports depend on, has declarations that were not admitted, so this file is not accepted", named[0]),
                    _ => &mut at_their_use,
                    _ => format!("modules that this file's imports depend on have declarations that were not admitted, so this file is not accepted: {}", named.join(", ")),
                    _ => None,
                    all.cut = next.cut;
                    all.names.extend(next.names.iter().map(|&(mut at, site)| {
                    all.text.push_str(" ∣ ");
                    all.text.push_str(&next.text);
                    antt_text::with_editor_note(crate::report::abridged(e), arena)
                    checked_in(
                    crate::cst::FieldDecl::Field { opened, .. } => opened.as_ref()?.list.as_ref(),
                    crate::elab::InfoKind::Name => &mut readings,
                    crate::report::edit_text(e)
                    crate::report::TO_DECIDE_IT,
                    d + &crate::report::line_of_names(g, &shown, 2)
                    d.push_str(&format!("⊢ {}", crate::report::goal_type_text_behind(g, 2)));
                    end: n.at.end,
                    false => line.to_string(),
                    fields.push(TokIx(k));
                    file: FILE,
                    for b in binders {
                    for f in &rd.fields.items {
                    for it in &cases.cases {
                    for it in &tubes.tubes {
                    for it in fields {
                    for it in items {
                    for s in &block.items {
                    if !g.boundary.is_empty() {
                    if !g.unfolding.is_empty() {
                    if !one_context {
                    if all.cut.is_some() {
                    if let Binder::Typed(it) | Binder::Implicit(it) = it {
                    if let Ok(at) = all.binary_search_by_key(&open.start, |it| it.names.start) {
                    if let Some(phi) = &g.cofibration {
                    item: r.item,
                    kind: token_kind(*k, false),
                    kind: TokenKind::Projection,
                    let (name, path, hash) = (h.name.clone(), h.path.clone()?, h.hash.clone());
                    let (text, held) = ((path.as_ref(), text), self.held.as_deref());
                    let asked = (opts, false, crate::elab::Gather::Nothing);
                    let by = all.text.len() as u32;
                    let end = start + below(6);
                    let mut d = String::new();
                    let shown = lines_of(g).join("\n") + "\n" + &d;
                    let start = below(20);
                    let there = at_its_use.cloned().unwrap_or(t);
                    let words = match describe.as_str() {
                    lhs: cst::LetLhs::Name(n) | cst::LetLhs::Instance(n),
                    match it {
                    None => Some((self.shown.get(&r.site)?.as_str(), None)),
                    one(names, until, end(id));
                    out.push((o, i));
                    push(
                    push(
                    push(*at, "a clause the message names".to_owned());
                    push(*at, "a pattern the message names".to_owned());
                    push(*at, words);
                    readings.clear();
                    readings.push(printed);
                    scope.and_then(|it| as_read.get(it.over.end as usize..item.end as usize));
                    self.binders(&rd.params);
                    self.cof(&f.cof);
                    self.dim(*name);
                    site: r.site,
                    Some((declared, cut)) => Some((declared.as_str(), *cut)),
                    Some((ReadText { name, path, hash }, None))
                    span: at.into(),
                    span: r.occurrence,
                    span: Span::new(label.span.start as usize - 1, label.span.end as usize).into(),
                    start: n.at.start,
                    true => format!("{line}{}", antt_text::print::CUT_MARKER),
                    ty: Some((_, ty)),
                    work.push(body);
                    |(path, name)| antt_ide::ReadFile::Module {
                    || crate::parse::is_the_mark_instance(src, toks, at)
                    || crate::parse::is_the_word_instances(src, toks, at) =>
                    }
                    }
                    }
                    }
                    }
                    }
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
                    }),
                    }),
                    },
                    };
                "native code enabled ({}): what it computes is trusted, not checked",
                "{}: {} : {}{}",
                && let Some(e) = &p.error
                && plain[from..hole.start as usize].chars().all(round)
                && plain[hole.end as usize..to].chars().all(round)
                (fields.iter()).for_each(|f| self.annotate(f.binder(), f.val));
                (g.context.iter().map(crate::report::entry_text))
                (name, TokenKind::Variable)
                (noted.normal_note.take()).map(|why| antt_text::with_editor_note(why, arena));
                (places.filter(|(path, _)| read.iter().all(|it| it.0.path != *path))).map(
                (self.interfaces.iter())
                (span, all)
                (stack, &crate::interface::Taken::Mounted),
                ));
                ));
                ),
                ),
                ..self.options.clone()
                .as_ref()
                .collect(),
                .collect();
                .collect();
                .collect::<Vec<_>>()
                .filter(|(s, _)| s.end <= c)
                .filter(|(s, _)| s.start <= inner.0 && inner.1 <= s.end)
                .filter(|h| module.as_ref() != Some(&h.name))
                .filter(|h| modules.iter().all(|m| m.name != h.name))
                .filter(|t| t.kind != TokenKind::Comment)
                .filter_map(|h| {
                .first()
                .get(&t.span)
                .is_some_and(|(s, _)| s.start > span.start && s.end < span.end)
                .is_some_and(|r| r.occurrence.start > span.start && r.occurrence.end < span.end)
                .iter()
                .join("\n");
                .map(|(declared, cut)| (format!("({module}) {declared}"), cut.map(cut_by)));
                .map(|(site, item)| LeadsTo { site, item })
                .map(|_| {
                .map(|g| {
                .map(|k| token_kind(*k, binding.contains(&t.span))),
                .map(|m| format!("`{}`", m.name))
                .map(|new| !aside().any(|it| it.start <= new.end && new.start <= it.end));
                .map_or_else(Vec::new, |t| self.names_in(t)),
                .max_by_key(|(s, _)| s.end - s.start)
                .min_by_key(|(s, _)| s.end - s.start)
                .node_at(offset)
                .refs_at(offset)
                .strip_prefix("use"))
                .take_while(|t| t.span.start < chosen.end)
                .trim_start()
                // (a filled hole's "does not fit" can name places as an error does)
                // (a note can suggest a limit's flag too: a derived member over its limit)
                // (no place in the text)
                // (not shown)
                // (the scope runs on over blanks and text set aside, where the author may be typing)
                0 => "can't use what depends on them".to_owned(),
                _ => format!(
                _ => {}
                _ => {}
                _ => {}
                _ if open.last() == Some(&true) && pair[1].kind == TokKind::Rw(Rw::Eq) => {
                _ if standing == all => "is analyzed against their signatures".to_owned(),
                assert_eq!(by_the_table, by_a_pass, "at {offset} of {nodes:?}");
                beginning_with(&use_paths, m, module.as_deref()).map(|(_, at)| visible(at));
                break (text, mended);
                context: (!context.is_empty()).then(|| context.join("\n")),
                context: None,
                continue;
                continue;
                crate::elab::error::Related::Abstract { .. }
                crate::elab::error::Related::Clause { at } => {
                crate::elab::error::Related::Decided { placeholder, by } => {
                crate::elab::error::Related::Introduced { name, describe, at } => {
                crate::elab::error::Related::PartOfTheGoal(_)
                crate::elab::error::Related::Pattern { at } => {
                crate::report::closed_over_text(o)
                crate::report::not_determined_text(o),
                cst::Binder::Cof { cof, .. } => self.cof(cof),
                cst::Binder::Typed(tb) | cst::Binder::Implicit(tb) => self.typed(tb),
                cst::Cof::Eq(..) | cst::Cof::Var(_) => {}
                cst::Cof::Forall { name, body, .. } => {
                cst::Cof::Joined(a, _, b) => work.extend([&**b, &**a]),
                cst::Cof::Paren { inner, .. } => work.push(inner),
                cst::Decl::Data(dd) => self.binders(&dd.params),
                cst::Decl::Module { params, .. } => self.binders(params),
                cst::Decl::Record(rd) => {
                cut: shown.last().and_then(|(_, cut)| *cut),
                declared,
                declared: ty.text,
                declared_cut: None,
                declared_cut: ty.cut,
                declared_names: self.names_in(&ty),
                declared_names: Vec::new(),
                Default::default(),
                doc: None,
                doc: None,
                Expr::Do(block) => {
                Expr::Lam { binders, .. } => {
                Expr::Let {
                Expr::Let { .. } | Expr::Unfold { .. } | Expr::Arrow { .. } => {}
                Expr::Pi { binders, .. } => self.binders(binders),
                Expr::Seq(items) => {
                false => Vec::new(),
                first.span.start.max(chosen.start),
                for (names, until) in binders.iter().map(of_a_lambda) {
                for f in &sys.faces {
                for it in &block.items {
                for it in binders {
                for next in readings {
                for open in binders.iter().map(|it| toks.span(cst::binder_toks(it).0)) {
                found.map_err(|why| session::NoModule::by_a_host(path, why)),
                from..u32::MAX
                goal_hovers.entry(whole).or_default().push(noted);
                hash: crate::artifact::sha256(m.src.as_bytes()),
                i.add_reading(readings, printed);
                if !(readings.iter()).any(|r| r.text == printed.text && r.cut == printed.cut) {
                if accounts.insert(i.span) {
                if crate::parse::is_the_mark_pattern(src, toks, at)
                if let Some(o) = stack.pop() {
                implicits_shown: false,
                import: *import,
                instantiated: None,
                instantiated: None,
                instantiated_cut: None,
                instantiated_cut: None,
                instantiated_names: Vec::new(),
                instantiated_names: Vec::new(),
                it if it.closes_bracket() => _ = open.pop(),
                it if it.opens_bracket() => open.push(false),
                item: to.item,
                Item::Elim { cases, .. } => {
                Item::Hcom { tubes, .. } | Item::Com { tubes, .. } => {
                Item::RecTy { fields, close, .. } => {
                Item::SigmaBinder { binder: it, .. } => one((it.open, it.colon), it.close, end(id)),
                kept.push(it);
                kind,
                kind,
                kind,
                kind: "Goal".to_owned(),
                kind: "Note".to_owned(),
                kind: "Unsolved".to_owned(),
                kind: crate::elab::error::ElabErrorKind::ResourceLimit.name(),
                kind: e.kind.name(),
                kind: ResKind::Field,
                kw, ty, eq, in_kw, ..
                labels.insert(i.span);
                last.span.end.min(chosen.end),
                LeadsTo::from(Site {
                let above = &scopes[..scopes.partition_point(|it| it.names.start <= from)];
                let around = self.node_at(first.occurrence.start);
                let at = antt_ide::Span {
                let at = Span::new(t.span.start as usize, last.span.end as usize);
                let built = r
                let by_a_pass = (nodes.iter())
                let by_the_table = smallest_at(&nodes, &table, offset);
                let faces: Vec<String> = g.boundary.iter().map(crate::report::face_text).collect();
                let item = item_around(from);
                let mut all = readings
                let mut readings = readings.into_iter();
                let name = crate::names::shown(&e.name).into_owned();
                let projection = self.projections.contains(&first.occurrence);
                let readings = match kind {
                let readings = node_types.entry(i.span).or_default();
                let readings = readings.entry(i.span).or_default();
                let rest =
                let rest = rest.map_or(0, |it| it.trim_start().len() as u32);
                let scope = above.last().filter(|it| from < it.names.end);
                let site = self.def_site(site)?;
                m.decls.iter().filter(|d| d.stands_in()).count(),
                match built {
                match cut.is_some() && k + 1 < shown.len() {
                message,
                message,
                message,
                message.push('\n');
                message.push_str(&format!(
                message.push_str(&format!(
                message.push_str(&format!("\nnote: {n}"));
                message.push_str(&format!("\n{line}"));
                message.push_str(&format!("boundary {}\n", faces.join(" | ")));
                message.push_str(&format!("given {phi}\n"));
                message.push_str(&format!("unfolding {}\n", g.unfolding.join(" ")));
                message.push_str(&line);
                message: antt_text::with_editor_note(note.words(), arena),
                message: format!("module `{written}` has {all} declaration(s) that were not admitted. This file {so}, and is not accepted yet"),
                message: match through.len() {
                message: message.clone(),
                message: worded(e),
                name: m.name.clone(),
                name: source.name.clone(),
                named.push(format!("{} more", through.len() - named.len()));
                names: Vec::new(),
                no_module @ Err(_) => session::try_check_found(text, no_module, opts),
                None => (t, None),
                None => stated.map(|path| in_file(path, Span::default())),
                None,
                not_apart @ session::SessionRefused::NotApart(_) => not_apart.to_string(),
                noted.span = whole;
                o.id,
                o.ty.glued,
                occurrence: i.span,
                of_a_signature |= scope.is_some_and(|it| it.of_a_signature);
                Ok((module, mut found)) => {
                one((*kw, ty.map_or(*eq, |it| it.0)), *in_kw, end(id));
                one((line.name, line.name), line.dot, end(line.body));
                out.extend(segments.map(|label| Token {
                out.push(p);
                out.push(Token {
                path,
                path,
                path: source.path.display().to_string(),
                project.looked.clone(),
                project.said.clone(),
                related: (g.probe.as_ref())
                related: places(&e.related),
                related: Vec::new(),
                related: Vec::new(),
                related: Vec::new(),
                related: Vec::new(),
                related: Vec::new(),
                resolve.plugins(),
                return Err(WOULD_NOT_PARSE.to_owned());
                return None;
                return Some((*s, t));
                scope.map_or(from, |it| it.over.start)..past(item.end).min(item.end - rest + 1)
                self.at.map(|at| (at, true)),
                self.def_site(LeadsTo {
                self.dim(line.name);
                self.enablers.as_ref(),
                self.keeps,
                self.tubes(tubes);
                session::enabled_by(&enabled, natives, &by)
                session::operators::brought(&module, text, &mut *resolve, natives, stack),
                session::operators::of_file(path, text, natives, stack),
                session::SessionRefused::Arena(r) => antt_text::not_analyzed(r.arena, &r.why),
                severity,
                severity,
                severity: Severity::Error,
                severity: Severity::Error,
                severity: Severity::Information,
                severity: Severity::Information,
                severity: Severity::Warning,
                site.file = FILE;
                site: to.site,
                Some((at, kind_at.get(&at).filter(|k| **k != ResKind::Module)?))
                Some((at, site(n.of)?))
                Some(antt_ide::NameInText { span, site })
                Some(around.filter(|_| projection)?.1)
                Some(own) => {
                Some(supplied) => (plugins.of_module(&child))
                Some(TokenKind::Keyword)
                span: (*span).into(),
                span: antt_ide::Span::visible(text, 0, 0),
                span: antt_ide::Span::visible(text, 0, 0),
                span: span.into(),
                span: t.span.into(),
                span: visible(at),
                span: visible(e.span),
                span: visible(g.span),
                span: visible(note.at),
                span: visible(o.span),
                span: visible(span),
                text: lines.collect::<Vec<_>>().join("\n"),
                through.push(m);
                tokens().all(|t| held.start <= t.span.start && t.span.end <= held.end)
                TokKind::LBrace => open.push(coming.pop_if(|it| *it == open.len()).is_some()),
                TokKind::Rw(Rw::Colon | Rw::Where) => _ = coming.pop_if(|it| *it == open.len()),
                TokKind::Rw(Rw::Record) => coming.push(open.len()),
                true => lines_of(&gs[0]),
                types.extend(ty.map(|it| it.1));
                types.push(*cod);
                types_within,
                unadmitted(m),
                Vec::from_iter(it.fields.items.iter().flat_map(|it| match it {
                whole.end = whole.end.max(close + 1);
                whole.start = whole.start.min(open);
                within = block_at(&blocks, from).map_or("", |it| &it.1);
                | crate::elab::error::Related::Beneath { .. }
                | crate::elab::error::Related::Guessed { .. }
                | crate::elab::error::Related::HeadOf(_) => {}
                | crate::elab::error::Related::NotInScope { .. }
                | crate::elab::error::Related::PartLeft(_) => {}
                | crate::elab::error::Related::RefusedAt { .. }
                | crate::elab::error::Related::Unlike { .. }
                |it: &recovery::Aside| it.declares.is_some() && it.declares.as_deref() == its;
                || e.kind == MissingCases && lacks_a_clause
                || e.kind == Scope
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } => self.annotate(*n, *ty),
                })
                })
                })
                })
                }))
                }));
                }),
                });
                },
                };
                };
            && !built_items.contains_key(&g)
            && !self
            && !self
            && (m.decls.iter()).any(|d| d.status != session::Status::Admitted)
            && asked.insert(site)
            && let Some((file, at)) = plugin.place(&m.name, m.path.as_deref(), &m.placed(site.span))
            && let Some(plugin) = plugins.of_module(&m.name)
            && site.span.is_a_place_of(&m.src, m.handles.len())
            (
            (
            (_, inst) => (as_written(), inst),
            (aside.iter()).any(|it| (d.span.start..until).contains(&it.span.start));
            (g.kernel, LeadsTo { site, item })
            (headers.iter())
            (it.right.start <= hole.start && hole.end <= it.right.end)
            (r.site, r.item) = (field.site, field.item);
            (seed >> 16) % n
            (self.nodes[..to].iter())
            (self.resolver.as_deref(), self.held.as_deref()),
            (self.resolver.as_deref(), self.held.as_deref()),
            (self.tokens[first..].iter())
            (Some(first), Some(last)) => (
            (Some(project), found)
            (true, Some(t)) => match self.types.get(&first.occurrence) {
            )
            )
            )
            ),
            ),
            ),
            ),
            ),
            );
            );
            );
            ..opts
            ..self
            ..self
            ..self
            .any(|row| row.occurrence == r.occurrence)
            .binary_search_by_key(&key(&span), |(s, _)| key(s));
            .chain(
            .chain(
            .chain([path.as_str()])
            .chain(children)
            .chain(placed)
            .chain(self.child_at(offset).cloned())
            .chain(self.names_of_the_header.iter().cloned())
            .chain(self.project.as_ref().and_then(Located::changed))
            .cloned();
            .collect()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect();
            .collect();
            .collect::<Vec<_>>();
            .copied(),
            .errors
            .filter(|(held, _)| {
            .filter(|(it, _)| at.start <= it.start && it.end <= at.end)
            .filter(|(name, _)| met.insert(name.clone()))
            .filter(|(s, _)| within(s))
            .filter(|_| first.kind != ResKind::Module)
            .filter(|at| text[*at as usize..].starts_with('*')),
            .filter(|e| aside.is_empty() || !scope(e));
            .filter(|e| e.in_scope && e.name != "_")
            .filter(|glob| offset < glob.at.end || glob.star == Some(offset))
            .filter(|it| around.starts_with(&*it.within))
            .filter(|it| it.holds.contains(&offset) && not_told(it))
            .filter(|r| r.kind != ResKind::Hole)
            .filter_map(|&(span, site)| {
            .filter_map(|(it, both)| Some((*it, both.strip_prefix(ty)?.strip_prefix('\n')?)))
            .filter_map(|n| {
            .filter_map(|r| {
            .filter_map(|r| {
            .find(|(beginning, _)| m.is_imported_as(file, beginning))
            .find(|(it, _)| at == (*it).into() || at == self.whole(*it).into())
            .find(|end| printed.text.is_char_boundary(*end))
            .flat_map(|glob| glob.brought.iter().chain(&glob.joined)))
            .flat_map(|g| g.context.iter().rev().chain(&g.opened))
            .flat_map(|it| it.under.iter().copied().chain([it.name, it.local()]));
            .get(next_comment)
            .is_some_and(|c| c.start <= i && i < c.end)
            .is_some_and(|t| t.span.start == offset && t.kind == TokenKind::Projection);
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .last()
            .map(|(beginning, at)| (beginning, *at))
            .map(|(source, import)| antt_ide::ReadFile::Module {
            .map(|(span, readings)| {
            .map(|e| {
            .map(|it| (it.name.clone(), it.kind));
            .map(|it| (text.len() - it.trim_start().len()) as u32)
            .map(|it| it.1)
            .map_err(|refused| refused.to_string())
            .max_by_key(|(s, _)| s.end - s.start)
            .nodes
            .or(at_its_use)
            .or_else(|_| crate::token::lex_with(written, crate::token::Guests::none_on(stack)));
            .or_else(|| declared_at.get(&KernelRef::Field(d)))
            .or_else(|| declared_at.get(&KernelRef::Sealed(d)))
            .or_else(|| self.types.get(&first.occurrence))
            .or_else(|| {
            .rev()
            .skip(1)
            .unwrap_or(0);
            .zip(places)
            // (`cut` speaks of the text's end: a line that is cut and is not the last says so in words)
            // (a hole that recovery put in: hover shows its goal over the whole stretch, and it has no diagnostic)
            // (a label of a record type with no name binds the field in the later fields' types)
            // (a module that is given terms stands for a function of antt's making)
            // (a name on a `mod` line has no row)
            // (a projection `.f` has no node of its own: the smallest around its first character is `t.f`)
            // (a range of the text, or a ticket; a tactic's row lies past the text's end, and is no place)
            // (a stretch past the end: no types, so every group goes as in a check)
            // (its own type, as its context has it. Beneath it, if that reads otherwise: what its place expects, or, where the variable
            // (most such texts are one printing, but a `rw`'s is put together)
            // (on a `use` line a path's first segments may be its module, with a row of its own: no projection follows that)
            // (the blanks that wait for the hole: no obligations, so they have no diagnostic of their own)
            // (the nodes are sorted by where they start)
            // (the reason its normal form is not shown can quote a kernel refusal: noted once,
            // a hole's row points at itself: there is nowhere to go
            // around the position (spec §7.3)
            // binders are the hover's context; the diagnostic is what a reader scans)
            // heads an application, its type at that use)
            // here, for this line and for the hover)
            // lines: where the branches' contexts differ, each section begins with its own.
            // not on a name: a `_` that binds answers with the type of what it binds; else the smallest elaborated node
            // one section per goal (a hole under a disjunction may read differently per branch). A goal's texts are read under its own
            // the goal with what is assumed there and the boundary the filler must extend (the
            _ => (chosen.start, chosen.end),
            _ => i.add_reading(node_types.entry(i.span).or_default(), printed),
            _ => None,
            _ => return None,
            _ => rows,
            _ => Vec::new(),
            _ => {}
            _ => {}
            _ => {}
            _ if accounts.contains(&i.span) => {}
            _ if blanks.contains(&t.span) => Some(TokenKind::Binder),
            _ if children.contains(&t.span) => Some(TokenKind::Module),
            _ if matches!(i.about, crate::elab::About::Head(..)) => {
            all.filter(|(path, _)| *path != project.file)
            allow_holes,
            allow_holes: options.allow_holes,
            aside: Vec::new(),
            at: from,
            at: glob.at,
            at: None,
            axioms: options.axioms,
            b'(' => stack.push(i),
            b')' => {
            blanks: Set::default(),
            blocks: Vec::new(),
            bound: Vec::new(),
            brought: names_brought(&glob.brought, by_name),
            built_items.insert(g, BuiltItem { name, declared });
            built_items: Map::default(),
            built_modules: Map::default(),
            by_lines: Vec::new(),
            by_statement: options.by_statement,
            cache: options.cache,
            cache_below: options.cache_below,
            carry: None,
            caught: Vec::new(),
            checked_in(held, (path, text), (&module, found), (opts, keeps, what))
            children: Vec::new(),
            children_of(text, toks, cst, module, &mut **resolve, &plugins)
            colored.extend(all.into_iter().filter(is_aside));
            colored.sort_by_key(|t| t.span.start);
            comments: &comments,
            computed.push((i.span, i.ty));
            computed: Vec::new(),
            computed_types: false,
            context: None,
            context: None,
            continue;
            continue;
            continue;
            continue;
            crate::cst::Decl::Open(it) => vec![&it.using],
            crate::cst::Decl::Record(it) => {
            cst,
            cut: i.cut.map(cut_by),
            declaration: crate::names::shown(&c.declaration).into_owned(),
            declared: declared.text,
            declared: ty.text,
            declared_cut: declared.cut,
            declared_cut: ty.cut,
            declared_names: self.names_in(&declared),
            declared_names: self.names_in(&ty),
            diagnostics.push(Diagnostic {
            diagnostics.push(Diagnostic {
            diagnostics.push(Diagnostic {
            diagnostics.push(Diagnostic {
            diagnostics.push(Diagnostic {
            diagnostics.push(Diagnostic {
            diagnostics: vec![Diagnostic {
            doc: None,
            doc: None,
            during: c.during.name().to_string(),
            edits.retain(|_| parses.next() == Some(true));
            enablers: None,
            enablers: Some(by),
            end: offset + 1,
            Err(_) if crate::parse_file_with(text, stack, &plugins).is_err() => Ok(None),
            Err(refusal) => Err(refusal.render(text)),
            Expr::Arrow { cod, .. } => types.push(*cod),
            Expr::Do(block) => {
            Expr::Lam { binders, .. } => {
            Expr::Let {
            Expr::Pi { binders, .. } => {
            Expr::Pi { binders, cod, .. } => {
            Expr::Seq(_) | Expr::Arrow { .. } | Expr::Unfold { .. } => {}
            Expr::Seq(items) if let [Item::Paren { inner, .. }] = items[..] => types.push(inner),
            false => ("ImportHasHoles".to_owned(), Severity::Information),
            false => Ok(hole),
            file,
            file: FILE,
            files: Map::default(),
            folds: options.folds,
            for e in &o.decided_by {
            for line in crate::report::blanks_that_wait(g) {
            for line in crate::report::tried_lines(o) {
            for offset in 0..30 {
            for_a_report: false,
            globals,
            globs: Vec::new(),
            goal_hovers.entry(noted.span).or_default().push(noted);
            goals: Vec::new(),
            header,
            heads: options.heads,
            held: None,
            holding.insert((size(k), k));
            holding.remove(&(size(k), k));
            holds,
            if !g.boundary.is_empty() {
            if !g.unfolding.is_empty() {
            if !kept.iter().any(|r| r.text == it.text && r.cut == it.cut) {
            if !out.contains(&p) {
            if edits.is_empty() {
            if edits.len() == had {
            if i.kind == crate::elab::InfoKind::Label {
            if let Item::Coe { line, .. } | Item::Com { line, .. } = it {
            if let Some((at, k)) = value {
            if let Some((s, t)) = (self.nodes[from..to].iter())
            if let Some(n) = &o.note {
            if let Some(p) = &g.probe
            if let Some(phi) = &g.cofibration {
            if let Some(whole) = put_aside(g.span.start, g.span.end) {
            if open < span.start && span.start <= close && close < span.end {
            if resolve.no_module(&child).is_some() {
            if site.file == file {
            if span.start <= open && open < span.end && span.end <= close {
            if through.len() > named.len() {
            implicits_shown: options.implicits_shown,
            instantiated: instantiated.map(|t| t.text),
            instantiated: None,
            instantiated_cut: instantiated.as_ref().and_then(|t| t.cut),
            instantiated_cut: None,
            instantiated_names: instantiated
            instantiated_names: Vec::new(),
            interfaces: crate::interface::Taken::Mounted,
            interfaces: Vec::new(),
            is_a_variable: matches!(r.kind, ResKind::Local(_)),
            Item::Coe { line, .. } => self.dim(line.name),
            Item::CofParen { cof, .. } | Item::CofBrack { cof, .. } => self.cof(cof),
            Item::Com { line, tubes, .. } => {
            Item::Hcom { tubes, .. } => self.tubes(tubes),
            Item::RecTy { fields, .. } => {
            Item::SigmaBinder { binder, .. } => self.typed(binder),
            Item::Sys(sys) => {
            item_encoder: options.item_encoder,
            joined: names_brought(&glob.joined, by_name),
            keeps: false,
            keeps: true,
            keeps_files: |_| true,
            keeps_records: options.keeps_records,
            kept: None,
            kernel: options.kernel,
            kind => lexical_kind(kind),
            kind @ (crate::elab::InfoKind::Name | crate::elab::InfoKind::HeadAtItsUse) => {
            kind: "NativeCode".to_owned(),
            kind: "UnusedUse".to_owned(),
            kind: crate::report::AXIOM_NOT_ACCEPTED.to_owned(),
            kind: e.kind.name(),
            kind: n.kind,
            kind: token_kind(r.kind, false),
            kind: token_kind(same[0].1.kind, false),
            kind: TokenKind::Comment,
            kind: TokenKind::Field,
            kind: w.kind().to_owned(),
            kw: open, close, ..
            let (_, path, of) = toks.in_a_block((*name)?)?;
            let (all, standing) = (
            let (from, to) = (it.right.start as usize, it.right.end as usize);
            let (kind, severity) = kind(in_error(m));
            let (kind, severity) = kind(through.iter().any(|m| in_error(m)));
            let (mut site, item) = (g.site, Some(id));
            let (span, ty) = self.blank_at(offset).or_else(|| self.node_at(offset))?;
            let (text, written) = split::with_edits(before, edits);
            let all = project.looked.changed().into_iter();
            let all = tokens(written, &raw, &[], &comments, &[], &Set::default());
            let aside = || mended.iter().flat_map(|it| &it.aside).map(|it| it.span);
            let at = self.cst.expr_span(self.toks, ty);
            let at = toks.span(*kw).start..toks.span(cst.last_of_a_decl(d)).end;
            let child = format!("{module}.{}", toks.text(src, name));
            let comments = session::comments(&raw);
            let context = match one_context {
            let declared = gs
            let declared = session::declared_as_admitted(&globals, &table, g, stack, whole_types)
            let follows = |item: &std::ops::Range<u32>| item.end == item_around(e.span.start).start;
            let found = &mut **resolve.insert(found);
            let found = resolver(path, stack);
            let found = session::resolver_under(
            let from = self.nodes.partition_point(|(s, _)| s.start <= o);
            let g = &noted;
            let had = edits.len();
            let held = held.zip(project.as_ref());
            let import =
            let its = e.span.holds_in(text).then(|| e.span.text(text));
            let lines = shown.iter().enumerate().map(|(k, (line, cut))| {
            let lines_of = |g: &crate::report::Goal| -> Vec<String> {
            let lost =
            let marks = self.toks.layout_on_one_line(at);
            let mended = mended(&text, &found, limits.stack);
            let message = antt_text::analysis_stopped(&limit, arena);
            let message = match refused {
            let module = table.home.mounts.written(module);
            let mut message = format!(
            let mut message = String::new();
            let mut named: Vec<String> = (through.iter().take(3))
            let mut nodes: Vec<(Span, ())> = (0..below(12))
            let mut noted = g.clone();
            let mut parses = (written.iter())
            let mut segments = crate::token::segments(src, t.span);
            let name = item.and_then(|g| Some(self.built_items.get(&g)?.name.clone()));
            let name = session::whole_name_of(&globals, &table, g).to_string();
            let one_context = gs.iter().all(|g| lines_of(g) == lines_of(&gs[0]));
            let opts = change(session::CheckOptions {
            let p = antt_ide::RelatedPlace {
            let path = m.path.clone()?;
            let project = Located::ask(path);
            let site = match &text.plugin {
            let so = match standing {
            let Some((written, at)) = beginning_with(&uses, m, module.as_deref()) else {
            let source = ReadText {
            let stated = text.path.as_deref();
            let table = Stretches::new();
            let text = format!("{} : {ty}", self.toks.written(self.src, name));
            let text = format!("{} : 𝕀", self.toks.written(self.src, name));
            let text = resolve.read(&child).ok()?;
            let to = self.nodes.partition_point(|(s, _)| s.start <= c);
            let ty = one_line(self.src, self.comments, &marks, at);
            let ty = self.within_the_limit(ty.clone());
            let types_within = (self.options.types_within).map(|_| Span::at(text.len() + 1));
            let value = segments.by_ref().find_map(|last| {
            let what = typed.map_or(Default::default(), crate::elab::Gather::Types);
            let within = |(_, text): &(_, &str)| site.span.end as usize <= text.len();
            limits: options.limits,
            lists_tactics: |_| false,
            long: [false; 2],
            m.decls.iter().filter(|d| s.contains(&d.status)).count()
            match b {
            match c {
            match d {
            match e {
            match found {
            match it {
            match pair[0].kind {
            match r {
            message,
            message.push_str(&crate::report::line_of_names(g, &message, 2));
            message.push_str(&format!("⊢ {}", crate::report::goal_type_text_behind(g, 2)));
            message: crate::report::header_warning_text(w),
            message: crate::report::unused_use_text(leaf.text(text)),
            message: format!(
            message: worded(e),
            module: module.to_string(),
            modules,
            name: n.name.clone(),
            name: r.occurrence.text(text).to_owned(),
            name: same[0].0.to_string(),
            Named::Item(item) => item_named(item),
            Named::Variable(byte) => rows_at(&resolutions, byte).first().map(|r| {
            names,
            names,
            names_of_the_header: Vec::new(),
            native_texts: Map::default(),
            natives: options.natives,
            next_comment += 1;
            no_advice: false,
            nodes.dedup();
            nodes.sort_by_key(|(s, _)| (s.start, s.end));
            nodes: Vec::new(),
            None => (
            None => one(*lhs, *body, SidesOf::Clause),
            None => session::Enablers::of_antt(),
            None => split::left_open(&edit.written(), goals, &checked).map_or(Ok(checked), Err),
            normal_form_of: None,
            noted.normal_note =
            of(m, &[Status::Rejected, Status::Unsolved, Status::Skipped]) > 0
            of_a_signature,
            of_a_signature,
            Ok(formatted) => Ok(Some(formatted)),
            open, colon, close, ..
            options,
            out.push((at, smallest));
            out.push(Token {
            over,
            parens: Map::default(),
            parts_of_the_goal: options.parts_of_the_goal,
            passes: options.passes,
            path: path(&now).or_else(|| path(self)),
            placed.insert(site, (file.display().to_string(), at.into()));
            placed: Map::default(),
            places: None,
            plugins,
            Printed {
            progress: None,
            project,
            projected.extend(names.first().map(|&(_, to)| Resolution {
            projections: Set::default(),
            put_aside(e.span.start, e.span.start + 1).is_some()
            read: Vec::new(),
            record_info: true,
            refs: Vec::new(),
            refused: Some(message),
            related: Vec::new(),
            related: Vec::new(),
            related: Vec::new(),
            related: Vec::new(),
            related: Vec::new(),
            ResKind::Def | ResKind::Con | ResKind::Sort | ResKind::Record | ResKind::Ruleset => {
            ResKind::Lifted => item_around(from).start..past(item_around(from).end),
            ResKind::Local(_) | ResKind::LevelParam => {
            resolver: None,
            resolver: Some(resolver),
            return Err(A_COMMENT.to_owned());
            return Err(IN_A_PROBE.to_owned());
            return None;
            return None;
            return None;
            return None;
            return printed;
            return self.hover(chosen.start);
            return self.hover(span.start);
            return Some(DefSite::Built { module, name });
            return Some(DefSite::OtherFile { path, span });
            return Some(DefSite::OtherFile { path, span });
            return Some(DefSite::ThisFile(span));
            return Some(Hover {
            return Some(Hover {
            return SurfaceAnalysis::only(text, message, project);
            return SurfaceAnalysis::only(text, message, project);
            rows: Default::default(),
            seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            self.annotate(n, tb.ty);
            self.cof(&t.cof);
            self.dim(t.name);
            self.native_texts.get(&site.file).copied().filter(within)
            self.options.clone(),
            self.shown.insert(self.site(name), text);
            self.shown.insert(self.site(name), text);
            session::try_check_gathering_by_need(text, module, found, (opts, what, keeps))
            session::try_check_with(text, module, found, (opts, keeps))
            session_wanted: false,
            severity: Severity::Error,
            severity: Severity::Error,
            severity: Severity::Information,
            severity: Severity::Warning,
            severity: Severity::Warning,
            shown: &mut shown,
            shown: Map::default(),
            shows_goals: |_, _| false,
            sides: Vec::new(),
            signatures: Default::default(),
            sites: (n.to.iter().filter_map(|to| self.def_site(*to))).collect(),
            smallest: Default::default(),
            smallest_goal: Default::default(),
            Some((at, format!("{path}."), of.1))
            Some((module, mut resolve)) => (
            Some((source, import))
            Some((Span::at(at as usize), asked)),
            Some((toks.span(name), site))
            Some(_) => one(*lhs, *body, SidesOf::ClauseWithWhere),
            Some(_) => session::Enablers::of_a_host(),
            Some(DefSite::OtherFile { path, .. }) => Some(path),
            Some(refusal) => Err(crate::report::abridged(&refusal.words())),
            Some(row) if a_dot && row.occurrence.end == offset => &[],
            Some(TokenKind::Hole)
            span: (*c).into(),
            span: first.occurrence.into(),
            span: it.into(),
            span: self.toks.span(t),
            span: self.whole(*span).into(),
            span: visible(at),
            span: visible(e.span),
            span: visible(leaf),
            span: visible(Span { start: 0, end: 0 }),
            span: visible(w.at()),
            src: text,
            stack,
            star: (text[glob.at.end as usize..]
            start: offset,
            std::path::Path::new(path),
            table,
            text,
            text: whole.map_or_else(|| i.ty.clone(), str::to_owned),
            through.sort_by_key(|m| !in_error(m));
            to: (same.iter().map(|&(_, r)| (r.site, r.item)))
            tokens: Vec::new(),
            TokKind::Name
            TokKind::Name | TokKind::QName => kind_at
            toks,
            true => ("ImportHasErrors".to_owned(), Severity::Error),
            true => Err("this part doesn't parse. Fix the syntax error first".to_owned()),
            type_limit: None,
            typed: None,
            types: Map::default(),
            types_within: options.types_within,
            unfoldable: n.unfoldable,
            unfoldable: same.iter().all(|(_, r)| r.unfold),
            untyped: Vec::new(),
            use crate::elab::error::ElabErrorKind::{MissingCases, Scope};
            uses: Map::default(),
            what: c.what.clone(),
            whole_types: options.whole_types,
            within: within.into(),
            {
            {
            {
            |e: &&crate::elab::error::ElabError| e.kind == crate::elab::error::ElabErrorKind::Scope;
            |it: &Bound| !it.is_a_variable || hole.is_none_or(|(at, _)| at.start <= it.at);
            |m: &session::ModuleReport| m.decls.len() - of(m, &[Status::Admitted, Status::Axiom]);
            || !self.untyped.iter().any(holds)
            || self.tokens[..before].last().is_some_and(a_comment)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            }],
        !(self.path.is_file() && std::fs::read(&self.path).is_ok_and(same))
        !matches!(m.checked_file, session::CheckedFile::Held(_))
        !rows_at(&resolutions, r.occurrence.start)
        "surface"
        && let Some(toks) = &toks
        &self,
        &self,
        &self,
        &self,
        (before.kind == TokenKind::Comment && offset < before.span.end).then_some(before.span)
        (checked.map_err(|limit| antt_text::analysis_stopped(&limit, limits.arena_capacity())))?
        (edit, goals): (&Edit, &[crate::report::Goal]),
        (globs
        (in_the_goal.chain(in_the_text))
        (module, file(r.site.file), at.start, at.end, r.item)
        (nodes.iter().zip(0..)).peekable(),
        (None, false, None),
        (None, None),
        (now.said != self.said).then(|| antt_ide::ReadFile::Project {
        (opts, keeps, crate::elab::Gather::Nothing) => {
        (opts, keeps, what) => {
        (path, before): (&str, &str),
        (path.match_indices('.').map(|(dot, _)| &path[..dot]))
        (printed.names.iter())
        (read.iter())
        (readings.into_sorted())
        (resolutions.iter()).filter(|r| r.site.file == FILE && r.site.span == r.occurrence);
        (self.computed.iter())
        (self.goals.iter()).any(|(at, _)| at.start < hole.start && hole.end < at.end)
        (self.goals.iter()).rfind(|(at, _)| at.start <= offset && offset <= at.end)
        (Some(toks), Some(cst), Some(module), Some(resolve)) => {
        (span, kept)
        (steps(d).saturating_add(sum.0), sum.1 + micros(d))
        )
        )
        );
        ..
        ..session::CheckOptions::under(limits)
        .chain(
        .chain(inside.flat_map(|it| it.2.leaves(false, false)))
        .chain(texts.map(|t| t.span))
        .collect()
        .collect()
        .collect()
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .copied()
        .filter(|at| !labels.contains(at))
        .filter(|d| typed.is_some() || !d.errors.is_empty()))
        .filter(|it| (it.0.start..=it.0.end).contains(&at));
        .filter(|m| m.plugin.as_ref().is_some_and(|s| s.built.is_some()))
        .filter(|m| m.plugin.is_none())
        .filter(|m| m.plugin.is_some())
        .filter(|r| r.site.file == FILE && r.site.span == r.occurrence)
        .filter(|t| matches!(t.kind, TokKind::Text | TokKind::Numeral(_)));
        .filter(|t| t.kind == TokKind::Rw(Rw::Underscore) && types.get(&t.span).is_some())
        .filter_map(|(name, _)| {
        .filter_map(|m| m.path.as_ref().map(|p| (m.file, p.display().to_string())))
        .filter_map(|m| {
        .flat_map(|(o, c)| [(o, (o, c)), (c, (o, c))])
        .flat_map(|n| n.to.iter().copied())
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .map(worded)
        .map(|((s, _), k)| (s.end.max(s.start + 1), k))
        .map(|(id, g)| {
        .map(|(module, c)| antt_ide::Caught {
        .map(|e| Diagnostic {
        .map(|glob| GlobSeen {
        .map(|it| (it.spelling.clone(), token_kind(it.kind, false)))
        .map(|leaf| (leaf.whole(text, toks), leaf.places(text, toks)))
        .map(|m| (m.file, m))
        .map(|m| (m.file, m.name.clone()))
        .map(|r| (crate::names::shown(&r.spelling), r))
        .map(|r| r.occurrence)
        .map(|same| NameBrought {
        .map(|t| t.span)
        .next();
        // (a fixed run of small numbers)
        // (A node begins and ends at a token of its own. So what must lie in it is the stretch from its first token to its last: a parenthesis at
        // (a read of a FIFO would wait for ever)
        // (a record's field and a sealed constant are definitions to the kernel, and have rows of their own kinds)
        // (a stretch that ends before it begins is none)
        // (a term in the hole may bind variables of its own)
        // (a text that is no module is formatted with no plug-in)
        // (an axiom is no fault of the module's: what depends on it is usable)
        // (and each text that was read for its header alone: which modules there are, and who may name them, rests
        // (every field is named: whoever adds one says whose it is)
        // (holes alone are work in progress, like the file's own goals)
        // (of each open bracket: whether it is a record's; and the depths of the `record`s whose braces are to come)
        // (right behind a word, the word is meant)
        // (so does a name that was chosen with what stands around it, as in parentheses)
        // (the arena can fill outside any declaration's elaboration, while an import's cache file
        // (the nodes are sorted by where they start)
        // (the text of a plug-in's module need not be its file's: [`crate::plugin::Plugin::place`])
        // (what was put aside may declare the other names that are missing)
        // (where a part of the text was put aside, these errors may come from that alone, and are left out)
        // a comment starts no term, so it shows nothing, whatever term stands around it
        // a hole: its goal — the type (with what is assumed and the boundary to extend) over its
        // a name alone, or a part of one, answers as it does at a position: as declared, and at this use
        // a parenthesis answers the term it encloses, even flush against a name (the name
        // a stretch of a comment is no term
        // a variable with no written annotation: its elaborated type is all there is
        // an undetermined implicit, level argument or `_`: where it arose, what decides it
        // constructor checked here — its type with this use's implicits and levels filled in),
        // context, as the report has it (spec §7.2); inside a probe's CONTENTS (`{! e !}`) a name
        // either end, as in `(f a)` of `(f a) b`, is outside every node.)
        // else, of a name that heads an application, its type at that use, else the name's own entry (a head whose
        // every candidate's signature, one per line, while the name is not disambiguated
        // every declaration's errors, a skipped group's scope error included
        // loads, say: that unwinds past the session, and the file's one answer is why)
        // on it. No place in this text names it)
        // or subterm of `e` answers for itself, the braces and the rest for the goal
        // table counts the position just past a name as the name's)
        // the modules that only other modules import have no import here: one entry for them all, at
        // the stretch's tokens (comments apart, which belong to no term)
        // the top of the document, naming the first few
        // the type at this use: the node recorded at exactly this occurrence (a bare name or
        // use was not noted, a binder or pattern variable at the place that binds it)
        // where a name in the printed type is bound or declared; one with no such place is left out
        _ => &[],
        _ => &[],
        _ => None,
        _ => None,
        _ => None,
        _ => Vec::new(),
        all.flat_map(move |it| rows(it.0).map(move |r| (it.1.trim_end().to_string(), r)))
        all.into_iter().cloned().collect()
        all.push(Scope {
        allow_holes: bool,
        analyze_in(
        Annotations {
        antt_text::with_editor_note(crate::report::abridged(&e.words()) + &flags, arena)
        arena,
        aside.iter().map(|it| it.span).find(holds)
        aside: aside.iter().map(|it| it.span).collect(),
        blanks,
        blocks,
        bound,
        Box::new(analyze_in(path.as_ref(), text, opts, resolver, how))
        Box::new(self.analysis(path, text))
        Box::new(shown::Kept {
        built_items,
        built_modules,
        by_lines,
        cache,
        caught,
        change: impl FnOnce(session::CheckOptions) -> session::CheckOptions,
        children,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        colored.extend(labels.map(|it| Token {
        colored.retain(|t| !is_aside(t));
        colored.sort_by_key(|t| t.span.start);
        comments,
        comments: &[],
        computed,
        crate::parse_file_with(text, stack, &plugins).map(drop)
        crate::report::CutBy::Answer => antt_ide::Cut::Answer,
        crate::report::CutBy::Caller => antt_ide::Cut::Caller,
        crate::report::CutBy::Display => antt_ide::Cut::Display,
        crate::report::CutBy::Type => antt_ide::Cut::Type,
        cst,
        cst: &cst,
        cst::Decl::Def { lhs, body, wh, .. } => Some(match wh {
        cst::Decl::Module { kw, name, .. } => {
        cst::Decl::Sig { ty, .. } => Some(*ty),
        decls,
        Default::default(),
        diagnostics,
        diagnostics.push(Diagnostic {
        diagnostics.push(Diagnostic {
        diagnostics.push(Diagnostic {
        diagnostics.push(Diagnostic {
        edits: &mut Vec<Edit>,
        edits: &mut Vec<Edit>,
        Err(limit) => {
        Expr::Seq(items) => &items[..],
        file,
        files,
        for &n in &tb.names {
        for (_, &(open, close)) in self.parens.sorted() {
        for (_, it) in all {
        for (k, pair) in (0..).zip(toks.toks.windows(2)) {
        for _ in 0..500 {
        for b in bs {
        for d in &self.cst.decls {
        for e in (d.errors.first().into_iter().chain(more)).filter(|e| !of_a_lack(e)) {
        for e in self.cst.exprs() {
        for g in &d.goals {
        for it in items {
        for m in (modules.iter()).filter(|m| m.stopped.is_none() && unadmitted(m) > 0) {
        for note in &d.noted {
        for o in d.obligations.iter().filter(|o| !in_what_lacks(o.span)) {
        for r in related {
        for t in &tubes.tubes {
        globals,
        globs,
        globs,
        goals: goal_hovers.into_sorted().collect(),
        header_warnings,
        headers,
        held.check(text, (module, &mut *found), (&at.said, &at.looked), &asked)
        if !through.is_empty() {
        if (self.comment_at(chosen.start)).is_some_and(|comment| chosen.end <= comment.end) {
        if chosen.end < chosen.start {
        if comments
        if hole.text(text) != hole.text(&recovery::without_comments(text)) {
        if i.kind == crate::elab::InfoKind::Computed {
        if let (Some(g), Some(module)) = (to.item, built_modules.get(&to.site.file))
        if let crate::elab::InfoKind::Projection | crate::elab::InfoKind::Label = i.kind {
        if let Ok(raw) = lexed {
        if let Some(&(o, c)) = self.parens.get(&offset) {
        if let Some((path, span)) = self.placed.get(&site).cloned() {
        if let Some((span, gs)) = smallest_at(&self.goals, &self.smallest_goal, offset)
        if let Some(field) = fields.get(&r.site.span) {
        if let Some(kind) = kind {
        if let Some(m) = supplied.get(&site.file)
        if let Some(module) = self.built_modules.get(&site.file).cloned() {
        if let Some(path) = self.files.get(&site.file).cloned() {
        if name.is_some_and(|name| chosen.end <= name.end) {
        if out.last().is_none_or(|(_, was)| *was != smallest) {
        if self.comment_at(offset).is_some() {
        if self.is_in_a_probe(*hole) {
        if self.refs_at(span.start).first().map(|r| r.occurrence) == Some(*span) {
        if self.toks.kind(name) == TokKind::Name {
        if self.toks.kind(name) == TokKind::Name {
        if shown.is_empty() && instantiated.is_none() {
        if site.file == FILE {
        if t.kind == TokKind::QName && !kind_at.contains_key(&t.span) {
        info,
        interfaces,
        is_surface(path)
        item => declared_at.get(&item).copied(),
        item.start as u32..item.end as u32
        item: r.item,
        Item::Elim { cases, .. } => &cases.cases[..],
        kept,
        KernelRef::Def(d) => (declared_at.get(&KernelRef::Def(d)))
        L::Annotated {
        L::Implicit { open, close, .. }
        L::Name(it) | L::Underscore(it) => ((*it, *it), *it),
        L::Typed(it) => ((it.open, it.colon), it.close),
        left: cst.expr_span(toks, left).start,
        let (alone, all) = crate::fillings::groups_at(text, at, stack)?;
        let (at, resolver) = (
        let (at, site) = self.children[..next].last()?;
        let (declared, instantiated) = match (shown.is_empty(), instantiated) {
        let (file, looked) = (file.to_path_buf(), crate::project::Looked::noted());
        let (from, mut of_a_signature) = (r.occurrence.start, r.kind == ResKind::LevelParam);
        let (hole, goals) = self.written_hole_at(offset)?;
        let (limits, resolver) = (self.options.limits, self.resolver.as_deref());
        let (module, at) = (r.kind == ResKind::Module, r.site.span);
        let (mut open, mut coming, mut fields) = (Vec::new(), Vec::new(), Vec::new());
        let (name, text) = session::builtin_text(site).or_else(native)?;
        let (natives, stack) = (self.options.natives, self.options.limits.stack);
        let (over, of_a_signature) = (Span { start, end }, false);
        let (plugins, brought) = match found {
        let (project, found) = located(path.as_ref(), limits.stack, resolver);
        let (span, ty) = held.or_else(around)?;
        let (text, mended) = loop {
        let _ = text;
        let a_comment = |it: &Token| it.kind == TokenKind::Comment && offset < it.span.end;
        let a_dot = (self.tokens.get(next))
        let all = listed(toks).into_iter().filter(|it| it.1.ends_with(' '));
        let all: std::collections::BTreeSet<&String> = (self.files.sorted().map(|(_, path)| path))
        let arena = antt_terms::syntax::ArenaCapacity::for_this_process();
        let around = block_at(&self.blocks, offset).map_or("", |it| &it.1);
        let around = || {
        let as_written = || {
        let at = at.saturating_sub(behind.into());
        let at = starts.peek().map_or(stop, |((s, _), _)| s.start.min(stop));
        let at_its_use = self.uses.get(&first.occurrence);
        let before = self.tokens.partition_point(|it| it.span.start <= offset);
        let before = self.tokens[..next].last()?;
        let behind = (text.as_bytes().get(at as usize)).is_none_or(u8::is_ascii_whitespace);
        let blank = self.blanks.contains(&span);
        let by = enablers.cloned().unwrap_or_else(|| match resolver {
        let checked = antt_terms::store::catch_resource_limit(|| {
        let checked = self.check(text, edit)?;
        let children = self.children.iter().filter_map(|(_, site)| match site {
        let declared = self.within_the_limit(declared);
        let end = (0..=limit)
        let Expr::Seq(items) = e else { continue };
        let first = self.tokens.partition_point(|t| t.span.end <= chosen.start);
        let flags = crate::message::antt_syntax::the_commands_flags(&e.message);
        let found = (self.resolver.as_ref()).and_then(|resolver| resolver(path, stack).ok());
        let from = self.nodes.partition_point(|(s, _)| s.start < chosen.start);
        let guests = crate::token::Guests::new(&plugins, stack);
        let had: Set<u32> = colored.iter().map(|it| it.span.start).collect();
        let held = (self.nodes[from..to].iter())
        let held = Some(held);
        let holds = match r.kind {
        let holds = |it: &Span| it.start <= offset && offset <= it.end;
        let holds = |it: &Span| it.start <= start && end <= it.end;
        let hole = self.hole_at(offset).ok_or(NO_HOLE)?;
        let hole = self.hole_at(offset);
        let how = (self.enablers.as_ref(), self.keeps, at);
        let i = i as u32;
        let in_error = |m: &session::ModuleReport| {
        let in_the_goal = (hole.iter().flat_map(|(_, goals)| goals))
        let in_the_text = (self.bound.iter().rev())
        let inner = match (tokens().next(), tokens().last()) {
        let instantiated = (self.node_of(first.occurrence))
        let instantiated = instantiated.map(|t| self.within_the_limit(t));
        let is_aside = |t: &Token| put_aside(t.span.start, t.span.end).is_some();
        let item = lines.item_around(&plain, at as usize);
        let k = self
        let key = |s: &Span| (s.start, s.end);
        let kind = match t.kind {
        let kind = |errors: bool| match errors {
        let labels = labels.filter(|it| !typed.covers(*it) && !had.contains(&it.start));
        let labels = labels.into_sorted().map(|it| toks.span(it));
        let labels: Set<_> = fields.into_iter().chain(opened).collect();
        let lacks_a_clause =
        let lexed = crate::token::lex_with(written, guests)
        let limits = antt_terms::store::Limits::on(stack).with_arena(arena);
        let limits = self.options.limits;
        let lines = in_the_hole(text, *hole).split(['\n', '\t']).map(str::trim);
        let lists = cst.decls.iter().flat_map(|it| match it {
        let more = d
        let mut below = |n: u32| {
        let mut kept: Vec<Printed> = Vec::new();
        let mut met = std::collections::BTreeSet::new();
        let mut out: Vec<antt_ide::RelatedPlace> = Vec::new();
        let mut push = |span: Span, message: String| {
        let mut seed = 12345u32;
        let mut through: Vec<&session::ModuleReport> = Vec::new();
        let mut whole = span;
        let mut within = "";
        let mut work = vec![c];
        let name = self.refs_at(chosen.start).first().map(|r| r.occurrence);
        let names = (i.names.iter())
        let names = toks.span(first).join(toks.span(last));
        let native = || {
        let next = (self.children).partition_point(|(at, _)| at.start <= offset);
        let next = (self.globs).partition_point(|glob| glob.at.start <= offset);
        let next = self.tokens.partition_point(|t| t.span.start < offset);
        let next = self.tokens.partition_point(|t| t.span.start <= offset);
        let not_told =
        let now = Located::ask(&self.file);
        let of = |m: &session::ModuleReport, s: &[Status]| {
        let of_a_lack = |e: &crate::elab::error::ElabError| {
        let on_paren = self.parens.contains_key(&offset);
        let opened = (lists.flat_map(|it| &it.items))
        let options = session::CheckOptions {
        let opts = self.options.clone();
        let path = std::path::Path::new(path);
        let path = |l: &Located| Some(l.said.as_ref().ok()?.as_ref()?.file.display().to_string());
        let placed = self.placed.sorted().map(|(_, (path, _))| path);
        let places = (self.project.iter()).flat_map(|project| {
        let printed = Printed {
        let read = Vec::from_iter(self.read.iter().filter(|(source, _)| source.changed()));
        let refs = if on_paren { &[] } else { self.refs_at(offset) };
        let room = crate::report::DATA_ROOM;
        let round = |c: char| c.is_whitespace() || c == '(' || c == ')';
        let rows = rows_at(&self.refs, offset);
        let rows = |at| rows_at(&resolutions, toks.span(at).end).iter().copied();
        let said = said_of(file);
        let same = |bytes: Vec<u8>| crate::artifact::sha256(&bytes) == self.hash;
        let scope =
        let shown: Vec<(&str, Option<antt_ide::Cut>)> = refs
        let site = |of: Named| match of {
        let smallest = holding.first().map(|&(_, k)| k);
        let Some(first) = refs.first() else {
        let Some(limit) = self.type_limit.filter(|limit| printed.text.len() > *limit) else {
        let span = site.span.into();
        let span = Span {
        let start = toks.span(until).end;
        let text = mended.as_ref().map_or(&*text, |it| &it.text);
        let to = self.nodes.partition_point(|(s, _)| s.start < chosen.end);
        let tokens = || {
        let told = |n: &NameBrought| antt_ide::Brought {
        let ty = self.within_the_limit(ty.clone());
        let unadmitted =
        let until = decls.get(k + 1).map_or(u32::MAX, |next| next.span.start);
        let uses = paths_of(text, toks, cst);
        let whole = i.ty.strip_suffix(antt_text::print::CUT_MARKER);
        let width = crate::fmt::WIDTH;
        let within = |s: &Span| chosen.start <= s.start && s.end <= chosen.end;
        Located { file, said, looked }
        long,
        match b {
        match crate::fmt::format_among(text, stack, &plugins, &brought?, width) {
        match cst.expr(ty) {
        match e {
        match edit.refused(&checked) {
        match i.kind {
        match it {
        match rows.first() {
        match self.aside.contains(&hole.0) {
        module,
        modules,
        mut resolutions,
        Named::Item(item) => item_named(item),
        Named::Variable(_) => None,
        names.iter().map(told).collect()
        names_of_the_header,
        names_of_the_header,
        native_texts,
        no_module @ Err(_) => session::try_check_found(text, no_module, opts),
        nodes,
        None => (text, &[][..], &[][..]),
        None => Vec::new(),
        None => {
        None,
        None,
        of,
        offset: u32,
        Ok((*hole, goals, Vec::from_iter(lines).join(" ")))
        Ok((module, found)) => {
        Ok(Err(refused)) => {
        Ok(Ok(checked)) => checked,
        out
        out.push(Token {
        parens,
        path,
        path,
        path: path.display().to_string(),
        placed,
        printed
        printed.cut = Some(antt_ide::Cut::Caller);
        printed.names.retain(|(at, _)| at.end as usize <= end);
        printed.text.truncate(end);
        project,
        project.unread.clear();
        projections,
        read,
        reason = "read once the check is over, for a line that is shown and for places: nothing that is saved goes by it"
        reason = "read when the session is over, for the editor's answers, which no cache record keeps"
        refs: resolutions,
        refused,
        ResKind::Con => TokenKind::Constructor,
        ResKind::Def | ResKind::Lifted => TokenKind::Definition,
        ResKind::Field => TokenKind::Field,
        ResKind::Hole => TokenKind::Hole,
        ResKind::LevelParam => TokenKind::Level,
        ResKind::Local(LocalKind::Cof) => TokenKind::Cofibration,
        ResKind::Local(LocalKind::Dim) => TokenKind::Dimension,
        ResKind::Local(LocalKind::Term) => TokenKind::Variable,
        ResKind::Local(LocalKind::Term) if binding => TokenKind::Binder,
        ResKind::Module => TokenKind::Module,
        ResKind::OperatorPart => TokenKind::OperatorPart,
        ResKind::Record => TokenKind::Record,
        ResKind::Ruleset => TokenKind::Ruleset,
        ResKind::Sort => TokenKind::DataType,
        ResKind::Tactic => TokenKind::Keyword,
        return &[];
        return &[];
        right: cst.expr_span(toks, right),
        Rw::Arrow
        Rw::Data
        Rw::F => Some(TokenKind::Cofibration),
        Rw::I => Some(TokenKind::Dimension),
        self
        self
        self
        self
        self
        self
        self
        self.at = at.map(|it| Span::new(it.start as usize, it.end as usize));
        self.caught.clone()
        self.check_under(text, edits, |opts| session::CheckOptions {
        self.check_with(text, &mut vec![edit.clone()], self.options.allow_holes)
        self.diagnostics.clone()
        self.globs[..next]
        self.goals.iter().flat_map(|(_, goals)| goals)
        self.long[usize::from(asked)]
        self.nodes.len()
        self.options.allow_holes = true;
        self.options.axioms = axioms;
        self.options.cache = cache;
        self.options.implicits_shown = yes;
        self.options.kernel = kernel;
        self.options.limits = max_steps.map_or(limits, |n| limits.with_max_steps(n));
        self.options.natives = natives;
        self.options.types_within = within.map(|it| Span::new(it.start as usize, it.end as usize));
        self.options.whole_types = Some(crate::report::WholeTypes { room, limit });
        self.refs_at(offset)
        self.refused.clone()
        self.sides.iter().find(|it| {
        self.tokens.clone()
        self.typed.as_ref().is_none_or(holds)
        shown,
        shown: &mut shown,
        sides,
        signatures,
        Site {
        site.as_ref().filter(|_| offset <= at.end)
        site: r.site,
        smallest: Default::default(),
        smallest_at(&self.nodes, &self.smallest, offset).map(|(s, t)| (*s, t))
        smallest_goal: Default::default(),
        Some(&self.nodes[k.ok()?].1)
        Some((alone.or((!asked).then(|| Span::at(text.len() + 1)))?, all))
        Some((span, self.types.get(&span).filter(|_| blank)?))
        Some(Bound {
        Some(DefSite::BuiltIn { name, text, span })
        Some(Hover {
        Some(Hover {
        Some(it) => (&*it.text, &it.errors[..], &it.aside[..]),
        Some(resolver) => {
        Some(self.names_of_a_glob(&self.glob_at(offset)?.brought))
        Some(self.names_of_a_glob(&self.glob_at(offset)?.joined))
        Some(toks) => tokens(text, toks, &resolutions, &comments, &children, &blanks),
        span: at.into(),
        src,
        stack,
        stopped,
        stops.into_iter().peekable(),
        Surface {
        Surface {
        Surface {
        Surface {
        Surface { held, ..self }
        surface.options,
        Surface::under(session::CheckOptions::under(limits))
        SurfaceAnalysis {
        table,
        text,
        text,
        text: &str,
        text: (&str, &str),
        text: (&str, &str),
        tokens,
        TokKind::Hole | TokKind::NamedHole | TokKind::HoleOpen | TokKind::HoleClose => {
        TokKind::Name
        TokKind::Numeral(_) | TokKind::BigNumeral => Some(TokenKind::Number),
        TokKind::ProjName | TokKind::ProjNum(_) => Some(TokenKind::Projection),
        TokKind::Rw(rw) => reserved_kind(rw),
        TokKind::Text => Some(TokenKind::String),
        toks,
        toks: &toks,
        type_limit: whole_types.and_then(|whole| whole.limit),
        typed,
        types,
        untyped: untyped.unwrap_or_default(),
        unused,
        use session::Status;
        uses,
        while let Some((_, k)) = starts.next_if(|((s, _), _)| s.start == at) {
        while let Some((_, k)) = stops.next_if(|(stop, _)| *stop == at) {
        while let Some(c) = work.pop() {
        while next_comment < comments.len() && comments[next_comment].end <= i {
        whole
        whole_types,
        {
        {
        {
        {
        | L::Record {
        | L::Tuple { open, close, .. }
        | Rw::Abbreviation
        | Rw::As
        | Rw::Axiom
        | Rw::Bar
        | Rw::Coe
        | Rw::Colon
        | Rw::Com
        | Rw::Deriving
        | Rw::Do
        | Rw::Elim
        | Rw::Eq
        | Rw::Fcoe
        | Rw::From
        | Rw::Hcom
        | Rw::In
        | Rw::Infix
        | Rw::Infixl
        | Rw::Infixr
        | Rw::Lambda => Some(TokenKind::Keyword),
        | Rw::LBrack
        | Rw::Let
        | Rw::MapsTo
        | Rw::Mod
        | Rw::Module
        | Rw::Mutual
        | Rw::Open
        | Rw::Package
        | Rw::Pub
        | Rw::RBrack
        | Rw::Record
        | Rw::Rest => None,
        | Rw::Ruleset
        | Rw::Tcoe
        | Rw::Times
        | Rw::Type
        | Rw::Underscore
        | Rw::Unfold
        | Rw::Unfoldable
        | Rw::Unfolding
        | Rw::Use
        | Rw::Where
        | TokKind::Comma
        | TokKind::Dot
        | TokKind::Eof => None,
        | TokKind::LBrace
        | TokKind::LInstance
        | TokKind::LParen
        | TokKind::QName
        | TokKind::RBrace
        | TokKind::RInstance
        | TokKind::RParen
        | TokKind::Semi
        | TokKind::SyntaxBody
        | TokKind::SyntaxClose
        | TokKind::SyntaxOpen
        | TokKind::VClose
        | TokKind::VOpen
        | TokKind::VSep
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } => ((*open, *close), *close),
        } => ((*open, *colon), *close),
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
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    "there's no hole here, or antt stopped at an error in this declaration. Fix that error first";
    #[cfg(test)]
    #[cfg(test)]
    #[expect(
    #[expect(
    #[test]
    &refs[lo..hi]
    &std::path::Path,
    (clauses.chain(cases.map(|it| one(it.lhs, it.body, SidesOf::Case)))).collect()
    (cst.mods().into_iter())
    (cst.uses().into_iter())
    (enablers, keeps, at): (Option<&session::Enablers>, bool, Option<(Span, bool)>),
    (module, found): (&str, &mut session::Resolve<'_>),
    (resolver, held): (Option<&ResolverFor>, Option<&session::Held>),
    (session::hooks::AFTER_THE_CHECK.take().into_iter()).for_each(|it| it());
    (shown.into_sorted()).map(|(site, _)| site.span).collect()
    )
    )
    ) -> Result<(Span, &[crate::report::Goal], String), String> {
    ) -> Result<session::Checked, String> {
    ) -> Result<session::Checked, String> {
    ) -> Result<session::Checked, String> {
    );
    )]
    )]
    .chain(modules.iter().filter(again).flat_map(|m| &m.decls))
    .collect();
    .filter(|d| !d.reused);
    // (a file that is no module of a library was not checked: the analysis could not begin, though the text has its colors)
    // (a kernel rejection can quote a whole hcom system: abridged for the editor; some refusals
    // (a name in an `open`'s list, which each use of it projects by, has the scope checker's row already)
    // (a name that a line of a `where` block brings may lead to its place in the list: on from there to the field)
    // (a parenthesis in a comment, a quoted text or a byte literal matches none)
    // (a projection that was elaborated more than once has one row for each field that it named)
    // (a tactic's steps may be slow ones: for a question by the clock too, if that is more than the records save)
    // (about a second, for what no record serves; an import that was admitted whole is in the cache from now on)
    // (before the check's answer is taken apart: the imported modules' lists, then the file's own)
    // (so that a look at a row whose item was not loaded is noted, and is no panic)
    // (the names lie from `first` to `last`, and are in scope from after `until` to `end`)
    // (the numbers of files go by the order of the visit, which a held session keeps from an earlier text)
    // (the one thing that is wanted of the session, which is then let go: its arena and tables are large)
    // (the resolver stays here: when the check is over it is asked where the text's child modules lie)
    // (the text's end belongs to its last item)
    // (what was put aside is colored by the lexer alone, if the written text lexes)
    // (where no type was recorded, the labels of records and `open` lines go by their place)
    // (with the texts that it has kept)
    // [`Analysis::changed_files`] compares these with the disk
    // a leaf of a `use` line that nothing uses
    // a module that the imports reach and that is not wholly admitted makes `antt check` reject this
    // a name noted at several types (a binder under several faces) shows each once, in the order met
    // a node recorded more than once (synthesized then checked against the expected type; checked
    // an axiom that the project does not accept
    // at a subtype's base then at the subtype) keeps its LAST reading in each branch
    // each imported module's source as the session read it, with the place in this text that imports it:
    // editor shows no command line, and the project file, which can enable an extension, is another document.
    // file: said at the module's import (a module that stopped is already an error there)
    // goal and the type of each name at its use from its elaboration (the kernel needs its large
    // group, the built-in prelude failing)
    // module has none, and `def_site` places its names in the compiled-in text; a plug-in's are placed below
    // name flags the editor's commands lack: the note says what helps)
    // ONE pass through the kernel yields everything: tokens and name resolution from its scoping,
    // rows are sorted by (start, end): those sharing `last`'s occurrence sit just below `hi`
    // signatures as written from its syntax, and every rejected declaration's errors, every hole's
    // site, so that the analysis needs no plug-in for it
    // stack; the server and `antt info` run on it)
    // the editor to list and link: each with words that make sense read alone
    // the items of modules that plug-ins fill, which have no text to be shown from: what is shown of each that an answer may name
    // the nodes that hold the offset that the walk has come to
    // the path of each imported module that was read from a file, for DefSite::OtherFile; a built-in
    // the places a message names in prose (the report's `related`, docs/elaborator/s7 §7.2), for
    // the readings of a name that heads an application, at its use
    // the rows of the projections `.f` and of the labels of record terms, which the scope checker cannot make: only the elaborator knows the record
    // the syntax errors that were mended, then the error that stopped the file, if any (lexical, layout, parse, a scope error outside any
    // under a cofibration split a use is elaborated once per branch: show every distinct reading
    // what else the header is warned of, and the text's paths
    // What the analysis trusts beside antt: said at the top of the file, as `antt check` says it on its summary line. An
    // where a tactic's account of its call stands: the type of a call that is the name alone, `cc`, does not replace it
    // where an item that a printed type names was declared
    // where each node stops holding offsets, soonest first
    // where each site in a plug-in's module that an answer may name lies, by its plug-in's word: asked here, once for a
    /// ([`Analysis::changed_files`])
    /// ([`session::declared_as_admitted`]). `None` for what the kernel holds nothing of: an item that was not admitted, a tactic, a set
    /// ([`Surface::with_resolver`]) they are words that name no flag and no file ([`session::Enablers::of_a_host`]).
    /// (`antt_terms::with_large_stack` hands it over): a declaration that recurses deeper than
    /// (start, end) — the smallest enclosing span answers a hover anywhere
    /// [`Analysis::caught`]: what the check caught ([`session::Checked::all_caught`]). This is the road on which types are recorded for
    /// [`Analysis::changed_files`] names the imported modules that are files, and neither a project file nor a plug-in's
    /// [`Analysis::is_long_again`], for an edit and for a question
    /// [`DefSite::Built`]'s
    /// [`FrontEnd::analyze`] with its own type, which has [`SurfaceAnalysis::goals`].
    /// [`FrontEnd::analyze`], and antt passes it on unread: it need not name a file. The analysis is the one that
    /// [`Self::check_with`], under the options that `change` makes of [`Self::check`]'s.
    /// [`Self::check`] with several `edits`, sorted and disjoint. An edit that does not parse in its place is removed; `Err` if none is left.
    /// [`Self::computed_type`]
    /// [`Self::hole_at`], if the author wrote it.
    /// [`session::Checked::names_of_the_header`]
    /// [`smallest_nodes`] of `goals`, made at the first question
    /// [`smallest_nodes`] of `nodes`, made at the first question that needs it
    /// [`Surface::asked_at`]
    /// [`Surface::holding`]
    /// [`Surface::keeping_the_session`]
    /// [`Surface::with_enablers`]; `None`: `antt`'s words, or under a resolver those that name no flag and no file
    /// [`Surface::with_resolver`]; `None`: project files say
    /// `(Module) name : T`, from the item as it was admitted, and the bound that stopped the text, if one did
    /// `antt tokens`, `antt info` and `antt lsp` answer from (they add [`Surface::past_holes`]), made by the same code, with these differences.
    /// `antt`'s ([`session::Enablers::of_antt`]), also for a host that hands over no resolver; under a host's resolver
    /// `artifact::sha256` of the text
    /// `printed` within the caller's own bound on a type's text, if it set one. No one printing passes that bound, but
    /// `Some` when the answer is another now: the project file found now, else the one found then.
    /// `span` with the parentheses that it lacks: a node ends at a token of its own, so `f (g x)` ends before its last parenthesis.
    /// `x : <the type as written>` for a named (not `_`) binder.
    /// a hash of one file's bytes would not do.
    /// a host, whose user may have no flag `--allow-native-ext` and no project file to look into. Without this the words are
    /// a level parameter, or an argument in the type of a signature or of a `let`
    /// A name declared in a plug-in's module is placed where its plug-in says ([`crate::plugin::Plugin::place`]); where that is nowhere, an
    /// a signature as written can, and so can a text that joins several readings.
    /// Analyses keep their session, so that [`SurfaceAnalysis::names_shown`] and its neighbors can answer. Such an analysis holds the session's memory until it
    /// and at each [`FrontEnd::format`], which module the text is, and no project file is. The path is whatever the host's caller hands to
    /// annotated binder's annotation, as written
    /// As [`Self::check`], and `Err` if the check refuses the edit of the hole with these `goals`, or leaves something open ([`split::left_open`]).
    /// At every offset the table names the node that a pass over all the nodes finds, for spans that nest,
    /// be out of scope.
    /// Checks `text` with `edit` made, as an analysis does. `Err`: what the edit wrote does not parse, or the check could not start or finish.
    /// constructor name: the rows of the last occurrence starting at or before the offset that
    /// counts the holes of imports.
    /// disjunction and reads differently in each), sorted by (start, end): what hovering the hole shows
    /// disjunction has several if it reads differently in the branches. A stretch that does not parse may have one.
    /// each `_` that binds something whose type `types` has
    /// each hole's span with its goals (several when it was elaborated in several branches of a
    /// each name that the text binds
    /// For a host: analyses check a text under the options of the host's own check (cache, limits, form of goals, `allow_holes`). The stack budget must be
    /// for each site in a plug-in's module that an answer may name and that has a place: the file and the place in it, as
    /// How many node types the info tree holds (tests).
    /// if the printer stopped at a bound, which: `text` is then the beginning alone, without the printer's marker
    /// import that is elaborated is cached. The file itself is elaborated, but under [`Surface::types_within`] and in [`Surface::normal_form`].
    /// is dropped. Use it on the thread that made it.
    /// It asks anew at each call. The answer turns on which project files exist and on more than one of them, so
    /// it binds an argument in the type of a signature or of a `let`
    /// it is reported as rejected (`ResourceLimit`) instead of overflowing the stack.
    /// item of a module that the plug-in fills is given by its module and its whole name ([`DefSite::Built`]).
    /// language server names none, and hands over the empty set of its registry: each document's project file says
    /// Later analyses are for a question about this place alone. Unless it lies in a block's header or a line that gives terms, the declarations that it does not touch have no types, and come from the cache's records where they can.
    /// Later analyses record types only for what lies inside `within`, in a declaration, with their computed forms ([`SurfaceAnalysis::computed_type`]). Declarations that it does not touch are read from and
    /// less the keys that antt does not read, which change no analysis
    /// matching parentheses of the text (open offset, close offset), outside comments, by either
    /// module read from no file has no entry, nor has a plug-in's)
    /// module's items, and several of them may be declared at one site
    /// module: whether what those rest on still stands is the host's to know. [`FrontEnd::format`] has the
    /// name of the prelude or of a native extension's module, a place in the compiled-in text.
    /// no project file was asked ([`Surface::with_resolver`])
    /// node of its own.
    /// of a declaration: the named block in which alone it is offered, `X.Y.`
    /// of a name that heads an application: its type at that use
    /// of each item of such a module that an answer may name: its whole name, and what hover shows as declared
    /// of lemmas
    /// offset: a parenthesis hovers as the term it encloses (the syntax tree keeps no node for it)
    /// on a parenthesis, the largest node the pair encloses — the parenthesized term, which has no
    /// one (`antt tokens --type-limit`), where a person's display stops at its cap.
    /// overlap, are empty, and are of one size.
    /// places it; for an item of a module that its plug-in fills and gives no place for, the module and the item's whole name; for a
    /// reached it
    /// resolver's plug-ins format their own syntax.
    /// still covers it, the caret just past a name's last character counting as on the name, unless a projection's dot stands there.
    /// that of the thread that analyzes. An analysis records types, takes mounted interfaces as they are, carries nothing, tells no listener, and only
    /// The `_` at `offset` that binds something, with the type of what it binds. (A `_` is one byte, and no table of names has it.)
    /// The analysis that could not begin or could not go on: one `ResourceLimit` diagnostic at the
    /// the analyzed file
    /// the caller's own bound on a type's text, if it set one ([`crate::report::WholeTypes::limit`])
    /// The clause or case whose right side is `hole`, but for parentheses. `plain`: the text without its comments.
    /// the clauses, and the cases of each `elim`
    /// The comment that `offset` lies in.
    /// The computed form of `ty`, a type that a hover with the span `at` shows, if it reads otherwise. Only under [`Surface::types_within`].
    /// the editor, so a panic in the run that records them is heard here
    /// the elaborated type of the name at this occurrence, in its context, where elaboration
    /// the files of the modules the analyzed file imports, by the file id their sites carry (a
    /// The front end for a server or command running on a thread whose stack budget is `stack`
    /// The glob whose token holds `offset`. (A token that stands right behind the glob, such as a comment, is asked about at the glob's end.)
    /// the globs of the header that were read, in the text's order
    /// The goals of the text's holes, in the text's order ([`crate::report::goal_json`] writes one as `antt report` does). A hole under a
    /// The hole at `offset`, its goals, and its text on one line. `Err` also if it is inside another hole or has a comment.
    /// the imported modules' sources as read, each with where this file imports it
    /// the info tree, flattened (spec §7.3): every elaborated node's type by span, sorted by
    /// The innermost hole that touches `offset`, with its goals.
    /// the interface files that antt wrote, each with its sum
    /// the module's name
    /// the name and the text of each enabled native extension's module, by the file id that its sites carry
    /// the name of each module that its plug-in fills with groups, by the file id that its sites carry. No text declares such a
    /// the name on each `mod` line, and where its child lies ([`children_of`])
    /// The names `names` of a glob, as an answer gives them.
    /// The names in `printed` for a hover. One whose site the editor has no place for is left out.
    /// The names to offer at `offset`, the nearest first; a module's items come as `M.x`. At a hole the variables are its goal's; elsewhere some may
    /// the occurrences of those projections
    /// the options of every analysis
    /// the plug-in said ([`crate::plugin::Plugin::place`])
    /// The resolution rows for the identifier at `offset` — one, or several for an overloaded
    /// the resolution table, by occurrence, with the elaborator's rows for the projections `.f` and for the labels of record terms
    /// The smallest elaborated node whose span holds `offset` (an empty span holds its start);
    /// the text whose types were recorded, if not all were
    /// The type recorded for the node that stands at exactly `span`.
    /// their checked artifacts where those are still valid, and an
    /// then, all the places that have types
    /// This front end accepting `axioms` ([`session::CheckOptions::axioms`]). Without this, those that each document's project file names.
    /// This front end checking as `antt check --allow-holes` does: a definition with a hole or a refused body mostly stands by its signature, so
    /// This front end checking in `held`'s session, where project files say which module a text is.
    /// This front end checking over `cache`, as `antt check` does: a file's imports are loaded from
    /// This front end for a host that embeds antt and finds modules in its own way: `resolver` is asked at each analysis,
    /// This front end for a program that reads the types as data (`antt tokens`): a hover's type is printed whole,
    /// This front end saying in `by`'s words who enabled a native extension, in the note of kind `NativeCode` at the top of a text. For
    /// This front end with [`session::CheckOptions::kernel`].
    /// This front end with `antt info --step-limit N`'s limit; `None`: the limit stays.
    /// This front end with the native extensions that `antt info` or `antt tokens --allow-native-ext EXT,…` names. The
    /// top of the text saying why, and no other answers ([`Analysis::refused`] says the same).
    /// What a name leads to, for the editor: a place in the analyzed file, in an imported module's file, or where its plug-in
    /// what hovering a name bound at this site shows: a declared name's signature or an
    /// what the lines of named blocks bring by name, each behind its block's path
    /// what the project file said of this file ([`Analysis::changed_files`]); `None`: a host said which module it is, and
    /// what uses it is analyzed too. antt's own commands ask for it.
    /// what was put aside since it does not parse
    /// where it is offered: a variable in its scope, a `where` function in its whole item, a declaration to the end of the text
    /// where it is written
    /// where it writes its names
    /// where its left side begins
    /// where the `*` of `from a.b use *` stands
    /// where the analysis looked for modules' files
    /// Where the child lies whose name on its `mod` line holds `offset`, the caret just past the name counting as on it.
    /// where the text names something, in its order: the bytes, and what the name leads to
    /// where they can be used
    /// Whether `hole` is inside another hole's `{! … !}`.
    /// Whether later answers show implicit arguments ([`session::CheckOptions::implicits_shown`]).
    /// Whether the file is gone, cannot be read, or holds other text. It always reads the file: size and timestamps can miss a write.
    /// which extensions are enabled for it ([`session::natives_of`]).
    /// why the analysis could not begin or could not go on ([`Analysis::refused`])
    /// within [`crate::report::DATA_CAP`], [`crate::report::DATA_ROOM`] and `limit` bytes a type, if the caller sets
    /// written to the cache's records, as in a check: they have goals and errors, but no parts at holes, and their projections and labels lead nowhere. An empty stretch has none. `None`: all types.
    all
    all.sort_by_key(|it| it.names.start);
    analyze_in(
    analyze_path_in(
    Annotations {
    antt_terms::StackBudget,
    arena: antt_terms::syntax::ArenaCapacity,
    around.max_by_key(|it| it.0.start)
    aside: Vec<Span>,
    asked: (session::CheckOptions, bool, crate::elab::Gather),
    at: Option<Span>,
    at: Span,
    at: u32,
    blanks: &Set<Span>,
    blanks: Set<Span>,
    blocks: Vec<Block>,
    bound: Vec<Bound>,
    brought: Vec<NameBrought>,
    built_items: Map<GlobalId, BuiltItem>,
    built_modules: Map<FileId, String>,
    by_lines: Vec<(String, Resolution)>,
    cache: Option<session::Cache>,
    cache: Option<session::Cache>,
    Case,
    caught: Vec<antt_ide::Caught>,
    children: &[(Span, Option<DefSite>)],
    children: Vec<(Span, Option<DefSite>)>,
    Clause,
    ClauseWithWhere,
    comments: &'a [Span],
    comments: &[Span],
    computed: Vec<(Span, String)>,
    cst: &'a Cst,
    cst: &Cst,
    cut: Option<antt_ide::Cut>,
    declared: Option<(String, Option<antt_ide::Cut>)>,
    diagnostics.sort_by_key(|d| (d.span.start, d.span.end));
    diagnostics: Vec<Diagnostic>,
    drop(resolve);
    enablers: Option<session::Enablers>,
    file: impl Fn(FileId) -> K,
    file: Option<&str>,
    file: std::path::PathBuf,
    files: Map<crate::scope::FileId, String>,
    fn accepted(
    fn analyze(&self, path: &str, text: &str) -> Box<dyn Analysis> {
    fn analyze_near(&self, path: &str, text: &str, at: u32, asked: bool) -> Box<dyn Analysis> {
    fn annotate(&mut self, name: TokIx, ty: cst::ExprId) {
    fn answers_at(&self, offset: u32) -> bool {
    fn ask(file: &std::path::Path) -> Located {
    fn binders(&mut self, bs: &[cst::Binder]) {
    fn blank_at(&self, offset: u32) -> Option<(Span, &Printed)> {
    fn brings(&self, offset: u32) -> Option<Vec<antt_ide::Brought>> {
    fn caught(&self) -> Vec<antt_ide::Caught> {
    fn changed(&self) -> bool {
    fn changed(&self) -> Option<antt_ide::ReadFile> {
    fn changed_files(&mut self) -> Vec<antt_ide::ReadFile> {
    fn check(&self, text: (&str, &str), edit: &Edit) -> Result<session::Checked, String> {
    fn check_under(
    fn check_with(
    fn child_at(&self, offset: u32) -> Option<&DefSite> {
    fn cof(&mut self, c: &cst::Cof) {
    fn collect(&mut self) {
    fn comment_at(&self, offset: u32) -> Option<antt_ide::Span> {
    fn def_site(&self, LeadsTo { site, item }: LeadsTo) -> Option<DefSite> {
    fn definition(&self, offset: u32) -> Vec<DefSite> {
    fn diagnostics(&self) -> Vec<Diagnostic> {
    fn dim(&mut self, name: TokIx) {
    fn format(&self, path: &str, text: &str) -> Result<Option<String>, String> {
    fn glob_at(&self, offset: u32) -> Option<&GlobSeen> {
    fn handles(&self, path: &str, text: &str) -> bool {
    fn hole_at(&self, offset: u32) -> Option<&(Span, Vec<crate::report::Goal>)> {
    fn hole_to_fill(
    fn hover(&self, offset: u32) -> Option<Hover> {
    fn is_in_a_probe(&self, hole: Span) -> bool {
    fn is_long_again(&self, asked: bool) -> bool {
    fn item(&mut self, it: &Item) {
    fn joins(&self, offset: u32) -> Option<Vec<antt_ide::Brought>> {
    fn name(&self) -> &str {
    fn names_in(&self, printed: &Printed) -> Vec<antt_ide::NameInText> {
    fn names_of_a_glob(&self, names: &[NameBrought]) -> Vec<antt_ide::Brought> {
    fn node_at(&self, offset: u32) -> Option<(Span, &Printed)> {
    fn node_of(&self, span: Span) -> Option<&Printed> {
    fn only(text: &str, message: String, project: Option<Located>) -> SurfaceAnalysis {
    fn other_files(&self) -> Vec<String> {
    fn refs_at(&self, offset: u32) -> &[Resolution] {
    fn refused(&self) -> Option<String> {
    fn sides_of(&self, plain: &str, hole: Span) -> Option<&Sides> {
    fn site(&self, t: TokIx) -> Site {
    fn the_table_answers_as_a_pass_over_the_nodes_does() {
    fn tokens(&self) -> Vec<Token> {
    fn tubes(&mut self, tubes: &cst::Tubes) {
    fn type_of(&self, chosen: antt_ide::Span) -> Option<Hover> {
    fn typed(&mut self, tb: &cst::TypedBinder) {
    fn whole(&self, span: Span) -> Span {
    fn within_the_limit(&self, mut printed: Printed) -> Printed {
    fn written_hole_at(&self, offset: u32) -> Result<&(Span, Vec<crate::report::Goal>), String> {
    for (at, message) in not_accepted {
    for (at, t) in toks.toks.iter().enumerate() {
    for (e, id) in cst.exprs().iter().zip((0..).map(cst::ExprId)) {
    for (i, b) in text.bytes().enumerate() {
    for (k, d) in decls.iter().enumerate() {
    for c in comments {
    for i in info {
    for leaf in unused.into_iter().filter(|_| aside.is_empty()) {
    for r in resolutions.iter_mut().filter(|r| r.site.file == FILE) {
    for site in named.chain(brought().map(|to| to.site)).chain(in_types) {
    for to in named.chain(brought()).chain(in_types) {
    for w in &header_warnings {
    found: &session::Found,
    globs.sort_by_key(|glob| glob.at.start);
    globs: Vec<GlobSeen>,
    goals: Vec<(Span, Vec<crate::report::Goal>)>,
    hash: String,
    held.and_then(by).unwrap_or_else(|| match asked {
    held: Option<(&session::Held, &Located)>,
    held: Option<std::rc::Rc<session::Held>>,
    holds: std::ops::Range<u32>,
    if !aside.is_empty() {
    if !enabled.is_empty() {
    if let (Some(toks), Some(cst)) = (&toks, &cst) {
    if let (Some(typed), Some(toks), Some(cst)) = (typed, &toks, &cst) {
    if let Ok(Some(project)) = &mut said {
    if let Some(cst) = &cst
    if offset > last.occurrence.end {
    inside.unwrap_or_default().trim()
    interfaces: Vec<(std::path::PathBuf, String)>,
    is_a_variable: bool,
    joined: Vec<NameBrought>,
    keeps: bool,
    kept: Option<Box<shown::Kept>>,
    kind: TokenKind,
    kind: TokenKind,
    left: u32,
    let (enabled, native_texts) = (in_force.names(), session::native_texts(in_force));
    let (many, slow) = again.fold((0, 0), |sum, d| {
    let (mut starts, mut stops) = (
    let (project, found) = located(path, stack, resolver);
    let (stack, arena) = (opts.limits.stack, opts.limits.arena_capacity());
    let (text, unread, aside) = match &mended {
    let (toks, cst) = crate::parse_file(src, unlimited).expect("the text parses");
    let (typed, untyped) = near.unzip();
    let (types, uses) = (each_once(readings), each_once(at_their_use));
    let (whole_types, natives) = (opts.whole_types, opts.natives);
    let again = (decls
    let again = |m: &&session::ModuleReport| {
    let all = |it: (_, &Cst)| (0..it.1.decls.len() as u32).map(cst::DeclId);
    let antts = |it: &&(std::path::PathBuf, _)| it.0.extension().is_some_and(|it| it == "iantt");
    let arena = antt_terms::syntax::ArenaCapacity::for_this_process();
    let around = blocks
    let as_read = as_read.as_ref().unwrap_or(&plain);
    let as_read = mended.as_ref().map(|_| recovery::without_comments(text));
    let binders =
    let binding: Set<Span> = resolutions
    let blanks: Set<Span> = (toks.iter().flat_map(|toks| &toks.toks))
    let blocks = blocks.unwrap_or_default();
    let blocks = parsed.map(|it| Vec::from_iter(all(it).filter_map(|d| named(it, d))));
    let bound = binders.filter_map(|r| {
    let bound = bound.collect();
    let brought = || {
    let built_modules: Map<FileId, String> = (modules.iter())
    let by = |(held, at): (&session::Held, &Located)| {
    let by_lines = by_lines.collect();
    let by_lines = parsed.into_iter().flat_map(|(toks, _)| {
    let by_name = |it: FileId| (it != FILE, !names.contains_key(&it), names.get(&it), it);
    let cases = items.flat_map(|it| match it {
    let caught = (checked.all_caught().into_iter())
    let checked = match antt_terms::store::catch_resource_limit(|| match found {
    let children = match (&toks, &cst, &module, &mut resolve) {
    let children: Set<Span> = children.iter().map(|(at, _)| *at).collect();
    let clauses = cst.decls.iter().filter_map(|d| match d {
    let declared = cst.decls.iter().filter_map(|d| match d {
    let declared_at: Map<KernelRef, LeadsTo> = (table.rows())
    let distinct = |(span, all): (Span, Vec<(Option<Run>, Printed)>)| {
    let each_once = |readings: Map<Span, Vec<Printed>>| -> Map<Span, Printed> {
    let end = |e| cst.expr_span(toks, e).end;
    let fields: Map<Span, &Resolution> = projected.iter().map(|r| (r.occurrence, r)).collect();
    let files: Map<FileId, String> = (modules.iter().filter(|m| m.plugin.is_none()))
    let globals = keeps.then_some(globals);
    let header = names_of_the_header;
    let hi = refs.partition_point(|r| r.occurrence.start <= offset);
    let in_file = |path: &std::path::Path, at: Span| DefSite::OtherFile {
    let in_force = globals.natives();
    let in_types = (info.iter().flat_map(|i| &i.names)).filter_map(|n| match n.of {
    let in_types = printed.flat_map(|printed| printed.names.iter().map(|&(_, to)| to.site));
    let in_what_lacks = |at: Span| lacking.iter().any(|item| item.contains(&at.start));
    let inside = (hole.text(text).strip_prefix("{!")).and_then(|it| it.strip_suffix("!}"));
    let inside = cst.blocks_of_the_header().into_iter().flat_map(|it| it.1);
    let interfaces = interfaces.filter(antts).cloned().collect();
    let interfaces = table.interfaces().into_iter().flat_map(|it| &it.files);
    let item_around = |at: u32| {
    let item_named = |of: KernelRef| match of {
    let items = cst.exprs().iter().flat_map(|e| match e {
    let kept = globals.map(|globals| {
    let key = |r: &Resolution| (r.occurrence.start, r.occurrence.end);
    let kind_at: Map<Span, ResKind> = resolutions.iter().map(|r| (r.occurrence, r.kind)).collect();
    let lacking = Vec::from_iter(aside.iter().map(|it| item_around(it.span.start)));
    let last = |e| cst.expr_toks(e).1;
    let limits = antt_terms::store::Limits::on(stack).with_arena(arena);
    let lines = recovery::Lines::of(&plain);
    let listed = |toks: &Tokens| toks.in_blocks.get().map_or(Vec::new(), |all| all.to_vec());
    let lo = refs[..hi].partition_point(|r| key(r) < key(&last));
    let long = [false, slow > saved.max(1_000_000)].map(|slow| slow || many > 5_000_000);
    let mended = mended(text, &found, stack);
    let micros = |d: &session::DeclReport| d.counters.elab_micros + d.counters.kernel_micros;
    let mut accounts: Set<Span> = Set::default();
    let mut all = Vec::new();
    let mut asked: Set<Site> = Set::default();
    let mut at_their_use: Map<Span, Vec<Printed>> = Map::default();
    let mut built_items: Map<GlobalId, BuiltItem> = Map::default();
    let mut colored = match &toks {
    let mut computed: Vec<(Span, String)> = Vec::new();
    let mut diagnostics: Vec<Diagnostic> = (unread.iter().chain(&stopped))
    let mut globs: Vec<GlobSeen> = (globs.iter())
    let mut goal_hovers: Map<Span, Vec<crate::report::Goal>> = Map::default();
    let mut holding = std::collections::BTreeSet::new();
    let mut labels: Set<Span> = Set::default();
    let mut next_comment = 0;
    let mut node_types: Map<Span, Vec<(Option<Run>, Printed)>> = Map::default();
    let mut one = |(first, last), until, end: u32| {
    let mut out = Vec::new();
    let mut out: Vec<(u32, Option<u32>)> = Vec::new();
    let mut out: Vec<Token> = Vec::with_capacity(toks.toks.len() + comments.len());
    let mut passed_over: Vec<Span> = comments
    let mut placed: Map<Site, (String, antt_ide::Span)> = Map::default();
    let mut projected: Vec<Resolution> = Vec::new();
    let mut readings: Map<Span, Vec<Printed>> = Map::default();
    let mut resolve = None;
    let mut rows: Vec<_> = (rows.iter())
    let mut said = crate::project::Project::locate(file);
    let mut shown = Map::default();
    let mut shown = signatures;
    let mut stack = Vec::new();
    let mut stops: Vec<(u32, u32)> = (nodes.iter().zip(0..))
    let mut types = Vec::from_iter(declared);
    let named = resolutions.iter().map(|r| LeadsTo {
    let named = resolutions.iter().map(|r| r.site);
    let named = |(toks, cst): (&Tokens, &Cst), d| match cst.decl(d) {
    let names: Map<FileId, &str> = modules.iter().map(|m| (m.file, &*m.name)).collect();
    let names_of_the_header = (header.iter())
    let near = at.filter(|_| found.is_ok()).and_then(|(at, asked)| {
    let no_module = crate::elab::error::ElabErrorKind::NoModule;
    let nodes = each_once(node_types.into_sorted().map(distinct).collect());
    let nodes: Vec<(Span, Printed)> = nodes.into_sorted().collect();
    let not_accepted = crate::report::axioms_not_accepted_in(&checked);
    let of_a_lambda = |it: &L| match it {
    let one = |left, right, of| Sides {
    let parens = (paren_pairs(text, &passed_over).into_iter())
    let parsed = toks.as_ref().zip(cst.as_ref());
    let past = |end: u32| end + u32::from(end as usize == written.len());
    let place = |r: &crate::scope::Brought| {
    let places = |related: &[crate::elab::error::Related]| -> Vec<antt_ide::RelatedPlace> {
    let plain = recovery::without_comments(written);
    let plugins = (found.as_ref()).map_or_else(|_| Default::default(), |(_, r)| r.plugins());
    let plugins = found.as_ref().ok()?.1.plugins();
    let printed = (types.sorted().map(|(_, printed)| printed)).chain(nodes.iter().map(|(_, p)| p));
    let projections: Set<Span> = (projected.iter().map(|r| r.occurrence))
    let put_aside = |start: u32, end: u32| {
    let read: Vec<_> = modules
    let refused = (stopped.iter().filter(|e| e.kind == no_module))
    let saved = decls.iter().filter(|d| d.errors.is_empty()).map(steps);
    let saved = saved.fold(0, u64::saturating_add) / 5;
    let scopes = parsed.map_or_else(Vec::new, |(toks, cst)| scopes(toks, cst));
    let session::Checked {
    let sides = parsed.map_or_else(Vec::new, |(toks, cst)| sides(toks, cst));
    let size = |k: u32| nodes[k as usize].0.end - nodes[k as usize].0.start;
    let Some(last) = hi.checked_sub(1).map(|k| refs[k]) else {
    let steps = |d: &session::DeclReport| d.steps.elaboration.saturating_add(d.steps.kernel);
    let stretch = table.partition_point(|(from, _)| *from <= offset);
    let supplied: Map<FileId, &session::ModuleReport> = (modules.iter())
    let surface = (surface.with_cache(cache).with_natives(natives)).with_step_limit(max_steps);
    let surface = Surface::under(session::CheckOptions {
    let table = table.get_or_init(|| smallest_nodes(nodes));
    let texts = (toks.iter().flat_map(|toks| &toks.toks))
    let tokens = colored;
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    let unread = Vec::from_iter(unread.iter().cloned().map(Into::into));
    let use_paths = parsed.map_or_else(Vec::new, |(toks, cst)| paths_of(text, toks, cst));
    let visible = |s: Span| antt_ide::Span::visible(text, s.start as usize, s.end as usize);
    let worded = |e: &crate::elab::error::ElabError| {
    let written = text;
    long: [bool; 2],
    looked: crate::project::Looked,
    m: &session::ModuleReport,
    match by {
    match k {
    match kind {
    match resolver {
    match rw {
    max_steps: Option<u64>,
    module: &str,
    name: String,
    name: String,
    name: String,
    name: String,
    names: Span,
    names: Vec<(antt_ide::Span, LeadsTo)>,
    names_of_the_header: Vec<(String, TokenKind)>,
    native_texts: Map<crate::scope::FileId, (&'static str, &'static str)>,
    natives: antt_terms::native::NativeSet,
    nodes: &'n [(Span, T)],
    nodes: Vec<(Span, Printed)>,
    of: SidesOf,
    of_a_signature: bool,
    of_a_signature: bool,
    offset: u32,
    options: session::CheckOptions,
    opts: session::CheckOptions,
    out
    out
    out
    out.sort_by_key(|t| t.span.start);
    out.sort_unstable();
    over: Span,
    parens: Map<u32, (u32, u32)>,
    passed_over.sort_by_key(|span| span.start);
    path.ends_with(".antt") && !path.ends_with(".core.antt")
    path: &std::path::Path,
    path: &std::path::Path,
    path: &std::path::Path,
    path: &std::path::Path,
    path: std::path::PathBuf,
    paths.iter().find_map(|(path, places)| {
    paths: &'p [(String, Vec<Span>)],
    placed: Map<Site, (String, antt_ide::Span)>,
    plugins: &crate::plugin::Plugins,
    project: Option<Located>,
    projected.dedup();
    projected.retain(|r| {
    projected.sort_by_key(|r| (r.occurrence.start, r.occurrence.end, r.site, r.item));
    projections: Set<Span>,
    pub fn analysis(&self, path: &str, text: &str) -> SurfaceAnalysis {
    pub fn asked_at(&mut self, at: Option<antt_ide::Span>) {
    pub fn computed_type(&self, at: antt_ide::Span, ty: &str) -> Option<&str> {
    pub fn goals(&self) -> impl Iterator<Item = &crate::report::Goal> {
    pub fn holding(self, held: std::rc::Rc<session::Held>) -> Surface {
    pub fn keeping_the_session(self) -> Surface {
    pub fn names_at(&self, offset: u32) -> Vec<(String, TokenKind)> {
    pub fn on_stack(stack: antt_terms::StackBudget) -> Surface {
    pub fn past_holes(mut self) -> Surface {
    pub fn show_implicits(&mut self, yes: bool) {
    pub fn types_within(&mut self, within: Option<antt_ide::Span>) {
    pub fn under(options: session::CheckOptions) -> Surface {
    pub fn with_axioms(mut self, axioms: session::AcceptedAxioms) -> Surface {
    pub fn with_cache(mut self, cache: Option<session::Cache>) -> Surface {
    pub fn with_enablers(self, by: session::Enablers) -> Surface {
    pub fn with_kernel(mut self, kernel: Option<session::kernel::Given>) -> Surface {
    pub fn with_natives(mut self, natives: antt_terms::native::NativeSet) -> Surface {
    pub fn with_resolver(self, resolver: Box<ResolverFor>) -> Surface {
    pub fn with_step_limit(mut self, max_steps: Option<u64>) -> Surface {
    pub fn with_whole_types(mut self, limit: Option<usize>) -> Surface {
    pub(crate) fn info_count(&self) -> usize {
    read: Vec<(ReadText, Option<antt_ide::Span>)>,
    recovery::mended(text, &|text| {
    refs: Vec<Resolution>,
    refused: Option<String>,
    resolutions.extend(projected);
    resolutions.sort_by_key(|r| (r.occurrence.start, r.occurrence.end, by_name(r.site.file)));
    resolutions: &[Resolution],
    resolve: &mut session::Resolve<'_>,
    resolver: Option<&ResolverFor>,
    resolver: Option<Box<ResolverFor>>,
    right: Span,
    rows.chunk_by(|(a, x), (b, y)| a == b && place(x).0 == place(y).0)
    rows.dedup();
    rows.sort_by(|(a, x), (b, y)| a.cmp(b).then_with(|| place(x).cmp(&place(y))));
    rows: &[crate::scope::Brought],
    said
    said: session::Located,
    shown: &'a mut Map<Site, String>,
    shown: Map<Site, String>,
    sides: Vec<Sides>,
    smallest: Stretches,
    smallest_goal: Stretches,
    Some(&nodes[table[stretch.checked_sub(1)?].1? as usize])
    src: &'a str,
    src: &str,
    src: &str,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    star: Option<u32>,
    stops.sort_unstable();
    SurfaceAnalysis {
    table.begin_a_run();
    table: &Stretches,
    text: &str,
    text: &str,
    text: &str,
    text: &str,
    text: (&std::path::Path, &str),
    text: String,
    to: Vec<LeadsTo>,
    tokens: Vec<Token>,
    toks: &'a Tokens,
    toks: &Tokens,
    toks: &Tokens,
    type_limit: Option<usize>,
    typed: Option<Span>,
    types: Map<Span, Printed>,
    unfoldable: bool,
    untyped: Vec<Span>,
    use cst::{Binder, LamBinder as L, Stmt};
    use super::{Span, Stretches, smallest_at};
    uses: Map<Span, Printed>,
    while let Some(&(stop, _)) = stops.peek() {
    while let Some(ty) = types.pop() {
    whole_types: Option<crate::report::WholeTypes>,
    within: Box<str>,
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
    } = checked;
    })
    })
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
#[cfg(test)]
#[cfg(test)]
#[derive(Clone)]
#[derive(Clone, Copy, PartialEq)]
) -> (Option<Located>, session::Found) {
) -> Option<&'n (Span, T)> {
) -> Option<(&'p str, Span)> {
) -> Option<recovery::Mended> {
) -> Result<(String, Box<session::Resolve<'static>>), String>;
) -> Result<session::Checked, session::SessionRefused> {
) -> SurfaceAnalysis {
) -> SurfaceAnalysis {
) -> SurfaceAnalysis {
) -> Vec<(Span, Option<DefSite>)> {
) -> Vec<NameBrought> {
) -> Vec<Token> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! "available after phase 4 even when elaboration fails") — so they survive a declaration that
//! "One server, two front doors"). Coloring and navigation come from what the session knows
//! *before elaboration* — the resolution table and the declared signatures (spec §3.3:
//! constructor name means (every candidate is offered until then).
//! declaration's located errors and every hole's goal. A host that embeds antt gets the same analysis
//! does not check; hover shows the declaration's signature, or a binder's annotation, *as
//! reached it (the type under the current substitution); diagnostics are every rejected
//! The surface language as a language-server front end (`antt_ide::FrontEnd`; `docs/tooling.md`,
//! under its own resolver, plug-ins and options ([`Surface::with_resolver`], [`Surface::under`]). Not yet: which candidate an overloaded
//! written*, and beneath it the elaborated type of the name at that use where elaboration
/// ([`children_of`]) as modules' names, each of `blanks`, the `_` that bind, as a binder, and the mark `pattern` as a keyword. An
/// ([`crate::cst::UseLeaf::places`]).
/// ([`crate::plugin::WithPlugins`]). An `Err` says why the text is no module, and then nothing of it is checked. It has the
/// (open, close) byte offsets.
/// [`analyze_path`] on a session whose term arena has the capacity `arena` and whose tasks may
/// [`Located::said`]
/// [`recovery::mended`], for a text that is a module.
/// [`smallest_nodes`]' table, once it is made.
/// [`Surface::with_cache`] says. `stack`: the budget of the current thread ([`Surface::on_stack`]; `UNLIMITED` in
/// [`SurfaceAnalysis::refs_at`] on the resolution table `refs`.
/// `None` for a name, which is colored by what it resolves to, and for punctuation, which has no color. A text that
/// A binder of a term.
/// A clause, or a case of an `elim`.
/// A glob of the header that was read: where it stands, the names that it brought and those of the file's leaves that it joined ([`names_brought`]).
/// a global at its declaration is colored by what it declares; all name parts of one mixfix
/// a line `(i. A)`, a tube `φ ↦ j. u` or `∀ i. φ` binds. Read off the concrete syntax, whose arenas
/// a module of the same name. What one name leads to (constructors may share one) is sorted by `file`, place and item, as a written name's rows in the resolution
/// A module's source as an analysis read it.
/// A name that a glob brought or joined ([`antt_ide::Brought`]), with what it leads to.
/// A name that the text binds.
/// a projection, a hole.
/// A type as the elaborator printed it.
/// Alphabetic reserved words and `λ` are keywords; `𝕀` and the cofibration connectives color
/// An item of a module that its plug-in fills with groups.
/// Analyses `text` under `opts`, which are a [`Surface`]'s. `resolver`, if one is given, is asked which module the text is, in place of the
/// Analyze `text`, the editor's contents of the file at `path`. Its `import`s resolve through the
/// and `natives` [`session::CheckOptions::natives`].
/// application share the operator-part color whatever the operator is.
/// beginning, and its place, which is where a check reports the module.
/// child lies as a whole. The check reads no child, so the scope checker has no row for such a name, and `resolve` is asked here. A file's child
/// child that it builds is given by its name. `None`: the child is there and has no place, as a text that is held in memory. A child that is
/// Collects what hovering a bound variable shows, from the binder as written: `x : A` for each
/// color the checker did not establish. Of a dotted name that ends in projections, `r.f` or `M.r.f`, the
/// Everything precomputed from one check of the file, as [`session::try_check_with`] makes it; the answers are plain data, unless the session is kept.
/// For a test: where the binders of the text `src` stand that hovering shows by what is written at them ([`Annotations`]).
/// For each `mod` line of `src`, the text of the module `module`, whose child can be had: the span of the name, in the text's order, and where the
/// For each stretch of the text, which of `nodes` is the smallest that holds its offsets: the stretch's first
/// hold exactly the nodes of the tree (the parser does not backtrack), walked flat.
/// identifier with no resolution row (after a scope error, or in a file that did not parse) and
/// lexes but is no module of a library is colored by these and its comments alone. For a program that lexes antt's
/// lexical kind, comments from the trivia, identifiers by the resolution table, the names of `children`
/// lies at the file's first byte. A plug-in's child lies where the plug-in places the whole module ([`session::Placed::Nowhere`]); if nowhere, a
/// matter.
/// module's dotted name and the resolver for a session that checks it, plug-ins and all
/// modules are read from disk and checked with it, or loaded from `cache` as
/// name of `(x y : A)` / `{x : A}` wherever such a binder stands (Π and Σ telescopes, annotated
/// next begins. `nodes` are sorted by start, then end. An empty span holds its start, and of two nodes as small
/// no front end in hand. It reads the name alone.
/// occurrence is a binder (interval and cofibration variables keep their sort's color there);
/// offset and the node's index (`None` where no node holds them), in the text's order; a stretch ends where the
/// project file ([`Surface::with_resolver`]); `enablers` and `keeps` are the [`Surface`]'s. `at`: as for [`FrontEnd::analyze_near`].
/// project file governing `path` (docs/packaging.md §2.2; [`session::try_check_path`]): imported
/// shape of [`session::resolver_for`], which answers from project files. The second argument is the budget of the thread
/// structural punctuation get no token and keep the editor's default color, rather than a
/// table are. A name comes unfoldable if each of its rows does.
/// table goes with one list of nodes and no other.
/// take `max_steps` steps (`None`: the default); `whole_types` is [`session::CheckOptions::whole_types`]
/// tests).
/// text itself ([`crate::token::lex`]) and is to color it as antt does.
/// that asks.
/// The check of `text`, in the session that is held if that serves.
/// The color of an occurrence from its resolution row. A term variable at its binding
/// The color that a token has by its lexical kind alone: a reserved word that is no punctuation, a numeral, a quoted text,
/// the complement of what `antt_text::ide` claims, so the order the binary asks in does not
/// the earlier is taken.
/// The file's colored tokens, in source order: reserved words, numerals and holes by their
/// The first of `paths`, written in the module `file`, that has a beginning which names the module `m`: that
/// The matching parentheses of `text` outside `comments`, the lexer's comments and quoted texts (given sorted), as
/// The nearest of `blocks` around the byte `at`.
/// The one file of an editor analysis.
/// The scopes of the text, sorted by where their names begin.
/// The smallest of `nodes` that holds `offset`. The first call fills `table` from `nodes` ([`smallest_nodes`]), so a
/// The surface front end. Claims `.antt` files that are not the core format's (`.core.antt`) —
/// The trimmed text between `{!` and `!}`; empty for any other hole.
/// The whole path of each leaf of the text's `use` lines, with the place of each of its beginnings, the shortest first
/// there and cannot be read is left out, though its line stands.
/// value is colored by what it resolves to, and each label with its dot as a projection.
/// What a glob brought, or joined, name by name, from the rows that the scope checker noted as it read the glob: in the order of the names' bytes, an item before
/// What the project file says of a file. An analysis of the file takes nothing else from project files.
/// Where a named block stands, its path, `X.Y.`, and whether it is `pub`.
/// Whether `path` names a file in the surface language: what [`Surface`] claims, for a caller that has
/// Which module the text at `path` is, and what the project file said, if it was asked.
/// Which module the text at a path is, and how it finds its imports, as a host says it ([`Surface::with_resolver`]): the
/// with their sort; structural punctuation (`: = → × ↦ | [ ] _`) gets no token, like parentheses.
/// λs, data, record and module parameters), for a field of `record { x : A }` and for an annotated `let`; `i : 𝕀` for the dimension
const A_COMMENT: &str = "a comment in this hole would be lost. Move it first";
const FILE: FileId = FileId(0);
const IN_A_PROBE: &str = "this hole is inside `{! … !}`. Remove the outer `{!` and `!}` first";
const NO_HOLE: &str =
const WOULD_NOT_PARSE: &str = "antt can't make this edit because the result wouldn't parse";
enum SidesOf {
fn analyze_in(
fn beginning_with<'p>(
fn block_at(blocks: &[Block], at: u32) -> Option<&Block> {
fn checked_in(
fn children_of(
fn cut_by(by: crate::report::CutBy) -> antt_ide::Cut {
fn in_the_hole(text: &str, hole: Span) -> &str {
fn located(
fn mended(
fn names_brought<K: Ord>(
fn paren_pairs(text: &str, comments: &[Span]) -> Vec<(u32, u32)> {
fn paths_of(text: &str, toks: &Tokens, cst: &crate::cst::Cst) -> Vec<(String, Vec<Span>)> {
fn reserved_kind(rw: Rw) -> Option<TokenKind> {
fn rows_at(refs: &[Resolution], offset: u32) -> &[Resolution] {
fn scopes(toks: &Tokens, cst: &Cst) -> Vec<Scope> {
fn sides(toks: &Tokens, cst: &Cst) -> Vec<Sides> {
fn smallest_at<'n, T>(
fn smallest_nodes<T>(nodes: &[(Span, T)]) -> Vec<(u32, Option<u32>)> {
fn token_kind(k: ResKind, binding: bool) -> TokenKind {
fn tokens(
impl Analysis for SurfaceAnalysis {
impl Annotations<'_> {
impl FrontEnd for Surface {
impl Located {
impl ReadText {
impl Surface {
impl SurfaceAnalysis {
impl SurfaceAnalysis {
impl SurfaceAnalysis {
impl SurfaceAnalysis {
mod helper;
mod normal;
mod recovery;
mod refine;
mod shown;
mod smallest_nodes_tests {
mod solve;
mod split;
pub fn analyze_path(
pub fn is_surface(path: &str) -> bool {
pub fn lexical_kind(kind: TokKind) -> Option<TokenKind> {
pub struct Surface {
pub struct SurfaceAnalysis {
pub type ResolverFor = dyn Fn(
pub use helper::Helper;
pub use normal::NormalForm;
pub use shown::{ItemShown, Member, NameShown};
pub use solve::Constraints;
pub use split::Edit;
pub(crate) fn analyze_path_in(
pub(crate) fn binders_shown_as_written(src: &str) -> Set<Span> {
pub(crate) fn said_of(file: &std::path::Path) -> session::Located {
pub(crate) use solve::is_whole;
struct Annotations<'a> {
struct Bound {
struct BuiltItem {
struct GlobSeen {
struct Located {
struct NameBrought {
struct Printed {
struct ReadText {
struct Scope {
struct Sides {
type Block = (std::ops::Range<u32>, String, bool);
type Stretches = std::sync::OnceLock<Vec<(u32, Option<u32>)>>;
use antt_ide::{Analysis, DefSite, Diagnostic, FrontEnd, Hover, Severity, Token, TokenKind};
use crate::ast::GlobalId;
use crate::cst::{self, Cst, Expr, Item};
use crate::elab::{KernelRef, Named, Run};
use crate::hash::{Map, Set};
use crate::scope::{FileId, LeadsTo, LocalKind, ResKind, Resolution, Site};
use crate::session::{self, one_line};
use crate::span::Span;
use crate::token::{Rw, TokIx, TokKind, Tokens};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
