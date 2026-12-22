


























































































































































































                            crate::matter::scope::Finding::GlobWithAnAlias,
                            toks.span(alias),
                        "that resolver answered with a module of a plug-in of its own",
                        )
                        .into());
                        .then(|| Span::new(from, to))
                        applied: u.applied,
                        at: place(u.at)?,
                        form: u.form,
                        name: toks.text(src, leaf.path).to_string(),
                        path: u.path,
                        public: u.public,
                        rename: alias.map(bound).transpose()?,
                        rename: alias.map(bound).transpose()?,
                        rename: alias.map(|t| toks.text(src, t).to_string()),
                        rename: u.rename,
                        return Err(ScopeError::of(
                        unfoldable: u.unfoldable,
                    "a plug-in's root is one segment of a module name, with no `.` in it, and `{root}` has more than one"
                    "its plug-in ({}) does not build it, and the host's resolver has no text for it{}: the host is to hold the text in the resolver inside `WithPlugins` (`session::HeldTexts`), or the plug-in is to build the module",
                    "its plug-in states a line at bytes that none of its stretches has (a bug in the plug-in: {})",
                    "what its plug-in states as written comes to 2 GiB or more, laid out at its columns (a bug in the plug-in: {})",
                    (alias, _) if leaf.syntax => GuestBrings::Syntax {
                    (alias, false) => GuestBrings::Item {
                    (alias, true) => GuestBrings::Module {
                    (Some(alias), _) if glob => {
                    (within && buffer.is_char_boundary(from) && buffer.is_char_boundary(to))
                    )));
                    _ if glob => GuestBrings::Glob,
                    ahead.push(handle);
                    crate::error::SyntaxErrorKind::ResourceLimit
                    crate::scope::ScopeErrorKind::ResourceLimit
                    format!("\0applied {names} {}", levels.text(&|row| row.to_string()))
                    GuestBrings::Glob => ("glob", None, None),
                    GuestBrings::Item { rename } => ("item", None, named(rename)),
                    GuestBrings::Module { rename } => ("module", None, named(rename)),
                    GuestBrings::Syntax { name, rename } => ("syntax", Some(name), rename.clone()),
                    h.bytes(format!("\0of the form {form:?}").as_bytes());
                    let from = whole.start.checked_add(bytes.start)? as usize;
                    let ticket = Span::ticket(ahead.len()).expect("fewer lines than tickets");
                    let to = whole.start.checked_add(bytes.end)? as usize;
                    let whole = stretches.get(stretch)?.at;
                    let within = from <= to && to <= whole.end as usize;
                    plugin.describe()
                    plugin.describe()
                    plugin.describe(),
                    return Err(no_text(None));
                    return Err(no_text(Some(
                    Some(ticket)
                    Some(UseLine {
                    why.map_or(String::new(), |why| format!(" ({why})"))
                    |rename: &Option<Name>| rename.as_ref().map(|n| n.canonical().to_string());
                    }
                    })
                    },
                    },
                    },
                "that is no name that antt's text could declare, or it has an argument place `◌`"
                (given(applied).iter()).for_each(|it| h.bytes(it.as_bytes()));
                (given(applied).iter()).for_each(|it| h.bytes(it.as_bytes()));
                ))
                )));
                )));
                ));
                .all(|c| crate::token::is_name_char(c) && c != antt_text::atoms::HOLE)
                .collect();
                .collect();
                .collect::<Result<Vec<Name>, Refusal>>()?;
                .collect::<Vec<_>>();
                .expect("the lexer read the opener off this list");
                .find(|s| s.opens(w[0].span.text(src)))
                .flat_map(|t| crate::token::segments(src, toks.span(*t)))
                .lock()
                .map(|i| Some((names.of(&i.module), place(i.at)?)))
                .map(|name| Name::of_canonical(&name.text).map_err(|e| e.at(name.span).into()))
                .map(|u| {
                .unwrap_or_else(std::sync::PoisonError::into_inner);
                // (a line that does not say its form gives the bytes that it gave before a line could say it)
                // (the files' resolver says of such a library that no plug-in is registered, which is untrue here)
                _ => crate::error::SyntaxErrorKind::Parse,
                _ => crate::scope::ScopeErrorKind::Scope,
                _ => crate::scope::ScopeErrorKind::Scope,
                _ => m.to_string().into(),
                ahead,
                applied,
                applied,
                applied: None,
                at,
                at: _,
                body: w[1].span,
                brings,
                brings: match (leaf.alias, leaf.groups.is_empty()) {
                crate::error::SyntaxErrorKind::ResourceLimit => {
                crate::scope::ScopeErrorKind::ResourceLimit => {
                e.named(name).into_iter().map(|i| i.global).collect()
                end: at.end,
                end: at.end,
                end: r.at.end,
                Err(why) => return Err(no_text(Some(&why))),
                Err(why) if why == crate::session::no_plugin_for(plugin.root()) => {
                export: import.export.to_string(),
                false => DelimitersCounted::WhereverTheyStand,
                form,
                h.bytes(format!("\0reads {path:?} {rooted} {brings:?}").as_bytes());
                h.bytes(format!("\0stretch {} {}", at.start, at.end).as_bytes());
                h.bytes(format!("\0use {said:?}").as_bytes());
                h.bytes(module.as_bytes());
                if let Some(form) = form {
                imports,
                it.iter().map(said).collect::<Vec<_>>()
                let brings = match brings {
                let found = crate::matter::scope::Finding::LevelsReachNoModule;
                let named =
                let path: Vec<&str> = path.iter().map(Name::canonical).collect();
                let read = &mut |_: &str| unreachable!("it is built");
                let rename = rename.as_ref().map(Name::canonical);
                let said = (path, rename, *public, *unfoldable);
                let said = |(names, levels): &(_, crate::ast::Passes)| {
                Max(a, _, b) => todo.extend([(&**a, up), (&**b, up)]),
                module: import.module.to_string(),
                modules: vec![m.name.clone()],
                NoNumberLeft => crate::message::Message::of(NoNumberLeftForABlock),
                NotSupplied::NoModule(format!("{why}; {hint}"))
                NotSupplied::NoText(format!(
                Num(t) => most = most.max(up.checked_add(number(*t))?),
                Ok(supply(name, (plugin, Some(Ok(said))), &self.0.names, read))
                Ok(text) => (text.src, text.path, None),
                Ok(text) if text.plugin.is_some() => {
                Paren { inner, .. } => todo.push((&**inner, up)),
                path,
                path,
                path,
                path.truncate(places.len());
                path: import.path.clone(),
                places,
                places.pop();
                places: _,
                plugin: by.clone(),
                plugin: crate::session::as_it_calls_itself(by),
                Plus(it, _, n) => todo.push((&**it, up.checked_add(number(*n))?)),
                public,
                reads,
                rename,
                rename_at: _,
                rename_at: leaf.alias.map(|t| toks.span(t)),
                return Err(format!(
                return Err(format!("two plug-ins are registered for the root `{root}`"));
                return Err(NotSupplied::NoModule(format!(
                return Err(NotSupplied::NoModule(format!(
                return Err(ScopeError::of(toks.span(given.head(&cst)), found).into());
                return Err(why);
                return Some(at);
                root: root.to_string(),
                rooted,
                rooted,
                saying: crate::token::said_of_a_use(r.message.to_string()),
                self.scoper.a_plugin_asks(e, Some(name));
                sources.entry(&*library.name).or_insert(&library.source);
                start: at.start,
                start: at.start,
                start: r.at.start,
                StatedAt::Host(handle) => {
                StatedAt::Written { stretch, bytes } => {
                stretches,
                TooDeep { .. } | NoNumberLeft => crate::scope::ScopeErrorKind::ResourceLimit,
                true => DelimitersCounted::OutsideCommentsAndQuotedTexts,
                unfoldable,
                use_end: whole.end,
                use_end: whole.end,
                use_start: whole.start,
                use_start: whole.start,
                uses,
                Var(_) => unreachable!("it names nothing"),
                whole: w[0].span.join(w[2].span),
                why: Box::new(why),
                work,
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
            "`{root}` is the root of a plug-in ({}), and the project lists library `{root}` with the {what} {} for its source: {wanted}; rename one of the two",
            "`{root}` is the root of a plug-in ({}), and the project lists no library of that name: {wanted}",
            "its plug-in declares the syntax export `{bad}`, which cannot name syntax: {WHAT_NAMES_SYNTAX} (a bug in the plug-in: {})",
            "its plug-in declares the tactic `{}`: {why} (a bug in the plug-in: {})",
            "its plug-in makes it, and says that its library is not at hand (a bug in the plug-in: {})",
            && crate::token::not_a_name(p).is_none()
            && p.chars()
            (buffer.into(), None, Some(stated.into()))
            (leaves.iter_mut()).for_each(|it| it.applied = Some((names, passes.clone())));
            (no, _) => no,
            (NotSupplied::NoModule(why), Some(hint)) => {
            ..Registered::default()
            ..Registered::default()
            ..self
            ..Supplied::default()
            .clone();
            .entries(self.iter().map(|p| p.root().to_string()))
            .expect("nothing unwinds under it")
            .finish()
            .ok_or_else(|| self.not_closed(false))
            .or_else(|| crate::tactic::ill_optioned(t.code.shapes(), t.code.options()));
            .or_else(|| self.scoper.syntax_available(module))
            // (a host's handles are never compared)
            // (A stated line that nobody wrote stands in no text: its place is a ticket, one of the first of the module's table. One that an author wrote stands in its stretch.)
            // (a syntax's name is one token, and no name of the path)
            // (all of a leaf but its places)
            // (all of a line but its place, as above. No module's name holds a NUL, so no import can be taken for a line)
            // (Cut as every dotted name is. Behind a dot a reserved word is the name that it spells, `lib.A.package`: so a segment goes by its canonical spelling.)
            // (it orders the work, and moves nothing that is checked)
            // (no place of a line: where a refusal of it is reported moves nothing that is checked)
            // (they stay for the whole check, and each may have kept the spare room of the host's list)
            // (Where each stretch begins and ends: the buffer alone does not say, and what the plug-in has antt read goes by it. No handle: antt stores a host's handles
            // (with which code made it: [`Supplied::source_hash`] holds that too)
            // and never reads them.)
            _ if !names_a_tactic(&t.name) => {
            _ if tactics[..k].iter().any(|u| u.name == t.name) => "the name is given twice",
            absent,
            absent: absent.map(|it| it.root().to_string()).collect(),
            ahead: _,
            all: plugins,
            answers: Default::default(),
            applied: None,
            at += 1;
            at += close.len();
            at += open.len();
            at,
            at.display()
            at: at.into(),
            at: at.into(),
            at: e.span,
            at: e.span,
            at: m.at,
            at: Span::new(from, buffer.len()),
            Box::new(crate::message::Message::of(found))
            Box::new(crate::message::Message::of(found))
            buffer,
            buffer.push('\n');
            built,
            built,
            built,
            by,
            by,
            by: plugin.map(|it| it.describe()),
            by: Some(plugin.describe()),
            by_root,
            bytes: bytes.into(),
            clippy::disallowed_fields,
            clippy::disallowed_methods,
            column: 0,
            continue;
            counted: match in_antt {
            crate::hash::fit(&mut ahead);
            crate::hash::fit(&mut imports);
            crate::hash::fit(&mut uses);
            crate::project::check_module_name(root)?;
            depth += 1;
            depth -= 1;
            drop(names);
            end: at.end,
            entry,
            Err(blamed(opener, s, &**plugin, Extent::NoCloser(end)))
            Err(blamed(opener, s, &**plugin, Extent::NoPlace(end)))
            Err(blamed(opener, s, &**plugin, Extent::Refused(&r)))
            Err(comment) => Err(crate::token::unterminated_comment(comment).into()),
            Err(no) => Err(no.why().to_string()),
            exporter,
            Extent::AskedFrom(byte) => FaultOfAnExtent::AskedToReadFromNoPlace { byte },
            Extent::NoCloser(byte) => FaultOfAnExtent::AnsweredWhereNoCloserStands { byte },
            Extent::NoPlace(byte) => FaultOfAnExtent::AnsweredNoPlace { byte },
            Extent::Refused(r) => FaultOfAnExtent::RefusedAtNoPlace {
            false => Err(outside(at, self.whole)),
            for (module, _) in imports {
            for GuestUse {
            for Laid { at, handle: _ } in stretches {
            for library in &project.libraries {
            for UseLine {
            form: None,
            form: Some(form),
            generated: it.generated,
            h.bytes(b"\0built, importing");
            h.bytes(b"\0keeps its imports");
            h.bytes(format!("\0tactic {t:?}").as_bytes());
            h.bytes(s.as_bytes());
            handle,
            handle: s.handle,
            identity,
            identity,
            identity: identity.into(),
            identity: plugin.and_then(|it| it.mark(module)).unwrap_or_default(),
            if by_root.insert(root.to_string(), k).is_some() {
            if depth == 0 {
            if glob {
            if leaves.is_empty() {
            if let Some(why) = plugins.iter().find_map(|p| unlisted(&**p)) {
            if root.contains('.') {
            imports,
            imports,
            inner,
            interfaces,
            keeps_its_imports,
            keeps_its_imports: false,
            keeps_its_imports: keeps_its_imports && built.is_none(),
            kind: crate::scope::ScopeErrorKind::Scope,
            kind: e.kind,
            kind: match e.kind {
            kind: match m.kind {
            kind: match r.kind {
            kind: r.kind,
            lent,
            let (Some(mut imports), Some(mut uses)) = (imports, uses) else {
            let found = crate::matter::scope::Finding::OutsideTheUseInHand {
            let found = crate::matter::scope::Finding::PlugInSwappedTheGroup {
            let given = |it: &Option<(usize, crate::ast::Passes)>| {
            let glob = leaf.glob(src, toks);
            let import = (toks.syntax.iter())
            let imports: Option<Vec<_>> = (imports.into_iter())
            let mut ahead = Vec::with_capacity(imports.len() + uses.len());
            let mut names = names
            let mut path = (leaf.groups.iter().chain(own))
            let mut place = |at: StatedAt| match at {
            let mut places = leaf.places(src, toks);
            let mut sources = std::collections::BTreeMap::new();
            let names = toks.written(src, given.head(&cst)).split('.').count();
            let no_text = |why: Option<&str>| {
            let own = (!leaf.syntax).then_some(&leaf.path);
            let passes = numbers_given(&toks, &cst, given)?;
            let path = (path.into_iter())
            let read = &mut |name: &str| self.inner.read(name);
            let root = p.root();
            let said = said.map(|it| *it);
            let Some((buffer, stretches)) = laid_out(&stretches) else {
            let stated = Stated {
            let unlisted = |p: &dyn Plugin| not_listed(sources.get(p.root()).copied(), p);
            let uses: Option<Vec<UseLine>> = (uses.into_iter())
            let why = crate::names::WhyNoName::OutsideTheUseInHand {
            match level {
            match read(name) {
            message: e.message,
            message: e.message,
            message: match m.kind {
            message: message.into(),
            message: r.message,
            message: r.message,
            minted: it.minted,
            module: crate::session::module_as_it_is_named(name),
            module: module.into(),
            NameRefused {
            None => &mut self.answers,
            None => all.push(Behind {
            None => continue,
            None => self.inner.children_given(name),
            None => self.inner.mark(name),
            None => self.inner.no_module(name),
            None => self.scoper.syntax_antt(from, until, self.whole),
            None => self.scoper.syntax_local(name.canonical(), at),
            None => self.scoper.syntax_named(module, name),
            NotSupplied::NoModule(why) | NotSupplied::NoText(why) => why,
            of_a_module_that_is_built: false,
            Ok(GuestUse {
            Ok(None) => Err(self.not_closed(true)),
            Ok(said) if said.built.is_some() => {
            Ok(Some(end)) => Ok(end),
            Ok(text) => Ok(crate::session::ModuleText::clone(text)),
            other => (other, text.into_owned()),
            other if rooted => (other, format!("package.{text}")),
            path: path.into(),
            Placed::Host(_) | Placed::Written { .. } => return None,
            Placed::Nowhere => Span::default(),
            Placed::Text(bytes) => Span::new(bytes.start as usize, bytes.end as usize),
            plugin.describe()
            plugin.describe()
            plugin.describe()
            plugin.describe()
            plugin.describe(),
            plugin: crate::session::as_it_calls_itself(&self.describe()),
            plugins,
            public,
            reads,
            reads,
            reason = "a file that brings in a module's syntax is held to all of that module's table and of what it reaches (Scoper::import_syntax, artifact::led_into; of a filled module's own syntax: Entry::term)"
            reason = "the exporter's table and those that it reaches count whole for the file that uses the syntax (Scope::of_the_exporter)"
            refused: Box::new(not_registered(&import.module)),
            refused: it.refused,
            rename,
            return Err(LexScope::from_no_place(self.opener, from));
            return in_words(said);
            return None;
            return self.inner.read(name);
            return Some(&self.exporter);
            root: root_of(module).to_string(),
            said => Err(Box::new(said)),
            scoper,
            self.answers().supplied(name),
            self.misused.set(Some(from));
            self.scoper.a_plugin_was_refused(as_one(refusal));
            self.sticks.set(Some(refusal.clone()));
            Some(_) => self.read(name).err(),
            Some(b) => b.modules.push(m.name.clone()),
            Some(e) => {
            Some(Err(NotSupplied::NoText(_)))
            Some(kept) => kept,
            Some(plugin) => plugin.children(name),
            Some(plugin) => Some(format!("{}\0{}", plugin.describe(), plugin.mark(name)?)),
            Some(why) => Err(Refusal::new(at, *why)),
            Some(why) => Err(Refusal::new(at, *why)),
            Some(why) => why,
            span: r.at,
            span: r.at,
            start: at.start,
            stretches,
            stretches,
            stretches,
            supply(name, (&*plugin, said), &self.plugins.0.names, read)
            syntax,
            syntax,
            syntax,
            syntax: crate::token::imported(import),
            syntax: crate::token::imported(import),
            t.name,
            tactics,
            tactics,
            TokKind::VSep => (TokKind::Semi, ";".to_string()),
            true => self.scoper.syntax_name(name, at),
            unfoldable,
            unreachable!("the line is the one declaration")
            Use {
            uses,
            uses,
            whole,
            work,
            work: _,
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
            } in reads
            } in uses
            })
            }),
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
        !matches!(self.kind, Scope | NotChecked)
        !open.is_empty() && !close.is_empty(),
        !open.is_empty() && !close.is_empty(),
        !p.is_empty()
        !self.0.absent.is_empty() && (above.chain([module])).any(|it| self.0.absent.contains(it))
        "body_end: an empty delimiter matches everywhere"
        "comments: no range of the text between characters"
        "comments_by_kind: no range of the text between characters"
        "pair_end: an empty delimiter matches everywhere"
        #[cold]
        #[cold]
        #[cold]
        #[expect(
        #[expect(
        #[inline(never)]
        #[inline(never)]
        #[inline(never)]
        && let Ok(leaves) = use_tree_of(src, at, &toks, stack)
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self,
        &self,
        &self.0.absent
        &self.0.interfaces
        (!self.whole.covers(at)).then(|| told(at, self.whole))
        (*self.scoper.syntax_group().own() != self.lent).then(|| told(&self.by))
        (own.inspect(|table| self.scoper.a_plugin_asks(table, None)))
        (plugin.is_some() || self.lack(module)).then(|| Supplied {
        (said.iter_mut().filter(|_| own)).for_each(|it| it.library = None);
        (self.kind, &self.text) == (other.kind, &other.text)
        )
        ))
        )));
        )));
        )));
        )),
        )]
        )]
        *self.0.asked_by.lock().expect("nothing unwinds under it") = it;
        .collect()
        .collect()
        .collect()
        .filter(|w| w[0].kind == TokKind::SyntaxOpen)
        .into()
        .map(|(comment, _)| comment)
        .map(|leaf| {
        .map(|w| {
        // (no name of syntax holds a NUL or a space, so what follows cannot be taken for one more of them)
        // (of a library that is not at hand the dependencies are not known)
        // (of the resolver's answer the text and its path are taken: the rest is said here, as for a module that is built)
        _ => unreachable!("the parser admits only numerals here"),
        absent: std::collections::BTreeSet<String>,
        as_one: impl Fn(&E) -> Option<&Refusal>,
        as_read(src, bare.as_ref().map_or(toks, |it| &it.0), false)
        at.holds_in(src),
        at.holds_in(src),
        at.start - s.at.start..at.end.min(s.at.end) - s.at.start,
        at: &crate::session::Placed,
        at: impl Into<StatedAt>,
        at: Span,
        at: Span,
        begun: &crate::build::Group<'t>,
        body_end(self.src, self.opener.end as usize, open, close)
        buffer.extend(std::iter::repeat_n(' ', s.column as usize));
        buffer.push_str(&s.bytes);
        buffer: &'e str,
        built,
        built: Option<BuiltModule>,
        BuiltImport {
        BuiltUse {
        BuiltUse {
        by: std::sync::Arc<str>,
        bytes: std::ops::Range<u32>,
        close,
        close: &s.close,
        crate::error::SyntaxError {
        crate::error::SyntaxError::finds(self.opener, || Finding::UseOfASyntaxNotClosed {
        crate::matter::parse::Finding::NoPlugInForAnImportedSyntax {
        crate::parse::parse_term(src, &toks, 0, guests.stack).map(|_| toks)
        crate::scope::ScopeError {
        crate::session::entry::Minted {
        cx.pair()
        declared: &[Declared<'t>],
        declared: &[Declared<'t>],
        end.map_err(|refusal| self.told(refusal))
        entry: &'e mut Entry<'t>,
        Err(r) => Err(r.into()),
        Err(r) if !(r.at.holds_in(src) && r.at.start >= opener.start) => {
        Err(ScopeError::of(Span::default(), found).into())
        err: ScopeError,
        err: ScopeError,
        export: &s.export,
        exporter: Arc<ModuleExports>,
        f.debug_list()
        false
        fault: match wrong {
        Filling {
        fn outside(at: Span, whole: Span) -> NameRefused {
        fn told(at: Span, whole: Span) -> Box<crate::message::Message> {
        fn told(by: &str) -> Box<crate::message::Message> {
        for (k, p) in plugins.iter().enumerate() {
        for s in syntax {
        for t in tactics {
        format!("sha256:{}", h.finish().to_hex())
        found
        from,
        from: None,
        from: Option<&str>,
        g: &mut crate::build::Group<'t>,
        group: &Built<'t>,
        guests,
        h.bytes(b"antt-plugin-module-1");
        h.bytes(by.as_deref().unwrap_or_default().as_bytes());
        h.bytes(identity.as_bytes());
        h.bytes(src.as_bytes());
        identity,
        identity: impl Into<String>,
        if !Span::reaches(room) {
        if *keeps_its_imports {
        if from < self.opener.end as usize || !self.src.is_char_boundary(from) {
        if k > 0 {
        if let Err(refusal) = &said {
        if let Some((project, _)) = inner.project() {
        if let Some(given) = &line.applied {
        if let Some(said) = self.answers().supplied(name) {
        if let Some(Stated {
        if refusal.sticks() {
        if self.exporter.module == module {
        if text[at..].starts_with(close) {
        import,
        import: &str,
        in_words(&said)
        inner: Box<crate::session::Resolve<'r>>,
        interfaces: Vec<crate::session::Below>,
        keeps_its_imports,
        laid.push(Laid {
        lent: crate::build::Identity,
        let (kind, text) = match kind(k) {
        let (mut todo, mut most) = (vec![(level, 0u32)], 0);
        let (project, _) = self.inner.project()?;
        let (toks, cst) = listed.as_ref().unwrap_or(written);
        let [crate::cst::Decl::Use(line)] = &cst.decls[..] else {
        let _ = (m, names);
        let _ = at;
        let _ = name;
        let _ = name;
        let _ = name;
        let _ = name;
        let above = module.match_indices('.').map(|(dot, _)| &module[..dot]);
        let absent = plugins.iter().filter(|it| !it.at_hand());
        let ahead = asked_by.and_then(|ask| ask(name)).ok_or(None);
        let asked_by = (self.plugins.0.asked_by.lock())
        let at = match at {
        let at = Span::at(from.min(u32::MAX as usize));
        let at = toks.toks[k].span;
        let at_hand = !self.plugins.lack(name);
        let bare = crate::fmt::brackets::without_the_needless(src, toks, (cst, &[]), guests.stack);
        let cst = crate::parse::parse(src, &toks, guests.stack)?;
        let cst = crate::parse::parse_import_line(src, &toks, stack)?;
        let end = crate::token::antt_end(self.src, from, until, self.syntax, self.guests);
        let end = match self.outside(at) {
        let first = after(Rw::Use, head) || after(Rw::From, head);
        let found = crate::matter::scope::Finding::AskedToReadFromNoPlaceInTheBody { from };
        let found = crate::matter::scope::Finding::NoPlaceToReadATerm {
        let found = crate::matter::scope::Finding::PlugInDoesNotFill {
        let found = match self.of_the_exporter(module) {
        let from = buffer.len();
        let head = k - usize::from(k > 0 && kind(k - 1) == TokKind::LParen);
        let hint = || self.undeclared_hint(name);
        let ill_made = crate::tactic::ill_shaped(t.code.shapes())
        let import = &self.syntax[self.import];
        let in_words = |said: &Result<_, NotSupplied>| match said {
        let it = self.entry.submit_so(names, group, false);
        let lines = crate::span::LineMap::new(src);
        let listed = crate::fmt::lists::all_in_brackets(of, None, guests.stack);
        let made = (self.scoper).syntax_unwritten(hint.canonical(), &self.by, anchor, false);
        let made = (self.scoper).syntax_unwritten(name.canonical(), &self.by, anchor, true);
        let minted = match self.whole.covers(at) {
        let minted = self.name(name, at)?;
        let mut by_root = crate::hash::Map::default();
        let mut h = antt_text::hash::Sha256::new();
        let mut leaves = leaves_of(src, at, &toks, line)?;
        let mut read = read(&it.text, &parsed(&it.text).ok()?);
        let mut said = (ahead.and_then(|it| it.map_err(Some))).unwrap_or_else(|said| {
        let name = name.canonical();
        let of = (src, &written.0, &written.1);
        let own = self.is_own(plugin.root());
        let own = self.of_the_exporter(module).map(Arc::clone);
        let plugin = self.of_module(module);
        let reached = self.exporter.reach.get(module);
        let refusal = Refusal::from(refusal);
        let refused = self.outside(at).or_else(|| self.swapped());
        let room = buffer.len() + s.column as usize + s.bytes.len();
        let root = root_of(&m.name);
        let rooted = (rooted && k == 0) || (first && crate::token::behind_package(src, at));
        let said = said.map_err(|no| match (no, at_hand.then(hint).flatten()) {
        let Some(by) = m.plugin.as_ref().and_then(|it| it.by.as_ref()) else {
        let Some(plugin) = self.plugins.of_module(name).cloned() else {
        let Supplied {
        let SyntaxImport { open, close, .. } = &self.syntax[self.import];
        let SyntaxImport { open, close, .. } = &self.syntax[self.import];
        let text = crate::fmt::in_its_one_spelling(src, toks, TokIx(k as u32));
        let tok = self.given(name, anchor)?.tok();
        let tok = self.told(made, |_| None)?;
        let tok = self.told(made, |_| None)?;
        let toks = crate::layout::layout(src, crate::token::lex_with(src, guests)?)?;
        let toks = crate::layout::layout_term(src, toks)?;
        let toks = crate::token::lex_import_line(src, at, lines)?;
        let used = match self.outside(at).or_else(|| self.swapped()) {
        let why = match ill_made {
        library: Some(plugin.root().to_string()),
        m: Filling<'_, 't>,
        match all.iter_mut().find(|b| b.root == root) {
        match crate::token::pair_end(self.src, self.opener.end as usize, open, close) {
        match plugin.module(name) {
        match self {
        match self.inner.kept() {
        match self.plugins.of_module(name) {
        match self.plugins.of_module(name) {
        match self.plugins.of_module(name) {
        matches!(
        matches!(self.inner.project(), Some((project, Some(own))) if project.libraries[own].name == root)
        misused: Default::default(),
        module: &s.module,
        mounts: Default::default(),
        name: &str,
        name: &str,
        name: name.to_string(),
        Name::read_to_bind(toks.written(src, t)).map_err(|e| Refusal::from(e.at(toks.span(t))))
        names: &mut NameTable<'_, 't>,
        names: &mut NameTable<'_, 't>,
        names: &NameTable<'_, 't>,
        names: &NameTable<'_, 't>,
        names: &NameTable<'_, 't>,
        names: NameTable<'_, 't>,
        None
        None
        None => (None, name),
        None => Some(format!(
        None => {
        Ok(end) => Ok(end),
        Ok(end) if !src[end..].starts_with(&*s.close) => {
        Ok(end) if end < from || !src.is_char_boundary(end) => {
        Ok(leaves)
        Ok(NameRef::of_name_tok(tok))
        Ok(Plugins(Arc::new(Registered {
        Ok(Var::of_tok(minted.tok(), false, at))
        Ok(Var::unwritten(tok, self.scoper.syntax_binder_id(tok)))
        Ok(Var::unwritten(tok, self.scoper.syntax_binder_id(tok)))
        Ok(WithPlugins {
        Ok::<_, crate::error::SyntaxError>((toks, cst))
        open,
        open: &s.open,
        opener,
        other => other != TokKind::Eof,
        parsed(crate::token::lex_stretch(src, at, syntax, &lines, guests)?)
        path,
        path: impl Into<String>,
        plugin: crate::session::as_it_calls_itself(&plugin.describe()),
        plugin: Some(Supplied {
        PluginModule {
        Plugins(Arc::new(Registered {
        plugins: Plugins,
        project.undeclared_hint(&project.module_named(name)?)
        public: bool,
        reached
        read.iter_mut().for_each(|t| t.at = it.back(t.at));
        refusal
        Refusal {
        Refusal {
        Refusal {
        Refusal {
        Refusal::new(e.at, e.why)
        rename: Option<Name>,
        return Err(blamed(opener, s, &**plugin, Extent::AskedFrom(byte)));
        return Err(no_plugin_for(none));
        return Err(NotSupplied::NoModule(format!(
        return Err(NotSupplied::NoModule(format!(
        return Err(NotSupplied::NoModule(format!(
        return Err(Refusal::no_place(at));
        return Err(Refusal::no_place(at));
        return Err(Refusal::no_place(at));
        return Err(Refusal::no_place(at));
        return Err(Refusal::no_place(at));
        return Err(Refusal::no_place(Span::at(from.min(u32::MAX as usize))));
        return Err(Refusal::no_place(Span::at(from.min(u32::MAX as usize))));
        return Err(SyntaxError::too_deep(opener, guests.stack.bytes()));
        return Ok(cx.pair()?);
        return Ok(leaves);
        s.handle,
        said
        said: Result<T, E>,
        Scope {
        scope: &GuestScope<'t>,
        scope: &GuestScope<'t>,
        ScopeError::of(at, found).into()
        ScopeError::of(opener, found).into()
        scoper: &'s mut Scoper<'a, 't>,
        self
        self
        self.0.all.is_empty()
        self.0.all.iter()
        self.answers().keep_supplied(name, &said);
        self.body.text(self.src)
        self.entry
        self.entry.builder()
        self.entry.comment(words)
        self.entry.exports_handed_over()
        self.entry.field(record, name)
        self.entry.global(g)
        self.entry.implicit_arguments(g)
        self.entry.import(module)
        self.entry.imports()
        self.entry.is_admitted(g)
        self.entry.is_an_instance(g)
        self.entry.level_names(g)
        self.entry.levels_taken(g)
        self.entry.mean_nothing(names, at, scope, spellings)
        self.entry.named(module, spelling)
        self.entry.open_what_is_shut(None);
        self.entry.open_what_is_shut(Some(module));
        self.entry.open_what_is_shut(Some(module));
        self.entry.open_what_is_shut(Some(module));
        self.entry.open_what_is_shut(Some(module));
        self.entry.parameters_of(module)
        self.entry.prelude()
        self.entry.refused(module)
        self.entry.settle(names)
        self.entry.stack()
        self.entry.submit(names, group)
        self.entry.submit_refused(names, declared, err)
        self.entry.submit_refused_group(names, begun, declared, err)
        self.entry.takes(module)
        self.entry.term(names, g, at, scope)
        self.inner.kept()
        self.inner.may_begin_with(from)
        self.inner.mounts(from)
        self.inner.named_whole(name)
        self.inner.names_are_fixed()
        self.inner.project()
        self.inner.resolve(from, import)
        self.inner.resolve_or_why(from, import)
        self.is_empty() && self.0.absent.is_empty()
        self.kind = crate::scope::ScopeErrorKind::ResourceLimit;
        self.message.hosts()
        self.message.of_the_hosts(payload);
        self.name == other.name && std::sync::Arc::ptr_eq(&self.code, &other.code)
        self.of_module(module).is_none() && !self.lack(module)
        self.of_root(root_of(module))
        self.plugins.clone()
        self.scoper.note_binder(name.canonical());
        self.scoper.note_binder(name.canonical());
        self.scoper.syntax_global(g)
        self.scoper.syntax_group()
        self.scoper.syntax_handed(key)
        self.scoper.syntax_term(at, refused)
        self.src
        self.stretches[n].at
        self.stretches[n].at.text(self.buffer)
        self.told(end, |it| Some(it))
        self.told(minted, |_| None)
        self.told(used, |it| Some(it))
        Some(&self.0.all[*self.0.by_root.get(root)?])
        Some((stated?.to_path_buf(), at))
        Some((word, pair)) => (Some(word), pair),
        Some(antt_terms::level::Level::constant(most)).filter(|it| it.is_small())
        Some(BuiltModule {
        Some(format!(
        Some(read)
        Some(Source::Folder { src }) => listed_with("folder", src),
        Some(Source::Interface { file }) => listed_with("interface", file),
        Some(Source::Plugin) => None,
        spellings: &[Name],
        src,
        src,
        src, at, syntax, guests,
        stated: Option<&std::path::Path>,
        StatedAt::Host(handle)
        sticks: Default::default(),
        Stretch {
        stretch: usize,
        stretches: &'e [Laid],
        syntax,
        syntax,
        syntax: crate::token::imported(s),
        syntax: Vec<String>,
        TokenRead { kind, text, at }
        TokKind::Comma if crate::fmt::ends_a_bare_list(toks, *k) => false,
        TokKind::Numeral(n) => n,
        TokKind::Rw(Rw::Bar) => !after(Rw::LBrack, *k),
        TokKind::Semi | TokKind::Comma => !kind(k + 1).closes_bracket(),
        true
        unfoldable: bool,
        use crate::build::MisuseKind::{NoNumberLeft, TooDeep};
        use crate::matter::parse::{DelimitersCounted, Finding};
        use crate::matter::resource_limit::Finding::NoNumberLeftForABlock;
        use crate::scope::ScopeErrorKind::{NotChecked, Scope};
        use crate::session::Placed;
        Vec::new()
        while let Some((level, up)) = todo.pop() {
        whole: Span,
        why: crate::message::WhyNot::NoPlugin {
        word,
        write!(f, "{} {:?}", self.name, self.code.shapes())
        written: module.to_string(),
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
        } = self;
        } else if text[at..].starts_with(open) {
        } else {
        })
        })
        })
        })
        })
        }) = built.as_deref()
        }) => {
        }))
        })))
        }),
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
    #[cfg(test)]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[must_use]
    #[must_use]
    (0..toks.len()).filter(stays).map(read).collect()
    (line.leaves(false, false).iter())
    (plugin, said): (&dyn Plugin, Option<Result<PluginModule, String>>),
    (toks.toks.windows(3))
    (word_is_one && open != "-" && (signs || (word.is_some() && brackets))).then_some(Shape {
    ) -> BuiltUse {
    ) -> crate::session::entry::Minted<'t> {
    ) -> Filling<'e, 't> {
    ) -> Option<(std::path::PathBuf, Span)> {
    ) -> PluginModule {
    ) -> Plugins {
    ) -> Result<(), Refusal> {
    ) -> Result<Node, Refusal> {
    ) -> Result<String, crate::message::WhyNot> {
    ) -> Result<T, E> {
    ) -> Result<Vec<bool>, Refusal> {
    ) -> Result<WithPlugins<'r>, String> {
    ) -> Scope<'s, 'a, 't> {
    ) -> Submitted<'t> {
    ) -> Submitted<'t> {
    ))
    );
    );
    );
    );
    )?)
    // (A caller that hands over no list of plug-ins asks for the count: [`uses_in_file`]. One that hands over its list, and has none
    // (as in `names_in_term`: a map of the lines of `src` is made only to word a refusal)
    // (as in `use_tree_at`: a map of the lines of `src` is made only to word a refusal)
    // (Asked of every import, not only of the one in hand, so that it fails at the outermost use or not at all. A use of the other could
    // (bytes: in UTF-8 a character's bytes match only where a character starts)
    // (no refusal of the lexer's holds a line that it counted)
    // (the rename is bound here, so it is held to what a file's is, as it is written)
    // (the two lexers call each other as deep as the text nests)
    // (they lie in rising order; an empty range at a stretch's end is the stretch's)
    // (with a body that begins with a dash it would make `--`, which begins a comment)
    // for the module, cannot know where the body ends, and does not guess)
    // made again over tokens that carry `src`'s lines.
    // stand in this one's body, and its refusal would then come back through this one's plug-in, at a place before the opener, and be
    // taken for a bug of that plug-in's)
    // What comes back holds spans and text. A token's line shows only in the words of the parser's refusals. So the tree is lexed with no map of `src`, and a refusal is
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
    /// # Errors
    /// # Errors
    /// # Panics
    /// # Panics
    /// ([`Behind`]), for the words that lay a fault on the plug-in, and as the maker of the names
    /// ([`crate::names::NameTable::place`]).
    /// ([`crate::project::Source::Plugin`]): the host's mistake. (A resolver that goes by no project takes every first
    /// ([`crate::session::Placed`]): its handle for what it built, or for a stretch with the bytes of that. Of a module that is a text, which the
    /// ([`crate::tactic`]). It is asked after [`Plugin::module`] has answered `Ok` for the name, and like that also ahead, on other threads and more than once: it must
    /// ([`Group::clause`] and its like). antt does not check that.
    /// ([`Group::misuse`] shows it) until the outermost use has returned, and a group that holds a
    /// ([`LexScope::pair`]), blind to everything else: a language that uses the delimiters itself wants its own. A plug-in that
    /// ([`Plugin::at_hand`]), for a name of which a directory below the cache holds a part ([`crate::carried`]).
    /// ([`Scope::group`]).
    /// (Boxed, and made out of line: [`Scope::term`] is entered once for each level of a nest of uses.)
    /// (docs/packaging.md §4.3a, "A program that is linked anew finds the cache cold"; "What a host may lean on" has the other cases).
    /// [`Bracket::file`] is `None` here: the formatter reads a text and knows no session.
    /// [`BuiltImport::at`]: the module's checked file holds them); what a
    /// [`BuiltModule::imports`], each at its place ([`StatedAt`]): a range of the buffer, or a ticket. Those tickets are the first of the module's table. (Of a module
    /// [`BuiltModule::reads`]
    /// [`BuiltModule::stretches`] as they are laid out in the buffer ([`crate::session::ModuleText::src`])
    /// [`BuiltModule::uses`], likewise
    /// [`BuiltModule::work`]
    /// [`crate::build::Var::generated`] makes one: goals and messages show it as
    /// [`crate::names::NameTable::given`] makes one: the label of a projection or of a named argument
    /// [`crate::project::Project::undeclared_hint`] for the module `name`, which its plug-in does not make: a root of the session that begins with
    /// [`crate::session::HeldTexts`] serves texts that a host holds). Its `use` lines say what it imports, and its `mod` lines what its
    /// [`crate::session::Placed::Nowhere`] stands for the module as a whole: the module's name on a `use` line leads there, and so does its name on
    /// [`crate::session::print_modules`], which fills a module also where its cached file holds. Each call for one text, stated imports and
    /// [`Entry::builder`].
    /// [`Entry::comment`].
    /// [`Entry::exports`]: the module's whole table so far, the rows of private names among them (`public: false`), and the rows that its
    /// [`Entry::field`]. The question is recorded, whatever the answer: the module's cached file is held to it. A field that is not `pub` is handed out
    /// [`Entry::global`]. What [`Plugin::fill`] submits may rest on the row's `name` and `kind`, and not on its `site`, as for [`Scope::global`].
    /// [`Entry::implicit_arguments`]
    /// [`Entry::import`], of the imports stated with the module. The module's cached file is then held to ALL that this table says and
    /// [`Entry::imports`], of the imports stated with the module. It counts as [`Filling::import`] of every one of them.
    /// [`Entry::is_admitted`]
    /// [`Entry::is_an_instance`]
    /// [`Entry::level_names`]
    /// [`Entry::levels_taken`]
    /// [`Entry::mean_nothing`].
    /// [`Entry::named`], of the imports stated with the module: what `module` exports as `spelling`. The question is recorded, found or
    /// [`Entry::parameters_of`]
    /// [`Entry::prelude`].
    /// [`Entry::refused`], of the imports stated with the module.
    /// [`Entry::submit_refused_group`].
    /// [`Entry::submit_refused`].
    /// [`Entry::submit`]. What the plug-in builds next is not to go by the holes and axioms that the reports find under the group: they are found anew
    /// [`Entry::takes`]
    /// [`Entry::term`]: the antt term written at `at` of the module's text.
    /// [`Filling::submit_refused`] or [`Filling::submit_refused_group`]. It may be a refusal of antt's own that the plug-in passes on ([`Scope::term`], [`Filling::term`]); the
    /// [`Filling::submit`], for a caller that needs the names alone: the group's body may be checked later, on another thread. What became of the group is told
    /// [`Group::hoist`].
    /// [`LexScope::antt`], for a plug-in that finds its way through a body again: where the antt text that
    /// [`LexScope::pair`] with antt's comments and quoted texts passed over ([`pair_end`]): a delimiter in one does not count.
    /// [`Plugin::at_hand`].)
    /// [`Plugin::build`] can keep no [`Var`] from [`Plugin::fill`], so this is how it reaches what `fill` binds around the text. [`Scope::term`] goes by the text's scoping and
    /// [`Plugin::build`] makes of it means the same. antt holds it to reading back as one body, and to nothing else: what the
    /// [`Plugin::build`]. An `Err` stops the module, as an error between
    /// [`Plugin::build`]. It is hashed, with [`Plugin::describe`], into each tactic's row, so that no cached verdict of a
    /// [`Plugin::describe`]
    /// [`Plugin::describe`] of the plug-in at work: who made the names that it makes here
    /// [`Plugin::describe`]. `None`: it is a part out of an interface
    /// [`Plugin::extent`] again.) So `build` must change nothing in the plug-in. On antt's
    /// [`Plugin::extent`] says that such a use ends; the groups that [`Plugin::fill`] submits for this module, the handles under which it
    /// [`Plugin::fill`] builds in, so one function can make terms for both. A node is placed once, in this
    /// [`Plugin::fill`] is called, and the first that is refused stops the module. A group that declares a name which one of
    /// [`Plugin::module`] and [`Plugin::tactics`] give the same in all else too: the text, the imports and the `use` lines among it. [`Plugin::children`] is not under it, and goes on being
    /// [`Plugin::module`] refuses ([`crate::carried`]). Under a root that is at hand such a name is no module, whatever lies below.
    /// [`Plugin::module`] would state as [`PluginModule::identity`], with all that this promises. And since the module is then not asked for, equal marks mean, in one build of the program, that
    /// [`Plugin::root`]
    /// [`Plugin::tactics`]
    /// [`PluginModule::built`]. `names` is a table over what the module's author wrote ([`Stretch`]), with no name in it yet. Called when the
    /// [`PluginModule::identity`]
    /// [`PluginModule::identity`] must change whenever what a tactic of the module gives for a call may change, as it must for
    /// [`PluginModule::keeps_its_imports`]
    /// [`PluginModule::syntax`]
    /// [`Plugins::absent`]
    /// [`Plugins::interfaces`]
    /// [`Scope::given`] as a binder, as [`crate::build::Var::given`] makes one: an implicit binder in a term that the
    /// [`Scope::name`] as a binder. It is known by its place, so one place gives one binder.
    /// [`Stretch::handle`]
    /// [`UseLine::applied`]
    /// [`UseLine::form`]
    /// [`UseLine::of_form`]
    /// [`UseLine::path`]
    /// [`UseLine::public`]
    /// [`UseLine::rename`]
    /// [`UseLine::unfoldable`]
    /// `[ ]`, `{! !}`) and outside every use of imported syntax, for each of which [`Plugin::extent`] is called
    /// `at`, given to antt as a term's place, is no range of the text on character boundaries. It
    /// `build` may be called any number of times for one use, and any result, a refusal too, may be dropped: antt may scope-check a
    /// `format` may be called several times for one use, at the same place or another, and any answer may be dropped (to word a refusal, and to settle the shapes around a body of several lines). So it must change nothing in the plug-in.
    /// `hint`, what is said of it is reported at `anchor`, and any number of them can be made at one
    /// `instance` that they bring is a candidate for what such a term leaves out.)
    /// `pub` can be named by its parent and the modules below that, and by nobody else: by a `use` line, by a path in a file's text,
    /// `refusal`, kept if it sticks. (Out of line, as [`LexScope::from_no_place`] is.)
    /// `Some`: the plug-in builds the module. `None`: it does not. The module is then a text, like a file's, which the host's resolver
    /// `Some`: these are its children, all of them. (A `mod` line in its text is then allowed if the child can be had, and
    /// `use` lines brought. A row that denotes a module holds that module's table: the cached file is then held to all that each such
    /// `x⟧` is one name of antt's, and `x ⟧` two. A closer that meets an open bracket of another kind is refused, at
    /// A child's name is a name of its parent, so a module declares nothing of that spelling, and brings in nothing under it but that
    /// a library which the session's own does not declare is read as a module of the session's own ([`crate::session::Modules::resolve`]).
    /// A MARK of the module `name`: by it a check leaves alone a module that it has judged before. It is asked in every check that goes by that record, so it should be cheap. `Some`: the very string that
    /// A name that has children and for which [`Plugin::module`] answers `Err` is a node with no text: paths
    /// A new binder whose name stands in no text and that no text names, as
    /// A plug-in that answers `false` makes no module: what it makes is not taken. A plug-in that wraps another passes this call on: the default would answer for it.
    /// a refusal that the plug-in was told and that holds whatever it answers ([`Refusal::sticks`])
    /// A stated import may be opened only now, which is why this, [`Filling::import`] and [`Filling::imports`] take `&mut self`.
    /// A stretch whose first byte stood in the author's first column.
    /// A use of the variable that `name` means where the use of the syntax stands: what [`Scope::term`] gives for that name, with no text read. `at`: its place, a range within the use
    /// after it, nor on where in the text the use stands: where antt reads a stretch by itself ([`Scope::term`]),
    /// All else that the plug-in builds stands in no text, at a ticket ([`crate::names::NameTable::place`]). Empty, if nothing was written.
    /// An `Err` is the plug-in's to pass on or to drop. But the module is stopped if a path in the term
    /// An author wrote it: these bytes of the `stretch`th of the module's stretches ([`BuiltModule::stretches`], counted from 0), counted from that
    /// anchor, in one another's scope. Its maker is given as [`Plugin::describe`]. A tactic under it takes it as a hypothesis, one that a person wrote in a term
    /// and by an import that is stated for a module ([`PluginModule::built`]). Of a path `Rattle.a.b.c` the module is the
    /// and none that the module declares; the shapes must be well made ([`crate::tactic::ill_shaped`]).
    /// another binder.
    /// answer for a name must not change for as long as [`Plugin::module`]'s is kept.
    /// antt holds the answer to this: it lies in the text, at or after `at.from`, and the closer stands there. The answer may turn on the text from the opener to that closer and on nothing
    /// antt ignores it for a module that the plug-in builds, and does not ask it of a text that is handed in as the file to check. Where the text's library is at hand as a
    /// antt was asked to read from byte `from`, which is no place in the body of the use that opens at `opener`. (Out of line: [`LexScope::antt`] is entered once for each level of a nest of plug-ins'
    /// antt's own refusal of a term ([`Scope::term`]) keeps its kind on the way through the plug-in
    /// as `antt fmt` writes it; empty where a block opens or closes
    /// asked. `None`, the default: the module is asked for, and hashed; so it must be for a module whose text the plug-in does not make.
    /// asks for a term, which it then does not read ([`Scope::term`]), and when `build` returns, where
    /// asks for their places, and those of the lines that are stated with the module ([`crate::names::NameTable::place`],
    /// back on the error that the module's report has for the refusal ([`crate::elab::error::ElabError::hosts`]), so the host need not put such a thing into the words and read it out
    /// be accepted. `as_one` gives it as a [`Refusal`], if it is of that type. Every call of this scope that can refuse comes through here, directly or
    /// before this returns.
    /// before this returns. antt's lexer reads the text, so `until` must stand there as a token of its own:
    /// begins at `from`, a place within the use in hand, ends.
    /// beside any other method of the plug-in, also for a module that it then does not read or has asked for before.
    /// between the delimiters
    /// binder around the use, a variable would BE that binder.)
    /// broken when the type gets a field more.
    /// built part alone, no answer of the plug-in's is at hand, and a filled module may cite through the lines that the text uses.
    /// bytes of it. `None`: nowhere. An editor is then given no place. For an item of a module that the plug-in fills, it is given the
    /// cached file of the module in which the use stands is held to what the set says of `name`, found or not. (The exporter's set and those
    /// change whenever one of these may change: what [`Plugin::build`] returns for a use of this module's syntax; where
    /// child.
    /// children are, unless [`Plugin::children`] says that. A plug-in hands antt no source text. (For a node that
    /// children lead to, but perhaps not for one whose mark holds ([`Plugin::mark`]). It is also asked for a name that is none: what a path gives below a node with no text, where that
    /// commas at its `∷`. It is no part of what two tokens are compared by.
    /// decides nothing.) `None`: read the `mod` lines of its text, as for a file; a module that is filled with groups then has
    /// declaration that calls the tactic outlives it.
    /// each one's place in `all`, by its root
    /// either language, is not known for one. At each place the closer is tried before the opener.
    /// ended at a module that was stopped, is not enabled or was carried by no step. A refusal at a limit, or for a bug of antt's, refuses the use in hand. And if a use of syntax in the
    /// entry has the key, and always in a file's text, which comes with no list.
    /// entry's table of globals after each group (`tests/filled.rs`).
    /// file keeps its bytes while other names of `module` come, go and change. (But a table that has syntax counts whole, whatever is asked
    /// file's text once more, with nothing elaborated, to learn where its names lead. (It then lexes the text once more too, and asks
    /// finds an author's nearer `λ x` first; this goes by the key alone.
    /// For [`Plugin::fill`]: the host cannot make the module in this run, which says nothing against it. It counts as a limit (the verdict is `out-of-stack`), so no cache keeps it.
    /// For a plug-in whose body is antt's own text, written tight against the delimiters or not.
    /// from fill to fill gives other generated names, and another print. And [`PluginModule::identity`] must change whenever the
    /// from the opener's first byte to the closer's last
    /// go through it, and it has no names of its own. (Where a path asks it for one, that `Err` is shown too: it may say why a
    /// group, and only a node made since [`Plugin::build`] was called is placed. The declaration around
    /// groups submitted here may change: whatever `fill` reads that is neither the module's text nor its stated
    /// handle that is given last stays. The handle goes where the message goes ([`crate::message::Message::hosts`]). So there is none where antt says something else in the message's
    /// has children and no text, [`Plugin::module`] answers `Err`, not this. So it does for every name where the library is not at hand:
    /// has: the one that stands inside [`WithPlugins`] is asked for it by the module's name ([`crate::session::Modules::read`];
    /// held to the identity. It is held to the rows and items that it read, each by a hash of its own, and its file stands while those do,
    /// held to: the library's declared dependencies, and the tree of modules. They are stated here because the
    /// host's resolver has, it is bytes of the text, and `stated` is the path that the resolver stated with it. As it stands here, such a text
    /// How long the module takes to fill and check, as the length in bytes of a text that would take as long. A check on several threads begins the heaviest chains of
    /// how the import line named `module` ([`SyntaxImport::path`])
    /// identity is hashed with the text, into each tactic's row, and into the hash of the module's whole table. A cached file is held to
    /// identity is to submit the same groups, hints and all (but for comments, which only a print shows: [`Filling::comment`]). So what an earlier call left in `&self` must not change them: a count that runs on
    /// If `inner` goes by a project that does not list a plug-in's root as a library whose modules a plug-in makes
    /// If a plug-in's root is no one segment of a module name (`Prim`, the root of antt's built-in
    /// If the module has no such stretch.
    /// If the module has no such stretch.
    /// imports is vouched for by the identity alone (and those too, if the plug-in states a mark). There is one exception, the front end's own code: a checked file must also name the running
    /// imports. It may hold uses of syntax again, for each of which [`Plugin::build`] is called
    /// in a term that the plug-in makes up. It goes wherever a written occurrence goes.
    /// in each run, and a cached file of this module is not dropped when they change.
    /// in hand. `None`: no variable of that name is in scope there, whatever else the name may mean. Refused, as by [`Scope::term`]: another place, and another group.
    /// in the module's report, and by [`Filling::is_admitted`] after [`Filling::settle`]. Until then, what is told of its row may change if the body is refused: build only uses of the row on it.
    /// into any scope. Each is read once, by itself, before [`Plugin::fill`] is called, as it is read when a term comes with it, and the first that is refused stops the module, at the leaf's
    /// is not among the node's children, so that the reason shown is the plug-in's own; and, under a root that is not at hand
    /// is reported AT that place, which whoever hands the refusal on sees to be none: so a
    /// is such a misuse too ([`crate::build::MisuseKind::TooDeep`]). The text's author may have caused
    /// is the stated file's own, so the place is the same bytes of that file, and what the plug-in built lies nowhere.
    /// it answered this byte, where the closer does not stand
    /// it answered this byte, which is no place behind the opener
    /// it asked antt to read from this byte, which is no place in the body
    /// It is asked for each module that a path goes through, and again when the module is checked, so it should be cheap. Its
    /// It is then not visited. Of its file the length and the seal are read in each run, so a module whose file is another by now, or is gone, is
    /// It needs no resolver, so any thread may call it.
    /// it refused the use at no place at or behind the opener
    /// it refuses the use. A plug-in that moves the group and puts it back between those is not seen: a
    /// its bytes' range in the buffer
    /// its plug-in has it and does not build it, and the host's resolver has no text for it: the whole refusal. The module is
    /// its plug-in has no such module, or answered what cannot be: why
    /// its syntax exports, each a name that [`shape`] reads: `⟦◌⟧`, `quote {◌}`
    /// leaves antt's state as it was in the middle of the work. `build` is written for every `'t`, so the
    /// lent: antt would write the term's nodes into that group.
    /// longest beginning to which children lead, step by step, from the root.
    /// Many modules state the same imports, so they share the names.
    /// missed: a body may not begin with `-` or `!`, since `{-` and `{!` are each one token of antt's. So of `quote { -x }` the space
    /// mistakes.
    /// misuse takes nothing more. A use whose built term nests deeper than a front end's builder allows
    /// module `Q` is `base.Q`, in every session): for finding what the plug-in keeps for that text
    /// module could not be made.)
    /// module declares it, with its constructors, fields and members: the declaring module need not be stated.
    /// module that one of its answers may name, whether the module was elaborated or loaded from the cache, and once more, as a whole, for a module that a `mod` line of
    /// module's name and the item's whole name instead (`antt_ide::DefSite::Built`). `at` says the place in the plug-in's own terms
    /// modules first. It is a guess that moves the order of the work alone: no verdict, hash or file goes by it.
    /// modules, is none: [`crate::project::check_module_name`]) or two have one root: the host's
    /// moves with a comment line in the declaring module and which the cache does not hold. All of it may go into the words of a refusal.
    /// name of `module` comes, goes or changes, as for [`Filling::import`]. Whoever wants to know of one name asks [`Scope::export`].
    /// name's characters.
    /// new body and the closer, to see that the body reads back as one. An `Err` is an error of the text, at a
    /// no children. [`Child::among`] makes the answer from a plain list of modules that are open to all.
    /// No plug-in, and `interfaces` in place of the modules at and below `absent`.
    /// Nobody wrote the line: the plug-in's own name for the place.
    /// not change while that answer is kept. Each is `pub`, and is brought in,
    /// Not so from [`Scope::term`]: every text that is elaborated is first scope-checked with nothing elaborated, and that
    /// not: the module's cached file is held to what `module`'s table says of that spelling, and to nothing else of the table. So the
    /// Nothing is read while another group stands in the place of the one that antt lent
    /// nothing, for as long as the [`WithPlugins`] lives. It must not change in that time. A check on several threads also asks ahead, from its other threads and
    /// of [`Scope::group`], every place in it a range of [`Bracket::src`], and is elaborated where the
    /// of `syntax`, the import in use
    /// of a module that is filled with groups ([`PluginModule::built`]): what is stated with it
    /// Of a text: its `use` lines serve that text alone, as a file's do. antt then hands the plug-in no table through them ([`Scope::exports`]), and a module that it fills, but for
    /// of it.)
    /// of the text around it. (A written binder is known by its place: named at the place of a
    /// of them again. That holds of a refusal that [`Plugin::fill`], [`Plugin::build`] or [`Plugin::extent`] returns, and of one that is handed to
    /// on", hold. A panic that comes out of a call of [`Filling`] must be let through, as for
    /// one below this module, cites nothing through them. So a line that the text does not use is warned of, and counts for nothing in the unfolding order.
    /// one copy of each module name stated as an import
    /// One line that says which code this is: for whoever reports a verdict
    /// One occurrence of `name` at `at`, a place within the use in hand, as [`crate::names::NameTable::name`] mints it: that place must hold the
    /// One occurrence of `name` that stands nowhere in the text, as
    /// one that uses it, it makes none of these calls for that module, so it cannot see such a change for itself. The
    /// Only an editor's analysis asks ([`crate::ide`]), when the session is over: once for each distinct place in the
    /// only so that the root is a plug-in's. Only under such a root does a part from a directory below the cache stand for a module that
    /// orders its modules before it elaborates any: the module that a leaf's path leads to counts as stated among `imports`, under its own name, also where the path comes to it through a row, or ends at one. Where a leaf brings a module, its path also serves as `module` in [`Filling::named`], written from the library's name on, not from a mount. They make no row of the module's table and bring nothing
    /// outlives the identity. An importer that only asked a module WITHOUT syntax by name is not
    /// part of it is so many bytes further on. Every place of the module's groups is a range of a stretch, or a ticket
    /// passes on. So a reader of the module cannot tell it from a text with those lines. They are read before
    /// place at or after the opener.
    /// place past the file's end is shown as the file's end.
    /// place: so a leaf with which no term comes is refused too. (What two leaves do to one another is seen where a term comes with both.) A leaf that comes with a term and is not
    /// place: where it blames the plug-in, where it makes a note of the refusal, and where it tells of the `<-` of a `do` statement in its stead.
    /// plug-in can keep no name or variable in `&self`; one that somebody else is to bind goes by
    /// plug-in is trusted.
    /// plug-in makes up, which text finds by its spelling and which a generated name therefore cannot be. Each call gives
    /// plug-in that asked is blamed where it was called. (Out of line: its callers are entered once for each level of a nest.)
    /// plug-in to see that formatting its output again gives the same, and that what
    /// plug-in writes an item by these lines, as of a text. A group that holds such a term goes by that term's scope ([`GuestScope`]), and the lines bring no name into that scope. (But an
    /// plug-in's language takes for a comment is the plug-in's to keep. Behind the opener `{` that asks for one thing that is easily
    /// plug-in's, whenever its identity moves. (A step above holds it to less, if `module` was a part.) Call it only to go through a table. Whoever wants to know of one name asks [`Filling::named`].
    /// program's build id, so a host may leave its code out of the identity, if the conditions of docs/packaging.md §4.3a, "What a host may lean
    /// read ([`Filling::term`], [`Scope::term`]) is made only while that request is under way. Each call for one use is handed the
    /// reading refuses a term which names, by a path, a module that has not been fetched yet. The text is then read again with the module at hand.
    /// recorded, and the cached file of the module in which the use stands is held to them. It may not rest on the row's `site`, which
    /// renamed, handed on and shadowed like any other name of the module. A name must be one that antt's text could declare,
    /// resolver has seen ([`crate::session::Modules::kept`]) until that is told to `forget`, or, over a resolver that keeps
    /// Returns `said` unchanged, and notes it if it is a refusal ([`Scoper::a_plugin_was_refused`]): the plug-in may drop a refusal that does not stick, and the text may then
    /// same [`Bracket`], and gets the same answers from [`Scope::exports`], [`Scope::export`] and [`Scope::handed`].
    /// scope where the use stands: the binders around it, the text's imports and its syntax
    /// segment for a library's name.)
    /// session checked or loaded them
    /// session comes to elaborate the module; in a check not at all where the module is taken from the cache, and never
    /// session orders its modules before it elaborates any. What such a module passes on by `pub use` may be cited too, whichever
    /// share the spelling. Of a module that only the text in hand imports, and that has no syntax, this question alone is recorded: the
    /// side: a refusal from a call whose result is dropped is not reported. A call for a use in a text that a plug-in asked antt to
    /// starts. The lexer asks at each opener of the plug-in's syntax. As it stands here, the pair is counted
    /// stated here goes down to no child behind a row for which nothing was fetched: it is told that the row's module has no such name.
    /// stays, and a formatter that trims its answer must put it back.
    /// stretch's first byte.
    /// Submit the groups of the module `name`, for which [`Plugin::module`] answered
    /// syntaxes.)
    /// table says, as for [`Filling::import`].
    /// tactic of the module gives for a call ([`Plugin::tactics`]). Where antt loads a module from the cache, this one or
    /// term misused the group, or left another in its place, going on gains nothing: antt refuses the
    /// text imports, or a module that the text in hand imports, each by the name written there.
    /// that bracket.
    /// that ends ([`LexScope::antt`]). All that stands between is the plug-in's: nothing there is a comment or a quoted text of antt's.
    /// that hash if its check asked anything of a table with syntax, or went through the table. So no such file, and no file of the module itself,
    /// that is taken as a part from a lower step of a build, each is nowhere.)
    /// that is written `until` and stands outside every bracket of antt's opened since `from` (`( )`, `{ }`,
    /// that it generates.
    /// that it names as parts: return it unchanged, so that they reach the module's report.
    /// that it reaches count whole anyway.)
    /// that one, so antt reports it as a limit and not as the plug-in's bug.
    /// the `mod` line that declares it, whether or not anything imports it.
    /// The `use` lines of the module, leaf by leaf: the names and modules that it brings into its own table, and with `pub`
    /// the analyzed text declares. No verdict and nothing that is cached rests on the answer, and antt does not hold it to anything: a
    /// The answer must not change: [`Plugins::new`] keeps it.
    /// The answer's further lines may begin at any column, even left of the text around the use.
    /// The antt term written at `at`, a range of the one text within the use in hand, read in the
    /// The body of one use, formatted: what is to stand between the delimiters. It is for the
    /// The budget of the thread that fills the module. One that was measured on another thread says nothing here.
    /// the buffer in which they lie
    /// the byte from which the plug-in asked antt to read, if that is no place in the body
    /// The bytes of the `n`th stretch, as the plug-in gave them ([`Stretch::bytes`]).
    /// The cached file of the module in which the use stands is then held to ALL that the set says, so it is made again whenever a
    /// The children of the module `name` (dotted, beginning with the root; the root itself is the library's root module):
    /// the column at which its first byte stood in the author's file, counted from 0, in characters: layout goes by columns. Behind a tab there is no such column: refuse that text.
    /// The entry that serves the filling, for this crate's tests: they have antt's own scope checker fill a module, and that reads the
    /// The export set of `module`: the module that exports the syntax in use, a module that ITS
    /// The export set of the module that exports the syntax in use, or of a module that its text imports.
    /// the export's own name in that module, whatever the line renames it to
    /// the export's own name there, whatever it was renamed to on import: `⟦◌⟧`
    /// the export's own name there, whatever it was renamed to on import: `⟦◌⟧`
    /// The first has in [`ModuleExports::taken_at`] the levels that the line which brought the syntax gave it.
    /// the first such report, whatever `build` returns. A misuse stays on the group
    /// The globals that `module` ([`Scope::exports`]) exports as `name`: several when constructors
    /// The group being built, for its formers of TERMS: `cx.group().app(f, x, at)`. It is the type that
    /// The group is lent. antt compares the group in place with the one that it lent when the plug-in
    /// the handles of those tickets, in the tickets' order. The module's table gives them out before the plug-in is handed it
    /// The import of these fields. A host that makes one by this call, and not by a literal that names every field, is not broken when the type gets a field more.
    /// The leaves of the `use` trees that the module's terms will be read with ([`GuestScope::uses`]), in any order, each once or more often. They are stated here because the session
    /// The line of these fields, which does not say its form ([`BuiltUse::of_form`]). A host that makes one by this call, and not by a literal that names every field, is not
    /// The module `name` (dotted, beginning with the root), or why there is none. It is asked for the modules that stated
    /// The module of these fields. A host that makes one by this call, and not by a literal that names every field, is not broken when the type gets a field more.
    /// the module that exports the syntax
    /// the module that exports the syntax in use
    /// the module that exports the syntax, as the import line writes it
    /// the module that the import line names, as written there
    /// the module's whole name, which meets no scope ([`ImportLine::module`])
    /// The modules at and below which nothing is at hand, so that parts stand there ([`crate::carried`]): the roots of plug-ins that say so ([`Plugin::at_hand`]), or what interfaces stand for.
    /// the modules that it supplied, by name, dependencies first: in the order in which the
    /// The modules that the groups may cite, each as an import line would write it. Each is held to what a `use` line of the module would be
    /// the name of the module whose text the use stands in, if that text is a module (a library's
    /// The node that one use of a syntax export stands for. It is made with the public formers
    /// The one text, as far as antt reads it here, as it stands. What stands before the body is not the plug-in's to read.
    /// the pair's two delimiters, between which the raw body stands
    /// The plug-in that owns `root`.
    /// The plug-in that owns the module `module`.
    /// the plug-in's own name for where it came from
    /// the plug-in's to supply. It must not change.
    /// The raw text between the delimiters.
    /// The root it owns: one segment of a module name, `Rattle`. It is the name of a library, which the host's project lists
    /// the same
    /// The tactics that the module `name` exports beside what its text or its groups declare, each under its name there
    /// the text as far as the lexer at work reads it
    /// the text that it shows ends sooner, and the formatter asks about a text of its own making, the opener, the
    /// The thread that checks asks at most once for each name through one resolver ([`WithPlugins`]): the answer is kept with what else the
    /// the two delimiters as this text writes them
    /// the use in hand, delimiters included ([`Bracket::whole`])
    /// The use is not closed. `in_antt`: the delimiters were counted with antt's comments and quoted texts passed over.
    /// the use is not the plug-in's to touch: it must call none of the group's formers of a declaration
    /// the use, delimiters included
    /// The variable that the host handed over under `key` ([`crate::session::entry::GuestScope::handed`]), to give to [`Group::local`]; of several under one key, the last. `None` if no
    /// the whole text that the use stands in, as it stands
    /// the word that stands before the pair, if there is one: `quote`
    /// them brings is refused, as in a text. The module that a line's path leads to counts as stated among `imports`, and so does each module that has a row through
    /// there by the plug-in's word, so it is not taken for a node without text
    /// This refusal, known to its host as `payload`: the host's own name for whatever it knows of the refusal beside the words, an error code or the thing that is refused. It comes
    /// this value lives
    /// through another call, except [`Scope::term`], which notes its own.
    /// to the tables that its rows lead into: it is made again whenever a name of `module` that the view shows comes, goes or changes, and, if `module` is a
    /// too. A group that cites it is refused, unless the module is the record's own or stands below it.
    /// two declarations stops a file: what was submitted stands, and nothing can import it. It may be kept, so the identity vouches for it as for the groups.
    /// use in hand, every use around it, and every use in a term that one of them asks for later, with
    /// use stands. A panic that comes out of a call of [`Scope`] or of a former must be let through: it
    /// visited as ever; damage inside it is seen only when something needs the file. A plug-in that wraps another passes this call on.
    /// Waits until all that was submitted ahead is admitted or refused.
    /// What [`Refusal::with`] gave it.
    /// What a tactic's code does is no part of the module's text, and not every key of the cache names the running program. So
    /// What an author WROTE of the module, piece by piece: the terms that antt is to read ([`Filling::term`]), and the names that are written.
    /// What holds the parts of the modules that are not at hand ([`crate::interface`]). It lies below the cache of each check.
    /// What is refused. A refusal of antt's own ([`Scope::term`], [`Filling::term`]) holds the places
    /// What is said of `module` where nothing of it has been read but perhaps a part. `None`: [`Plugins::leave_to_a_file`].
    /// What stands for the module's source in the cache: a hash of its text and of all this. Each struct is taken apart with every field named and no `..`:
    /// what the `mod` lines of a file's header say. A module is there because its parent declares it, and a child that is not
    /// What the session's table says of `g`. What [`Plugin::build`] RETURNS may rest on the row's `name` and its `kind`: the look is
    /// whatever else was generated anew. In a program that has fixed its own build id, nothing else vouches for the plug-in's code
    /// Whatever the module's text does not say and its meaning rests on (a hash of the foreign source, say). It must
    /// where a refusal of it is reported
    /// where a refusal of it is reported
    /// Where it stands; in `use` lines that [`file_as_read`] has put in order, where they all stand; in a list that it has written, the brackets stand at the chain's `[]` and the
    /// where one of the imports stated for it cannot be had. It may be called again for the same module: by a check that starts over, and by
    /// Where the `n`th of the module's stretches lies ([`BuiltModule::stretches`], counted from 0): the place to give antt for the whole of it. A
    /// Where the antt text that begins at `from`, a place in the body, ends: the offset of the first token
    /// where the body begins: the offset past the opener
    /// Where the body ends if the pair is counted and nothing else is looked at ([`body_end`]): a string or a comment, of
    /// Where the body of the use that opens at `at` ends: the offset, in the one text, at which its closer
    /// Where the place `at` of the module `name` lies in a file that a reader can open: the file, and the
    /// where the plug-ins' answers are kept if `inner` keeps nothing ([`crate::session::Modules::kept`]): then for as long as
    /// Where the plug-ins' answers are kept: with what else `inner` has seen, so that its `forget` empties them too.
    /// Whether `module` can only be the text of a file: no plug-in owns it, and it is at hand.
    /// Whether `module` is at or below one of [`Plugins::absent`].
    /// Whether `root` is the name of the session's own library.
    /// Whether a module of this library for which the check was not asked, and whose checked file lies in a directory below the cache, may stand as judged by the cache's own record.
    /// Whether another run could answer otherwise though no text has changed. Such a refusal holds whatever the plug-in makes of it.
    /// Whether the library under this root is at hand in this session. `false`: the host was not handed it, and has registered the plug-in
    /// Whether there is no plug-in and no interface, so that each module is a text.
    /// which group antt lends for the use ([`Scope::group`])
    /// which the path goes down. A line that ends at a child of a row's module is to say that it brings a module ([`BuiltUse::of_form`]); else it is told that the module has no such name. What antt shows of a group that holds no term read for the
    /// which the plug-in puts under it too.
    /// who may have asked [`Plugin::module`] ahead of the reading
    /// whoever adds a field must say here whether the hash holds it, or why not.
    /// Why antt reads no term, if the plug-in has put another group in the place of the one that it was
    /// Why nothing is read or named at `at`, if it lies outside the use in hand. A body sees nothing
    /// with [`crate::project::Source::Plugin`] for its source, and every module of that library, `Rattle` and `Rattle.…`, is
    /// writes its own reads [`LexScope::text`] from [`Opening::from`] on, and where its text holds antt again asks antt where
    absent: std::collections::BTreeSet<String>,
    all
    all: Vec<Arc<dyn Plugin>>,
    answers: crate::session::Kept,
    asked_by: std::sync::Mutex<Option<Arc<AskedAhead>>>,
    AskedFrom(usize),
    assert!(
    assert!(
    assert!(
    assert!(
    at: Span,
    at: Span,
    at: Span,
    at: Span,
    at: Span,
    at: Span,
    at: Span,
    at: Span,
    at: Span,
    Bound, BoundKind, FileNames, MentionKind, Mentioned, TermNames, names_in_file, names_in_term,
    buffer: &'e str,
    Built, Declared, Entry, GuestBrings, GuestScope, GuestUse, ImportLine, LeafForm, Submitted,
    by: std::sync::Arc<str>,
    by_root: crate::hash::Map<String, usize>,
    crate::error::SyntaxError::finds(import.module_at, || {
    crate::error::SyntaxError::finds(opener, || Finding::PlugInSaysWronglyWhereAUseEnds {
    crate::message::ImportRefused {
    crate::project::check_module_name(name).map_err(NotSupplied::NoModule)?;
    crate::tactic::reads_as_one_name(name)
    crate::token::comments(src, at, to)
    crate::token::comments(src, at, to).collect()
    crate::token::pair_end(src, from, open, close)
    cst: &crate::cst::Cst,
    entry: &'e mut Entry<'t>,
    exporter: Arc<ModuleExports>,
    fn answers(&mut self) -> &mut crate::session::Kept {
    fn at_hand(&self) -> bool {
    fn build<'t>(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, 't>) -> Result<Node, Refusal>;
    fn children(&self, name: &str) -> Option<Vec<Child>> {
    fn children_given(&mut self, name: &str) -> Option<Vec<Child>> {
    fn describe(&self) -> String;
    fn eq(&self, other: &NamedTactic) -> bool {
    fn eq(&self, other: &TokenRead) -> bool {
    fn extent(&self, at: &Opening<'_>, cx: &mut LexScope<'_>) -> Result<usize, Refusal> {
    fn fill<'t>(
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn format(&self, at: &Bracket<'_>, cx: &mut FmtScope<'_>) -> Result<String, Refusal>;
    fn from(e: crate::error::SyntaxError) -> Refusal {
    fn from(e: crate::scope::ScopeError) -> Refusal {
    fn from(e: NameRefused) -> Refusal {
    fn from(handle: Handle) -> StatedAt {
    fn from(m: crate::build::Misuse) -> Refusal {
    fn from(r: Refusal) -> crate::error::SyntaxError {
    fn from(r: Refusal) -> crate::scope::ScopeError {
    fn from_no_place(opener: Span, from: usize) -> Refusal {
    fn is_own(&self, root: &str) -> bool {
    fn kept(&mut self) -> Option<&mut crate::session::Kept> {
    fn mark(&mut self, name: &str) -> Option<String> {
    fn mark(&self, name: &str) -> Option<String> {
    fn may_begin_with(&mut self, from: &str) -> Option<std::sync::Arc<[String]>> {
    fn module(&self, name: &str) -> Result<PluginModule, String>;
    fn mounts(&mut self, from: &str) -> antt_text::show::Mounts {
    fn named_whole(&mut self, name: &str) -> Result<String, String> {
    fn names_are_fixed(&self) -> bool {
    fn no_module(&mut self, name: &str) -> Option<String> {
    fn not_closed(&self, in_antt: bool) -> Refusal {
    fn of_the_exporter(&self, module: &str) -> Option<&Arc<ModuleExports>> {
    fn outside(&self, at: Span) -> Option<Box<crate::message::Message>> {
    fn place(
    fn plugins(&self) -> Plugins {
    fn project(&self) -> Option<(&crate::project::Project, Option<usize>)> {
    fn read(&mut self, name: &str) -> Result<crate::session::ModuleText, String> {
    fn resolve(&mut self, from: Option<&str>, import: &str) -> Result<String, String> {
    fn resolve_or_why(
    fn root(&self) -> &str;
    fn stands_below(&self) -> bool {
    fn swapped(&mut self) -> Option<Box<crate::message::Message>> {
    fn tactics(&self, name: &str) -> Vec<NamedTactic> {
    fn told(&self, refusal: crate::error::SyntaxError) -> Refusal {
    fn told<T, E>(
    fn undeclared_hint(&self, name: &str) -> Option<String> {
    fn wants_its_text(&mut self, name: &str) -> bool {
    for (k, s) in stretches.iter().enumerate() {
    for (k, t) in tactics.iter().enumerate() {
    for m in modules {
    from: usize,
    given: &crate::cst::Applied,
    guests: crate::token::Guests<'_>,
    guests: crate::token::Guests<'_>,
    guests: crate::token::Guests<'_>,
    guests: crate::token::Guests<'_>,
    guests: crate::token::Guests<'_>,
    guests: crate::token::Guests<'_>,
    guests: crate::token::Guests<'_>,
    guests: crate::token::Guests<'a>,
    Host(Handle),
    if !at.holds_in(src) {
    if !at.holds_in(src) {
    if !at.holds_in(src) {
    if !at.holds_in(src) {
    if !at.holds_in(src) {
    if !plugin.at_hand() {
    if !Span::at(from.min(u32::MAX as usize)).holds_in(src) {
    if !Span::at(from.min(u32::MAX as usize)).holds_in(src) {
    if guests.stack.exhausted() {
    if let Ok(toks) = crate::token::lex_use_tree(src, at, None)
    if let Some(bad) = syntax.iter().find(|s| delimiters(s).is_none()) {
    if let Some(byte) = cx.misused.take() {
    if let Some(none) = (syntax.iter()).find(|s| plugins.of_module(&s.module).is_none()) {
    import: usize,
    import: usize,
    import_line_at(src, at, stack)?;
    inner: Box<crate::session::Resolve<'r>>,
    interfaces: Vec<crate::session::Below>,
    leaves_of(src, at, toks, &line)
    lent: crate::build::Identity,
    let (at, to) = (at.start as usize, src.len());
    let (at, to) = (at.start as usize, src.len());
    let (first, last) = (TokIx(given.head(cst).0 + 1), cst.expr_toks(given.whole).1);
    let (mut at, mut depth) = (from, 0usize);
    let (mut buffer, mut laid) = (String::new(), Vec::with_capacity(stretches.len()));
    let (open, close) = pair.split_once(antt_text::atoms::HOLE)?;
    let (src, path, built) = match built {
    let (text, open, close) = (src.as_bytes(), open.as_bytes(), close.as_bytes());
    let (word, pair) = match name.split_once(' ') {
    let after = |word, k: usize| k > 0 && kind(k - 1) == TokKind::Rw(word);
    let all = all.collect::<Option<_>>();
    let all = all.ok_or_else(|| refused(Finding::LevelForAModuleIsTooLarge))?;
    let all = levels.iter().map(|it| value(it).map(Some));
    let answer = plugin.extent(&at, &mut cx);
    let at = Opening {
    let at = toks.span(first).join(toks.span(last.max(first)));
    let bound = |t: crate::token::TokIx| {
    let brackets = matches!((open, close), ("(", ")") | ("{", "}") | ("[", "]"));
    let from = opener.end as usize;
    let kind = |k: usize| toks.toks[k].kind;
    let levels = (given.levels.as_ref()).filter(|_| given.rest.is_none() && given.names_nothing());
    let levels = levels.ok_or_else(|| refused(Finding::MoreThanNumbersOnAHostsLine))?;
    let line = crate::parse::parse_use_tree(src, toks, stack)?;
    let lines = crate::span::LineMap::new(src);
    let listed_with = |what: &str, at: &std::path::Path| {
    let mut all: Vec<Behind> = Vec::new();
    let mut cx = LexScope {
    let named = |p: &str| {
    let next = stretches.partition_point(|s| s.at.start <= at.start);
    let number = |t: TokIx| match toks.kind(t) {
    let parsed = |src: &str| {
    let parsed = |toks| {
    let plugin = plugins.of_module(&s.module).expect("asked just now");
    let PluginModule {
    let read = |k: usize| {
    let read = |lines: Option<&crate::span::LineMap>| {
    let read = |src: &str, written: &(Tokens, crate::cst::Cst)| {
    let refused = |finding| Refusal::from(ScopeError::of(at, finding));
    let root = plugin.root();
    let rooted = crate::token::rooted_in(src, at, toks.span(line.tree.span_tokens().0));
    let rooted = crate::token::rooted_in(src, at, toks.span(TokIx(0)));
    let s = &syntax[import];
    let s = stretches[..next].last().filter(|s| at.start <= s.at.end)?;
    let sign = |p: &str| named(p) && !p.chars().any(char::is_alphanumeric);
    let signs = sign(open) && sign(close) && !open.starts_with(close) && !close.starts_with(open);
    let Some(plugins) = guests.plugins else {
    let sorted = crate::fmt::uses::in_one_form(src, &written.0, &written.1).and_then(|it| {
    let src = &src[..at.end as usize];
    let src = &src[..at.end as usize];
    let stays = |k: &usize| match kind(*k) {
    let tactics = plugin.tactics(name);
    let toks = crate::token::lex_use_tree(src, at, Some(&lines))?;
    let toks = parsed(tokens_in_term(src, at, syntax, guests)?).or_else(|_| {
    let toks = tokens_in_use_tree(src, at)?;
    let value = |level: &crate::cst::Level| {
    let wanted = "a plug-in's root is a library of the project, listed with `Source::Plugin` for its source and with its dependencies";
    let word_is_one = word.is_none_or(|w| named(w) && w.chars().any(char::is_alphanumeric));
    let written = parsed(src)?;
    line: &crate::cst::UseDecl,
    match cx.sticks.take().map_or(answer, Err) {
    match source {
    misused: std::cell::Cell<Option<usize>>,
    module.split('.').next().unwrap_or(module)
    name: &str,
    names: &std::sync::Mutex<crate::hash::Texts>,
    names: std::sync::Mutex<crate::hash::Texts>,
    NoCloser(usize),
    NoModule(String),
    None
    NoPlace(usize),
    NoText(String),
    Ok(as_read(src, &tokens_in_import_line(src, at)?, false))
    Ok(as_read(src, &toks, false))
    Ok(as_read(src, &toks, rooted))
    Ok(crate::ast::Passes::new(all))
    Ok(crate::session::ModuleText {
    Ok(crate::token::antt_end(src, from, until, syntax, guests)?)
    Ok(crate::token::lex_header(src, crate::token::Guests::NONE)?.syntax)
    Ok(crate::token::lex_import_line(src, at, None)?)
    Ok(crate::token::lex_stretch_for_spans(
    Ok(crate::token::lex_use_tree(src, at, None)?)
    Ok(crate::token::use_tree_end(src, from)?)
    Ok(sorted.unwrap_or_else(|| read(src, &written)))
    Ok(uses(src, &crate::token::lex_with(src, guests)?))
    Ok(uses(src, &tokens_in_term(src, at, syntax, guests)?))
    opener: Span,
    opener: Span,
    opener: Span,
    plugin: &dyn Plugin,
    plugins: Plugins,
    pub ahead: Vec<Handle>,
    pub applied: Option<(usize, crate::ast::Passes)>,
    pub at: Span,
    pub at: Span,
    pub at: Span,
    pub at: StatedAt,
    pub at: StatedAt,
    pub body: Span,
    pub body: Span,
    pub built: Option<BuiltModule>,
    pub built: Option<std::sync::Arc<Stated>>,
    pub by: Option<String>,
    pub bytes: String,
    pub close: &'a str,
    pub close: &'s str,
    pub code: std::sync::Arc<dyn crate::tactic::Tactic>,
    pub column: u32,
    pub export: &'s str,
    pub export: &'s str,
    pub export: String,
    pub file: Option<&'s str>,
    pub fn antt(&mut self, from: usize, until: &str) -> Result<usize, Refusal> {
    pub fn antt(&self, from: usize, until: &str) -> Result<usize, Refusal> {
    pub fn at_the_margin(bytes: impl Into<String>, handle: Handle) -> Stretch {
    pub fn builder(&self) -> crate::build::Builder<'t> {
    pub fn comment(&mut self, words: &str) -> Result<(), Refusal> {
    pub fn export(&self, module: &str, name: &Name) -> Vec<GlobalId> {
    pub fn exports(&self) -> ModuleExports {
    pub fn exports(&self, module: &str) -> Option<Arc<ModuleExports>> {
    pub fn field(&self, record: GlobalId, name: &Name) -> Option<GlobalId> {
    pub fn for_this_run(mut self) -> Refusal {
    pub fn generated(&mut self, hint: &Name, anchor: Span) -> Result<Var<'t>, NameRefused> {
    pub fn given(&mut self, name: &Name, anchor: Span) -> Result<NameRef<'t>, NameRefused> {
    pub fn given_var(&mut self, name: &Name, anchor: Span) -> Result<Var<'t>, NameRefused> {
    pub fn global(&self, g: GlobalId) -> Option<&GlobalEntry> {
    pub fn global(&self, g: GlobalId) -> Option<&GlobalEntry> {
    pub fn group(&mut self) -> &mut Group<'t> {
    pub fn handed(&self, key: &str) -> Option<Var<'t>> {
    pub fn implicit_arguments(&self, g: GlobalId) -> Option<&[Option<ImplicitBinder>]> {
    pub fn import(&mut self, module: &str) -> Option<&Result<Arc<ModuleExports>, String>> {
    pub fn imports(&mut self) -> &[(ImportLine, Result<Arc<ModuleExports>, String>)] {
    pub fn is_admitted(&self, g: GlobalId) -> bool {
    pub fn is_an_instance(&self, g: GlobalId) -> bool {
    pub fn is_empty(&self) -> bool {
    pub fn iter(&self) -> impl Iterator<Item = &Arc<dyn Plugin>> {
    pub fn level_names(&self, g: GlobalId) -> Option<&[String]> {
    pub fn levels_taken(&self, g: GlobalId) -> u32 {
    pub fn local(&mut self, name: &Name, at: Span) -> Result<Option<Node>, Refusal> {
    pub fn mean_nothing(
    pub fn name(&mut self, name: &Name, at: Span) -> Result<NameRef<'t>, NameRefused> {
    pub fn named(&mut self, module: &str, spelling: &Name) -> Vec<&crate::scope::Import> {
    pub fn new(
    pub fn new(
    pub fn new(
    pub fn new(at: Span, message: impl Into<crate::message::Message>) -> Refusal {
    pub fn new(module: impl Into<String>, at: impl Into<StatedAt>) -> BuiltImport {
    pub fn new(plugins: Vec<Arc<dyn Plugin>>) -> Result<Plugins, String> {
    pub fn of_form(self, form: LeafForm) -> BuiltUse {
    pub fn of_module(&self, module: &str) -> Option<&Arc<dyn Plugin>> {
    pub fn of_root(&self, root: &str) -> Option<&Arc<dyn Plugin>> {
    pub fn pair(&self) -> Result<usize, Refusal> {
    pub fn pair_in_antt(&self) -> Result<usize, Refusal> {
    pub fn parameters_of(&mut self, module: &str) -> Option<crate::ast::GlobalId> {
    pub fn payload(&self) -> Option<Handle> {
    pub fn prelude(&self) -> &ModuleExports {
    pub fn refused(&self, module: &str) -> Option<&crate::message::WhyNot> {
    pub fn settle(&mut self, names: &NameTable<'_, 't>) {
    pub fn stack(&self) -> antt_terms::StackBudget {
    pub fn stretch(&self, n: usize) -> Span {
    pub fn submit(&mut self, names: &NameTable<'_, 't>, group: &Built<'t>) -> Submitted<'t> {
    pub fn submit_ahead(
    pub fn submit_refused(
    pub fn submit_refused_group(
    pub fn takes(&mut self, module: &str) -> Option<u32> {
    pub fn term(
    pub fn term(&mut self, at: Span) -> Result<Node, Refusal> {
    pub fn text(&self) -> &'s str {
    pub fn text(&self) -> &str {
    pub fn var(&mut self, name: &Name, at: Span) -> Result<Var<'t>, NameRefused> {
    pub fn with(mut self, payload: Handle) -> Refusal {
    pub fn written(&self, n: usize) -> &'e str {
    pub form: Option<LeafForm>,
    pub from: usize,
    pub handle: Handle,
    pub handle: Handle,
    pub identity: String,
    pub identity: String,
    pub imports: Vec<(std::sync::Arc<str>, Span)>,
    pub imports: Vec<BuiltImport>,
    pub keeps_its_imports: bool,
    pub keeps_its_imports: bool,
    pub kind: TokKind,
    pub message: crate::message::Message,
    pub module: &'s str,
    pub module: &'s str,
    pub module: String,
    pub module: String,
    pub modules: Vec<String>,
    pub name: String,
    pub open: &'a str,
    pub open: &'s str,
    pub path: ImportPath,
    pub path: String,
    pub plugin: String,
    pub public: bool,
    pub reads: Vec<GuestUse>,
    pub reads: Vec<GuestUse>,
    pub rename: Option<Name>,
    pub root: String,
    pub src: &'s str,
    pub stretches: Vec<Laid>,
    pub stretches: Vec<Stretch>,
    pub syntax: Vec<String>,
    pub syntax: Vec<String>,
    pub tactics: Vec<NamedTactic>,
    pub text: String,
    pub unfoldable: bool,
    pub uses: Vec<BuiltUse>,
    pub uses: Vec<UseLine>,
    pub whole: Span,
    pub whole: Span,
    pub word: Option<&'a str>,
    pub work: usize,
    pub work: usize,
    pub written: &'s str,
    pub(crate) fn absent(&self) -> &std::collections::BTreeSet<String> {
    pub(crate) fn are_asked_ahead_by(&self, it: Option<Arc<AskedAhead>>) {
    pub(crate) fn entry(&self) -> &Entry<'t> {
    pub(crate) fn interfaces(&self) -> &[crate::session::Below] {
    pub(crate) fn lack(&self, module: &str) -> bool {
    pub(crate) fn leave_all_to_files(&self) -> bool {
    pub(crate) fn leave_to_a_file(&self, module: &str) -> bool {
    pub(crate) fn new(
    pub(crate) fn new(
    pub(crate) fn no_place(at: Span) -> Refusal {
    pub(crate) fn none_over(
    pub(crate) fn said_ahead(&self, plugin: &dyn Plugin, name: &str) -> SaidAhead {
    pub(crate) fn source_hash(&self, src: &str) -> String {
    pub(crate) fn sticks(&self) -> bool {
    pub(crate) fn unread(&self, module: &str) -> Option<Supplied> {
    pub(crate) fn why(&self) -> &str {
    pub(crate) kind: crate::scope::ScopeErrorKind,
    read(None).or_else(|_: Refusal| read(Some(&crate::span::LineMap::new(src))))
    read: &mut dyn FnMut(&str) -> Result<crate::session::ModuleText, String>,
    Refused(&'r Refusal),
    s: &SyntaxImport,
    scoper: &'s mut Scoper<'a, 't>,
    shape(name).map(|s| (s.open, s.close))
    Some((
    Some((buffer, laid))
    src: &'a str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    sticks: std::cell::Cell<Option<Refusal>>,
    stretches: &'e [Laid],
    syntax: &'a [SyntaxImport],
    syntax: &[SyntaxImport],
    syntax: &[SyntaxImport],
    syntax: &[SyntaxImport],
    syntax: &[SyntaxImport],
    syntax: &[SyntaxImport],
    toks: &Tokens,
    toks: &Tokens,
    toks: &Tokens,
    until: &str,
    use crate::cst::Level::{Max, Num, Paren, Plus, Var};
    use crate::error::SyntaxError;
    use crate::matter::parse::{FaultOfAnExtent, Finding};
    use crate::matter::scope::Finding;
    use crate::project::Source;
    use crate::session::entry::{GuestBrings, GuestUse};
    use_tree_at(src, at, stack)?;
    use_tree_of(src, at, &toks, stack)
    UseLine,
    uses_in_file_with(src, crate::token::Guests::NONE)
    uses_in_term_with(src, at, syntax, crate::token::Guests::NONE)
    while at < text.len() {
    whole: Span,
    Written {
    wrong: Extent<'_>,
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
    } = (said.unwrap_or_else(|| plugin.module(name))).map_err(NotSupplied::NoModule)?;
    })
    })
    })
    })
    });
    })?;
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
#[cold]
#[cold]
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Default)]
#[derive(Default)]
#[inline(never)]
#[inline(never)]
) -> crate::error::SyntaxError {
) -> Result<crate::ast::Passes, Refusal> {
) -> Result<Tokens, Refusal> {
) -> Result<usize, crate::error::SyntaxError> {
) -> Result<usize, Refusal> {
) -> Result<Vec<crate::session::entry::GuestUse>, Refusal> {
) -> Result<Vec<crate::session::entry::GuestUse>, Refusal> {
) -> Result<Vec<crate::session::entry::GuestUse>, Refusal> {
) -> Result<Vec<crate::session::entry::GuestUse>, Refusal> {
) -> Result<Vec<TokenRead>, crate::error::SyntaxError> {
) -> Result<Vec<TokenRead>, Refusal> {
) -> Result<Vec<TokenRead>, Refusal> {
) -> Result<Vec<TokenRead>, Refusal> {
) -> Result<Vec<Use>, crate::error::SyntaxError> {
) -> Result<Vec<Use>, Refusal> {
) -> Supply {
// ------------------------------------------------------------------------ what needs no plug-in
// ------------------------------------------------------------------------------- the plug-in
// ---------------------------------------------------------------------------------- the scope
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
//!   ([`crate::matter::scope::Finding::OutsideTheUseInHand`] and its neighbors).
//!   ([`crate::message::Message::matter`]: `None` of a place in antt that still makes words alone). It can be given a number too, and the two lie side by side.
//!   [`Filling::submit_refused_group`] on the declaration's error. There is none where antt says something else in the message's place: where it blames the plug-in, where it makes a note of a
//!   `Refusal::new(at, words).with(Handle(7))` ([`Refusal::with`], [`crate::span::Handle`]) comes back as `error.hosts() == Some(Handle(7))` on the report's error ([`crate::elab::error::ElabError::hosts`]).
//!   computed from what `build` is handed.
//!   equality hangs on it, and it means something in one run only, since no cache holds an error.
//!   it. From `extent` it is to be a place of the text, at or after the opener, and from `format` a place of the text: else the same. From `fill` it is to be a place of the module, in its text
//!   limit's on either road.
//!   or among its tickets: one that is none is moved to the text's start, and the message and its number stay. [`Filling::submit_refused`] moves such an error likewise, and adds a refusal
//!   refusal that says "not checked", and where it tells of the `<-` of a `do` statement. [`Plugin::format`]'s refusal reaches no report.
//!   that tells the front end of its bug.
//!   The number is the host's own: a constant for each code will do, or an index into a list that the host keeps. antt stores it and hands it back: no verdict, key or
//! **How a plug-in refuses.** [`Plugin::fill`], [`Plugin::build`], [`Plugin::extent`] and [`Plugin::format`] fail by a [`Refusal`]: a place in the text, and a message. ([`Plugin::module`] gives a
//! - *A refusal of antt's own* ([`Scope::term`], [`Filling::term`]; a name's, [`NameRefused`], by `?`) is passed on as it is: it holds the places that it names, and what antt found as data
//! - *In `build`,* which must change nothing in the plug-in, a number can name only what was known before the call: a constant, an index into a list that was fixed earlier, or a number that is
//! - *The kind* is not the plug-in's to say. An error made of its refusal is of the kind `Scope`; of what `extent` returns, of the kind `Parse`. A refusal of antt's own that tells of a limit stays a
//! - *The place,* and what antt does with one that will not do. From `build` it is to lie within the use in hand: a refusal at any other place is told as the plug-in's bug, in antt's words, which quote
//! - *What antt finds of a front end's own call* is a refusal like those: a place outside the use in hand, bytes that are no range of the text, a group of another entry
//! - *What the host knows beside the words:* an error's code, the thing that is refused. Do not put it into the words and read it out of the report again: NAME THE REFUSAL.
//! - *Where it comes back:* from [`Plugin::fill`] and [`Plugin::extent`] on `ModuleReport::stopped`; from [`Plugin::build`], [`Filling::submit_refused`] and
//! [`crate::session::entry::Entry::term`].
//! ```
//! ```text
//! `build` is RE-ENTRANT: a body may hold antt again, which the plug-in hands back to antt by its
//! `format` ([`FmtScope::term`]). Hence `&self` on every method of the trait. All places, at any depth, are
//! `open◌close`, or a word before one, `quote {◌}` ([`shape`]), whose hole holds raw text, not an antt term.
//! A HOST is a Rust program that links this crate. It registers a [`Plugin`] that owns a ROOT, a
//! A PLUG-IN'S ROOT IS A LIBRARY WHOSE MODULES COME FROM CODE AND NOT FROM A FOLDER. The host lists the root in the project
//! and the libraries' declared dependencies (docs/packaging.md §1, §2.2).
//! declarations as data, and a path for messages ([`Plugin::module`]). A module that it does not build is a text that the host's
//! file would: its children and whether each is `pub` ([`Plugin::children`]), the modules that it imports, its
//! first segment of module names ([`Plugin::root`]), and antt asks the plug-in for every module under
//! formatter calls. Whatever it builds is elaborated and kernel-checked where it
//! groups of the surface builder that the plug-in submits ([`Plugin::fill`]), and elaborated and
//! it does a file's: one resolver answers for both ([`WithPlugins`]), and who may name what goes by the one tree of modules
//! kernel-checked like anything else. Some exports are SYNTAX: a closed name
//! lemma : … ⟦len⟧ … ⟦*src⟧ …
//! like any library, with its dependencies ([`crate::project::Source::Plugin`]). For each module the plug-in states what a
//! Most of what such a module exports is ordinary: declared in the module's text, or in
//! needs it: the module's groups; [`Plugin::extent`], which the lexer calls at each opener and
//! offsets into the ONE text that the outermost reader was given.
//! opener on, the text is the plug-in's, comments and quotes included, until the plug-in says stop. What
//! place ([`Scope::term`]), and that term may hold bodies again. So are `extent` ([`LexScope::antt`]) and
//! Plug-in namespaces and syntax imports.
//! resolver has: a plug-in hands antt no source text. From there antt finds, names and loads the module as
//! sentence alone.) `Refusal::new(at, words)` makes one of the plug-in's own words. antt carries them to the report and reads nothing out of them.
//! stands, so the kernel trusts nothing new.
//! that root.
//! The same door the other way about, antt as the guest of another front end's text, is
//! use Rattle.hello.copy_in.{syntax ⟦◌⟧, function, spec}
//! What is read without the plug-in: that the import brings syntax ([`MARKER`]), and where the first use opens. From an
//! which returns a node of the surface builder ([`crate::build`]); and [`Plugin::format`], which the
//! which says where the use ends; [`Plugin::build`], which the scope checker calls for each use and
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
///         let mut g = m.builder().group(&[], &[]);
///         let mut own = NameTable::new("", brand);
///         m.term(&mut own, &mut g, Span::new(0, 0), &GuestScope::default());
///     branded(|brand| {
///     });
///   [`ModuleExports::file`]. The cached file of the module in hand is then held to that whole table, and is made again whenever any name that it shows moves: so
///   ask by name wherever that will do. Where a lower step of a build has carried only a part of a module, and the part lacks names, "not found" and
///   clock ([`Submitted::reports`]).
///   file is held to what was asked in the call that made it, so ask again;
///   limit of the run decided that, the module is made again under any other limit.)
///   plug-in cannot tell it from another: pass a refusal on where that will do.)
///   taking the table, or one whose rows lead to it, stop the module in hand;
/// #         let mut g = m.builder().group(&[], &[]);
/// #         let mut own = NameTable::new("", brand);
/// #     branded(|brand| {
/// #     });
/// # fn fill<'t>(mut m: Filling<'_, 't>, mut names: NameTable<'_, 't>) {
/// # use antt_elab::session::entry::GuestScope;
/// # use antt_elab::session::entry::GuestScope;
/// # use antt_elab::{names::{NameTable, branded}, plugin::Filling, span::Span};
/// # use antt_elab::{names::{NameTable, branded}, plugin::Filling, span::Span};
/// # }
/// ([`crate::session::entry::GuestScope::syntax`]): what [`Scope::term`],
/// ([`crate::session::entry::GuestUse::applied`]); any other argument is refused.
/// ([`crate::session::ModuleText::plugin`]).
/// ([`crate::token::Token::kind`], [`crate::token::Token::span`]). A use of syntax is three tokens: the opener, the raw body, the closer. A
/// ([`Plugin::mark`]) it may not call [`Plugin::module`] or [`Plugin::tactics`] either. So what they make may rest only on what a cached file is held to:
/// ([`SyntaxImport::module`]).
/// (`antt_text::quoted::extent`). Nor does a text begin in a byte literal, `b'"'` as a word of its own (`antt_text::quoted::byte`). `at` is a range of `src` on character boundaries that begins outside every comment
/// (A stretch of no bytes that begins the buffer has the place that stands for nowhere.)
/// (for [`Filling::submit_refused`], which takes the scope checker's kind of error)
/// (for the formatter, whose refusals are the parser's kind)
/// (what a closer of the surface builder refuses: nesting past the stack and a want of numbers are
/// - a row's `name` and `kind` ([`Scope::global`], [`Filling::global`]), its implicit arguments ([`Filling::implicit_arguments`]) and level parameters ([`Filling::level_names`]), and whether an item has a field or a member;
/// - a row's `site`, which moves with a comment line;
/// - all that a table says that antt hands over ([`ModuleExports`]: [`Filling::import`], [`Filling::imports`], [`Scope::exports`]), but for
/// - an id or an answer that it got in an EARLIER call, for this module or another, and kept in `&self`: a module's cached
/// - how a group was checked: whether it was installed from a record ([`Submitted::installed`]), and what its reports say of records, memory and the
/// - that a term was refused ([`Scope::term`], [`Filling::term`]). (One refusal goes by the run and not by the text, that at the stack's limit, and a
/// - the number of a [`GlobalId`] or of a file, or the order of two: they are numbers of this run;
/// - the prelude ([`Filling::prelude`]), and the module's own table so far ([`Filling::exports`]);
/// - the text, the names that a [`Bracket`] states, and the identity ([`PluginModule::identity`]);
/// - the words or the place of a refusal that it drops;
/// - what a table says of a name that the plug-in asks it for ([`Filling::named`], [`Scope::export`]), found or not;
/// - what the host handed over ([`Scope::handed`]): the list is `fill`'s own, so the identity vouches for it;
/// - whether a group that it submitted in this call was admitted, which names were minted for it, and whether an `open` that defines nothing has a report. (Where a
/// - whether two ids that it got in this call are equal;
/// - which spellings mean nothing in a scope that it states ([`Filling::mean_nothing`]);
/// [`body_end`] with antt's comments and quoted texts passed over, by THE rule ([`comments`]): a delimiter in one does not
/// [`comments`], with the kind of each. Nothing after `at`'s end is read, so a block comment that the end cuts has `closed: false`, as one that nothing closes has.
/// [`crate::session::entry::Entry::term`] and [`crate::fmt::format_term`] will meet there.
/// [`crate::session::entry::Entry`] offers a front end for a module of its own, each method with the
/// [`crate::session::ModuleReport::placed`] answers with the handle, or with the stretch's handle and the bytes.
/// [`extent`] is called as deep as uses of syntax nest.)
/// [`Plugin::build`] is called again while a call of it is under way ([`Scope::term`]): keep state
/// [`Plugin::extent`] as it is. Otherwise: [`uses_in_file_with`].
/// [`Plugin::fill`] beside this. A table that the plug-in makes itself has another `'t`, and a call that is
/// [`term_as_read`] of a whole file, without the tokens that `antt fmt` removes, and with lists and the `use` lines as it writes them. So two files that read as equal tokens
/// [`term_as_read`] of the `use` tree at `at`. Refused: what [`use_tree_at`] refuses.
/// [`term_as_read`] of the import line at `at`. Refused: what [`import_line_at`] refuses.
/// [`Tokens::written`] the token as it stands. Comments are no tokens: those before a token, and those after it on its line,
/// [`tokens_in_use_tree`] of what [`import_line_at`] reads.
/// [`use_tree_at`] for a stretch that holds one whole import line with no marks, in either form: `use a.b.{c}`, `from a.b use c`. A module may be given numbers, as levels
/// [`use_tree_at`] of the tree's tokens.
/// [`use_tree_at`] says. A comment behind the tree's last token is no part of the tree: it is the host's. ([`term_end`] does not serve: it does not read the name of a syntax, `quote {◌}`.)
/// [`UseLine`], as a plug-in states it.
/// [`uses_in_file`] for the antt term written at `at`, a range of `src`, with `syntax` in force
/// [`uses_in_file`] with the plug-ins that say where their uses end.
/// [`uses_in_term`] with the plug-ins that say where their uses end.
/// ```
/// ```
/// ```
/// ```compile_fail,E0521
/// `guests` saying where their uses end: what [`uses_in_term_with`] and [`names_in_term`] go by. For a host that colors such a term, or
/// `inner`'s to give ([`PluginModule::built`]). What a path names is `inner`'s to say for every module:
/// `read` gives the text of a module that the plug-in does not build.
/// `until` must stand there as a token of its own. A closer that meets an open bracket of another kind is refused, at that
/// `use` lines counts for the module's place in the unfolding order: antt cannot know what the plug-in then left
/// `{! !}`) and outside every use of `syntax`, which is in force throughout. antt's lexer reads the text. So antt's comments
/// a `{-` is never the opener `{`.
/// A block stands between [`TokKind::VOpen`] and [`TokKind::VClose`], and a new line that parts two of its items is a `;`. Left out: comments, `|` after `[`, and `;` or `,` before a
/// a host words such a refusal with [`crate::elab::error::ElabError::words_placing`], which hands it each place to say in its own way.
/// A module that a plug-in fills with groups ([`Plugin::fill`]): a part of what
/// A module that its plug-in builds: groups of the surface builder ([`crate::build`]), which [`Plugin::fill`] submits when the session
/// A module that the groups of a built module may cite ([`BuiltModule::imports`]).
/// A pair has one hole. Each of its parts is a name by itself with no letter and no digit in it, and neither part is the
/// A plug-in that a run's verdicts rest on: it supplied a module that the session read. The kernel
/// A resolver with plug-ins beside it: how a host registers them. Of a module under a plug-in's root it says what the
/// A stretch in the buffer.
/// A tactic under the name by which a module exports it ([`Plugin::tactics`]).
/// A token of a text as antt's grammar reads it ([`term_as_read`]).
/// A word is a name by itself that holds a letter or a digit, and no `◌`. It is matched as a whole token, and is reserved in a
/// and outside a quoted text, `--` begins one to the line's end where nothing stands before it, or a space, a line's
/// and quoted text, as a body does. A comment that `at`'s end cuts is given as far as that.
/// and quoted texts are passed over, each use of syntax ends where its plug-in among `guests` says ([`Plugin::extent`]), and
/// antt lays a module's stretches out in a buffer of its own, one after the other: between two a newline, and before each as many spaces as
/// antt's. Outside a comment
/// anything. For a host that has to know which plug-ins a file wants before it can hand them over: each import names its module
/// are its [`Tokens::leading`] and [`Tokens::trailing`], and those after the last token's line are the `Eof`'s. A token's column is
/// At each place a comment or a quoted text is tried first, then `close`, then `open`; both are non-empty. So the `{` of
/// at which that starts. `Ok(None)`: the text ends first. `Err(at)`: a `{-` at byte `at` is met first, which nothing
/// beginning of the other. (Such an opener is known as the BEGINNING of a run, so that `⟦len⟧` needs no spaces; one made of
/// begins one: from a `"` to the next `"` on its line that no backslash takes along
/// blanks behind `from` then holds a start that lies beyond this end, and is to test for that before it cuts the text. Whether the tree is well formed
/// bracket. What [`LexScope::antt`] gives a plug-in, from outside.
/// by the character before them. After `{` they do, after `⟦` they do not.
/// checker and by the formatter alike. (Only the checker knows which module imports, and says so.)
/// closer. The body of a use of `syntax` is one entry, as written, for the host to compare.
/// closes. `from` lies outside every comment and quoted text, as a body's beginning does. For a host that looks for the
/// comes to elaborate the module, and what is stated with them.
/// count. Where the text that begins at byte `from` of `src` meets the `close` that matches: `Ok(Some(end))`, the offset
/// dotted name is one, which [`crate::token::segments`] cuts. [`Tokens::text`] gives what a token spells, and
/// end of antt's text in its own. It is the count behind [`LexScope::pair_in_antt`], for a plug-in whose body is antt's own text.
/// end, or one of `( ) { } ⦃ ⦄ . ; , @ " »`, and after no other character; and `{-` opens one wherever it
/// ends by the pair.
/// file that brings the syntax in.
/// first. What runs on past the stretch's end is cut off. `None`: it begins in no stretch.
/// fn fill<'t>(mut m: Filling<'_, 't>, mut names: NameTable<'_, 't>) {
/// front end that has to know every body before [`Plugin::build`] is called for the first. The outermost
/// Give the whole text and an offset, not a slice that begins at the body: whether dashes at `from` begin a comment goes
/// hand ([`Scope::term`]), and the module is stopped at that limit if its check comes to read a path.
/// handle, and which bytes of that stretch. Where the WORDS of a refusal name a place, antt's own wording gives the buffer's line and column:
/// have one tree up to those rules, which this shares with the formatter and cannot check, if `◌∷◌` associates to the right and no dotted name begins an operator.
/// header would take it for a new line of the header. `stack` is the budget of the calling thread: the call is refused if that is spent.
/// in that buffer, and every place in a written text that the plug-in gives antt is a range of the buffer. The buffer is antt's, and a place in it
/// It is for a stretch of antt's own text that holds no use of imported syntax: in a raw body nothing is a comment of
/// It may NOT rest on these five, which the cache does not hold. A plug-in that goes by one is served what it made before:
/// its `column` says. So its lexer and its layout rule meet each stretch at the author's columns. [`Filling::stretch`] gives a stretch's range
/// leaf is used. A tree has no marks: `pub` and `unfoldable` stand before the word `use`. It has no layout either: a line of it may begin in the first column, where a file's
/// letters would cut names apart.) Behind a word the pair may also be one of antt's own brackets, `(◌)`, `{◌}` or `[◌]`,
/// lexer and parser, and comes leaf by leaf, in written order, as data. Nothing is looked up: which beginning of a path is a module, and what that module has, is found where the
/// limits, and all else the front end's bug)
/// looks for a word in it.
/// m.term(&mut names, &mut g, Span::new(0, 0), &GuestScope::default());
/// non-empty. It is the count behind [`LexScope::pair`], by which antt's lexer ends a use of imported syntax unless its plug-in
/// not known for one. `None`: the text ends first. At each place `close` is tried before `open`; both are
/// Once any call of a `Scope` in a text has returned an `Err`, dropped or not, antt warns of no unused `use` leaf in that text, and each of its
/// One module under a plug-in's root: what its plug-in builds of it, and what it states that no text says.
/// One piece of an author's text ([`BuiltModule::stretches`]).
/// One use of a syntax export.
/// One use of imported syntax in a text, as the lexer reads it.
/// only: what stands inside a body is its plug-in's to read. No plug-in need be registered, so each use ends
/// passed it does not compile:
/// plug-in says: what it builds, its children, whether it can be had. The text of a module that the plug-in has and does not build is
/// reading it needs nothing but the text.
/// Refused: an `at` that is no range of `src`, and what the lexer, the layout or the parser refuses.
/// says nothing to a reader. [`crate::session::ModuleReport::placed`] says which stretch a place of a report lies in, by the plug-in's own
/// says otherwise ([`Plugin::extent`]). (The count that passes over antt's comments and quoted texts is [`pair_end`].)
/// says. With a list that lacks a plug-in for the module of ANY import of `syntax`, it is refused, at that import. With no list, it
/// signature that it has there. What opens and ends a module is left out, and what asks about the
/// so that the text can be held while antt is asked.
/// stands, which its `-}` closes; inside one only `{-` and `-}` count, and they nest. In a quoted text nothing
/// takes nothing from a plug-in, since whatever one builds is elaborated and checked like written
/// text that uses its syntax SAYS rests on it, so whoever reports a verdict lists these beside it.
/// text, so a run with one can be clean ([`crate::session::entry::Finished::is_clean`]). But what a
/// that goes by the libraries and their declared dependencies, and a root is a library. Everything else is `inner`'s
/// that of `src`, and its line is counted from 0 at the line that `at` begins on.
/// that starts. The pair is counted, blind to everything else: a string or a comment of either language is
/// The buffer of `stretches` ([`Stretch`]), and where each lies in it. The first begins the buffer, after its column's spaces. `None`: the buffer
/// The comments of antt's in the stretch `at` of `src`, in order: THE rule, a function of the characters.
/// The error that blames `plugin` for its answer on where the use of `s` that opens at `opener` ends. (Out of line: [`extent`] is called as deep as uses of syntax nest.)
/// The first segment of a module's name.
/// The leaves of `line`, which stands at `at`.
/// The levels that `given` gives, if it gives numbers alone.
/// The list of `toks`, which have parsed. `rooted`: the lexer left a `package.` out of the first token.
/// The module `name` as `plugin`, which owns its root, supplies it. Its library is the root: the caller clears that for the session's own.
/// The plug-ins behind a run that reports `modules`, each where the first of its modules stands.
/// The plug-ins of a session, at most one for a root, and what the session does not have at hand.
/// The range `at` of the buffer as bytes of the stretch in which it begins: the stretch's handle, and the bytes counted from the stretch's
/// The refusal of a text whose header imports the syntax `import` from a module that has no plug-in: [`not_registered`]'s sentence, at the module's name on the line. (Out of line:
/// The same name for the very same value: the two point at one allocation.
/// The shape of `name` if it can name syntax: a PAIR, `open◌close`, or one WORD, a space and a pair.
/// The syntax that the header of the file `src` brings in, in the order written. The header alone is read, and no plug-in is asked
/// The term at `at` as antt's grammar reads it, for a host that moves its lines. Two terms with equal lists parse to one tree. A term and its layout by `antt fmt` have equal lists,
/// The text is lexed and not laid out, so none of the tokens that layout adds is among them. Each has its kind and its place in `src`
/// The tokens of the `use` tree that stands at `at` of `src`, as [`use_tree_at`] reads them: for a host that colors it. What [`tokens_in_term`] says of its tokens holds of
/// The tokens of the antt term written at `at`, a range of `src`, as antt's lexer reads it with `syntax` in force and the plug-ins among
/// The tree of a `use` line that stands at `at` of `src`, a text that need not be antt's: what an antt file writes behind the word `use`, and nothing else. It is read by antt's own
/// the tree's last token. It is read by the grammar of a `use` line, passing over antt's comments, and the first token that cannot go on with the tree ends it.
/// The two delimiters of `name` if it can name syntax ([`shape`]).
/// The uses of imported syntax in the file `src`, in order, by the lexer alone: nothing is resolved. For a
/// The word that marks an item in the braces of a `use` line as syntax: `use M.{syntax ⟦◌⟧, function}`. It is a
/// these. A `package.` before the tree is part of no token.
/// token that is written `until` and stands outside every bracket of antt's opened since `from` (`( )`, `{ }`, `[ ]`,
/// too. All of a session's plug-ins are registered in one: those of an `inner` that is itself one of these are not seen.
/// under a lock, and do not hold it across a call of [`Scope::term`]. Several threads may call at once, each for a module of its own but in [`Plugin::module`] and [`Plugin::tactics`] ([`crate::session::CheckOptions::places`]).
/// Unless a brace has closed the tree, that token is read too, so it must be one that antt's lexer can read. What comes back is `from` if nothing there can begin a tree, as at `ghost use {}`: a host that has skipped
/// unless a plug-in lays out a body of its syntax.
/// unread. So a plug-in that tries a call to see whether it is refused turns those warnings off for the file. An `Err` that tells of a limit refuses the use in
/// What [`Plugin::build`] is handed: the scope in which the use stands, and the group being built.
/// What [`Plugin::extent`] is handed: the text, and the way back to antt's lexer. Every method takes `&self`,
/// What a host may rely on. [`Tokens::toks`] holds the tokens in order, and the last is a [`TokKind::Eof`], empty, at `at`'s end.
/// What a host registers for one root. Every method takes `&self`, because
/// What a name of syntax says: `⟦◌⟧`, `quote {◌}` ([`shape`]).
/// What a name that [`delimiters`] does not take is told, after a colon.
/// WHAT A PLUG-IN MAY GO BY. For a module that is loaded from the cache antt calls neither [`Plugin::build`] nor [`Plugin::fill`], and for one whose mark holds
/// What a plug-in said of a module ahead of the reading. `Ok`: it builds the module, and this is [`supply`]'s answer. `Err`: its bare answer, for [`supply`] on the thread that has the resolver.
/// What an `import` that brings syntax is told when there is no plug-in for its module, `module` as the line names it: by the lexer, where the text uses the syntax, by the
/// What is stated with a module that is filled with groups, where a text has its header.
/// What is wrong with a plug-in's answer to [`Plugin::extent`], as [`extent`] hands it to [`blamed`].
/// What was said of a module that is no file's text, by its plug-in or by a part ([`crate::carried`]), as the session keeps it
/// where [`LexScope::pair`] says: that is where the checker will end it if its plug-in leaves
/// Where a line that is stated with a built module stands ([`BuiltImport::at`], [`BuiltUse::at`]). Of a refusal there
/// Where a use of a syntax export opens: what [`Plugin::extent`] is asked about.
/// Where the antt term that begins at byte `from` of `src` ends, for a host whose own text holds antt: the offset of the first
/// Where the body of the use of `syntax[import]` whose opener stands at `opener` of `src` ends: as its plug-in among `guests`
/// Where the text that begins at byte `from` of `src` meets the `close` that matches: the offset at which
/// Where the tree of a `use` line that begins at byte `from` of `src` ends, for a host whose own text holds one behind a word of its own: `ghost use lib.M.{a, b};`. It is the end of
/// Whether a tactic can be called `name`: a name that written alone lexes as one name, with no argument place.
/// which by themselves would turn every bracket of a file raw. No opener is `-` alone.
/// whole run. antt makes the module's one [`NameTable`], over the buffer of the module's stretches ([`Stretch`]), and hands it to
/// Why a module under a plug-in's root cannot be had ([`supply`]).
/// Why a project does not list the root of `plugin` as a library whose modules a plug-in makes, if it does not. `source`: that of the project's library with the root's name, if it has one.
/// Why a use was refused: an error of the text, reported at `at`, a range of [`Bracket::src`].
/// With the table that it is handed it does:
/// word only there, before an item's name. The text thus says of itself where raw bodies are, so
/// would be too long for spans to say its places.
/// }
enum Extent<'r> {
fn as_read(src: &str, toks: &Tokens, rooted: bool) -> Vec<TokenRead> {
fn blamed(
fn laid_out(stretches: &[Stretch]) -> Option<(String, Vec<Laid>)> {
fn leaves_of(
fn names_a_tactic(name: &str) -> bool {
fn not_listed(source: Option<&crate::project::Source>, plugin: &dyn Plugin) -> Option<String> {
fn numbers_given(
fn root_of(module: &str) -> &str {
fn supply(
fn use_tree_of(
fn uses(src: &str, toks: &Tokens) -> Vec<Use> {
impl BuiltImport {
impl BuiltUse {
impl crate::session::Modules for WithPlugins<'_> {
impl Eq for NamedTactic {}
impl Eq for TokenRead {}
impl From<crate::build::Misuse> for Refusal {
impl From<crate::error::SyntaxError> for Refusal {
impl From<crate::scope::ScopeError> for Refusal {
impl From<Handle> for StatedAt {
impl From<NameRefused> for Refusal {
impl From<Refusal> for crate::error::SyntaxError {
impl From<Refusal> for crate::scope::ScopeError {
impl LexScope<'_> {
impl NotSupplied {
impl PartialEq for NamedTactic {
impl PartialEq for TokenRead {
impl PluginModule {
impl Plugins {
impl Refusal {
impl std::fmt::Debug for NamedTactic {
impl std::fmt::Debug for Plugins {
impl Stretch {
impl Supplied {
impl<'e, 't> Filling<'e, 't> {
impl<'r> WithPlugins<'r> {
impl<'s, 'a, 't> Scope<'s, 'a, 't> {
impl<'s> Bracket<'s> {
pub const MARKER: &str = "syntax";
pub enum StatedAt {
pub fn body_end(src: &str, from: usize, open: &str, close: &str) -> Option<usize> {
pub fn comments(src: &str, at: Span) -> Vec<Span> {
pub fn comments_by_kind(src: &str, at: Span) -> Vec<(Span, Comment)> {
pub fn delimiters(name: &str) -> Option<(&str, &str)> {
pub fn file_as_read(
pub fn import_line_as_read(
pub fn import_line_at(
pub fn pair_end(src: &str, from: usize, open: &str, close: &str) -> Result<Option<usize>, usize> {
pub fn shape(name: &str) -> Option<Shape<'_>> {
pub fn syntax_of_the_header(src: &str) -> Result<Vec<SyntaxImport>, crate::error::SyntaxError> {
pub fn term_as_read(
pub fn term_end(
pub fn tokens_in_import_line(src: &str, at: Span) -> Result<Tokens, Refusal> {
pub fn tokens_in_term(
pub fn tokens_in_use_tree(src: &str, at: Span) -> Result<Tokens, Refusal> {
pub fn use_tree_as_read(
pub fn use_tree_at(
pub fn use_tree_end(src: &str, from: usize) -> Result<usize, Refusal> {
pub fn uses_in_file(src: &str) -> Result<Vec<Use>, crate::error::SyntaxError> {
pub fn uses_in_file_with(
pub fn uses_in_term(src: &str, at: Span, syntax: &[SyntaxImport]) -> Result<Vec<Use>, Refusal> {
pub fn uses_in_term_with(
pub struct Behind {
pub struct Bracket<'s> {
pub struct BuiltImport {
pub struct BuiltModule {
pub struct BuiltUse {
pub struct Filling<'e, 't> {
pub struct Laid {
pub struct LexScope<'a> {
pub struct NamedTactic {
pub struct Opening<'s> {
pub struct PluginModule {
pub struct Plugins(Arc<Registered>);
pub struct Refusal {
pub struct Scope<'s, 'a, 't> {
pub struct Shape<'a> {
pub struct Stated {
pub struct Stretch {
pub struct Supplied {
pub struct TokenRead {
pub struct Use {
pub struct WithPlugins<'r> {
pub trait Plugin: Send + Sync {
pub use crate::scope::term_names::{
pub(crate) const WHAT_NAMES_SYNTAX: &str = "syntax is named by two delimiters around one `◌`, as in `⟦◌⟧`, or by one word and such a pair, as in `quote {◌}`, with one space between them; a delimiter must be a name by itself (so not `→` or another sign that antt reserves) that holds no letter or digit and does not begin the other, and behind a word the pair may also be `(◌)`, `{◌}` or `[◌]`; the first delimiter may not be `-` alone, which before a dash would begin a comment; the word must be a name by itself that holds a letter or a digit, and no `◌`";
pub(crate) enum NotSupplied {
pub(crate) fn behind(modules: &[crate::session::ModuleReport]) -> Vec<Behind> {
pub(crate) fn extent(
pub(crate) fn in_a_stretch(stretches: &[Laid], at: Span) -> Option<(Handle, std::ops::Range<u32>)> {
pub(crate) fn no_plugin_for(import: &SyntaxImport) -> crate::error::SyntaxError {
pub(crate) fn not_registered(module: &str) -> crate::message::ImportRefused {
pub(crate) type AskedAhead = dyn Fn(&str) -> Option<SaidAhead> + Send + Sync;
pub(crate) type SaidAhead = Result<Supply, Box<Result<PluginModule, String>>>;
struct Registered {
type Supply = Result<crate::session::ModuleText, NotSupplied>;
use crate::ast::{GlobalId, ImplicitBinder};
use crate::build::{Group, Node, Var};
use crate::fmt::FmtScope;
use crate::names::{Name, NameRef, NameRefused, NameTable};
use crate::scope::{GlobalEntry, ModuleExports, ScopeError, Scoper};
use crate::session::Child;
use crate::session::entry::{
use crate::span::{Handle, Span};
use crate::token::{Comment, ImportPath, Rw, SyntaxImport, TokIx, TokKind, Tokens};
use std::sync::Arc;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
