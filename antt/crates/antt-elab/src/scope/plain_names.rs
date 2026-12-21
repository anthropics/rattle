


































                                    (self.asked.all_of(e).names().iter()).any(|i| i.global == *g)
                                    |(q, _)| Self::module_between_ticks(&q),
                                    || "?".to_string(),
                                )
                                .find(|(_, e)| {
                                .map_or_else(
                                })
                            (self.header().qualifiers.sorted())
                        (None, _) => Takes::Alias,
                        (Some(path), None) => Takes::Line(public, itself(*path)),
                        (Some(path), Some(_)) => Takes::Applied(public, itself(*path)),
                        .collect();
                        .iter()
                        .map(|g| {
                        crate::matter::scope::Unbound::TakenByTheBlockFurtherDown { line }
                        return Ok(Some(Named::Tactic(it)));
                        self.record(span, site, ResKind::Con);
                        })
                    " or the prelude also brings a `{name}`, which is not meant here either: to mean it, write {}",
                    ". `{name}` also names a module here, which is not meant either: bring the module in `as` another name",
                    && matches!(s.lookup_frames(text), Some(Visible::Global(_))),
                    (it.local(), takes)
                    (qualified.iter().map(|q| format!("`{}`", crate::names::shown(q)))).collect::<Vec<_>>().join(" or ")
                    (self.frames.qualifier(first)).is_some_and(|e| !e.taken_at.is_empty());
                    (self.passes_alike(e, export, name)).then(|| format!("{q}.{}", export.spelling))
                    .map(|path| (path.to_string(), a_group(&u)))
                    .then(|| written(path(u), path(u)).trim_end_matches(".*"))
                    // one row per candidate: which one is meant is the elaborator's to say
                    // prelude's count as `Prim`)
                    // which modules: the qualifiers whose export sets hold each candidate (the
                    false => crate::matter::scope::Unbound::OpenedFurtherDown { line },
                    for site in self.con_sites(&cs) {
                    from.dedup();
                    from.sort();
                    if let Some(it) = self.tactic_at(g, to.site, span)? {
                    let (to, kind) = (self.globals.for_the_editor(g), self.global_res_kind(g));
                    let call = grp!(self).tactic(t.row, shape, span, Vec::new(), at);
                    let export = (self.asked.all_of(e).names().iter()).find(|i| i.global == *g)?;
                    let itself = |path| self.text(path) == self.text(it.path) && it.alias.is_none();
                    let mut from: Vec<String> = gs
                    let name = self.opened[k as usize].name;
                    let passes = self.frames.passes(text, g);
                    let s = self.site(self.span(tok));
                    let takes = match (it.groups.first(), &u.applied) {
                    let v = self.openee_term(k, span);
                    name = crate::names::shown(&name)
                    name: Self::name_spelling(text),
                    Ok(Some(self.with_its_own_set(call, &t, span)))
                    return self.err(span, format!("`{text}` is ambiguous: brought in from {} ({} declarations); write it qualified, or bring one of them in `as` another name", from.join(" and "), gs.len(), text = crate::names::shown(&text)));
                    self.group_mut().constructor_ref(cs, at)
                    self.group_mut().global_at(g, passes, at)
                    self.group_mut().proj(v, NameRef::of_name_tok(name), at)
                    self.group_mut().where_ref(NameRef::of_name_tok(tok), at)
                    self.record(span, s, ResKind::Lifted);
                    self.record(span, to, kind);
                    self.record_opened(k, span);
                    true => crate::matter::scope::Unbound::DeclaredFurtherDown { line },
                    true if at > FILE && s.lookup_blocks(name).is_some() => {
                    }
                    }
                    }
                    };
                ". A ",
                ". A ",
                && self.cst.binds(|t| words(t).any(|word| word == name))
                && self.frames.constructors(name).is_some()
                (applied && !rooted || is_late(u).is_some())
                (self.frames.qualifiers().into_iter()).find_map(|(q, e)| {
                (self.hidden).push(self.text(name).to_string(), Hidden::Own(part));
                )
                ));
                .any(|row| !self.levels_passed(e, row).all_given()),
                .collect();
                .is_some_and(|it| !it.1.declares() || self.is_the_preludes(part))
                .map(|group| self.toks.written(self.src, *group))
                // (not in a term that a host hands over)
                // an opened name: the field projected from the opened value, `t'.f`
                _ => None,
                all.filter(named).map(takes).collect()
                constructor: s.named_at(t),
                crate::matter::scope::Finding::LevelParameterAsATerm {
                crate::message::Notion::IMPORT_LINE,
                crate::message::Notion::IMPORT_LINE,
                cst::Decl::Data(d) => Some(d.name),
                cst::Decl::Record(r) => Some(r.name),
                cst::Decl::Sig { name, .. } => Some(*name),
                d = *inner;
                false
                false => groups.join("."),
                format!(
                format!(" also brings a `{name}`, which is not meant here either, and its module is brought in under `{name}` too: to mean it, bring the module in `as` another name and write it qualified by that")
                if written(it.open, it.close).contains('\n') || !it.fits_a_from_line(self.toks) =>
                left_open(&format!("{root}{}", written(path(u), path(u))))
                let all = u.leaves(false, false).into_iter();
                let applied =
                let applied = format!("({root}{})", written(it.open, it.close));
                let first = antt_text::show::first_name(self.text(path(u)));
                let line = s.lines().line_col(s.src, s.span(below).start).0 as u64;
                let named = |it: &cst::UseLeaf| u.in_the_body && !it.glob(self.src, self.toks);
                let public = marks.public.is_some();
                let takes = |it: cst::UseLeaf| {
                None => !table.is_some_and(|e| lacks(e)) && self.stands_in_a_group_of(leaf, q),
                None => None,
                None => self.err(span, Self::tactic_wants(text, t.shapes, 0)),
                None if self.mentioned.is_some() && open(table?) => left_open(&self.on_a_line(q)),
                pattern_abbrev: s.lookup_pending(text).is_none()
                place: place.clone(),
                return None;
                return self.err(span, why);
                self.group_mut().sibling(NameRef::of_name_tok(tok), at),
                Some((applied, a_group(&u)))
                Some((u, _)) => left_open(written(path(u), path(u))),
                Some(it) => it.levels.is_some() && applies(u, leaf),
                Some(shape) => {
                true => format!("package.{}", groups.join(".")),
                Vec::from_iter((o.using.items.iter()).map(|it| (it.local(), Takes::Open)))
                Visible::Ambiguous(gs) => {
                Visible::Cons(cs) => {
                Visible::Global(g) => {
                Visible::Opened(k) => {
                Visible::Where(tok) => {
                what.name = Self::name_spelling(name);
                what.why = match takes.declares() {
                why.push(format!(
                words(t).for_each(|word| _ = all.borrow_mut().insert(word));
                || self.globals.looks().is_a_pattern(*g)
                }
                }
                }
                }
                }
                }
                }
                })
                };
                };
            &self.src[self.span(first).start as usize..self.span(last).end as usize]
            (_, d) if let cst::Decl::Open(o) = self.cst.decl(d) => {
            (false, _) => format!(". This file also has another `{name}`, which is not meant here either: rename one of the two").into(),
            (marks, d) if let cst::Decl::Use(u) = self.cst.decl(d) => {
            (true, false) => crate::m![
            (true, true) => crate::m![
            )));
            .collect();
            .filter(move |it| self.taken_from.of_module(it.0).is_none() && met.insert(it.0));
            .filter(|_| self.frames.outward().any(a_table) && self.lookup_frames(text).is_none());
            .filter_map(|g| {
            .find(|&t| self.text(t) == name && self.span(t).start >= at.end)?;
            .is_some_and(|it| self.may_head_a_pattern(&it))
            .map(|(_, table)| (table.module.as_str(), table))
            .or_else(|| header().find(a_group))
            .or_else(|| header().next());
            // (no item can follow here: the name is a call if the tactic has the shape with no place)
            // (the error of its use)
            // a constructor of the declaration being scoped, met in a pattern, is a pattern
            ],
            ],
            _ => Vec::new(),
            all.into_inner()
            crate::matter::scope::Finding::BundleAsATerm { bundle },
            crate::matter::scope::Finding::ConstructorWhereNamesAreBound {
            crate::matter::scope::Finding::NotInScope { what }
            crate::matter::scope::Finding::NotInScope { what }
            false => Ok(()),
            if !self.stands_in_a_group_of(leaf, q) {
            if let Some((below, takes, at)) = below {
            if self.lookup_pending(self.text(name)).is_none() {
            let (site, kind) = (self.site(l.site), l.kind);
            let (tok, kind) = (p.tok, p.kind);
            let all = std::cell::RefCell::new(crate::hash::TextSet::default());
            let found = crate::matter::scope::Finding::TacticThatTheFrontEndRefuses { tactic };
            let groups: Vec<&str> = (leaf.groups.iter())
            let mut what = Box::new(s.unbound(name));
            let mut what = Box::new(s.unbound(written));
            let open = |e: &ModuleExports| lacks(e) && e.taken_at.is_empty();
            let operator = whole.starts_with(HOLE) || whole.ends_with(HOLE);
            let rest = &leaf.whole(self.src, self.toks)[self.text(path(u)).len()..];
            let s = self.site(self.span(tok));
            let tactic = self.named_by(entry.name, &[]);
            let var = l.var;
            let whole = self.path_from_a_library_on(leaf).0;
            let whole = self.text(t);
            match whole.decl(d) {
            matches!(self.globals.get(*g).kind, GlobalKind::Con { .. })
            None => (self.asked.named(e, name).iter())
            None => line.by_the_path(q),
            None => Ok(None),
            None => return self.err(span, why),
            None => self.may_be_a_constructor(text),
            None => u.leaves(false, false).iter().any(|leaf| match &u.applied {
            None => {
            None if self.frames.qualifier(name).is_some() => {
            options: besides.options,
            return match late().find(|it| open(&it.1)) {
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(None);
            return Ok(self.lookup_frames(name));
            return Ok(Some(Named::Term(
            return Ok(Some(Named::Term(match v {
            return Ok(Some(Named::Term(self.group_mut().local(var, at))));
            return self.finds(span, found);
            return self.finds_cold(span, |_| {
            return Some(line);
            row: g,
            self.frames.uncover(self.last_name(at), |it| it.0 == at);
            self.name(t, self.span(t))?;
            self.record(span, s, kind);
            self.record(span, site, ResKind::Local(kind));
            self.refuse_hidden_as((name, name, span), true, self.covered_below(name))?;
            self.whole.binds(|t| {
            set: besides.set,
            shapes,
            site,
            Some((_, table)) => !lacks(table),
            Some((applied, _)) => line.by_the_path_as_written(&applied),
            Some(it)
            Some(it) => Some((written(it.open, it.close).to_string(), a_group(&u))),
            Some(it) if it.open == path(u) => {
            Some(match leaf.rooted(self.src, self.toks) {
            Some(Named::Part) => unreachable!("no module stands before it"),
            Some(Named::Tactic(t)) => match t.shapes.iter().position(|s| s.places.is_empty()) {
            Some(Named::Term(n)) => Ok(Some(n)),
            Some(p) => p.kind == ResKind::Con,
            Some(passes) => !passes.all_given(),
            Some(Visible::Cons(gs) | Visible::Ambiguous(gs)) => gs,
            Some(Visible::Global(g)) => vec![g],
            Some(Visible::Where(_) | Visible::Opened(_)) => Vec::new(),
            span,
            true => self.err(at, self.is_not_in_scope(text)),
            Visible::Ambiguous(gs) => gs.iter().any(is_con),
            Visible::Cons(_) => true,
            Visible::Global(g) => self.globals.looks().is_a_pattern(*g),
            Visible::Where(_) | Visible::Opened(_) => false,
            what.also = (s.not_meant_either(name, to_unfold)).filter(|_| !s.the_host_refuses(name));
            what.also = s.not_meant_either(name, true);
            what.why = crate::matter::scope::Unbound::UnfoldedInItsOwnDeclaration;
            while let cst::Decl::Marked { inner, .. } = whole.decl(d) {
            whole.split(HOLE).filter(move |_| operator).chain([whole])
            whole.strip_suffix(rest).map(Unmarked::of) == Some(Unmarked::of(q))
            why == Hidden::Own(crate::matter::scope::OwnPart::Type)
            {
            || !std::ptr::eq(self.cst, self.whole)
            || (self.covered_below(part))
            || (self.frames.lines().flat_map(|it| &it.read)).filter(|it| it.1.module == module);
            || (self.header().imports.denotes(text)).filter(|_| self.the_host_refuses(text));
            || table.passes(row) == self.frames.passes(name, row.global)
            }
            }
            }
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
            })));
            }),
            });
            });
            },
            };
        !leaf.groups.is_empty() && group.map(Unmarked::of) == Some(Unmarked::of(q))
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self,
        &self,
        &self,
        &self,
        (name, written, span): (&str, &str, Span),
        (self.frames.below(name)).filter(|_| self.lookup_pending(name).is_none())
        (self.frames.means(name)).is_some_and(|it| !header.is_asked_for(name, it.at > HEADER))
        (self.lookup_frames(text).or_else(|| behind().cloned()))
        )
        // (a line that gives terms counts once it has been read)
        // (a name that the host refuses does not turn a constructor's pattern into a variable: the pattern is refused)
        // (a qualifier of the hidden spelling is hidden with it)
        // (each as its module exports it: an import may have renamed it)
        // (The answer goes by what the header brings under the spelling, also where it is "no": a definition that a line brings hides a
        // (the file's own tree: while a term that is read later is scoped, `self.cst` is that term's)
        // constructor of the prelude, so that a pattern binds the name. So whoever asks has used the line, and the look-up notes it.)
        all.for_each(|it| below.entry(self.last_name(it.0)).or_default().push(it));
        among: usize,
        among: usize,
        at: Span,
        at: Span,
        at: Span,
        below
        below: Option<(TokIx, Takes, usize)>,
        crate::message::Message::of(crate::matter::scope::Finding::NotInScope { what })
        crate::message::Message::of(finding)
        for &name in names {
        for at in names {
        g: GlobalId,
        if !hidden && below.is_none() {
        if entry.kind != GlobalKind::Bundle {
        if let Some((_, l)) = self.locals.lookup_among(text, among) {
        if let Some(line) = self.declared_below_in_a_block(name, at) {
        if let Some(p) = self.lookup_pending(text) {
        if let Some(v) = self.lookup_frames(text) {
        if matches!(self.lookup_frames(text), Some(Visible::Ambiguous(_))) {
        if self.level_index(text).is_some() {
        if self.lookup_local(text).is_some() || self.the_host_refuses(text) || !con {
        if self.lookup_pending(name).is_none() && !declared {
        if self.tactics_refused.contains(&g) {
        in_the_file.contains(name)
        let (text, span) = (self.text(t), self.span(t));
        let a_group = |u: &&cst::UseDecl| matches!(u.tree, cst::UseTree::Group { .. });
        let a_table = |(at, f): (_, &Frame<'_>)| f.block.is_some() && f.has_a_module(at, text);
        let applies = |u: &cst::UseDecl, leaf: &cst::UseLeaf| {
        let behind =
        let below = below.filter(|_| !hidden);
        let bundle = self.named_by(entry.name, &[]);
        let con = match self.lookup_pending(text) {
        let declared = self.is_hidden(name) && !self.the_host_refuses(name);
        let entry = self.globals.get(g);
        let entry = self.globals.get(g);
        let finding = crate::matter::scope::Finding::NotInScope { what };
        let GlobalKind::Tactic(shapes, besides) = entry.kind else {
        let group = whole.strip_suffix(&format!(".{}", self.text(leaf.path)));
        let header = &self.header().imports;
        let header = || self.whole.use_lines().filter(takes);
        let hidden = (self.frames.means_past(text, true))
        let hidden = self.is_hidden(name);
        let hidden_before = self.hidden.len();
        let imported = !qualified.is_empty();
        let in_the_body = |u: &&cst::UseDecl| u.in_the_body;
        let in_the_file = self.bound_in_the_file.get_or_init(|| {
        let is_con = |g: &GlobalId| {
        let is_late = |u: &cst::UseDecl| late().find(|it| std::ptr::eq(it.0, u));
        let lacks = |e: &ModuleExports| match self.asked.passes_of_a_late_row(e, name) {
        let late =
        let late = (self.frames.lines().flat_map(|it| &it.read))
        let leaves = self.whole.uses();
        let left_open = |path: &str| Some((format!("({path} …)"), false));
        let line = (late().rev().map(|it| it.0).filter(in_the_body).find(takes))
        let line = crate::message::Import::of(whole, name);
        let module = table.map_or(q, |e| e.module.as_str());
        let mut below = Below::default();
        let mut met = TextSet::default();
        let mut qualified: Vec<String> = (others.iter())
        let name = crate::names::shown(&name);
        let named = |mut d: DeclId| {
        let names = |d: &DeclId| match self.marks(*d) {
        let others = match self.lookup_frames(name) {
        let path = |u: &cst::UseDecl| u.tree.span_tokens().0;
        let r = read(self);
        let root = if rooted { "package." } else { "" };
        let rooted = crate::token::behind_package(self.src, self.span(path(u)));
        let shared = |why| {
        let Some(u) = line else {
        let t = (whole.file.iter().filter_map(|&d| named(d)))
        let table = self.taken_from.get(&Unmarked::of(q));
        let takes = |u: &&cst::UseDecl| match is_late(u) {
        let text = self.text(t);
        let what = Box::new(self.unbound_at(text, start, at));
        let what = Box::new(self.unbound_if_told(text));
        let whole = (self.taken_from.get(&Unmarked::of(q))).map_or(q, |e| e.module.as_str());
        let whole = self.path_from_a_library_on(leaf).0;
        let whole = self.whole;
        let words = |t: TokIx| {
        let written = leaves.iter().find_map(|leaf| {
        let written = |first: TokIx, last: TokIx| {
        match &u.applied {
        match hidden.is_some_and(|it| self.may_head_a_pattern(&it.it)) {
        match meant {
        match self.applied_as_written(q, name) {
        match self.named_spelled(text, span, at, among)? {
        mut why: crate::message::Parts,
        name: &str,
        names: &[TokIx],
        Ok(None)
        Ok(Some(TacticAt {
        part: crate::matter::scope::OwnPart,
        place: &crate::matter::scope::OnlyBindsNames,
        qualified.retain(|q| q.split('.').next() != Some(name));
        r
        read: impl FnOnce(&mut Self) -> SResult<T>,
        self.by_name(decls.iter().flat_map(names))
        self.err(span, why)
        self.finds(
        self.finds_cold(self.span(t), |s| {
        self.finds_cold(span, |s| {
        self.finds_cold(span, |s| {
        self.hidden.truncate(hidden_before);
        self.hidden.why(name).is_some_and(|why| !shared(why))
        self.is_a_constructor(row.global)
        self.is_hidden(name) || self.covered_below(name).is_some()
        self.is_hidden(part)
        self.lookup_pending(text).is_some() || self.may_be_a_constructor(text)
        self.name_spelled(text, span, at, usize::MAX)
        self.refuse_a_bundle(g, span)?;
        self.refuse_hidden(text, text, span)?;
        self.refuse_hidden_as((name, written, span), false, self.covered_below(name))
        self.taken_from.in_words().chain(late)
        site: Site,
        Some(self.lines().line_col(self.src, self.span(t).start).0)
        span: Span,
        span: Span,
        span: Span,
        span: Span,
        start: usize,
        t: TokIx,
        text: &str,
        text: &str,
        text: &str,
        to_unfold: bool,
        use antt_text::atoms::HOLE;
        use crate::names::NameRef;
        why.push(match (imported, qualified.is_empty()) {
        written.unwrap_or_else(|| self.on_a_line(q))
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        }))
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
    #[cold]
    #[cold]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline]
    ) -> crate::message::Message {
    ) -> SResult<()> {
    ) -> SResult<()> {
    ) -> SResult<()> {
    ) -> SResult<Option<crate::build::Node>> {
    ) -> SResult<Option<Named>> {
    ) -> SResult<Option<TacticAt>> {
    ) -> SResult<T> {
    ///
    /// ([`Hidden::Own`]): `part` says which part that is. A name of a `mutual` block is in scope there
    /// ([`Self::a_word_with_no_numeral`]).
    /// ([`Self::ops_at`]). When nothing better was found to say and the name can be cut at parts
    /// (`n+n`, `¬p`, `a≡n+1`; not `length-map`, a dash between declared names), it goes on with what to write if the operator was meant (at several parts, only if no name at hand is near). A fact about what is in
    /// (A numeral behind a minus is told so only if the cut does not serve, and a sign in front is cut off only where the text would then read.)
    /// [`Frames::below`]. A name that is being declared is never taken.
    /// [`Self::is_refused_here`] of an operator's part. A declaration further down does not count: from there on the part is refused as a name too.
    /// [`Self::name_spelled`] where a tactic's name may stand: at an item of a sequence.
    /// [`Self::name`] of the spelling `text`, whose occurrence is `span`, with only the first `among`
    /// `to_unfold`: as for [`Self::not_meant_either`]. `below`: what takes the name further down.
    /// a part, as `◌>◌` has `>`? An operator that neither begins nor ends with a hole does not count.
    /// a record's field is a label, and is not hidden in its own type.
    /// already, as its siblings are, and means itself. For the names that a declaration brings into the file's scope;
    /// constructor and something else (to use it is then an error, in a pattern too).
    /// Does the file, or the term that is being read, bind or declare `name` somewhere ([`Cst::binds`]), or an operator that has it for
    /// For a name in a place that only binds (a component of a λ's or a `let`'s tuple pattern, the names of `(x → h)`): the
    /// heads its clauses; a sibling is an error later), and what [`Self::may_be_a_constructor`] holds of.
    /// In a pattern, the names that do not bind: the members of the group being defined (the function itself
    /// it is not in scope (the caller may still read it as a section or bind it as a pattern
    /// it); the resolution is recorded at the name's token, which is also where every node of a
    /// item, or for a `where`-bound function, is, and so `‹out`. Before any of these, a name that the file declares below `at`, where the name stands, is
    /// locals in scope.
    /// module or goes through the name of a line that does. It is `(a.b …)` if that line has a line break or arguments that fit no `from` line, or if `name` needs arguments that no line gives.
    /// name at hand that is nearest, if one is ([`Self::the_nearest_name`]). An option's word of a tactic's call is told besides what the option wants
    /// not meant in silence: one more sentence says whose it is and how to mean it.
    /// of such operators, with no letter or digit in them, into numerals and names in scope
    /// Read by `read` the part of a declaration that comes before `names` are in scope, with them hidden
    /// rebuilt opened value stands.
    /// refusal if the name means a constructor here, since a variable so called reads as a match.
    /// Refuses a pattern's variable that is spelled like a constructor which a named block hides.
    /// Resolve a plain name occurrence (recording the resolution) and make its node, or `None` if
    /// scope; whether it was meant is the reader's to say (`lo≢mid` may be a lemma's name). Failing
    /// short or behind `package.`. With no such list: as a new line would write it.
    /// that begins with it. For a name that no binder has taken.
    /// that, a name that begins `⟨` is told how antt's printed path abstraction is written, and `‹private` or `‹where-bound` what antt's mark for a private
    /// The line of the first declaration below `at` that declares `name`, in a named block around or at the file's top level: a signature, a `data` or a `record`.
    /// The line that brings `name` in from the module that a `use` line of this file names as `q`.
    /// The line that brings `names` is being read.
    /// The message of a name that nothing binds, by [`Self::unbound_if_told`] alone. (Out of line, so that what it makes lies in no caller's frame.)
    /// The module's path in the advised line, if not `q`; and whether the file has a list of names that begins so. It is copied from a line whose names hold here, and that applies the
    /// The modules that `use` lines name, each with the path by which advice names it. A line below the header counts from there to the end of its block.
    /// The names that the `open` and `use` lines of the block `decls` bring.
    /// The node is made at `at` (the item's place: the name's own token, or the parentheses around
    /// The path before a list of this file's header that takes names from the module at `q`, a path from a library's name on: as the file writes it, which may be
    /// The refusal `why` of a use of `name`, which the file is declaring. If something else has the spelling, it is
    /// The refusal of `written` at `span` if `name` is [`Self::hidden`] here (not a constructor's, in its own type, that other types share), or is [`Self::covered_below`]: `written` is `name`, or a dotted name
    /// The refusal of a name that nothing binds ([`Self::unbound`]), for a name in a term, or a mark's first word in a pattern, where the operators usable are those at `start`
    /// The tactic that `g` is, if it is one. Each name that means a tactic comes here, however it is written.
    /// told so, and then a spelling from another language ([`crate::habits`]) that is not [`Self::is_the_files_own`] is told antt's way.
    /// variable).
    /// What `name`, a name to unfold, means with no variable in scope. It is refused if it is being declared, is taken further down, or the host refuses it.
    /// Where all of that finds nothing to add, the message says what the name is if a goal showed it ([`Self::as_a_goal_shows_it`]), or gives the hint of [`crate::habits::NAMES`], or else advises the one
    /// Whether [`Self::refuse_hidden`] refuses `name`.
    /// Whether `meant` is a constructor or a `pattern abbrev`, or may be one.
    /// Whether `name` came with the prelude, and no line has asked for anything so named.
    /// Whether the `row` of `table` gives its item what `name` gives it here.
    /// Whether the blocks and imports make `text` a constructor's name, or leave it ambiguous between a
    fn is_hidden(&self, name: &str) -> bool {
    fn may_be_a_constructor(&self, text: &str) -> bool {
    fn stands_in_a_group_of(&self, leaf: &cst::UseLeaf, q: &str) -> bool {
    pub(super) fn applied_as_written(&self, q: &str, name: &str) -> Option<(String, bool)> {
    pub(super) fn before_in_scope<T>(
    pub(super) fn binds_no_constructor(
    pub(super) fn by_name(&self, all: impl Iterator<Item = (TokIx, Takes)>) -> Below<'a> {
    pub(super) fn covered_below(&self, name: &str) -> Option<(TokIx, Takes, usize)> {
    pub(super) fn declared_above(&self, name: &str, span: Span) -> SResult<Option<Visible>> {
    pub(super) fn declared_below(&self, name: &str, at: Span) -> Option<usize> {
    pub(super) fn group_as_written(&self, q: &str) -> String {
    pub(super) fn is_not_in_scope(&self, text: &str) -> crate::message::Message {
    pub(super) fn is_pattern_head(&self, text: &str) -> bool {
    pub(super) fn is_refused_beside_an_operator(&self, part: &str) -> bool {
    pub(super) fn is_refused_here(&self, name: &str) -> bool {
    pub(super) fn is_the_files_own(&self, name: &str) -> bool {
    pub(super) fn is_the_preludes(&self, name: &str) -> bool {
    pub(super) fn line_bringing(&self, q: &str, name: &str) -> crate::message::Import {
    pub(super) fn may_head_a_pattern(&self, meant: &Visible) -> bool {
    pub(super) fn name(&mut self, t: TokIx, at: Span) -> SResult<Option<crate::build::Node>> {
    pub(super) fn name_spelled(
    pub(super) fn named_on_lines(&self) -> impl Iterator<Item = (&str, &Arc<ModuleExports>)> {
    pub(super) fn named_spelled(
    pub(super) fn no_table_hides_a_constructor(&self, text: &str, at: Span) -> SResult<()> {
    pub(super) fn not_in_scope_at(
    pub(super) fn not_meant(
    pub(super) fn opened_by(&self, decls: &[DeclId]) -> Below<'a> {
    pub(super) fn passes_alike(&self, table: &ModuleExports, row: &Import, name: &str) -> bool {
    pub(super) fn refuse_a_bundle(&self, g: GlobalId, span: Span) -> SResult<()> {
    pub(super) fn refuse_hidden(&self, name: &str, written: &str, span: Span) -> SResult<()> {
    pub(super) fn refuse_hidden_as(
    pub(super) fn tactic_at(
    pub(super) fn uncover(&mut self, names: impl Iterator<Item = TokIx>) {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
//! What a name with no dot refers to, and the refusal of one that is not in scope.
impl<'a, 't> Scoper<'a, 't> {
use layers::{Below, Takes};
use super::*;
}
