




































                                                *item, m, f, &fits,
                                                || s.stands_at_or_below_the_home_of(row.global))
                                            && (row.unfold
                                            &because,
                                            &mut vec![&params[..]],
                                            (None, &body.items),
                                            )
                                            .the_way_to_a_module_of_that_name_which_has(
                                            a_block: exports.block_in > 0,
                                            admit,
                                            after: after(),
                                            name: Self::dotted_name(shown),
                                            None,
                                            private_to: Box::new(self.module_had(&exports)),
                                            self.is_not_in_scope(text),
                                            Self::is_no_definition_of_its_module(shown, after()),
                                            shown,
                                            shown,
                                            | cst::Decl::Mod { .. }
                                            | cst::Decl::Module { .. }
                                            | cst::Decl::Open(_)
                                            | cst::Decl::Use(_)
                                        "`{w}` goes on a signature (`{w} {f} : …`, once, above the clauses), not on a clause: remove it here"
                                        && !f.contains('.')
                                        && let Some(way) = self
                                        && self.may_unfold.contains(&row.global);
                                        ),
                                        ),
                                        )?;
                                        crate::matter::scope::Finding::NamedToUnfoldIsPrivate {
                                        cst.decl(self.unwrap_private(b.items[j]).1),
                                        cst::Decl::Mutual(_)
                                        is_def(s, row.global)
                                        kind: ScopeErrorKind::Scope,
                                        let _ = self.skip_group(admit, m, None, &because);
                                        message: message.into(),
                                        None => self.or_what_is_in_the_way(
                                        return Err(e);
                                        return Err(e);
                                        self.or_what_is_in_the_way(
                                        self.skip_module_body(
                                        Some(why) => why,
                                        span,
                                        span: self.span(kw),
                                        why.advise(way);
                                        | cst::Decl::Fixity(_)
                                        | cst::Decl::Unfolding { .. }
                                        }
                                    "its `mutual` block",
                                    "refused with its `mutual` block: see `{}`",
                                    "refused with its `mutual` block: {}",
                                    "the block around it declares twice",
                                    (None, false) => self.err(
                                    (None, true) => self.finds_cold(span, |_| {
                                    (Some(why), _) => self.err(span, why),
                                    )
                                    ),
                                    );
                                    *k == 0 || self.group_names(**it).is_none()
                                    // (refused in the name pass, but its names are wanted all the same)
                                    // (what the line can take: a definition that this file may unfold)
                                    _ => {
                                    axiom: s.named_at(*name),
                                    axiom: s.named_at(*name),
                                    continue;
                                    crate::names::shown(&self.text(ns[0].0))
                                    cst.decl(self.unwrap_private(items[j]).1),
                                    cst::Decl::Def { .. }
                                    cst::Decl::Module { params, body, .. } => {
                                    e.message.finding()
                                    first,
                                    if let Some(Begins::Type(item, m, f)) = &begins
                                    if self.in_mutual {
                                    if self.in_mutual {
                                    let e = ScopeError {
                                    let f = crate::names::shown(&self.text(*name)).into_owned();
                                    let fits = |s: &Self, row: &Import| {
                                    let message = format!(
                                    let mut why = match self.member_is_not_unfolded(shown, after())
                                    let w = self.text(kw);
                                    matches!(
                                    name: s.named_at(*name),
                                    None => crate::matter::scope::MarkOfABody::Abbrev,
                                    self.asked.hides(&exports, rest),
                                    self.errors.push(e);
                                    self.errors.push(e);
                                    self.member_is_not_unfolded(shown, after()),
                                    Some(_) => crate::matter::scope::MarkOfABody::Unfoldable,
                                    what: Box::new(s.unbound_if_told(text)),
                                    why
                                    {
                                    {
                                    || self.holds_the_block(&exports)
                                    }
                                    }
                                    }
                                    }
                                    }
                                    }),
                                    };
                                    };
                                    };
                                && j > 0
                                && matches!(
                                (row.global, row.unfold || own)
                                )
                                )
                                ) {
                                ),
                                ),
                                ..
                                .and_then(|m| self.group_names(m).map(|ns| (m, ns)));
                                .collect::<Vec<_>>(),
                                .filter(|_| !unnamed_item);
                                .find(|d| !matches!(cst.decl(**d), cst::Decl::Unfolding { .. }))
                                .find_map(|m| self.group_names(*m).map(|ns| (*m, ns)));
                                .into(),
                                .iter()
                                .iter()
                                .map(|d| self.span(self.cst_decl_tok(*d)).start);
                                .map(|j| items[j])
                                .map(|n| (*n, GlobalKind::Con { sort: GlobalId(0) }, None))
                                .not_checked_for(
                                .rposition(at_or_before)
                                // a mark goes on a signature; on a clause it would mean nothing, so it is
                                // an error there (the clause still counts, or its function would be
                                // missing a case)
                                _ => owner,
                                b.items.iter().rposition(&at_or_before).is_some_and(|j| {
                                body,
                                clauses.push(d);
                                crate::matter::scope::Finding::AxiomWithClauses {
                                crate::matter::scope::Finding::NotInScope {
                                crate::matter::scope::Finding::UnfoldableOnAnAbbreviationWithNoLine {
                                crate::matter::scope::Finding::UnfoldingLineUnderAnAxiom {
                                crate::names::written_behind_package(&format!("{own}.{text}"))
                                for kw in marked {
                                i = Some(j - 1);
                                if let Some(e) = self.misplaced_mark(&marks, inner) {
                                if owner.as_ref().is_some_and(|(o, _)| *o == m) {
                                kind: ScopeErrorKind::Scope,
                                kw,
                                let (marks, inner) = self.marks(decls[j]);
                                let body = (None, &body.items[..]);
                                let its = items.iter().skip_while(|it| *it != o).enumerate();
                                let its = its.take_while(|(k, it)| {
                                let its = Vec::from_iter(its.map(|it| *it.1));
                                let own = self.globals.file_of(row.global) == self.file
                                let r = self.skip_module_body(admit, params, body, e, because);
                                mark: match marks.unfoldable {
                                marks.unfoldable.is_some() || g.sealing.everywhere();
                                match cst.decl(self.unwrap_private(m).1) {
                                message: Plain::SecondUnfoldingLine.into(),
                                None => format!(
                                None => self.err(span, {
                                params.pop();
                                params.push(&own[..]);
                                params: own,
                                r?
                                return itself(self);
                                return match (
                                self.enter_failed_group(admit, *o, ns, &e);
                                self.errors.push(e);
                                self.errors.push(e.clone());
                                self.in_mutual,
                                self.in_private = modes.3 || self.unwrap_private(*o).0;
                                self.in_private = modes.3 || self.unwrap_private(m).0;
                                self.in_private,
                                self.may_miss_more(Some(ns[0].0), &its, &e);
                                self.note_a_definition_declared_twice(ns);
                                self.pattern_mode,
                                self.probe(self.span(*kw))?;
                                self.skip_fresh,
                                Some((_, ns)) => format!(
                                Some(*n)
                                Some(at) if e.span.start < at => first,
                                Some(why) => self.err(span, why),
                                span: self.span(*kw),
                                |m: &DeclId| self.span(self.cst_decl_tok(*m)).start <= e.span.start;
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
                                });
                                },
                                };
                            (
                            (marks.axiom, clauses.first().map(|c| cst.decl(*c)))
                            (marks.unfoldable, marks.abbreviation, on_the_line.is_empty())
                            (None, None) => crate::matter::scope::WordOfABody::Unfolding,
                            (None, Some(_)) => crate::matter::scope::WordOfABody::Abbrev,
                            (Some(_), _) => crate::matter::scope::WordOfABody::Unfoldable,
                            (Some(own), Some((_, Visible::Global(g)))) if is_def(self, *g) => {
                            ) = modes;
                            .and_then(|()| self.signature_shows_nothing_private(g, false))
                            .asked
                            .bundle(crate::names::NameRef::of_name_tok(*name), s.span(*name)))
                            .find(|i| is_def(self, i.global))
                            .iter()
                            .named(&exports, rest)
                            .shows_no_private_definition(g, false)
                            // (an error at the block's own marks or at its `unfolding` line, which stand before every member, is
                            // (the members have set it for themselves)
                            // a member (an `import`, a stray clause, a nested block name none)
                            // it — a clause counting for the signature above it — if that names
                            // of a member operator is then "depends on", not "no fixity in scope"
                            // the first member's)
                            // the member the error is in: the item starting last at or before
                            // the members' fixity lines join the block as they would have, unless
                            // they already did (an error past the block's name pass): a later use
                            _ => break,
                            _ => None,
                            _ => return itself(self),
                            _ => self.skip_group(admit, m, e, because),
                            crate::matter::scope::Finding::AxiomInAMutualBlock
                            crate::matter::scope::Finding::MarkOnAMemberOfAMutualBlock {
                            cst::ConDecl::Con { names, .. } => names
                            cst::ConDecl::Fixity(_) => Vec::new(),
                            cst::Decl::Def { .. } => {
                            cst::Decl::Fixity(_) => {
                            cst::Decl::Module {
                            cst::Decl::Sig { name: n, .. } if self.clause_names(decls[k], *n) => {
                            d = *inner;
                            e
                            e.message.advise(way);
                            false => Plain::UnfoldingLineOutOfPlace.into(),
                            for &m in &items {
                            g,
                            g.private = private;
                            g.sealing = sealing;
                            if e.kind != ScopeErrorKind::NotChecked {
                            if e.kind != ScopeErrorKind::NotChecked {
                            if let Some((o, ns)) = &owner {
                            kind: ScopeErrorKind::NotChecked,
                            kind: ScopeErrorKind::Scope,
                            let at = cst.expr_span(s.toks, *lhs);
                            let at_or_before =
                            let because = match &owner {
                            let body_begins = (b.items.iter())
                            let first = (items.iter())
                            let items = self.mutual_items_flat(&b.items);
                            let mut i = items
                            let name = crate::names::shown(text);
                            let owner = i
                            let owner = match body_begins {
                            let unnamed_item =
                            let way = format!("to unfold the file's `{name}`, write `{hidden}`");
                            marked.push(*kw);
                            message: Plain::ModuleBlockDeclaresNothing.into(),
                            message: self
                            None => {
                            None if self.declares_in(&exports) && is_below(self, rest) => {
                            out.extend(self.admit_an_open(admit, o, *g, value)?);
                            out.extend(self.admit_and_declare(admit, g)?);
                            return match self.under_a_nearer_name(shown) {
                            return s.err(s.span(*name), format!("`{0}`'s clauses stand apart from this signature, after {between}: a definition's clauses go directly below its signature — move those declarations above it{1}", crate::names::shown(&s.text(*name)), if s.in_mutual { ", or these clauses up: in this block a function may call those below it" } else { "; functions that call one another go into a `mutual` block, each with its clauses under its signature" }));
                            return s.finds_cold(at, |s| {
                            return s.finds_cold(s.span(word), |s| {
                            return self.err(self.span(*kw), Plain::UnfoldingLineOfAMember);
                            return self.finds_cold(self.span(*kw), |s| {
                            return self.finds_cold(span, |s| {
                            s.in_hand = (s.in_private, sealing.clone());
                            s.shows_no_private_definition(&mut g, s.in_private)?;
                            s.signature_shows_nothing_private(&g, s.in_private)?;
                            s.signature_shows_nothing_private(&g, s.in_private)?;
                            s.signature_shows_nothing_private(&g, s.in_private)?;
                            self.enter_failed_open(admit, o, &e);
                            self.errors.push(ScopeError {
                            self.frames.truncate(at.0, &mut self.ops);
                            self.globals.file_of(g) == self.file || self.may_unfold.contains(&g),
                            self.in_private = modes.3;
                            self.in_unfoldable =
                            self.is_the_own_module(it) && !self.frames.join_the_file()
                            self.levels.truncate(at.3);
                            self.skipped_fixities(&[], &items, false);
                            self.truncate_locals(at.1);
                            self.truncate_pending(at.2);
                            Some(row) => {
                            span: self.span(*kw),
                            span: self.span(b.kw),
                            true => Plain::UnfoldingLineOfAMember.into(),
                            while let Some(j) = i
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
                            } => {
                            });
                            });
                            });
                            });
                            });
                            };
                            };
                            };
                        && !(body.items.iter()).any(|&d| self.takes_the_parameters(d))
                        && !modes.2
                        && !under.is_some_and(|u| self.clause_names(decls[m], u))
                        && let Err(e) = self
                        && let Some(first) = self.names_one_declared_twice(recorded)
                        && name.is_none()
                        && the_files.is_none()
                        (_, Visible::Global(g)) if is_def(self, g) => Ok((g, true)),
                        (g.private, g.sealing.instance) = (private, self.text(*kw) == "instances");
                        (listed.into_iter()).for_each(|(at, it)| g.unfold(it, at));
                        (self.in_mutual, marks.unfoldable.or(marks.abbreviation))
                        ),
                        .any(|l| l.module_param && l.name.as_deref() == Some(name));
                        .extend(own.and_then(|it| self.not_the_files_name(it)));
                        .into(),
                        .into_scoped();
                        .iter()
                        .locals
                        .not_checked_for("it", first, "this block declares twice")
                        .unwrap_or_else(|m| crate::build::scope_checker_misused_the_builder(&m))
                        // (a clause under any number of marks is still a clause: below)
                        // (a member of a `mutual` block says nothing of its own: the block does. An axiom's group says all that there is
                        // (an abbreviation with no line unfolds everywhere already)
                        // (before the function's own name is in scope: nothing unfolds itself)
                        // (blocks read meanwhile have set it for their own declarations)
                        // (in a `mutual` block the line is the block's)
                        // (other modules see an axiom's signature as they see a definition's)
                        // (the names of a second line still count, so that the clauses are checked as they were meant)
                        // to say, and shows no body: [`crate::build::Group::axiom`])
                        _ => no_definition(self, false),
                        _ if self.lookup_local(text).is_some() => return no_definition(self, true),
                        a_variable,
                        admit.admit(self.toks_view(), self.globals.for_the_session(), &g)?;
                        after: after(),
                        after: after(),
                        break;
                        cst::ConDecl::Con { .. } => None,
                        cst::ConDecl::Fixity(f) => Some(f),
                        decls.get(j).map(|d| cst.decl(*d))
                        e = match cst.decl(self.unwrap_private(m).1) {
                        Err(e) => {
                        Err(e) => {
                        Err(e) if modes.2 => return Err(e),
                        g.private = private;
                        g.private = private;
                        g.private = private;
                        g.private = private;
                        g.sealing.instance = marks.instance.is_some();
                        if !s.in_mutual && !axiom {
                        if !s.in_mutual {
                        if !s.in_mutual {
                        if !s.in_mutual {
                        if !s.in_mutual {
                        if j > k + 1 {
                        if let (Some(_), Some(cst::Decl::Def { lhs, .. })) =
                        if let (Some(word), Some(_), true) =
                        if let Some(between) = &apart {
                        if marks.axiom.is_some() {
                        if self.in_mutual {
                        j += 1;
                        j += 1;
                        kind: ScopeErrorKind::Scope,
                        kind: ScopeErrorKind::Scope,
                        let (axiom, sealing) = (marks.axiom.is_some(), marks.sealing(unfolding));
                        let (header, marked) = ((*name, levels.as_ref(), *ty), (axiom, may_stand));
                        let after = crate::matter::scope::UnfoldWord::Unfolding;
                        let after = crate::matter::scope::UnfoldWord::Unfolding;
                        let g = s.data(dd)?;
                        let g = s.record_decl(rd, admit)?;
                        let hidden = match (own, self.frames.of_the_module(text)) {
                        let listed = s.unfolded(after, names, &[*name])?;
                        let listed = s.with_the_blocks_lines(&marks, *name, listed);
                        let mut d = decls[j];
                        let mut g = (g
                        let mut g = s.function(header, &clauses, marked, admit)?;
                        let mut g = s.new_group(None, true);
                        let mut marked = Vec::new();
                        let own = (self.module_name.as_deref()).filter(|it| {
                        let unfolding = s.unfolded(after, &on_the_line, &[*name])?;
                        let unfolding = s.with_the_blocks_lines(&marks, *name, unfolding);
                        match c {
                        match cst.decl(d) {
                        match cst.decl(self.unwrap_private(decls[i]).1) {
                        message: match self.in_mutual {
                        message: message.into(),
                        name: s.item(g, shown.to_string()),
                        name: Self::dotted_name(shown),
                        None
                        None => "a definition needs its signature first (`f : A` on the line before its clauses)".to_string(),
                        None => {
                        None => {
                        Ok(g)
                        Ok(g)
                        Ok(g)
                        Ok(g)
                        Ok(mut g) => {
                        Ok(OpenLine::OfABlock(g, value)) => {
                        Ok(OpenLine::OfAClause(..)) => unreachable!("not asked for"),
                        on_the_line.extend(names);
                        out.extend(self.admit_and_declare(admit, g)?);
                        out.extend(self.admit_and_declare(admit, g)?);
                        out.extend(self.admit_and_declare(admit, g)?);
                        out.extend(self.admit_and_declare(admit, g)?);
                        out.extend(self.admit_and_declare(admit, g)?);
                        return Err(e);
                        return Err(e);
                        return itself(self).map_err(|mut e| {
                        return itself(self);
                        return self.err(span, why);
                        return self.finds_cold(self.span(word), |_| {
                        return self.finds_cold(self.span(word), |_| {
                        return Some(ns[0].0);
                        s.check_fresh_definition(*name)?;
                        s.check_fresh_definition(*name)?;
                        s.record_binding(*name, ResKind::Ruleset);
                        s.ruleset(*name, *list, private)
                        s.shows_no_private_definition(&mut g, private)?;
                        scoped = Err(e);
                        scoped = Err(ScopeError {
                        self.clauses_apart(decls, j, *name)
                        self.errors.push(ScopeError {
                        self.frames.len(),
                        self.in_mutual,
                        self.in_private = base_private || private || self.unwrap_private(m).0;
                        self.in_private,
                        self.in_unfoldable = marks.unfoldable.is_some() || g.sealing.everywhere();
                        self.in_unfoldable = true;
                        self.levels.len(),
                        self.locals.len(),
                        self.pattern_mode,
                        self.pending.len(),
                        self.skip_fresh,
                        Some((exports, rest)) => match self
                        Some(_) => return no_definition(self, false),
                        Some(n) => format!("this is a clause of `{0}`, whose signature stands further up with other declarations in between: a definition's clauses go directly below its signature — move those declarations above `{0}`'s signature", crate::names::shown(&self.text(n))),
                        Some(Visible::Global(g)) if is_def(self, g) => (
                        span: self.span(*kw),
                        span: self.span(t),
                        tb.names.iter().any(|&t| self.text(t) == name)
                        while let cst::Decl::Marked { kw, inner, .. } = cst.decl(d) {
                        word: match (marks.unfoldable, marks.abbreviation) {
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
                        });
                        });
                        });
                        });
                        });
                        });
                        },
                        },
                        },
                        };
                        };
                    && self
                    (admitted, Some(g))
                    );
                    );
                    *name,
                    ..
                    ..
                    ..
                    .chain(dd.cons.items.iter().flat_map(|c| {
                    .collect()
                    .collect(),
                    .cons
                    .contains_key(name);
                    .expect("a frame")
                    .filter_map(|c| match c {
                    .fixities
                    .frames
                    .items
                    .iter()
                    .last()
                    // (a block's parameters are elaborated with a declaration that takes them, never on their own, and a `ruleset` or a bundle takes none)
                    // (a fixity line below may name a parameter of ANY block given up on the way
                    // (an axiom stands by itself, so that it has a report of its own, and the run's list names it)
                    // (as `recovering` does for a group: the block is given up as a refused one is, its first member carrying
                    // (each member of a `mutual` block on its own, so that each is reported; a
                    // (in a named block this path means the file's definition, not the one being declared)
                    // (it may read what the groups before it left: those are admitted first)
                    // (so is what is said of the bodies)
                    // (the `unfolding` line stands directly under the signature)
                    // (The name is read as in a term, except that a variable, which can never be unfolded, hides no definition here. Else a definition `A` of
                    // `module _` blocks nest, block → module → block: probed per level, located
                    // `module _` or `mutual` wrongly among them walked all the same, for its names)
                    // a clause with no signature before it: say so and go on — naming, when it
                    // a refused `mutual` block (outside another): the member the error is in —
                    // a refused `open` (it was checked whole before binding) is reported as a rejected
                    // a refused probe here stops the file)
                    // at the `module` keyword (a refused header skips the block — see `module`;
                    // down: the telescopes travel in one list, the nested block's on it for the
                    // duration of the call)
                    // further down the block, behind other declarations, say that here (the group
                    // group under its first item's name; the block goes on, and the users of its
                    // it, the other members are reported not checked (naming that member), every
                    // line in between does not end it)
                    // looks like a clause of a function declared further up this block, whose it is
                    // member's names and fixities are entered, the stacks go back, the block goes on
                    // names are skipped (`enter_failed_open`; where it is the session that refuses, `opened_came_to_nothing`)
                    // no clause under the signature: if this function's clauses appear to stand
                    // that takes them in says the rest, at the clause)
                    // the function group: this signature and the clauses after it (a fixity
                    // the item starting last at or before it, if that is a named member — carries
                    // the note in place of an error)
                    // this file could not be named on the line under `module _ (A : …)`.)
                    _ => match self.declared_above(text, span)? {
                    _ if is_below(self, text) => {
                    admit.admit_kept(self.toks_view(), self.globals.for_the_session())?;
                    after: word,
                    again,
                    assoc: f.assoc,
                    body,
                    body,
                    body,
                    crate::matter::scope::Finding::MarkOnAMutualBlockOfDataTypes {
                    crate::matter::scope::Finding::NamedToUnfoldIsNoDefinition {
                    crate::matter::scope::Finding::NamedTwiceToUnfold {
                    cst.decl(self.unwrap_private(decls[i]).1),
                    cst::Binder::Cof { .. } => false,
                    cst::Binder::Typed(tb) | cst::Binder::Implicit(tb) => {
                    cst::Decl::Def { .. } | cst::Decl::Fixity(_)
                    definitions: shut.iter().map(|(_, item)| item.clone()).collect(),
                    e = r?;
                    e.message.advise_perhaps(NO_EMPTY_LIST);
                    Err(refusal) if self.goes_on_past(&refusal) => continue,
                    fixities.entry(self.text(name)).or_insert(fixity);
                    fixity: fixities.get(self.text(name)).copied(),
                    for &m in &items {
                    GlobalKind::Def,
                    if !params.is_empty()
                    if let (true, Some(word)) =
                    if let (true, Some(word)) = (self.in_mutual, marks.axiom) {
                    if let Ok(g) = &mut scoped
                    if let Some(mut g) = scoped {
                    if let Some(mut g) = scoped {
                    if let Some(mut g) = scoped {
                    if let Some(mut g) = scoped {
                    if let Some(mut g) = scoped {
                    if let Some(ns) = self.group_names(d).filter(|_| counts(it)) {
                    if let Some(why) = self.member_is_not_unfolded(shown, after()) {
                    if scoped.is_ok()
                    if self.clause_names(decls[m], name)
                    if self.frames.join_the_file() && is_below(self, rest) {
                    if self.in_mutual {
                    if self.in_mutual {
                    index: index as u32,
                    k += 1;
                    k += 1;
                    k += 1;
                    k += 1;
                    k += 1;
                    k += 1;
                    k += 1;
                    k += 1;
                    k += 1;
                    k += 1;
                    k += 1;
                    k += 1;
                    k += 1;
                    k = j;
                    kind: ScopeErrorKind::NotChecked,
                    kw,
                    kw,
                    kw,
                    let above = (0..k).rev().find_map(|i| {
                    let admitted =
                    let apart = if clauses.is_empty() && marks.axiom.is_none() {
                    let at = (
                    let declared = self.group_names(decls[k]).unwrap_or_default();
                    let e = ScopeError {
                    let e = ScopeError {
                    let head = (levels.as_ref(), &params[..], the_files);
                    let items = self.mutual_items_flat(&b.items);
                    let marks = (marks.public.is_some(), marks.unfoldable.is_some());
                    let may_stand = admit.refused_bodies_stand() && !self.in_mutual;
                    let message = match above {
                    let modes = (
                    let mut clauses = Vec::new();
                    let mut j = k + 1;
                    let mut on_the_line: Vec<TokIx> = Vec::new();
                    let mut scoped = self.sealed_mutual(&marks, &b.items, admit);
                    let named = (*name, marks.public.is_some());
                    let names = [(*name, GlobalKind::Def, Some(sig_span))];
                    let names = self.group_names(decls[k]).unwrap_or_default();
                    let names = self.group_names(decls[k]).unwrap_or_default();
                    let names = self.group_names(decls[k]).unwrap_or_default();
                    let r = self.skip_module_body(admit, params, (*name, &body.items), e, because);
                    let recorded = self.written_so_far();
                    let scoped = self.recovering(admit, &decls[k..=k], &declared, |s, _| {
                    let scoped = self.recovering(admit, &decls[k..=k], &names, |s, _| {
                    let scoped = self.recovering(admit, &decls[k..=k], &names, |s, _| {
                    let scoped = self.recovering(admit, &decls[k..=k], &names, |s, admit| {
                    let scoped = self.recovering(admit, &decls[k..j], &names, |s, admit| {
                    let sig_span = self.span(*name).join(cst.expr_span(self.toks, *ty));
                    let t = cst.expr_toks(*lhs).0;
                    let the_files = cst.decl(inner).is_the_module_line().then(|| self.span(*kw));
                    level,
                    levels,
                    match scoped {
                    match self.open_line(o, false) {
                    message: self
                    name,
                    name,
                    name, levels, ty, ..
                    name: Self::dotted_name(shown),
                    name: Some(name),
                    one_of_several: below.len() != 1,
                    opened,
                    out.extend(self.block_goes_on(named, (it, &body.items), admit)?);
                    out.extend(self.late_line(u, marks, admit)?);
                    out.extend(self.module(head, (*name, &body.items), admit)?);
                    own,
                    params,
                    params.pop();
                    params.push(&own[..]);
                    params: own,
                    public,
                    record: GlobalId(0),
                    refused => return refused,
                    return Err(e);
                    return Err(e);
                    return match self.own_item(rest, span, shown)? {
                    return Ok(Some(g));
                    self.asked.was_the_reading_of(shown, span);
                    self.errors
                    self.errors.push(e);
                    self.errors.push(e);
                    self.errors.push(e);
                    self.in_private = base_private || private;
                    self.joins_those_of_its_name(tok);
                    self.mod_decl(*name, marks.public.is_some())?;
                    self.probe(self.span(*kw))?;
                    self.probe(self.span(*kw))?;
                    self.probe(self.span(*kw))?;
                    self.refuse_behind_a_name_that_is_being_declared(shown, span, Some(below))?;
                    self.refuse_for_the_host(shown, span)?;
                    self.skipped_fixities(params, &items, true);
                    self.use_decl(u, &marks)?;
                    shut.push((span, self.item(g, name)));
                    Some(self.span(*name).join(cst.expr_span(self.toks, *ty))),
                    span: self.span(names[0].0),
                    TokKind::QName => match self.module_path_read(shown, span) {
                    while j < decls.len() {
                    while let Some(cst::Decl::Unfolding { kw, names }) =
                    {
                    {
                    {
                    {
                    {
                    {
                    | cst::Decl::Bundle { .. }
                    | cst::Decl::Data(_)
                    | cst::Decl::Record(_)
                    | cst::Decl::Ruleset { .. }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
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
                    })
                    }))
                    });
                    })?;
                    })?;
                    })?;
                    })?;
                    })?;
                    },
                    },
                    };
                    };
                    };
                    };
                    };
                !(has_fixity || enclosing_param || given_up_param)
                !matches!(
                "`{}` is written twice in front of this declaration: once is enough",
                "`{}`'s declaration",
                && !fresh.iter().any(|f| self.text(f.local()) == name)
                && !self.in_a_named_block();
                && (self.in_a_named_block() || self.lookup_blocks(name).is_none())
                && let TokKind::Numeral(level) = self.toks.kind(f.level)
                && self.lookup_local(name).is_none()
                (name, kind, None)
                )
                )]
                *name,
                ..
                .any(|r| r.site == self.globals.site_for_words_and_the_editor(*first))
                .collect(),
                .collect(),
                .collect();
                .copied()
                .filter(|(_, g)| self.globals.get(*g).kind.may_be_unfolded())
                .filter(|(tok, kind, _)| !visible(self, *tok, kind))
                .filter(|it| it.sealing.instance && self.toks.in_blocks.get().is_some())
                .filter(|m| m.private)
                .flat_map(Scoped::declared_names)
                .flat_map(Scoped::declared_names),
                .iter()
                .iter()
                .iter()
                // (a definition of the file's own, by its module's whole path)
                // (a line of the header: one that is refused stops the file, but see `refused_leaves`)
                // (a note, and no error: the group writes an operator that a refused `open` would have brought)
                // (all such names of the line are told at once: each refusal costs its reader a check)
                // (giving a `module _` up, every block parameter still bound is an ENCLOSING
                // (one that stands where it belongs is taken with its signature, below)
                // (the declaration is still scoped, without a mark it cannot take and with a repeated mark counted once,
                // (the name is resolved, to the first declaration, but its author may mean the second: checked against the first,
                // (the other names of the line are read all the same)
                // back to the state at entry (the group's own functions bracket theirs; this is
                // block's, whose fixity the refused block could not have declared)
                // for an error thrown midway)
                // so that later declarations can use its names)
                // the group would draw errors that follow from the refusal alone, or be admitted against an item that was not meant)
                _ => "another declaration".to_string(),
                _ => e = self.skip_group(admit, d, e, because),
                _ => None,
                _ => None,
                _ => out.push(d),
                _ => under = None,
                _ => Vec::new(),
                all.paths.clone()
                Announced::Now(g) => {
                Announced::Taken(declared) => (declared, None),
                continue;
                continue;
                crate::matter::scope::Finding::CannotBeUnfoldedHere {
                crate::matter::scope::Finding::UnfoldableOnAnAbbreviatedBlock
                crate::names::shown(&self.text(ns[0].0))
                cst::Decl::Bundle { name, names, .. } => {
                cst::Decl::Data(dd) => dd
                cst::Decl::Data(dd) => {
                cst::Decl::Def { .. } => {
                cst::Decl::Def { lhs, .. } => {
                cst::Decl::Fixity(_) => k += 1,
                cst::Decl::Fixity(_) => {}
                cst::Decl::Fixity(f) => vec![f],
                cst::Decl::Marked { .. } => unreachable!("`marks` goes through every mark"),
                cst::Decl::Mod { name, .. } => {
                cst::Decl::Module {
                cst::Decl::Module {
                cst::Decl::Module { body, .. } => work.extend(body.items.iter().rev()),
                cst::Decl::Mutual(b) => work.extend(b.items.iter().rev()),
                cst::Decl::Mutual(b) => work.extend(b.items.iter().rev()),
                cst::Decl::Mutual(b) => {
                cst::Decl::Mutual(b) => {
                cst::Decl::Open(..) => "an `open`".to_string(),
                cst::Decl::Open(o) => {
                cst::Decl::Record(rd) => {
                cst::Decl::Ruleset { kw, name, list, .. } => {
                cst::Decl::Sig {
                cst::Decl::Sig { .. }
                cst::Decl::Sig { name, .. } => Some(*name),
                cst::Decl::Sig { name: n, .. } => under = Some(*n),
                cst::Decl::Sig { name: n, .. } if self.text(*n) == want => return None,
                cst::Decl::Unfolding { kw, .. } => {
                cst::Decl::Use(u) => {
                cst::Decl::Use(u) if header_has_ended => {
                cst::Mark::Abbreviation => marks.abbreviation.replace(*kw).is_some(),
                cst::Mark::Axiom => marks.axiom.replace(*kw).is_some(),
                cst::Mark::Instance => marks.instance.replace(*kw).is_some(),
                cst::Mark::Pattern => marks.pattern.replace(*kw).is_some(),
                cst::Mark::Pub => marks.public.replace(*kw).is_some(),
                cst::Mark::Unfoldable => marks.unfoldable.replace(*kw).is_some(),
                e.message.spell_the_imports(&scope);
                Err(refusal) if self.goes_on_past(&refusal) => continue,
                Err(refusal) if self.goes_on_past(&refusal) => {}
                field: Some(value),
                for &name in &f.names {
                found => found?,
                fresh.push(it);
                GlobalKind::Record,
                head: OpenedHead::Global(value),
                if !shut.iter().any(|(_, told)| told.spelled() == name) {
                if a_constructor {
                if begins.is_some() {
                if e.kind != ScopeErrorKind::NotChecked {
                if let Some(Begins::Own(rest)) = begins {
                if self.in_mutual {
                if self.in_mutual {
                if self.patterns_read.iter().any(|p| p.said == NO_EMPTY_LIST) {
                it => {
                it @ cst::Decl::Module {
                Item::Name(t) => Some(self.text(*t)),
                labels: Vec::new(),
                let _ = self.declare(tok, gid);
                let begins = (self.toks.kind(t) == TokKind::QName).then(|| self.path_begins(shown));
                let e = ScopeError {
                let enclosing_param = module_given_up
                let fixity = Fixity {
                let fixity = self.frames.fixity(self.frames.len() - 1, &name);
                let given_up_param = params.iter().flat_map(|ps| ps.iter()).any(|b| match b {
                let has_fixity = self
                let head = self.span(dd.name).join(cst.expr_span(self.toks, dd.ty));
                let its = stated.extract_if(.., |it| it.0 == tok);
                let kind = GlobalKind::Field {
                let mut e = self.or_for_a_refused_leaf(e);
                let name = self.text(n);
                let name = shown.to_string();
                let Some(first) = self.names_one_declared_twice(recorded) else {
                let sp = self.span(n);
                marks.again = Some(*kw);
                match self.finds_cold(span, |s| {
                name,
                name: it.name,
                of_a_clause: false,
                Ok(match self.toks.kind(t) {
                Ok(None)
                Ok(None)
                opened,
                opened.as_ref().map(|o| o.public.is_some()),
                out.extend(self.read_the_lines_that_waited(admit)?);
                own.push((if k < *taken { here } else { at }, g));
                projs: Vec::new(),
                public,
                public.is_some(),
                rd.name,
                refused => return refused,
                return Ok(e);
                return self.finds_cold(self.span(word), |_| {
                s.finds_cold(span, |_| crate::matter::scope::Finding::UnfoldingOfItself {
                s.finds_cold(span, |_| {
                said.push(own);
                self.bound = Default::default();
                self.cst.decl(d),
                self.enter_failed_group(admit, d, names, &e);
                self.enter_failed_group(admit, d, names, &e);
                self.enter_refused_leaves(decls, admit);
                self.errors.iter().any(|e| e.span == sp)
                self.errors.push(e);
                self.errors.push(e);
                self.errors.push(e);
                self.frames.truncate(nf, &mut self.ops);
                self.globals.for_the_session().mark_instance(gid);
                self.globals.for_the_session().mark_pattern(*it);
                self.if_unused.clear();
                self.in_the_body = true;
                self.join_those_of_their_names(dd);
                self.levels.truncate(nv);
                self.may_miss_more(names.first().map(|it| it.0), group, &e);
                self.note_a_definition_declared_twice(names);
                self.opened.len() as u32 - 1,
                self.opened[k as usize].written = Some((name, fixity));
                self.pattern_mode = pattern_mode;
                self.patterns_read.clear();
                self.private_globals.insert(gid);
                self.private_globals.insert(gid);
                self.read_the_empty_groups();
                self.read_the_globs(decls)?;
                self.rebound.clear();
                self.share_constructors_with_the_header();
                self.shares_names = true;
                self.skip_fresh = skip_fresh;
                self.stated.extend(its.map(|it| (gid, it.1)));
                self.tell_of_the_header(decls, true, admit)?;
                self.tell_of_the_header(decls, true, admit)?;
                self.text(it.local()).to_string(),
                self.text(kw)
                self.truncate_locals(nl);
                self.truncate_pending(np);
                self.unfoldable_globals.insert(gid);
                self.unfoldable_globals.insert(gid);
                Some(self.span(rd.name).join(cst.expr_span(self.toks, rd.ty))),
                std::iter::once((dd.name, GlobalKind::Sort, Some(head)))
                untyped: true,
                vec![(
                written: None,
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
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
                } => {
                } => {
                } if !again.is_empty() || self.is_a_later_part(*name) => {
                })
                })
                })
                }) {
                });
                });
                };
                };
                };
                };
            "not checked: {what} names `{}`, which {is_declared_twice}, so antt cannot tell which declaration is meant. The second was refused: give it another name, and this is checked again",
            "with nothing indented below it this line is the file's own, and the file is the module `{module}`: write `mod {own} … where`. To begin a named block, indent its declarations below this line"
            && matches!(
            &fresh,
            &unread,
            &value,
            &value,
            (body.split_first()).map(|(d, below)| (cst.decl(*d), below))
            (marks.unfoldable, marks.abbreviation, on_the_line.is_empty())
            (std::iter::once(&g).chain(g.below()))
            )
            )),
            ),
            );
            );
            )],
            .collect()
            .collect();
            .collect();
            .collect();
            .collect();
            .count();
            .filter(|&i| {
            .filter_map(|d| match cst.decl(self.marks(*d).1) {
            .filter_map(|i| match i {
            .flat_map(|&d| match cst.decl(self.unwrap_private(d).1) {
            .into(),
            .into_iter()
            .is_some_and(|(home, here)| ModuleExports::seen_whole_from(home, here))
            .iter()
            .iter()
            .map(|(index, (name, public, opened))| {
            // (a constructor's name that a `use` line brings stays the line's: the clash may be what refused the group)
            // (a group begins. What a refused group, block or `module _` header before it bound is not its own. A `mutual` block
            // (a line refused already — when the header pass or the `mutual` block's own pass read
            // (in its own module and below it any line may name it, by whatever road the name came)
            // (the global, and whether its row lets this file unfold it)
            // (the header stands above every declaration: the first that is no line of it ends it)
            // (the mark is the text's, admitted or not: a line that passes the right on is not told that the mark is wanting)
            // an enclosing module's parameter counts as visible too
            // is one group.)
            // it — has its error recorded; reading it again would record it twice)
            0 | 1 => first,
            _ => (None, items),
            _ => match cst.decl(self.unwrap_private(decls[from]).1) {
            _ => names
            _ => None,
            _ => return,
            _ => Set::new(),
            _ => Vec::new(),
            admit.refused_too(std::mem::take(&mut self.missed));
            admit.the_advised_lines_go_by(&scope);
            atoms::atoms(want).all(|p| it.any(|n| *n == p))
            crate::names::shown(&self.globals.get(first).name)
            cst::Decl::Bundle { name, .. } => vec![(*name, GlobalKind::Bundle, None)],
            cst::Decl::Data(dd) => {
            cst::Decl::Def { .. }
            cst::Decl::Record(rd) => vec![(
            cst::Decl::Ruleset { name, .. } => vec![(*name, GlobalKind::Set, None)],
            cst::Decl::Sig { name, ty, .. } => {
            cst::FieldDecl::Field {
            cst::FieldDecl::Fixity(_) => None,
            d = *inner;
            d = *inner;
            e,
            e,
            Err(e) => {
            false => std::mem::take(&mut self.noted_by_a_telescope),
            for (_, it) in declared.iter().filter(|_| sealing.pattern) {
            for e in loose.iter_mut().chain(out.as_mut().err()) {
            fresh.extend(self.fields_written(d));
            group,
            group,
            if !(brought && a_constructor) {
            if !had.insert(g) {
            if !may && !self.stands_at_or_below_the_home_of(g) {
            if !said.iter().any(|p| p.said == own.said) {
            if !self.has_a_place(it) {
            if !self.header_told && header_has_ended {
            if !self.header_told {
            if !self.in_mutual {
            if !self.in_the_body && header_has_ended && !cst.decl(inner).is_the_module_line() {
            if again {
            if bound.is_ok() {
            if f.names.iter().any(|&n| {
            if has.insert(g) {
            if header_has_ended {
            if instances.contains(&tok) {
            if let cst::Decl::Data(dd) = cst.decl(self.unwrap_private(d).1) {
            if let cst::FieldDecl::Fixity(f) = f
            if let Err(e) = self.collect_fixities(d) {
            if let Some(e) = self.misplaced_mark(&marks, inner) {
            if let Some(word) = word {
            if private || private_members.contains(&tok) {
            if self.frames.joining(name).next().is_none()
            if self.in_private {
            if self.in_unfoldable {
            if self.in_unfoldable || a_bundle || marks.unfoldable.or(marks.abbreviation).is_some() {
            if wanted && let Err(e) = self.add_fixity(f) {
            k => format!("{first} and {} more", k - 1),
            kind: ScopeErrorKind::NotChecked,
            kind: ScopeErrorKind::NotChecked,
            kind: ScopeErrorKind::Scope,
            let (g, may) = match found {
            let (marks, inner) = self.marks(decls[k]);
            let (name, k) = (
            let (private, inner) = self.unwrap_private(d);
            let (shown, span) = (self.dotted(t), self.span(t));
            let a_constructor = matches!(self.globals.get(gid).kind, GlobalKind::Con { .. });
            let after = || word.clone();
            let again = match mark {
            let asked = |at| self.header().imports.is_asked_for(name, at > HEADER);
            let bound = (self.frames).bind_top(name.clone(), Visible::Opened(k), &mut self.ops);
            let brought = (self.frames.means(name)).is_some_and(|it| !it.own && asked(it.at))
            let declared: Vec<(TokIx, GlobalId)> = (admitted.iter().copied())
            let found = (|| -> SResult<(GlobalId, bool)> {
            let frame = self.frame_of_a_named_block(it);
            let header_has_ended = !cst.decl(inner).is_of_the_header();
            let is_below = |s: &Self, name: &str| below.iter().any(|b| name == s.text(*b));
            let is_def = |s: &Self, g: GlobalId| s.globals.get(g).kind.may_be_unfolded();
            let itself = |s: &Self| {
            let left = self.skip_module_body(admit, params, (None, body), e, because);
            let made = std::cell::OnceCell::new();
            let mut it = names.iter();
            let mut loose = std::mem::take(&mut self.errors);
            let name = self.text(it.local());
            let name = self.text(tok);
            let no_definition = |s: &Self, a_variable: bool| {
            let private = marks.private;
            let refused = self.finds_cold(*first, |_| {
            let scope = || made.get_or_init(|| self.own_scope());
            let site = self.globals.for_the_editor(g);
            let text = shown.names;
            let wanted = f.names.iter().all(|&n| {
            let word = (marks.unfoldable.or(marks.abbreviation)).or(line.map(|(kw, _)| kw));
            m += 1;
            match admit.announce(self.toks_view(), self.globals.for_the_session(), g) {
            match cst.decl(inner) {
            match cst.decl(inner) {
            match cst.decl(self.unwrap_private(d).1) {
            match cst.decl(self.unwrap_private(d).1) {
            match cst.decl(self.unwrap_private(decls[m]).1) {
            match refused {
            message: "".into(),
            message: because.to_string().into(),
            message: format!(
            None => s.lookup_local(s.text(tok)).is_some(),
            None,
            Ok(g) => {
            opened.head = OpenedHead::Global(value);
            opened.projs.clear();
            OpenedFrom::UsedBehind(all) if self.block_named(&it.name).is_some() => {
            out.extend(self.read_the_lines_that_waited(admit)?);
            out.push((span, g));
            return e;
            return false;
            return false;
            return left;
            return matches!(items.first(), Some(Item::Name(t)) if self.text(*t) == want);
            return None;
            return Ok(body);
            return own;
            return run(self, admit).map(Some);
            return self.finds_cold(self.span(word), |_| {
            return self.mutual(items, admit);
            return Vec::new();
            return;
            return;
            return;
            return;
            return;
            return;
            ScopedKind::Function { .. } => Some((g.sealing.clone(), false)),
            ScopedKind::Mutual(_) => Some((g.sealing.clone(), true)),
            ScopedKind::Mutual(members) => members
            self.declare(tok, gid)?;
            self.errors = loose;
            self.errors.push(e);
            self.file,
            self.file,
            self.file,
            self.first_line_is_refused(it);
            self.frames.len(),
            self.frames.push(frame, &mut self.ops);
            self.globals.for_the_session(),
            self.globals.for_the_session(),
            self.globals.for_the_session(),
            self.in_private = base_private || private;
            self.in_private = base_private || private;
            self.in_private = base_private;
            self.in_the_body = true;
            self.in_unfoldable = marks.unfoldable.is_some();
            self.levels.len(),
            self.locals.len(),
            self.named_block_begins();
            self.named_block_ends(false);
            self.names_the_item(g, span);
            self.note_definitions(&declared, sealing, *block, bodies);
            self.opened.push(Opened {
            self.pending.len(),
            self.probe(self.span(it))?;
            self.record(span, site, self.global_res_kind(g));
            self.toks_view(),
            self.toks_view(),
            self.toks_view(),
            shown::bodies_of(&g, private),
            shown::signatures_of(&g, private),
            Some((cst::Decl::Unfolding { kw, names }, rest)) => (Some((*kw, &names[..])), rest),
            Some((tok, kind, _)) if visible(self, *tok, kind) => Vec::new(),
            Some(_) => true,
            Some(ns) if !ns.is_empty() => format!(
            Some(Visible::Cons(_)) => !matches!(kind, GlobalKind::Con { .. }),
            Some(Visible::Global(g)) if self.globals.get(*g).kind.may_be_unfolded() => *g,
            span: self.span(item),
            span: self.span(kw),
            span: self.span(names[0].0),
            true => Vec::new(),
            written
            {
            {
            | cst::Decl::Fixity(_)
            | cst::Decl::Marked { .. } => return None,
            | cst::Decl::Mod { .. }
            | cst::Decl::Module { .. }
            | cst::Decl::Mutual(_)
            | cst::Decl::Open(_)
            | cst::Decl::Unfolding { .. }
            | cst::Decl::Use(_)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => Some((
            })
            })
            })
            })
            })
            }) {
            })();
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
        &mut self,
        &mut self,
        &mut self,
        &self,
        &self,
        (fields.enumerate())
        (home.zip(self.module_name.as_deref()))
        (marks, d)
        (marks.private, inner)
        (named, body): (Option<TokIx>, &'a [DeclId]),
        (recorded, noted): (usize, usize),
        (self.frames.declared_twice().take(noted)).find(|first| {
        (self.resolutions.len(), self.frames.declared_twice().count())
        )
        );
        );
        );
        );
        );
        );
        );
        *taken = lines.len();
        // (a field takes no name in the block, so no name of the block stands in its way)
        // (a file that is its header alone)
        // (a line below may bring an instance back before its group is admitted)
        // (a loop, not a recursion: the nesting may be deeper than the stack)
        // (also of a file that stopped: the groups before the stop are admitted all the same)
        // (before the functions' own names are in scope: nothing unfolds itself)
        // (count what stands between by declaration, a signature's own clauses with it)
        // (each member of a `mutual` block sees the constructors of all)
        // (each with its place)
        // (every variable that the group's text binds, at any depth, and those parameters)
        // (no group is named, so nothing is reported, and the error is never read)
        // (only the file's own blocks count: a session import of that spelling — a prelude name
        // (such an `open` line has no report if it is admitted: what the telescope noted waits for the next group)
        // (the locals that are bound still are the parameters of the `module _` blocks around it)
        // (the parser refuses an empty list)
        // (the signature each later clause stands under, as the grouping will read it)
        // (unless the block declares a fixity for it, a use in operator form is not checked: `fixity::Declarable::RefusedOpen`)
        // (what the group says of unfolding, if it declares definitions)
        // a `mutual` block is admitted as one group, but `private` goes on its members one by
        // are private too
        // belong to the enclosing block: collect the block's first
        // earlier binding stands (also across an anonymous module's frames, whose names join the
        // enclosing block)
        // fixities may precede what they name, and those written among constructors or fields
        // names is entered: its constructors must not join the first one's
        // one: the names a private member declares (a data declaration's constructors with it)
        // only names not already visible are entered: when the error was a duplicate name, the
        // — is shadowable and must not keep this group's names out)
        // … and when the group's own first name is the duplicate (a second `data ℕ`), none of its
        admit.a_refused_open_binds(&bound);
        admit.admit_kept(self.toks_view(), self.globals.for_the_session())?;
        admit.binds(bound);
        admit.blocks_bind(around.clone());
        admit.blocks_pass_on(own.map(|it| (it.0, it.1)).collect());
        admit.ends(self.toks_view(), self.globals.for_the_session());
        admit.patterns_read(said);
        admit.rebinds(rebound);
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
        admit: &mut dyn Admit,
        admit: &mut dyn Admit,
        because: &str,
        because: &str,
        below: &[TokIx],
        bound.covered = (self.toks.in_blocks.get()).map(|_| self.covered_here().to_vec());
        bound.names.extend(around.iter().cloned());
        bound.within = self.path_of_the_block();
        collect: bool,
        d: DeclId,
        d: DeclId,
        decls: &'a [DeclId],
        decls: &'a [DeclId],
        decls: &'a [DeclId],
        decls: &[DeclId],
        e: &ScopeError,
        e: &ScopeError,
        e: &ScopeError,
        e: Option<ScopeError>,
        else {
        first: GlobalId,
        first: usize,
        for &d in body {
        for &d in if collect { decls } else { &[] } {
        for &d in if self.in_mutual { decls } else { &[] } {
        for &t in names {
        for (k, &(at, g)) in lines.iter().enumerate() {
        for (tok, gid) in admitted {
        for (tok, gid) in entered {
        for f in &rd.fields.items {
        for f in lines {
        for it in fresh {
        for it in items {
        for opened in &mut self.opened[first..] {
        for own in self.take_patterns_read() {
        format!(
        g.sealing = sealing;
        g: Scoped,
        group: &[DeclId],
        if !atoms::has_a_hole(want) {
        if !self.waiting_lines.is_empty() {
        if functions.is_empty() {
        if let (Some(word), Some(_), true) =
        if let Err(e) = self.check_fixities_bound() {
        if let Some((first, _)) = shut.first() {
        if let Some((sealing, block)) = &sealing {
        if let Some(it) = named {
        if m == decls.len() || m == from {
        if matches!(fresh.first(), Some((_, GlobalKind::Record, _))) {
        if self.declared_again.get() != Some(*tok) {
        if self.in_mutual {
        if self.in_mutual {
        if self.in_mutual || marks.abbreviation.is_some() || marks.axiom.is_some() {
        if self.mentioned.is_some() {
        is_declared_twice: &str,
        items: &'a [DeclId],
        items: &[cst::UsingItem],
        let (_, inner) = self.unwrap_private(d);
        let (admitted, back) =
        let (bodies, mut stated) = (
        let (line, items) = match items.split_first().map(|(d, rest)| (cst.decl(*d), rest)) {
        let (lines, taken) = &mut self.blocks_unfold;
        let (marks, inner) = self.marks(d);
        let (marks, inner) = self.marks(d);
        let (module, own) = (crate::names::written(&module), crate::names::shown(own));
        let (mut out, mut had) = (Vec::with_capacity(names.len()), crate::hash::Set::new());
        let (nf, nl, np, nv) = (
        let (pattern_mode, skip_fresh) = (self.pattern_mode, self.skip_fresh);
        let a_bundle = matches!(names, [(_, GlobalKind::Bundle, _)]);
        let after = crate::matter::scope::UnfoldWord::Unfolding;
        let around: Vec<String> = (self.locals.iter().filter_map(|l| l.name.clone())).collect();
        let base_private = self.in_private;
        let base_private = self.in_private;
        let behind = |it: OpenedHere| match it.head {
        let between = (from..m)
        let bound: Vec<&str> = fresh.iter().map(|it| self.text(it.local())).collect();
        let cst = self.cst;
        let cst = self.cst;
        let cst = self.cst;
        let cst = self.cst;
        let cst = self.cst;
        let cst = self.cst;
        let cst = self.cst;
        let cst = self.cst;
        let cst = self.cst;
        let cst = self.cst;
        let cst::Decl::Def { lhs, .. } = cst.decl(d) else {
        let cst::Decl::Record(rd) = self.cst.decl(self.unwrap_private(d).1) else {
        let cst::Expr::Seq(items) = cst.expr(*lhs) else {
        let d = group[0];
        let entered = admit.unscoped(
        let entered = admit.unscoped(
        let entered = admit.unscoped(
        let err = e.unwrap_or_else(|| ScopeError {
        let fields = rd.fields.items.iter().filter_map(|f| match f {
        let first = match self.frames.joining(self.text(*tok)).next() {
        let first = match self.group_names(decls[from]) {
        let functions: Vec<TokIx> = (items.iter())
        let group = items.first().map(cst::UsingItem::local);
        let group = names.first().map(|(t, _, _)| *t);
        let here = Span::at(self.span(name).start as usize);
        let home = self.homes.get(&self.globals.file_of(g));
        let instances = Vec::from_iter(
        let kw = marks.again?;
        let line = self.unfolded(crate::matter::scope::UnfoldWord::Unfolding, names, &[]);
        let lines: Vec<&cst::Fixity> = decls
        let marked = (marks.pattern.is_some(), marks.instance.is_some() || set);
        let module = self.as_a_warning_says(self.module_name.as_deref()?);
        let mut bound = std::mem::take(&mut self.bound);
        let mut d = d;
        let mut fixities: crate::hash::Map<&str, Fixity> = crate::hash::Map::default();
        let mut fresh: Vec<&cst::UsingItem> = Vec::new();
        let mut fresh: Vec<(TokIx, GlobalKind, Option<Span>)> = match names.first() {
        let mut g = self.mutual(items, admit)?;
        let mut has: crate::hash::Set<_> = own.iter().map(|(_, g)| *g).collect();
        let mut k = 0;
        let mut m = from;
        let mut marks = Marks::default();
        let mut out = self.file_as_it_is_read(decls, admit);
        let mut out = Vec::new();
        let mut out = Vec::with_capacity(items.len());
        let mut rebound = std::mem::take(&mut self.rebound);
        let mut said = match self.offering_an_open {
        let mut shut: Vec<(Span, crate::matter::NamedItem)> = Vec::new();
        let mut under: Option<TokIx> = None;
        let mut work = vec![d];
        let mut work: Vec<DeclId> = items.iter().rev().copied().collect();
        let names: Vec<&str> = items
        let on_the_line = line.map_or(&[][..], |(_, names)| names);
        let out = out?;
        let out = self.block(decls, admit);
        let own = (module.rsplit('.').next()).filter(|it| *it != written.characters())?;
        let own = passed.filter(|it| it.2.is_empty() && self.globals.file_of(it.0) == self.file);
        let passed = self.used_in_force().into_iter().flat_map(behind);
        let private = g.private || self.in_private;
        let private = items.iter().all(|d| self.marks(*d).0.public.is_none());
        let private_members: Set<TokIx> = match &g.kind {
        let recorded = self.written_so_far();
        let sealing = marks.sealing(unfolding);
        let sealing = match &g.kind {
        let set = matches!(self.cst.decl(inner), cst::Decl::Ruleset { kw, .. } if self.text(*kw) == "instances");
        let Some(&(_, value)) = entered.first() else {
        let Some(&(_, value)) = entered.first() else {
        let Some((cst::Decl::Unfolding { names, .. }, below)) =
        let Some((tok, ..)) = names.first().filter(|it| it.1.may_be_unfolded()) else {
        let Some(item) = o.using.items.first().map(cst::UsingItem::local) else {
        let Some(names) = self.group_names(d) else {
        let takes = |d: &_| !matches!(d, cst::Decl::Ruleset { .. } | cst::Decl::Bundle { .. });
        let unfolding = self.unfolded(after, on_the_line, &functions)?;
        let unfolding = self.with_the_blocks_lines(marks, functions[0], unfolding);
        let unread = ScopeError {
        let value = [(item, GlobalKind::Def, None)];
        let value: Vec<_> = (fresh.first().map(|it| (it.local(), GlobalKind::Def, None)))
        let visible = |s: &Self, tok, kind: &_| match s.frames.joining(s.text(tok)).next() {
        let want = self.text(name);
        let want = self.text(name);
        let why = format!(
        let written = &self.resolutions[recorded..];
        let written = Unmarked::of(self.text(name));
        marks.private = marks.public.is_none()
        marks: &Marks,
        marks: &Marks,
        match run(self, admit) {
        module_given_up: bool,
        mut e: Option<ScopeError>,
        mut own: Vec<(Span, GlobalId)>,
        name: TokIx,
        names.first().is_some_and(|n| *n == want) || {
        names: &[(TokIx, GlobalKind, Option<Span>)],
        names: &[(TokIx, GlobalKind, Option<Span>)],
        names: &[TokIx],
        None
        None
        o: &cst::OpenDecl,
        o: &cst::OpenDecl,
        Ok(back)
        Ok(below)
        Ok(e)
        Ok(g)
        Ok(out)
        Ok(out)
        Ok(out)
        out
        out
        own
        params: &[&[cst::Binder]],
        params: &mut Vec<&'a [cst::Binder]>,
        rebound.extend(around.iter().filter(|n| self.is_brought(n)).cloned());
        run: impl FnOnce(&mut Self, &mut dyn Admit) -> SResult<Scoped>,
        self.block_decls(decls, admit, true)
        self.blocks_unfold.0.extend(line?);
        self.check_all_ops("at the end of the file");
        self.declared_again.set(None);
        self.enter_failed_group(admit, d, &names, &err);
        self.enter_failed_names(admit, &o.using.items, e);
        self.err::<()>(self.span(name), why).err()
        self.errors.append(&mut self.empty_groups_refused);
        self.first_named_of(d, takes).is_some()
        self.first_named_of(d, |_| true)
        self.frames.cover(FILE, self.opened_by(decls));
        self.frames.note_declared_twice(first);
        self.globals.for_the_session().mark_ahead(&fresh, marked);
        self.in_force = Default::default();
        self.in_hand = (private, sealing.clone());
        self.in_private = base_private;
        self.private_globals.insert(value);
        self.private_globals.insert(value);
        self.read_the_empty_groups();
        self.read_the_globs(decls)?;
        self.refuse_unlike_marks();
        self.refused_a_line = true;
        self.refused_a_line = true;
        self.scan(decls);
        self.skipped_fixities(params, body, true);
        self.tell_what_it_rebinds(admit);
        self.tell_what_it_rebinds(admit);
        Some(match between {
        Some(match cst.decl(inner) {
        Some(ScopeError {
        what: &str,
        while k < decls.len() {
        while let cst::Decl::Marked { inner, .. } = cst.decl(d) {
        while let cst::Decl::Marked { kw, mark, inner } = self.cst.decl(d) {
        while let Some(d) = work.pop() {
        while let Some(d) = work.pop() {
        while m < decls.len() {
        word: crate::matter::scope::UnfoldWord,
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
        })
        })
        })
        })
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
    #[cold]
    #[inline(never)]
    #[inline(never)]
    ) -> Option<GlobalId> {
    ) -> Option<ScopeError> {
    ) -> SResult<Option<Scoped>> {
    ) -> SResult<Option<Scoped>> {
    ) -> SResult<Option<ScopeError>> {
    ) -> SResult<Scoped> {
    ) -> SResult<Vec<(Span, GlobalId)>> {
    ) -> SResult<Vec<Scoped>> {
    ) -> SResult<Vec<Scoped>> {
    ) -> SResult<Vec<Scoped>> {
    ) -> String {
    ) -> Vec<(Span, GlobalId)> {
    ) {
    ) {
    ) {
    ) {
    ) {
    ///
    ///
    /// (`because`, a note at its own head), all their names entered unadmitted, and the enclosing
    /// (from `from`, the first declaration after the signature) looks like one of its clauses by
    /// [`Admit::rebinds`], of the group that is about to be offered. (A `mutual` block's members are offered to an admitter that
    /// [`Admit::unscoped`]) so that later declarations still resolve them, and return `None` —
    /// [`ScopeErrorKind::NotChecked`]), drop whatever the failed group left on the scope checker's stacks, enter the group's names (by
    /// [`Self::block_decls`], which refuses the block whole and goes on.
    /// [`Self::block`]; `collect` false when the block's fixity declarations are in its frame
    /// [`Self::enter_failed_group`] take them (head first, with the span of its written
    /// [`Self::enter_failed_open`] binds them, so that their users are skipped and draw no error of their own.
    /// [`Self::file`], but for the last step.
    /// [`Self::first_named`] among the declarations that `counts` says yes to.
    /// [`Self::group_names`] leaves them out, and only a record that was refused is asked for them.
    /// [`Self::mutual`] of a block with `marks` in front of it, with what the block says of unfolding (spec §4.14). A block of functions
    /// `e` comes back if no group took it (nothing in the body names anything); the caller has
    /// `is_declared_twice` (the words say where).
    /// `module _` and `mutual`), for a note pointing at where a block's error was reported.
    /// `mutual`'s own `private` is not carried to its members).
    /// `open r use {f}`) is skipped for the record's sake, and draws no error of its own.
    /// `own`, the line of the definition or `mutual` block whose first name is `name`, and what the lines of the `module _` blocks around it add (spec §4.14). An `abbrev` has its own line alone.
    /// `params` holds the telescopes of the refused block and of every nested `module _` between
    /// A `module _` block whose header was refused: none of its body can be scoped without the
    /// A block of `data` declarations has no body to unfold, and takes neither.
    /// A group that could not be scoped (`e`): enter its names — those not already visible —
    /// A name is a definition of this file, or one that a `use` line brought, bare or through a qualifier;
    /// A record's fields are entered with it ([`Self::fields_written`]), as a data type's constructors are. So whoever names a field of a record that was refused (`R.f`,
    /// admitted, so that their users are skipped. Bound so, they leave with the block, as what an `open` brings does. The value's
    /// all that stands between would be in their keys.
    /// already (a `module _` body: its header collected them before reading the telescope).
    /// already, or a parameter of a given-up block (`params`: the telescopes of the refused block
    /// also has what the session kept admitted at the end). A group
    /// An `open` that was refused (`e`) is reported under its first item's name, as a group is by [`Self::enter_failed_group`]. The
    /// an import, a `module _`, a `mutual` — callers giving a block up walk into the last two).
    /// an unadmitted name, not as lacking a fixity. Left out, a line at a time: a line refused
    /// and of every nested `module _` between it and these lines — a parameter's fixity dies with
    /// are bound already: they are `self.opened[first..]`. They are made the fields of a value that was not admitted, as
    /// binding also decides how patterns are read. Nor over or by a data type or a record: such a group declares more names than
    /// block already, that is noted to the end of the block ([`Frames::note_declared_twice`]). Not over or by a constructor, whose
    /// block goes on (dependents then say so). Nested blocks are probed per level, as `block` is.
    /// block up, where every member's names are wanted however it was written (a nested
    /// blocks around it, and the value of an `open` at a use of a name that it brought.
    /// clause, a fixity line, an import) is passed over and `e` handed back.
    /// comes before any second signature of `name`. If so, what stands between, worded for the
    /// declaration") and how many more. A guess for the wording only: nothing is re-grouped.
    /// declarations reported); a refused `use` or `mod` line, an anonymous module's
    /// deferring admitter): a member's error is the block's and propagates to the `mutual` arm of
    /// else is reported not checked (`because`, a note at its own head); its names are entered
    /// entered, so that a later use of one of its operators parses and is reported as depending on
    /// every other group — through `private`, nested blocks and `mutual` — as not checked
    /// fixities clashing at its exit, or the stack probe still stops it.
    /// For a signature `name` with no clause beneath it: whether a clause further down `decls`
    /// form its first item, in operator form its name parts in order among the items.
    /// front of is the parser's: `Parser::marked`.)
    /// Hand a scoped group to the session and bind the names it declares. The group comes back
    /// header is refused is skipped whole and a refused `mutual` block likewise (each of their
    /// How many rows the table of occurrences has, and how many definitions the open blocks have declared twice: taken before a
    /// Inside a `mutual` block there is no recovery (its members are admitted together through a
    /// it and `body` (pushed on the way down, popped on the way up), for [`Self::skipped_fixities`].
    /// it is marked `pub`, and the fixity that the record's own fixity lines give it. (A line that is itself refused gives what it says all the same.) They are no names of the block, so
    /// its block), or — when the block given up is a `module _` (`module_given_up`) — a parameter
    /// its tokens, is not as well explained as a clause of the signature it stands under, and
    /// library's name on, and need not know what the file covers. (A text that a front end hands over has its lines as data, which meet no scope.)
    /// message: the name of the first declaration in between (or "an `import`", "another
    /// names on an `unfolding` line or after an `unfold` too. It has none for what antt copies into a group: the headers of the
    /// names that it would have brought, those that mean nothing here yet, are bound as the fields of a value that was not
    /// occurrences had `recorded` rows names one. The table has a row for each name that a text writes, operators' parts and the
    /// of an `unfold … in` (then `below` is empty). `word`: which of the two, for what is found.
    /// of any enclosing block. Errors are recorded.
    /// of the latter the row must say that whoever holds it may unfold it. What else a name on
    /// One group of a block being given up on: it carries `e` if that is still to be placed,
    /// only gathers them. What they bind is told with the block.)
    /// Only what was declared twice by then counts.
    /// Reads the `unfolding` line that stands first in `body`, a `module _` block's, if one does. Gives back the declarations below it.
    /// recorded it already, unless it is a note, so it is then reported loose, on its own.
    /// Resolves the names on the `unfolding` line of the definition `below` (for a `mutual` block: of all its functions), or those
    /// row has the first of those names, which is the name that a skipped user's error cites. The value is bound under no name.
    /// same check.
    /// scope checker's own, and through `admit` the session's. It is where the spelling is settled. Whoever advises a line names the module from a
    /// Scope-check a block's declarations in order, handing each group to `admit` as it completes
    /// Scope-check one declaration group with `run`; if it fails, record the error (unless it is a note:
    /// signature); `None` for a declaration that introduces none itself (a clause, a fixity line,
    /// so that later declarations see its names. The file is one such block ([`Scoper::file`], which
    /// telescope, so the header's error `e` is reported on the block's first named group and
    /// text is scoped, for [`Self::names_one_declared_twice`].
    /// that fails scope checking is recorded and skipped (`recovering`), a `module _` block whose
    /// the block goes on with the next group (one unbound name no longer stops the file). `group`: the group's declarations.
    /// The fields that `d` writes, if it is a record's declaration, as [`Self::enter_failed_group`] enters them behind the record's name: each with its place among the fields, whether
    /// The file: its block of declarations, then the check that every fixity named something. Last, the `use` lines that antt advised on the way are spelled for the text: the
    /// The first declaration of a definition that an open block declares twice, if the text that was scoped since the table of
    /// The first definition under a block's line takes each name at its place on the line. The later ones take it at an empty place before `name`: with the place on the line,
    /// The fixity lines of a block being given up on join the current block for the names just
    /// The group of `names` has just been refused. If that was because its own first name, a definition's, means a definition of the
    /// The head name of the first group under `d` that names anything (through `private`,
    /// The items of a `mutual` block with any `mutual` wrongly nested in it opened up in place (a
    /// the line must be is checked by the elaborator (spec §4.14), so that every front end gets the
    /// The marks in front of `d`, and the declaration under them.
    /// The names one declaration group of a block would introduce, as [`Self::recovering`] and
    /// The note of a declaration that is not checked because `what` (it, or the header of a block around it) names `first`, which
    /// the one, and the rule is kept to the case that was met.
    /// The refusal of `name` on the file's own line, `mod M … where`, if it is not the last name of the module's path, as its own text writes that.
    /// The session refused the value of the `open` `o`, and has reported it: the value is of no record type, say. The names
    /// them in the current block so that later declarations referring to them still resolve (but not a constructor whose name a `use` line brings and does not share). `d`: its declaration.
    /// through [`Admit::unscoped`], which also reports the group under its head name, and declare
    /// unadmitted either way ([`Self::enter_failed_group`]). A declaration that names nothing (a
    /// unfolds as a whole: `unfoldable` and `abbrev` stand on the block, and its one `unfolding` line comes first inside it.
    /// unless the session has taken it ([`Announced::Taken`]).
    /// What is wrong with where `marks` stand, if anything is: one written twice. (Which declaration each may stand in
    /// when first read (its error is recorded already); one naming a name with a fixity here
    /// Whether `d` (under any marks) looks like a clause of `name` by its tokens: in prefix
    /// Whether `d` is private ([`Marks::private`]), and the declaration under its marks.
    /// Whether something under `d` takes the parameters of the blocks around.
    /// Whether this text's module is the one that declares `g`, or stands below it.
    /// worklist, not a recursion: the nesting may be deeper than the stack) — for giving a refused
    fn clause_names(&self, d: DeclId, name: TokIx) -> bool {
    fn clauses_apart(&self, decls: &[DeclId], from: usize, name: TokIx) -> Option<String> {
    fn enter_failed_group(
    fn file_as_it_is_read(
    fn first_named_of(&self, d: DeclId, counts: impl Fn(&cst::Decl) -> bool) -> Option<TokIx> {
    fn misplaced_mark(&self, marks: &Marks, _inner: DeclId) -> Option<ScopeError> {
    fn mutual_items_flat(&self, items: &[DeclId]) -> Vec<DeclId> {
    fn not_the_files_name(&self, name: TokIx) -> Option<ScopeError> {
    fn note_a_definition_declared_twice(&mut self, names: &[(TokIx, GlobalKind, Option<Span>)]) {
    fn sealed_mutual(
    fn skip_group(
    fn skipped_fixities(
    fn stands_at_or_below_the_home_of(&self, g: GlobalId) -> bool {
    fn with_the_blocks_lines(
    pub fn file(&mut self, decls: &'a [DeclId], admit: &mut dyn Admit) -> SResult<Vec<Scoped>> {
    pub(super) fn admit_and_declare(
    pub(super) fn block(
    pub(super) fn block_decls(
    pub(super) fn enter_failed_names(
    pub(super) fn enter_failed_open(
    pub(super) fn fields_written(&self, d: DeclId) -> Vec<(TokIx, GlobalKind, Option<Span>)> {
    pub(super) fn first_named(&self, d: DeclId) -> Option<TokIx> {
    pub(super) fn group_names(&self, d: DeclId) -> Option<Vec<(TokIx, GlobalKind, Option<Span>)>> {
    pub(super) fn line_of_a_block(&mut self, body: &'a [DeclId]) -> SResult<&'a [DeclId]> {
    pub(super) fn marks(&self, mut d: DeclId) -> (Marks, DeclId) {
    pub(super) fn names_one_declared_twice(
    pub(super) fn not_checked_for(
    pub(super) fn opened_came_to_nothing(
    pub(super) fn recovering(
    pub(super) fn skip_module_body(
    pub(super) fn takes_the_parameters(&self, d: DeclId) -> bool {
    pub(super) fn tell_what_it_rebinds(&mut self, admit: &mut dyn Admit) {
    pub(super) fn unfolded(
    pub(super) fn unwrap_private(&self, d: DeclId) -> (bool, DeclId) {
    pub(super) fn written_so_far(&self) -> (usize, usize) {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
// Modified by Anthropic, 2026-12-15
//! A block of declarations, group by group: marks, `unfolding` lines, and how checking continues after a refused group.
impl<'a, 't> Scoper<'a, 't> {
use super::*;
}
