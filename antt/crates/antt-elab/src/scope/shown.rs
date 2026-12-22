



























                            (it.0, it.2) = (at, through);
                            ..refused
                            .flat_map(|c| c.names.iter().map(|n| (*n, d.name))),
                            .iter()
                            at.start < it.0.start && open.len() == it.1.len()
                            by_an_unfold,
                            through,
                        && open.contains(&item)
                        && self.is_private_above_and_shut(item)
                        (Arc::clone(&nothing), stated.flatten().copied().collect())
                        // (only a form lets it pass, and the core does not look at it)
                        Arc::new(then.filtered(|g| open.contains(g)))
                        at,
                        by_an_unfold: false,
                        continue;
                        d.cons
                        found.push(Found {
                        found.push(refused);
                        if let Some(it) = waiting.get_mut(&item).filter(first) {
                        item,
                        item: self.named_at(of),
                        let (through, by_an_unfold) = (Some(item), true);
                        let first = |it: &&mut (Span, Open, _)| {
                        let stated = new.iter().filter_map(|g| s.stated.get(g));
                        let user = if m.private { first } else { *name };
                        self.private_definitions_in(&m.ast, clauses, &open, user, &mut found);
                        through: None,
                        through: None,
                        user: name,
                        || (!open.contains(&item) && self.is_private_above_and_shut(item))
                        }
                        });
                        };
                    );
                    .collect(),
                    .filter(|other| other != g)
                    .find(|(n, _)| *n == first)
                    .is_some_and(|d| d.abbreviation && !d.line.is_empty());
                    .iter()
                    .iter()
                    .map(|(_, o)| *o)
                    .map(|by| self.item_by_its_own_name(by)),
                    .map_or(first, |(_, ty)| *ty);
                    _ => item,
                    _ => None,
                    at,
                    at,
                    at,
                    by_an_unfold: false,
                    by_an_unfold: true,
                    by_an_unfold: true,
                    continue;
                    continue;
                    continue;
                    d.line.is_empty() && !d.in_a_block && !d.abbreviation && !d.axiom
                    declared: self.named_at(name),
                    found.push(Found {
                    found.push(refused);
                    GlobalKind::Con { sort } if self.private_globals.contains(&item) => sort,
                    if let ScopedKind::Function { name, clauses, .. } = &m.kind {
                    if self.is_private_and_has_no_body(item)
                    in_a_private_block: self.in_a_private_block(),
                    in_signatures: Vec::new(),
                    item,
                    item,
                    item: *opened,
                    items.push((f.item, f.through));
                    may_be_abbreviations: false,
                    names.push((at, item, nothing.clone()));
                    names.push((at, item, open.clone()));
                    None => open,
                    None => {
                    opened: self.shown_items(&items),
                    pending.extend(
                    pending.push((d.name, d.name));
                    private: vec![ShownItem {
                    return Ok(());
                    row.global == g && !row.public && !self.asked.unfolds_outside(table, row)
                    ScopedKind::Function { name, .. } => Some(*name),
                    shown: self.shown_definition(user, how, block),
                    Some(_) => {
                    Some(open) => (s.with(open, &all), new),
                    Some(then) if !Arc::ptr_eq(then, &open) && then.any(|g| !open.contains(g)) => {
                    through,
                    through,
                    through: None,
                    user,
                    user,
                    user,
                    {
                    {
                    }
                    }
                    }
                    }
                    }
                    } else if !for_all.contains(&item)
                    });
                    }],
                && !self.definitions.get(g).is_some_and(|d| d.axiom)
                && let Some(d) = self.definitions.get(&g)
                (b.1, std::mem::take(&mut b.2), std::mem::take(&mut b.3))
                (false, *name)
                (self.asked.named(table, name).into_iter()).any(|row| {
                (self.definitions.get(g)).is_some_and(|d| {
                (true, first)
                *name,
                .is_some_and(|d| d.line.is_empty() && !d.in_a_block && !d.axiom)
                // (A private constructor of the file is told as its type, which carries the mark. Another file's is left as it is: to look at its type's row, which the text
                // (a type of the same block, which is no item yet: it is held by its spelling)
                // (an `abbrev` with a line of its own is sealed under that line, and nothing is unfolded in a signature)
                // (an `abbrev` with a line of its own unfolds only where all that the line names does)
                // (The block unfolds as a whole. So whoever unfolds a `pub` member sees the private members' bodies too: those count for the first `pub` one.)
                // (What is shown by itself has been held to the rule. A `pub` one that only an `unfold … in` on the way opens stays shut for other modules.)
                // does not name, would be one more read in the checked file.)
                _ => &mut g.ast,
                _ => return false,
                _ => {}
                abbreviation: !sealing.opaque,
                all.extend(found.iter().map(|it| it.item).filter(|it| met.insert(*it)));
                at,
                axiom: sealing.axiom,
                behind,
                continue;
                continue;
                continue;
                continue;
                declared: self.named_at(name),
                Finding::UnfoldInAShownBodyOpensMoreThanTheLine {
                for m in members {
                found.push(Found {
                found.push(Found {
                found.retain(|it| !it.by_an_unfold && s.private_globals.contains(&it.item));
                from = all.len();
                if !items.iter().any(|(item, _)| *item == f.item) {
                if !self.private_globals.contains(&item) {
                if d.shown || !unfolds(if private { &open } else { for_all }) {
                if private && !unfolds(&open) {
                if sealed && self.private_globals.contains(&item) {
                in_a_block: block,
                in_a_private_block: self.in_a_private_block(),
                in_signatures,
                in_signatures: self.further(&items, name, None),
                item: self.item_by_its_own_name(*item),
                items.push((f.item, f.through));
                let (new, mut found) = (all[from..].to_vec(), Vec::new());
                let (open, names) = match open {
                let finding = Finding::PrivateInAPublicSignature {
                let item = match self.globals.get(item).kind {
                let mut met = all.iter().copied().collect::<Set<_>>();
                let name_of = |m: &Scoped| match &m.kind {
                let names = names.into_iter().map(|g| (at, g, open.clone()));
                let of = pending
                let open = match then {
                let private = self.private_globals.contains(&item);
                let refused = Found {
                let sealed = (self.definitions.get(&item))
                let Some(d) = self.definitions.get(&item) else {
                let Some(d) = self.definitions.get(&item).filter(|_| met.insert(item)) else {
                let Some(first) = members.iter().filter(|m| !m.private).find_map(name_of) else {
                let then = (waiting.get(&item).map(|it| &it.1)).or(gone_through.get(&item));
                let unfolds = |open| !d.axiom && self.unfolds_where(item, open);
                line: sealing.unfolding.iter().map(|(_, on)| *on).collect(),
                may_be_abbreviations,
                may_be_abbreviations: items.iter().all(|(g, _)| plain(g)),
                may_go_on_the_line: definitions && (how != Shown::Abbreviation || has_a_line),
                names,
                names.into_iter().map(|(_, n, u)| (n, u)).collect(),
                private,
                private: self.shown_items(&items),
                private: self.shown_items(&items),
                return Err(why);
                return self.finds(at, finding);
                return;
                s.goes_through(names, &open, user, &mut found);
                ScopedKind::Data(d) => {
                ScopedKind::Mutual(members) => &mut members[0].ast,
                ScopedKind::Record(r) => pending.push((r.name, r.name)),
                self.private_definitions_in(&g.ast, clauses, &open, *name, &mut found);
                self.private_globals.contains(&g)
                shown: !private && (!sealing.opaque || sealing.unfoldable),
                shown: self.shown_definition(user, how, block),
                Shown::Abbreviation => MarksThatShow::Abbrev,
                Shown::Both => MarksThatShow::Both,
                Shown::Bundle => MarksThatShow::Bundle,
                Shown::Unfoldable => MarksThatShow::Unfoldable,
                siblings: declared
                Some(d) if d.abbreviation || d.axiom => todo.extend(d.line.iter().copied()),
                through: (through.filter(|by| !self.globals.get(*by).name.contains('@')))
                todo.extend(&d.with_it);
                todo.extend(d.with_it.iter().copied());
                todo.push((&w.ast, clauses, Some(*ty)));
                todo.push((&w.ast, clauses, Some(*ty)));
                unfolds,
                unfolds.into_iter().map(|(_, g)| g).collect(),
                waiting.insert(item, (at, open, through));
                with_it: on_the_line.chain(others).collect(),
                }
                }
                }
                }
                }
                }
                }
                } else {
                })
                })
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
            &mut found,
            &nothing,
            (d.name, roots)
            (false, false) => Shown::Abbreviation,
            (false, true) => Shown::Both,
            (r.name, roots)
            (self.definitions.get(g))
            (true, false) => return Ok(()),
            (true, true) => Shown::Unfoldable,
            (true, true) if g.sealing.bundle => Shown::Bundle,
            ))
            );
            ..
            .any(|table| {
            .collect()
            .filter(|table| table.whole && table.module == *home)
            .filter_map(|(_, table)| table.as_ref().ok())
            .map(|(item, through)| ShownItem {
            // (an `unfold … in` in the body of an `abbrev` that a signature names is not refused here)
            [(at, line, nothing.clone())].into_iter(),
            _ => false,
            _ => return Ok(()),
            _ => vec![(g, private)],
            at,
            declared: self.named_at(name),
            defines: Some(name),
            Finding::PrivateInAShownBody {
            first.refuse_for_a_form(why, found.iter().map(|it| it.item).collect());
            for (at, item, _) in m.ast.definitions_named(&roots) {
            for (at, item, open, through) in met.drain(..) {
            for f in &found {
            for opened in d.unfolds.iter().filter(|g| !self.unfolds_where(**g, &open)) {
            found.retain(|f| !f.by_an_unfold);
            found.sort_by_key(|f| (f.at.start, f.at.end));
            GlobalKind::Field { public, .. } => !public && self.globals.file_of(g) == self.file,
            GlobalKind::Sort | GlobalKind::Record | GlobalKind::Con { .. } => {
            gone_through.insert(item, open);
            if !self.unfolds_where(item, open) {
            if f.user == user && !items.iter().any(|(item, _)| *item == f.item) {
            if found.iter().any(|it| it.through.is_some()) {
            if let ScopedKind::Function { clauses, ty, .. } = &w.kind {
            if let ScopedKind::Function { clauses, ty, .. } = &w.kind {
            if let Some(&(at, first)) = siblings.first() {
            if open.contains(&g) || !seen.insert(g) {
            if open.insert(g)
            if private {
            in_a_block: block,
            in_a_private_block: self.in_a_private_block(),
            in_signatures: Vec::new(),
            let (nothing, at, mut from) = (Arc::new(Set::new()), Span::default(), 0);
            let (private, names, unfolds) = body.map_or((true, Vec::new(), Vec::new()), |b| {
            let body = bodies.iter_mut().find(|(name, ..)| name == tok);
            let d = &self.definitions[&item];
            let finding = Finding::PrivateInAPublicSignature {
            let first = match &mut g.kind {
            let more = all[items.len()..].iter().take(MOST_FURTHER + 1);
            let mut all = Vec::from_iter(items.iter().map(|it| it.0));
            let mut found: Vec<Found> = Vec::new();
            let mut items: Vec<(GlobalId, Option<GlobalId>)> = Vec::new();
            let mut names = Vec::new();
            let mut roots = of(&d.params);
            let mut roots = of(&r.params);
            let mut siblings = m.ast.mentions(&roots, &pending_names);
            let mut todo = vec![on];
            let names = d.names.iter();
            let names = m.ast.definitions_named(&[*openee]).into_iter();
            let names = named_in_the_body(&m.ast, clauses);
            let names = names.map(|(_, n, u)| (n, u)).collect();
            let noted = Declared {
            let nothing = Arc::new(Set::new());
            let on_the_line = sealing.unfolding.iter().map(|(_, on)| *on);
            let others = declared.iter().map(|(_, o)| *o).filter(|other| other != g);
            let plain = |g: &GlobalId| {
            let public = (r.fields.iter().zip(&r.field_public)).filter(|(_, public)| **public);
            let Some(&Found { at, .. }) = found.first() else {
            let Some((item, (at, open, through))) = waiting.pop_last() else {
            let Some((name, roots)) = signature_of(m) else {
            let through = Some(item);
            let unfolds = m.ast.unfolded_below(&[*openee]).into_iter();
            let unfolds = unfolded_in_the_body(&m.ast, clauses);
            marks: match how {
            match &m.kind {
            match self.definitions.get(&g) {
            may_be_abbreviations: false,
            met.extend(d.siblings.iter().map(|s| (at, *s, open.clone(), through)));
            met.extend(names.map(|(n, unfolded)| (at, *n, self.with(&open, unfolded), through)));
            name,
            name: self.named_at(user),
            openee,
            private: self.shown_items(&items),
            return false;
            return false;
            return false;
            return Ok(());
            return Ok(());
            return open.clone();
            return self.finds(
            return self.finds(at, finding);
            roots.extend(d.cons.iter().map(|c| c.ty));
            roots.extend(public.map(|((_, ty), _)| *ty));
            roots.push(d.ty);
            roots.push(r.ty);
            s.shown_items(&Vec::from_iter(more.map(|&g| (g, None))))
            ScopedKind::Function { .. } if private => return Ok(()),
            ScopedKind::Function { name, clauses, .. } => {
            ScopedKind::Mutual(members) => members.iter().map(|m| (m, m.private)).collect(),
            ScopedKind::Mutual(members) => {
            self.definitions.insert(*g, noted);
            self.globals.get(*g).kind == GlobalKind::Def
            self.goes_through(names.into_iter(), &nothing, name, &mut found);
            siblings.sort_by_key(|(at, _)| (at.start, at.end));
            Some((
            Some((*name, private, names, unfolds.map(|(_, g)| g).collect()))
            while from < all.len() && all.len() - items.len() <= MOST_FURTHER {
            while let Some(item) = todo.pop() {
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
            })
            })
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
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self,
        &self,
        &self,
        (at, line): (Span, GlobalId),
        (by_an_unfold, all): (bool, &mut Vec<Found>),
        (items.iter())
        (self.available.sorted())
        )
        );
        // (a line seals an `abbrev` that has none, and it helps only a definition that has a body)
        // (An `abbrev` with a line of its own does not unfold everywhere, and a function of a block or an axiom cannot be an `abbrev`: there the advice would lead nowhere.)
        // (an `open` line of the block is no part of the body: each use is a projection there)
        // (In a block a member names another by a pending name, which is no global yet. The private types of the block and their constructors, each with its type's
        // (only a module at or below it sees a module's private rows)
        // (Whoever unfolds it unfolds what its line names, and can write the `pub` ones among those, whether the body names them or not.)
        // name, which carries the mark:)
        _ => None,
        _ => of(g, private).into_iter().collect(),
        _ => return None,
        _ => std::slice::from_ref(g),
        all.clone_from(&found);
        Arc::new(all)
        ast: &Ast,
        block: bool,
        Box::new(ShownDefinition {
        clauses: &[Clause],
        declared: &[(TokIx, GlobalId)],
        for &(at, on) in (g.sealing.unfolding.iter()).filter(|_| g.sealing.unfoldable) {
        for (at, item) in unfolded_in_the_body(ast, clauses) {
        for (m, _) in members.iter().filter(|(_, private)| *private) {
        for (m, private) in members {
        for (tok, g) in declared {
        for f in &found {
        for w in clauses.iter().flat_map(|c| &c.where_) {
        for w in clauses.iter().flat_map(|c| &c.where_) {
        for_all: &Set<GlobalId>,
        found.retain(|f| !f.by_an_unfold);
        found.retain(|f| f.by_an_unfold == by_an_unfold);
        found.retain(|f| f.through != Some(f.item));
        found.sort_by_key(|f| (f.at.start, f.at.end));
        found: &mut Vec<Found>,
        found: &mut Vec<Found>,
        g: &mut Scoped,
        g: &Scoped,
        g: &Scoped,
        if !ModuleExports::seen_whole_from(home, here) {
        if by_an_unfold {
        if file == self.file || !self.globals.get(g).kind.may_be_unfolded() {
        if found.is_empty() {
        if let Err(why) = self.shows_none_of_the_kind(g, private, (true, &mut found)) {
        if more.iter().all(|g| open.contains(g)) {
        items: &[(GlobalId, Option<GlobalId>)],
        let (block, first) = match &g.kind {
        let (mut names, mut met) = (Vec::new(), Set::new());
        let (mut todo, mut seen) = (vec![g], Set::new());
        let (name, roots) = signature_of(m)?;
        let (Some(home), Some(here)) = (self.homes.get(&file), self.module_name.as_deref()) else {
        let [behind, in_signatures] = [Some(&open), None].map(|it| self.further(&items, user, it));
        let definitions = (items.iter()).all(|(g, _)| {
        let file = self.globals.file_of(g);
        let finding = Finding::PrivateInAPublicSignature {
        let has_a_line = !g.sealing.unfolding.is_empty();
        let how = match (g.sealing.opaque, g.sealing.unfoldable) {
        let items = Vec::from_iter(found.iter().map(|f| (f.item, None)));
        let may_be_abbreviations = items.iter().all(|(g, _)| plain(g));
        let members: Vec<(&Scoped, bool)> = match &g.kind {
        let mut all = (**open).clone();
        let mut found = Vec::new();
        let mut found = Vec::new();
        let mut found: Vec<Found> = Vec::new();
        let mut gone_through: Map<GlobalId, Open> = Map::default();
        let mut items: Vec<(GlobalId, Option<GlobalId>)> = Vec::new();
        let mut met = Vec::from_iter(names.map(|(at, item, open)| (at, item, open, None)));
        let mut open = Set::new();
        let mut pending: Vec<(TokIx, TokIx)> = Vec::new();
        let mut todo: Vec<GlobalId> = named.collect();
        let mut waiting = std::collections::BTreeMap::<_, (Span, Open, _)>::new();
        let name = self.globals.get(g).name;
        let names = m.ast.definitions_named(&roots).into_iter();
        let names = named_in_the_body(ast, clauses).into_iter();
        let names = names.map(|(at, item, unfolded)| (at, item, self.with(open, &unfolded)));
        let nothing = Arc::new(Set::new());
        let open = Arc::new(open);
        let open = self.open_where_these_are(g.sealing.unfolding.iter().map(|(_, on)| *on));
        let pending_names: Vec<TokIx> = pending.iter().map(|(n, _)| *n).collect();
        let plain = |g: &GlobalId| {
        let roots: Vec<TmRef> = clauses.iter().map(|c| c.body).chain(ty).collect();
        let roots: Vec<TmRef> = clauses.iter().map(|c| c.body).chain(ty).collect();
        let Some(&Found { at, user, .. }) = found.first() else {
        loop {
        match self.globals.get(g).kind {
        mut bodies: Bodies,
        name: TokIx,
        names: impl Iterator<Item = (Span, GlobalId, Open)>,
        Ok(())
        Ok(())
        open
        open: &Open,
        open: Option<&Open>,
        out.append(&mut ast.definitions_named(&roots));
        out.append(&mut ast.unfolded_below(&roots));
        private: bool,
        private: bool,
        private: bool,
        ScopedKind::Data(d) => {
        ScopedKind::Function { name, clauses, .. } => {
        ScopedKind::Function { name, ty, .. } => (*name, vec![*ty]),
        ScopedKind::Mutual(members) => &members[..],
        ScopedKind::Mutual(members) => members.iter().filter_map(|m| of(m, m.private)).collect(),
        ScopedKind::Open {
        ScopedKind::Record(r) => {
        sealing: &Sealing,
        self.finds(
        self.finds(at, finding)
        self.goes_through(
        self.goes_through(names, open, user, found);
        self.goes_through(names.into_iter(), &open, first, &mut found);
        self.leaving_no_mark(|s| {
        self.opens(&mut all, more.iter().copied());
        self.opens(&mut open, named);
        self.shows_none_of_the_kind(g, private, (false, &mut found))?;
        Some((name, names.map(|it| it.1).collect()))
        true
        user: TokIx,
        user: TokIx,
        user: TokIx,
        while let Some(g) = todo.pop() {
        while let Some(g) = todo.pop() {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        });
        };
        };
        };
        };
        };
        };
        };
    ) -> SResult<()> {
    ) -> SResult<()> {
    ) -> SResult<()> {
    ) -> SResult<()> {
    ) -> Vec<ShownItem> {
    ) {
    ) {
    ) {
    // (a `where`-bound function's type is part of the body that it stands in; the definition's own type is not)
    // (the blocks are gone through by a loop: they nest as deep as a text likes)
    ///
    ///
    ///
    ///
    /// [`Self::private_definitions_in`] for `names`, each with its place and what is unfolded there. `for_all`: what the shown definition's line opens.
    /// `all`: for what is found.
    /// `bodies` has what its body names.
    /// `item` is no private name: an `unfold … in` opens it, and the shown definition's line does not
    /// `items`, each with the definition in whose body it stands, as a finding holds them.
    /// `open`, and what is unfolded wherever all of `more` are.
    /// `private`: the function is not marked `pub`; of a block each member says so for itself. The refusal stands at the first such name and lists them all, of one kind (private names, or `unfold … in`s); of a
    /// `unfoldable abbrev`, which has an `unfolding` line
    /// A definition is gone through with what is unfolded at all the places that lead to it, so the order of the names does not count. The last declared goes first: all
    /// a line counts as shut.
    /// and `user`. `open`: what is unfolded in that body.
    /// and other modules see that of every `pub` declaration. So only an `abbrev` with no `unfolding` line is allowed, whose body is then shown with it.
    /// block, those that count for the same `pub` member.
    /// fields; and the parameters of the `module _` blocks around the group. `private`: the group is not marked `pub`; of a block each member says so for itself.
    /// file counts only if it is among them.) An axiom of the file holds nothing shut: to name it on a line, or in an `unfold … in`, seals nothing.
    /// it is an `abbrev`
    /// it is an `axiom`: it has no body, so nothing unfolds it, whatever line names it, and it takes no `abbrev`
    /// it is held to the rule by itself: it is `pub`, and an `abbrev` or `unfoldable`
    /// It sees less than the file's own side does. The table is at hand only if a line or a path of this file names that
    /// it stands in a `mutual` block, which carries its marks and its line
    /// module. It does not tell an `abbrev` with no line from a definition that is marked `unfoldable`: a private one of the latter kind is allowed here. An `abbrev` with
    /// of those are gone through likewise, and those of what they name. What is found there stands at the name in `clauses` that led to it.
    /// Puts [`Self::open_where_these_are`] of `named` into `open`.
    /// Puts on `found` each place in the body that `clauses` are ([`named_in_the_body`]) that names a private definition which is not allowed there, with that definition
    /// Records what `sealing` says of each of `declared`: one function, or (`block`) the functions of a `mutual` block. Each comes with the token of its name, by which
    /// Refuses the arguments that `line` lists, which the `pub` name `name` passes on at `at`, if they name something private that no print can unfold.
    /// Refuses the group `g` if it is `pub` and its signature names something private that no print can unfold there. A signature is read with nothing unfolded,
    /// Refuses the group `g`, a function or a `mutual` block, if it is shown and its body, or what its line opens for other modules, names a private definition that is not allowed there.
    /// so of the row: it is not `pub`, and whoever is outside may not unfold it.
    /// table adds one read.
    /// that names it has then been gone through, but for the other functions of its block.
    /// the definition in whose body the private one stands, if that is not the shown body itself: a print unfolds it
    /// The definition that is declared at `user`, as a finding holds it. `block`: it stands in a `mutual` block.
    /// the definitions on its `unfolding` line, its own or its block's
    /// The definitions that are unfolded wherever all of `named` are: those, what unfolds with each of them, and so on.
    /// the name in the shown body: the definition's own, or that of the definition through which it is shown
    /// the other functions of that block, which unfold with it: a call of one is no global's name in `names`
    /// The refusal for `unfold … in`s of its own text is left with the group, since it turns on their types.
    /// the shown definition
    /// The signature: a definition's type; a data type's parameters, its type and its constructors' types; a record's parameters, its type and the types of its `pub`
    /// unfold it.
    /// What a print unfolds for an outsider is shown with the body: an `abbrev` of the file that the body names, and a definition that is unfolded there (if it is `pub`, by the line). So the bodies
    /// What is asked of the table is written down by the row's spelling, which the text's own name for `g` has usually asked for already. A name that came by another
    /// what its body names, each with what the `unfold … in`s around the name open ([`named_in_the_body`])
    /// What of this file would be refused next, and so on, if `items` were unfolded beside `open`, or with no `open` were marked `pub`. It stops past [`MOST_FURTHER`].
    /// what the `unfold … in`s in its body open
    /// what unfolds wherever it does: the definitions on its `unfolding` line, and the other functions of its `mutual` block
    /// Whether `g` is a private data type, record or constructor of the file, or the projection function of a private field. It has no body, so no print can
    /// Whether `g` is a private definition of a module above this one, whose private names this file sees, and stays shut for other modules. That module's table says
    /// Whether `g` unfolds where `open` is unfolded: it is among those, or it is an `abbrev` of the file and all that its line names does. (A definition of another
    Abbreviation,
    abbreviation: bool,
    at: Span,
    axiom: bool,
    Both,
    Bundle,
    by_an_unfold: bool,
    fn further(
    fn goes_through(
    fn is_private_above_and_shut(&self, g: GlobalId) -> bool {
    fn is_private_and_has_no_body(&self, g: GlobalId) -> bool {
    fn open_where_these_are(&self, named: impl Iterator<Item = GlobalId>) -> Set<GlobalId> {
    fn opens(&self, open: &mut Set<GlobalId>, named: impl Iterator<Item = GlobalId>) {
    fn private_definitions_in(
    fn shown_definition(&self, user: TokIx, how: Shown, block: bool) -> Box<ShownDefinition> {
    fn shown_items(&self, items: &[(GlobalId, Option<GlobalId>)]) -> Vec<ShownItem> {
    fn shows_none_of_the_kind(
    fn unfolds_where(&self, g: GlobalId, open: &Set<GlobalId>) -> bool {
    fn with(&self, open: &Open, more: &[GlobalId]) -> Open {
    in_a_block: bool,
    item: GlobalId,
    let (name, mut roots) = match &m.kind {
    let members = match &g.kind {
    let members = members.iter().filter(|m| private || m.private);
    let mut out = Vec::new();
    let mut out = Vec::new();
    let mut todo: Vec<(&Ast, &[Clause], Option<TmRef>)> = vec![(ast, clauses, None)];
    let mut todo: Vec<(&Ast, &[Clause], Option<TmRef>)> = vec![(ast, clauses, None)];
    let named = |m: &Scoped| {
    let of = |binders: &[Binder]| binders.iter().map(|b| b.ty).collect::<Vec<TmRef>>();
    let of = |m: &Scoped, private: bool| match &m.kind {
    line: Vec<GlobalId>,
    match &g.kind {
    members.filter_map(named).collect()
    names: Vec<(GlobalId, Vec<GlobalId>)>,
    out
    out
    pub(super) fn arguments_show_nothing_private(
    pub(super) fn note_definitions(
    pub(super) fn shows_no_private_definition(
    pub(super) fn signature_shows_nothing_private(
    roots.extend(m.modules.iter().flat_map(|(_, binders, _)| of(binders)));
    shown: bool,
    siblings: Vec<GlobalId>,
    Some((name, roots))
    through: Option<GlobalId>,
    Unfoldable,
    unfolds: Vec<GlobalId>,
    user: TokIx,
    while let Some((ast, clauses, ty)) = todo.pop() {
    while let Some((ast, clauses, ty)) = todo.pop() {
    with_it: Vec<GlobalId>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
    };
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!   `unfoldable pub` one opens for other modules.
//! - a private data type, record, constructor or axiom of the file has no body, so it is never allowed.
//! - an `abbrev` with an `unfolding` line of its own unfolds only where what that line names does, and an `unfold g in e` needs `g` on the line, unless it is a field whose type has one element at most.
//! - the signature of every `pub` declaration is held to it, with nothing unfolded ([`Scoper::signature_shows_nothing_private`]).
//! - what unfolds in a shown body is shown with it, so its own body is held to the rule too ([`Scoper::goes_through`]). So is a `pub` definition that the line of an
//! `unfoldable`. In the body of a shown definition, its `where` blocks included, a private definition, of the file or of a module above it, is allowed only if it
//! an abbrev), in which case it will be unfolded by the printer in any context where it is not visible. Its goal is that whatever antt prints in a
//! as a whole. Its body is held to the rule.) Of a definition of another file only its own name counts: what its line or its block unfolds with it is not known here.
//! Four rules widen it:
//! module can be written there: a body that other modules can come to see names nothing that they cannot name, unless a print can unfold it for them.
//! name one function of a `mutual` block is to name them all. (To name a private function of the shown definition's own block is allowed: the block unfolds
//! The rule: a private definition cannot show up in a public unfoldable definition (or abbrev) unless it is unfolded there (or is
//! This file holds the refusal. A definition is SHOWN if it is `pub` and other modules can unfold it: it is an `abbrev`, or it is marked
//! unfolds there: it is an `abbrev`; or it is named on the shown definition's `unfolding` line, on the line of a definition that is named there, and so on. To
//! What a definition shows to other modules, and what it may not show them.
/// [`Bodies`] of the group `g`; `private`: a function that is no member of a block is not marked `pub`.
/// A private definition that a shown body may not name.
/// Every name that an `unfold … in` opens in the body that `clauses` are, `where` blocks included, with its place ([`Ast::unfolded_below`]).
/// Every place in the bodies of `clauses`, and in the types and bodies of the functions in their `where` blocks, that names a global ([`Ast::definitions_named`]).
/// How other modules can come to see a definition's body: the marks on it, or on its `mutual` block.
/// The definitions that are unfolded at a place.
/// The name of a declaration, and the terms that other modules see of it if it is `pub`.
/// What a group's functions name in their bodies, each function by the token of its name ([`Scoper::note_definitions`]).
/// What the rule needs to know of a definition that the file has declared ([`Scoper::definitions`]).
/// What the signatures of the group's private declarations name, each by the token of its name.
enum Shown {
fn named_in_the_body(ast: &Ast, clauses: &[Clause]) -> Vec<(Span, GlobalId, Vec<GlobalId>)> {
fn signature_of(m: &Scoped) -> Option<(TokIx, Vec<TmRef>)> {
fn unfolded_in_the_body(ast: &Ast, clauses: &[Clause]) -> Vec<(Span, GlobalId)> {
impl Scoper<'_, '_> {
pub(super) fn bodies_of(g: &Scoped, private: bool) -> Bodies {
pub(super) fn signatures_of(g: &Scoped, private: bool) -> Vec<(TokIx, Vec<GlobalId>)> {
pub(super) struct Declared {
pub(super) type Bodies = Vec<(TokIx, bool, Vec<(GlobalId, Vec<GlobalId>)>, Vec<GlobalId>)>;
struct Found {
type Open = Arc<Set<GlobalId>>;
use crate::hash::Map;
use crate::matter::scope::{Finding, MOST_FURTHER, MarksThatShow, ShownDefinition, ShownItem};
use super::*;
}
}
}
}
}
}
}
}
}
