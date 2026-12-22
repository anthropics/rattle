




















































































































































































































































                            .characters()
                            .into()
                            args.extend(pats);
                            args.extend(pats);
                            fixity: r.field_fixities[k],
                            heads.push(con);
                            index: k as u32,
                            opened: r.opened(k),
                            public: r.field_public[k],
                            record,
                        declare(*field, kind);
                        declare(*name, GlobalKind::Def);
                        declare(name, GlobalKind::Con { sort });
                        for Case { con, pats, .. } in cases {
                        if let ClauseLhs::Patterns { pats, .. } = lhs {
                        let kind = GlobalKind::Field {
                        name: s.named_at(tok),
                        op: Head::Con(cs), ..
                        out.push((of, *tactic, shut, *name_at));
                        tactic, name_at, ..
                        todo.extend(where_);
                        Unmarked::of(tk.text(t).trim_start_matches('?'))
                        }
                        }
                        };
                    $binds(*h, BoundBy::Hypothesis);
                    $binds(*x, BoundBy::Field);
                    && (self.in_a_named_block() || self.frames[FILE].names.contains_key(name)) =>
                    && atoms::atoms(&leaf.name).any(|part| parts.contains(part)))
                    .any(|l| l.name.as_deref() == Some(name)))
                    .iter()
                    .map(|row| (row.spelling.characters(), None)),
                    .rev()
                    .take_while(|l| l.module_param)
                    _ => {}
                    ArgPat::Explicit(p) | ArgPat::Named(_, p) => todo.push(p),
                    ArgPat::Named(x, Pat::Var(y)) if x.tok == *y => $binds(*y, BoundBy::Pun),
                    args.extend(pats);
                    at.start as usize + off + part.len(),
                    at.start as usize + off,
                    crate::matter::scope::Finding::DeclaredAlreadyInThisGroup {
                    declare(*name, GlobalKind::Set);
                    declare(*name, group.sealing.kind());
                    false => fixity::Declarable::Import,
                    for &name in d.cons.iter().flat_map(|c| &c.names) {
                    for (k, (field, _)) in r.fields.iter().enumerate() {
                    for Clause { lhs, where_, .. } in clauses {
                    group.ast.children(t, &mut terms);
                    heads.push(con);
                    holes.push((group.ast.span(node), name));
                    if let Some(name) = defines {
                    if let Tm::Tactic {
                    let name = name.map(|t| {
                    let record = declare(r.name, GlobalKind::Record);
                    let sort = declare(d.name, GlobalKind::Sort);
                    members.extend(g.declared_names());
                    name: s.named_at(tok),
                    name: s.named_at(tok),
                    name: s.named_at(tok),
                    name: s.named_at(tok),
                    name: Self::as_it_is_kept(name),
                    op: Head::Where(f), ..
                    Tm::Elim { cases, .. } => {
                    Tm::Head(Head::Con(cs))
                    to_follow.push(j);
                    todo.extend(clauses.iter().flat_map(|c| c.where_.iter()))
                    todo.extend(clauses.iter().flat_map(|c| c.where_.iter()))
                    true => fixity::Declarable::Opened,
                    TuplePat::Anon(_) => {}
                    TuplePat::Name(x) => binds(*x, by),
                    TuplePat::Tuple(ps) | TuplePat::Record(_, ps) => parts.push((ps, by)),
                    used[j] = true;
                    {
                    | Tm::OpApp {
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    } = group.ast.get(t)
                    } if cs.len() > 1 => found.push(cs),
                    });
                 may pass on one build and not another)",
                 of this build of the checker, not a judgment about the input; inputs close to it \
                 the checker runs with — it is nested deeper than the reader can follow (a limit \
                "deep nesting: resolving the names in this needs more than the {} MiB of stack \
                $definitions.push(*g);
                $passes(&*tm);
                && at_hand.insert(&leaf.module);
                && self.locals[..frame.locals_base]
                && table.as_ref().is_ok_and(|table| has_it(table))
                (self.module_rows().filter(|row| row.public))
                ),
                ..
                ..
                ..Import::lent_as(spelling.to_string(), *g, fixity)
                .any(|l| *l == Unmarked::of(name))
                .chain(&self.made_rows)
                .chain(d.cons.iter().flat_map(|c| c.names.iter().copied()))
                .chain(r.fields.iter().map(|(n, _)| *n))
                .chain(taken.flat_map(|it| self.asked.named(it, PARAMETERS)))
                .cloned(),
                .collect(),
                .collect(),
                .count();
                .data_type_of(i.global)
                .filter(|p| !(as_con && p.kind == ResKind::Con))
                .filter(|v| !matches!(*v.it, Visible::Ambiguous(_)));
                .iter()
                .map_or("", |sort| said.name(sort));
                .or_else(|| self.frames.means_past(name, true))
                .read_as_libraries
                .unwrap_or(self.levels_of_the_module_line().len() as u32),
                // (for this module and those below it; [`ModuleExports::sealed`] has the rest)
                // (its members' names come with the members)
                _ => (it, of, true),
                _ => members.extend(g.declared_names()),
                _ => None,
                _ => None,
                _ => Set::default(),
                _ => {}
                continue;
                crate::matter::scope::Finding::DeclaredAlreadyInThisBlock {
                crate::matter::scope::Finding::DeclaredAlreadyInThisBlock {
                crate::matter::scope::Finding::DeclaredAlreadyInThisGroup {
                crate::matter::scope::Finding::NameBeginsSyntax {
                crate::matter::scope::Finding::RedeclaresAParameterOfTheModule {
                false => at,
                false => fixity::Declarable::RefusedOpen,
                false => self.homes.get(&file).cloned().unwrap_or_default(),
                file: self.file,
                fixity::Declarable::Opened
                format!("`{name}` is the first name of a `use` line of this file, where it means the library `{name}`. A declaration is nearer than a library, so this one would cover it: begin that line's path with `package.{name}`, or give this another name"),
                found.push(PatternVariable { at, name, by });
                if !used[j] && *name == Unmarked::of(&leaf.name) {
                if let Tm::Head(Head::Hole { name, .. }) = group.ast.get(node) {
                if shares
                items.insert(*g);
                LamBinder::Tuple(ps)
                let (at, name) = (tk.span(x), tk.bare(x).to_string());
                let listed = opened.listed_at(self.toks, self.file);
                let mut terms = vec![root];
                let opened = &self.opened[*k as usize];
                let shared = (self.frames.constructors(name)).filter(|_| p.kind == ResKind::Con);
                let shut = is_abstract && (inside || bodies.contains(&root));
                levels: Some(levels),
                made_by,
                match arg {
                match p {
                match Scoper::came_late(self.frames, it.at, self.name(op)) {
                match tm {
                name,
                name: Self::as_it_is_kept(name),
                None
                None
                None => break,
                None => self.native_child_of_the_file(file),
                note: Note::ATailReachesAsFarRightAsItCan
                opened.field.map(item).or(listed).into_iter().collect()
                other.items.contains(g) && (other.unfolds || !leaf.unfolds) && written(other)
                panic!("antt's list of operators in scope offered `{name}` here, but no local, declaration or import binds it, or its imports are ambiguous")
                pat: LetPat::Tuple(ps) | LetPat::Record(_, ps),
                public: !self.private_globals.contains(g),
                r.item,
                r.occurrence.end,
                r.occurrence.start,
                r.site.file.0,
                r.site.span.end,
                r.site.span.start,
                return self.finds_cold(self.span(tok), |s| {
                roots.extend(clauses.iter().map(|c| c.body).chain([*ty]));
                roots.extend(d.cons.iter().map(|c| c.ty).chain([d.ty]));
                roots.extend(r.fields.iter().map(|f| f.1).chain([r.ty]));
                roots.extend(types(&d.params));
                roots.extend(types(&r.params));
                roots.push(*t);
                ScopedKind::Data(_)
                ScopedKind::Data(d) => {
                ScopedKind::Function { clauses, .. } => clauses.iter().map(|c| c.body).collect(),
                ScopedKind::Function { clauses, .. } => {
                ScopedKind::Function { clauses, .. } => {
                ScopedKind::Function { clauses, .. } => {
                ScopedKind::Function { name, .. } => {
                ScopedKind::Mutual(_) if !inside => (it, it, false),
                ScopedKind::Mutual(members) => todo.extend(members),
                ScopedKind::Mutual(members) => todo.extend(members.iter().rev()),
                ScopedKind::Mutual(ms) => todo.extend(ms.iter()),
                ScopedKind::Mutual(ms) => todo.extend(ms.iter()),
                ScopedKind::Open { defines, .. } => {
                ScopedKind::Open { names, .. } => opened.extend(names.iter().map(|n| n.name)),
                ScopedKind::Record(r) => {
                ScopedKind::Ruleset { name, .. } => {
                self.frames.fixity_of(&shared?, name)
                self.frames.sorts.insert(g, sort);
                self.least_of.insert(module, name.to_string());
                self.span(tok),
                self.span(tok),
                self.stack.bytes() >> 20
                Some((_, its)) => Some(its.as_ref().ok()?.module.as_str()),
                Some(MadeARow::APubUseLinePassesOnAConstructor)
                Some(MadeARow::AUseLineBringsAModuleUnderIt)
                Some(Pat::Anon(_)) => {}
                Some(Pat::Con { con, pats, .. }) => {
                Some(Pat::Hyp(x, h)) => {
                Some(Pat::Tuple(parts) | Pat::Record(.., parts)) => todo.extend(parts),
                Some(Pat::Var(x)) => $binds(*x, BoundBy::Match),
                span,
                Tm::Head(Head::Where(f))
                true => fixity::Declarable::OpenNotTold,
                true => Span::new(
                true => String::new(),
                used.extend(leaf.items.iter().copied());
                Visible::Cons(cs) => cs,
                Visible::Cons(vec![g])
                Visible::Global(g) => std::slice::from_ref(g),
                Visible::Where(_) | Visible::Ambiguous(_) | Visible::Opened(_) => continue,
                while let Some(t) = terms.pop() {
                | LamBinder::Annotated { parts: ps, .. } => Some((ps, BoundBy::Lambda)),
                | LamBinder::Record(_, ps)
                | ScopedKind::Open { .. }
                | ScopedKind::Record(_)
                | ScopedKind::Ruleset { .. } => {}
                | Tm::OpApp {
                || (atoms::has_a_hole(&leaf.name)
                || (leaf.brought.is_some() && passed_on.contains(&(leaf.name.as_str(), None)))
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } => Some(*f),
                });
            #[cfg(test)]
            #[cfg(test)]
            #[cfg(test)]
            && !self.given_children.is_empty()
            && (self.frames.means(name)).is_some_and(|it| matches!(*it.it, Visible::Cons(_)));
            && (self.keeps_its_imports || !self.is_a_plugins())
            && (self.pending.named(name)).any(|p| !(as_con && p.kind == ResKind::Con))
            && self
            && was.module != module
            (
            (i.spelling.clone(), !own, id, home, of.to_string(), name)
            (leaf.items.iter()).any(|g| passed_on.contains(&(leaf.name.as_str(), Some(*g))))
            (self.leaves.iter()).any(|other| {
            (self.rows_of(FILE).filter(|row| !shared(row)))
            )
            )
            )
            ));
            );
            *of_the_module.entry(&leaf.module).or_default() += 1;
            *used |= self.asked.stepped_into.borrow().contains(&leaf.module)
            ..crate::message::ImportRefused::new(path.characters(), here, why)
            ..Sealing::default()
            .any(|l| l.module_param && l.name.as_deref() == Some(name))
            .as_ref()
            .chain(
            .chain(&self.frames[scope].lines.used_modules)
            .chain(own.filter(move |it| it.public || !file))
            .chain(own.into_iter().flat_map(|l| l.names.iter().copied()))
            .chain(self.qualified_where(|it| it.has_part(part)))
            .characters()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect();
            .collect();
            .collect();
            .collect();
            .expect("a node is read inside a group")
            .filter(|_| in_force)
            .filter(|g| !self.unfoldable_globals.contains(g))
            .filter(|g| said.has_members(*g))
            .filter(|g| self.globals.file_of(*g) == self.file)
            .filter(|row| row.public)
            .into(),
            .iter()
            .iter()
            .locals
            .lookup_among(name, self.watermark.get() as usize)
            .map(crate::names::NameRef::of_name_tok)
            .map(|child| Unmarked::of(child).kept()))
            .map(|it| &*it.0.module)
            .map(|row| (row.spelling.as_str(), Some(row.global)))
            .map(|row| (row.spelling.clone(), row.global))
            .map(|row| (row.spelling.to_string(), row.table.module.clone()))
            .raw_ast_ref()
            .to_string()
            // (a nearer module may have the name: then the use is refused)
            // (the part itself, where the name is written at `at` as it is spelled)
            // (what keeps constructors from sharing the name)
            // (what the `*` of a record's line brings takes no fixity line there)
            // `mutual` made the group's names pending up front: one entry is this declaration's own
            // a local operator is its binder's id: valid wherever the use stands
            _ => &[],
            _ => None,
            _ => None,
            _ => None,
            _ => self,
            _ => Visible::Global(g),
            _ => Visible::Global(g),
            _ => {}
            _ if let Some(it) = opened.filter(|it| it.untyped) => match it.of_a_clause {
            _ if opened && f.block.is_some() && frame.block.is_none() => false,
            _ if opened.is_some_and(|it| !it.came_by_a_star(self.toks)) => {
            a_name(k) || (self.index.with_part(part, self.watermark.get())).any(|other| other != op)
            a_plugin_was_at_fault: false,
            a_star_was_told: false,
            a_word_left_behind: None,
            a_word_with_no_numeral: None,
            absent: Vec::new(),
            added,
            Added::NotedByTheScopeChecker {
            anothers_option: None,
            around: Vec::new(),
            as_con && plain && matches!(f.lines.imports.denotes(name), Some(Visible::Cons(_)))
            aside: Vec::new(),
            asked.insert(AskedOutside::SomeGiven);
            asked: Asked::default(),
            asked_outside: Default::default(),
            at,
            at: self.at,
            at: word.at,
            at_a_limit: false,
            available: Arc::new(LoadedModules::default()),
            behind: Default::default(),
            behind_a_block: Default::default(),
            behind_package: Vec::new(),
            beside_a_child: Vec::new(),
            block_in: 0,
            blocks_unfold: Default::default(),
            bound: Default::default(),
            bound_in_the_file: Default::default(),
            bounds_read: Default::default(),
            brings_nothing: false,
            brought: Vec::new(),
            builder: crate::build::Builder::alone(antt_terms::StackBudget::UNLIMITED),
            calls_read: 0,
            came_by_a_private_row: Default::default(),
            children: Vec::new(),
            children_named: Default::default(),
            children_passed_by: Vec::new(),
            clippy::disallowed_methods,
            clippy::disallowed_methods,
            clippy::disallowed_methods,
            clippy::disallowed_methods,
            covered_by_the_walk: Default::default(),
            covered_on_the_way: Default::default(),
            cst,
            declarable,
            declared_again: std::cell::Cell::new(None),
            definitions: Default::default(),
            empty_groups: Vec::new(),
            empty_groups_refused: Vec::new(),
            errors: Vec::new(),
            false => Came::Asked,
            false => f.lines.bring(name),
            file,
            file: self.file,
            file: self.file,
            fixity: self.fixity_of(op, &winner),
            fixity::PatElem::Hole => None,
            fixity::PatElem::Part(part) => Some(part),
            for (j, leaf) in self.leaves.iter().enumerate() {
            for arg in args.drain(..) {
            for node in (0..group.ast.len() as u32).map(TmRef) {
            for p in ps {
            for root in group.roots() {
            for tm in ast.$terms() {
            frame: self.frames.len() - 1,
            frames: Frames::default(),
            free_names: None,
            from_private_rows: Vec::new(),
            further
            given_children: Vec::new(),
            GlobalKind::Con { .. } => ResKind::Con,
            GlobalKind::Con { .. } => Visible::Cons(vec![g]),
            GlobalKind::Con { sort } => Some(sort),
            GlobalKind::Con { sort } => {
            GlobalKind::Def => ResKind::Def,
            GlobalKind::Field { .. } => ResKind::Field,
            GlobalKind::Lifted => ResKind::Lifted,
            GlobalKind::Record => ResKind::Record,
            GlobalKind::Set | GlobalKind::Bundle => ResKind::Ruleset,
            GlobalKind::Sort => ResKind::Sort,
            GlobalKind::Tactic(..) => ResKind::Tactic,
            globals: Looked::new(globals),
            globs: Vec::new(),
            globs_read: Vec::new(),
            group.set_instances_told(above.chain(self.instances_told(u32::MAX)).collect());
            group.set_opened(self.opened_here());
            group: None,
            handed: Vec::new(),
            head,
            head_of_a_line: None,
            header_told: true,
            HeaderWarning::Covered(_) => "CoveredName",
            HeaderWarning::Covered(c) => c.at,
            heads: Default::default(),
            held_as: None,
            hidden: Default::default(),
            hidden: Hiddens::default(),
            homes: Default::default(),
            identity: String::new(),
            if atoms::atoms(&leaf.name).any(|part| parts.contains(part)) {
            if others > 1 || (others == 1 && as_con) {
            if tk.tokens().kind(x) != TokKind::Rw(crate::token::Rw::Underscore) {
            if_unused: Vec::new(),
            in_a_do_block: false,
            in_a_probe: false,
            in_force: Default::default(),
            in_hand: Default::default(),
            in_mutual: false,
            in_private: false,
            in_the_body: false,
            in_unfoldable: false,
            instances_above: Vec::new(),
            it => it,
            item,
            item: Some(g),
            keeps_its_imports: false,
            kind,
            kind,
            kind: ScopeErrorKind::Internal,
            kind: ScopeErrorKind::ResourceLimit,
            kind: ScopeErrorKind::Scope,
            known: None,
            labels_before_as: Vec::new(),
            last_listed: None,
            LeadsTo::from(Site {
            leaf_brought: (false, false),
            leaves: Vec::new(),
            leaves_by_name: Default::default(),
            left_sides: Vec::new(),
            lent_levels: &[],
            let above = self.instances_above.iter().filter(open).cloned();
            let asked = AskedOutside::Below(whole.into(), below.clone().map(|it| it.0));
            let asked = AskedOutside::Covered(whole.into(), covered);
            let asked = AskedOutside::Means(path.to_string(), self.mounts.meant(path));
            let bodies: Set<TmRef> = match &group.kind {
            let file = self.globals.file_of(i.global);
            let fixity = (self.frames).fixity(self.frames.holder(at, spelling), spelling);
            let further = upto < at.end;
            let globals = match v {
            let home = match own {
            let id = if own { i.global.0 } else { 0 };
            let its = (self.available).least(|_, t| t.as_ref().is_ok_and(|t| t.file == file));
            let name = crate::names::shown(&name);
            let name = said.name(i.global).to_string();
            let of = said
            let open = |it: &&InstanceTold| (it.0 as usize) < self.modules.len();
            let others = (self.pending.named(name))
            let own = file == self.file;
            let part_at = match at.holds_in(self.src) && at.text(self.src) == name {
            let plain = !f.lines.hide.iter().any(|it| it == name);
            let Some(name) = &self.leaves[k].through else {
            let v = (self.frames.means(name))
            level_places: TextMap::default(),
            levels,
            levels: Vec::new(),
            libraries: None,
            lift_from: (0, 0),
            lifts: Vec::new(),
            lines: Default::default(),
            lines_of: HEADER,
            locals: Locals::default(),
            made_rows: Vec::new(),
            marked: Default::default(),
            marked_here: Default::default(),
            match &g.kind {
            match &g.kind {
            match &group.kind {
            match its {
            match kind {
            match todo.pop() {
            may_lift: false,
            may_unfold: Set::new(),
            members_known: Default::default(),
            mentioned: None,
            message: crate::elab::error::blaming_antt(what).into(),
            message: format!(
            message: msg.into(),
            missed: Vec::new(),
            mod_lines: None,
            mod_lines_for_the_leaves: None,
            module,
            module.starts_with(crate::session::NATIVE_MODULE_PREFIX)
            module_name: None,
            modules: ModuleRows::new(modules),
            modules: Vec::new(),
            modules_begun: Vec::new(),
            mounts: Default::default(),
            mounts: self.mounts.clone(),
            name: self.name.last(),
            name: self.text(tok).to_string(),
            name: Unmarked::of(word.text),
            named.extend(group.ast.terms().filter_map(|tm| match tm {
            named: Default::default(),
            names,
            names,
            names.contains(&leaf.name)
            names_alone: Vec::new(),
            names_may_be_lent: None,
            names_of_refused_leaves: Vec::new(),
            namespaces,
            next_module: 0,
            no_module_has: Default::default(),
            None => self.fixity_of(op, &self.winner(op)),
            None => self.least_of.remove(module),
            None => Vec::from_iter(names.sorted().map(|it| (&**it.0, it.1))),
            None => {
            not_at_hand: Vec::new(),
            noted_by_a_telescope: Vec::new(),
            occurrence,
            offering_an_open: false,
            opaque: self.abbreviation.is_none(),
            opened: Vec::new(),
            opened_alone: Vec::new(),
            opened_names: Set::new(),
            opened_values: Set::new(),
            opens_in_a_clause: Default::default(),
            operator_parts: Vec::new(),
            ops: OpIndex::default(),
            ops_read: 0,
            ops_walked: 0,
            ops_walked_in_all: 0,
            ops_walks: 0,
            out.extend(globals.iter().map(|g| Import {
            owed: true.into(),
            parameters_of: Default::default(),
            passed_by: Vec::new(),
            passed_over: false,
            passes_unknown_members: false,
            PatHead::Con(_) | PatHead::Sibling(_) | PatHead::As(..) | PatHead::Rest => None,
            PatHead::Con(cs) if cs.len() > 1 => Some(cs),
            PatHead::Def(g) => {
            pattern: self.pattern.is_some(),
            pattern_mode: false,
            patterns_read: Vec::new(),
            pending: Pendings::default(),
            places_compared: Default::default(),
            plugins: crate::plugin::Plugins::default(),
            private_globals: Set::new(),
            private_links: Vec::new(),
            qualified: Default::default(),
            reach: Default::default(),
            read.extend(group.ast.read_by_antt().into_iter().flatten());
            read_as_libraries: Vec::new(),
            read_once: false,
            reads_on: false,
            reason = "the comment above says where the ids came from"
            reason = "the comment above says where the ids came from"
            reason = "the ids are of rows that the header's lines asked a table for"
            reason = "where a name was declared, for an editor alone"
            rebound: Vec::new(),
            refusals_passed: Vec::new(),
            refused_a_grouping: false,
            refused_a_line: false,
            refused_leaves: Vec::new(),
            resolutions: Vec::new(),
            return Err(a_declaration_wants_a_name_that_is_a_row(
            return Err(self.too_deep(span));
            return it.info.clone();
            return it.sites.clone();
            return None;
            return Ok(());
            return Ok(());
            return self.err(
            return self.err(part_at, crate::token::bad_part_message(name, part, &what));
            return self.finds_cold(at, |_| crate::matter::scope::Finding::NotAUsableName {
            return self.finds_cold(self.span(tok), |_| {
            return self.finds_cold(self.span(tok), |s| {
            return self.finds_cold(self.span(tok), |s| {
            return self.finds_cold(self.span(tok), |s| {
            return self.finds_cold(self.span(tok), |s| {
            return Vec::new();
            return;
            s.frames.push(Frame::default(), &mut s.ops);
            ScopedKind::Data(_)
            ScopedKind::Data(_)
            ScopedKind::Data(d) => std::iter::once(d.name)
            ScopedKind::Data(d) => {
            ScopedKind::Function { clauses, .. } => (clauses, &[]),
            ScopedKind::Function { clauses, .. } => (clauses, &mut []),
            ScopedKind::Function { name, .. } => vec![*name],
            ScopedKind::Function { ty, clauses, .. } => {
            ScopedKind::Mutual(_) => {}
            ScopedKind::Mutual(members) => (&[], members),
            ScopedKind::Mutual(members) => (&mut [], members),
            ScopedKind::Mutual(members) => members.first().unwrap_or(self),
            ScopedKind::Mutual(ms) => ms.iter().flat_map(Scoped::declared_names).collect(),
            ScopedKind::Open { defines, .. } => defines.iter().copied().collect(),
            ScopedKind::Open { openee: t, .. } | ScopedKind::Ruleset { list: t, .. } => {
            ScopedKind::Record(r) => std::iter::once(r.name)
            ScopedKind::Record(r) => {
            ScopedKind::Ruleset { name, .. } => vec![*name],
            sealed,
            self.asked.names_an_item_of(home, at);
            self.asked_outside.borrow_mut().insert(asked);
            self.asked_outside.borrow_mut().insert(asked);
            self.asked_outside.borrow_mut().insert(asked);
            self.declared_again.set(Some(tok));
            self.in_force = Default::default();
            self.lost_a_name(&was.module);
            self.lost_a_name(&was.module);
            self.modules.iter().collect()
            self.parts.entry(part.into()).or_insert(last);
            self.uses.parts.borrow_mut().insert(part.to_string());
            self.uses.spellings.borrow_mut().insert(name.to_string());
            self.uses_the_spelling(name);
            self.uses_what_is_visible(v);
            shares_names: false,
            signatures: Vec::new(),
            site,
            site: self.globals.get(g).site,
            skip_fresh: false,
            Some((least, _)) => self.least_of.insert(module.to_string(), least.clone()),
            Some(_) => {}
            Some(_) if shares && self.module_rows().any(a_module) => {
            Some(_) if shares && self.rows().any(|it| it.public && it.spelling == name) => {
            Some(cst::Decl::Module {
            Some(it) => it.info.fixity,
            Some(it) => Vec::from_iter(names.get(it).map(|v| (it, v))),
            Some(least) if name < least.as_str() => *least = name.to_string(),
            Some(MadeARow::ANamedBlock) if !as_con => None,
            Some(MadeARow::AUseLineBringsIt)
            span,
            span,
            span,
            span,
            src,
            stack,
            stated: Default::default(),
            sticks: None,
            stopped_at_one_of_two: Default::default(),
            syntax: Vec::new(),
            syntax: Vec::new(),
            tactics_refused: Vec::new(),
            taken_at: Passes::default(),
            taken_from: Default::default(),
            takes: (self.levels_of_another())
            Tm::Lam(binders, _) => parts.extend(binders.iter().filter_map(|b| match b {
            Tm::Let {
            todo.extend(group.below());
            todo.extend(group.below());
            todo.extend(group.below());
            todo.extend(group.below().map(|it| match group.kind {
            tok,
            toks,
            true => Came::Unasked,
            true => f.lines.imports.denotes(name).is_some(),
            unfoldable: self.unfoldable.is_some(),
            unfoldable_globals: Set::new(),
            unfolding,
            upto = upto.max(at.end);
            use_at_fault: None,
            uses: Uses::default(),
            uses_at_work: 0,
            uses_met: 0,
            Vec::new()
            views: Default::default(),
            Visible::Ambiguous(_) => unreachable!("an ambiguous spelling has no operator form"),
            Visible::Ambiguous(_) => unreachable!("an ambiguous spelling has no operator form"),
            Visible::Cons(cs) => cs.iter().map(|c| item(*c)).collect(),
            Visible::Cons(cs) => Head::Con(cs.clone()),
            Visible::Cons(gs) | Visible::Ambiguous(gs) => items.extend(gs.iter().copied()),
            Visible::Global(g) => Head::Global(*g, self.frames.passes(self.name(op), *g)),
            Visible::Global(g) => looks.as_its_table_says().has_members(g).then_some(g),
            Visible::Global(g) => vec![item(*g)],
            Visible::Global(g) => {
            Visible::Global(g) if it.own => looks.is_namespace(g).then_some(g),
            Visible::Opened(k) => Head::Opened { k: *k },
            Visible::Opened(k) => {
            Visible::Where(_) | Visible::Opened(_) => {}
            Visible::Where(t) => Head::Where(*t),
            Visible::Where(t) => vec![site(self.toks.span(*t))],
            waiting_lines: Vec::new(),
            waits_on: None,
            went_on: false,
            whole: cst,
            whole: true,
            Winner::Block(it) => self.frames.fixity_of(it, name),
            Winner::Block(it) if !it.own => {
            Winner::Block(v) => of_visible(&v.it),
            Winner::Block(v) => of_visible(&v.it),
            Winner::Block(v) if let Visible::Opened(k) = *v.it => Some(&self.opened[k as usize]),
            Winner::Block(v.unwrap_or_else(|| {
            Winner::Local(..) => fixity::Declarable::RecordBody,
            Winner::Local(..) => None,
            Winner::Local(_, l) => Head::Local(l.var.id()),
            Winner::Local(_, l) => vec![site(l.site)],
            Winner::Local(_, l) if !l.op_fixity => fixity::Declarable::Nowhere,
            Winner::Local(_, l) if l.module_param => fixity::Declarable::ModuleBlock,
            Winner::Local(slot, l)
            Winner::Local(slot, l) if l.op_fixity => self.frames.local_fixity(name, *slot),
            Winner::Pending(_) | Winner::Block(..) => fixity::Declarable::Declaration,
            Winner::Pending(p)
            Winner::Pending(p) => Head::Sibling(p.tok),
            Winner::Pending(p) => self.frames.fixity(p.frame, name).or_else(|| {
            Winner::Pending(p) => vec![site(self.toks.span(p.tok))],
            {
            | ScopedKind::Open { .. }
            | ScopedKind::Open { .. }
            | ScopedKind::Record(_)
            | ScopedKind::Record(_)
            | ScopedKind::Ruleset { .. } => (&[], &[]),
            | ScopedKind::Ruleset { .. } => (&mut [], &mut []),
            |k: &u32| (self.levels.get(*k as usize)).is_some_and(|t| self.text(*t) == name);
            |leaf: &HeaderLeaf| leaf.counts || self.has_used(leaf, &items) || passed_on(leaf);
            || !self.given_children.is_empty()
            || !self.globs_read.is_empty()
            || (frame.module.is_some()
            || (leaf.brought.as_ref()).is_some_and(|module| stepped_into.contains(module))
            || (stepped_into.contains(&leaf.module) && self.is_a_plugins())
            || leaf.items.iter().any(|g| said.is_an_instance(*g))
            || of_a_plugin
            || self.a_star_was_told && self.uses.unread.get()
            || self.frames.join_a_table() && self.frames.beside().any(|f| brings(f) && !shares(f))
            || self.qualified.iter().any(|it| it.has_part(text))
            || self.refused_a_line
            || self.uses.unread.get()
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => parts.push((ps, BoundBy::Let)),
            })
            })
            }) => &levels.names,
            }))
            })),
            }));
            }));
            }));
            }),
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
        !written(leaf) && leaf.items.iter().all(instead)
        "write `{name} ← {}` as a statement before the one that holds the action (the actions to its left first), and `{name}` in the action's place",
        #[expect(
        #[expect(
        #[expect(
        #[expect(
        $s.group
        $s.group.as_mut().expect("a node is made inside a group")
        &mut self,
        &self,
        &self,
        &self.frames[HEADER].lines
        &self.frames[self.lines_of].lines
        (clauses.iter_mut().flat_map(|c| &mut c.where_)).chain(members)
        (leaf.items.iter().any(|g| used.contains(g)) && !self.is_a_spare_name(leaf))
        (parts.enumerate()).all(|(k, part)| {
        (self.frames.lines_mut(HEADER).imports).enter(i, came, &data_type_of, &mut self.ops);
        (self.frames.lines_mut(HEADER).qualifiers).enter(&Unmarked::of(q), exports);
        (self.header().used.iter().filter(move |_| file))
        (self.header().used_modules.iter().filter(move |_| file))
        (self.index.starting_with(led, part, self.watermark.get())).chain(qualified)
        (self.index.with_part(part, self.watermark.get()))
        (self.levels.iter().copied())
        (self.module_name.as_deref()).is_some_and(|module| self.plugins.of_module(module).is_some())
        (self.module_rows().filter(|row| row.public))
        (self.of_a_clause && self.field.is_none()).then(|| Site { file, span }.into())
        (self.qualified(op)).map_or_else(|| self.index.name(op), |it| &it.name)
        (self.qualified(op)).map_or_else(|| self.index.pattern(op), |it| &it.pattern)
        (self.rows().filter(|row| row.public))
        (self.tables.sorted()).map(|(name, table)| (name.as_str(), table))
        (self.tables.sorted()).map(|(name, table)| (Unmarked::of(name), table))
        )
        );
        )]
        )]
        )]
        )]
        *self.last.borrow_mut() = Some((op, found.clone()));
        .and_then(|rest| rest.strip_suffix(')'))
        .collect();
        .filter(|t| !t.ends_with('…') && !t.split(a_word).any(|word| word == "do"));
        // (`push_levels` refuses a spelling that is in scope; an entry outlives its level)
        // (A `use` line's first name is read off the header alone, so that the tree of modules is known before anything is checked. A declaration of that spelling is nearer
        // (a group, the declaration that it counts for, and whether it is a part of that one's body)
        // (a loop: a `mutual` block's members are groups)
        // (a loop: groups nest as deep as a text likes)
        // (a loop: groups nest as deep as a text likes)
        // (a shared name exports only what this module declares, so that `M.c` means `M`'s own constructor)
        // (An arena may hold a node that no term refers to, at the same place as the node that is in use, so each place is kept once. A hole in a probe's contents, `{! ? !}`, has a place of its own and so keeps its own number.)
        // (each member of a `mutual` block holds the telescopes of the blocks around it)
        // (Each row is this module's own, or came out of another module's table, or was made and marked by [`Self::member_row`].)
        // (Each row is this module's own, or came out of another module's table, or was made and marked by [`Self::member_row`]: a field, say.
        // (every file has the prelude: an entry for it would say nothing)
        // (loops: groups and patterns nest as deep as a text likes)
        // (of several leaves that keep a module at hand any one will do)
        // (the module that it stood for may have lost its least or only name)
        // (the widest of those that begin at one byte comes first, so what covers a stretch has been kept before it)
        // (whether there is any: [`Self::unused_leaves`])
        // a field is reached as `r.f` or `R.f`, never bare: it takes no name in the block
        // a module's names join the enclosing block, so they must be fresh there too
        // by module and name. (Not by id for what it brings: those ids depend on the other modules' texts and on the
        // by spelling; of one spelling, what this file declares first, in the order declared, and then what it brings,
        // Only constructors share a spelling, so only their types' names can decide between two rows.)
        // order in which this session loaded them, and this module's cached file is held to neither.)
        // spelling (but for a name that constructors share)
        // than a library and would cover it.)
        // what the header made a row of this module's table: a top-level declaration would be a second row of that
        all.filter(move |it| is(it.0)).map(|it| OpId(it.1))
        asked
        below
        blocks: bool,
        clauses.iter().flat_map(|c| &c.where_).chain(members)
        clippy::disallowed_fields,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        covered
        crate::message::ImportRefused {
        cs.iter().map(|c| self.globals.for_the_editor(*c)).collect()
        cst: &'a Cst,
        Err(ScopeError {
        Err(ScopeError {
        file: FileId,
        for (leaf, used) in self.leaves.iter().zip(&mut used) {
        for (spelling, v) in all {
        for _ in [HEADER, FILE] {
        for leaf in &self.leaves {
        for leaf in (self.leaves.iter()).filter(|leaf| atoms::has_a_hole(&leaf.name)) {
        for part in parts_of(name) {
        found
        found
        found
        found
        found
        found.dedup();
        found.extend(heads.into_iter().filter_map(|head| match head {
        found.sort();
        found::noting(&mut e.message, Note::ATailReachesAsFarRightAsItCan);
        globals: &'a mut GlobalTable,
        group
        holes.dedup_by_key(|(at, _)| *at);
        holes.into()
        holes.sort_by_key(|(at, _)| (at.start, at.end));
        if !atoms::has_a_hole(name) {
        if !crate::session::may_be_a_native_childs(file) {
        if !fixity::is_operator_name(name) {
        if !self.children.is_empty()
        if !self.mounts.is_empty() {
        if !self.mounts.is_empty() {
        if !self.mounts.is_empty() {
        if !self.skip_fresh
        if !self.uses.parts.borrow().contains(part) {
        if !self.uses.spellings.borrow().contains(name) {
        if (found.as_ref()).is_some_and(|it| !it.own || matches!(*it.it, Visible::Cons(_))) {
        if (self.frames.joining(name)).any(|v| !(as_con && matches!(v, Visible::Cons(_))))
        if (self.syntax.iter()).any(|s| s.3.contains(' ') && s.0 == name) {
        if blocks {
        if file == self.file || file == crate::session::PRIM_FILE {
        if let Some((off, part, what)) = crate::token::part_not_a_name(name) {
        if let Some((slot, l)) = self
        if let Some(home) = home {
        if let Some(it) = self.qualified(op) {
        if let Some(it) = self.qualified(op) {
        if let Some(made_by) = made_by.filter(|_| self.frames.join_a_table()) {
        if let Some(v) = &found {
        if let Some(was) = self.tables.insert(name.to_string(), table)
        if let Some(was) = self.tables.remove(name.characters()) {
        if matches!(self.globals.get(g).kind, GlobalKind::Field { .. }) {
        if self.frames.bind_top(name, v, &mut self.ops).is_err() {
        if self.frames.join_the_file()
        if self.frames.lines().any(|it| it.bring(name)) {
        if self.locals[frame.locals_base..]
        if self.mentioned.is_some()
        if self.skip_fresh {
        if self.stack.exhausted() {
        ImportWord { text, at }
        in_force: bool,
        last.is_some_and(|last| *last <= self.left)
        lent.unwrap_or_else(|| own.get_or_init(|| crate::span::LineMap::new(self.src)))
        let (_, parent) = self.available.least(|module, table| {
        let (clauses, members): (&[Clause], &[Scoped]) = match &self.kind {
        let (clauses, members): (&mut [Clause], &mut [Scoped]) = match &mut self.kind {
        let (items, stepped_into) = (self.items_used(), self.asked.stepped_into.borrow());
        let (lent, own) = &self.lines;
        let (mut found, mut heads, mut args) = (Vec::new(), Vec::new(), Vec::new());
        let (mut found, mut parts) = (Vec::new(), Vec::new());
        let (mut opened, mut todo) = (Vec::new(), vec![self]);
        let (mut todo, mut named) = (vec![self], Vec::new());
        let (mut used, parts) = (self.uses.items.borrow().clone(), self.uses.parts.borrow());
        let (names, parts) = (self.uses.spellings.borrow(), self.uses.parts.borrow());
        let (path, here) = (Unmarked::of(path), self.module_name.as_deref());
        let (scope, file) = (self.frames.scope(), self.frames.join_the_file());
        let a_module = |row: &ModuleRow| takes_the_name(name, &row.spelling);
        let all = match only {
        let all = self.qualified.iter().zip(ops::QUALIFIED..);
        let alone = |module: &str| stepped_into.contains(module) && of_the_module[module] == 1;
        let asked = AskedOutside::Mounted(child.to_string(), mounted.1.clone());
        let asked = crate::session::tree::asked_to_write(&self.mounts, whole);
        let below = self.mounts.below_as_written(whole);
        let brings = |f: &Frame<'_>| match f.blocks.contains_key(name) {
        let came = match self.globals.file_of(i.global) == crate::session::PRIM_FILE {
        let covered = self.mounts.cover(whole);
        let data_type_of = |g: GlobalId| match looks.get(g).kind {
        let declarable = match &winner {
        let file = scope == FILE;
        let file = self.globals.file_of(g);
        let found = (self.frames.means(name)).filter(|it| it.own || !self.is_lent_alone(name));
        let found = found.map(|it| it.it.into_owned());
        let found = last.map_or_else(|| self.look_up(op), |it| it.1);
        let frame = self.frames.last().expect("a frame");
        let given = |(names, levels)| Applied {
        let has_it = |table: &ModuleExports| table.modules.iter().any(|r| r.table.file == file);
        let head = match &winner {
        let home = self.module_of_the_file(file);
        let instead = |g: &GlobalId| {
        let is_abstract = self.sealing.opaque && !self.sealing.unfoldable;
        let item = |g: GlobalId| LeadsTo {
        let items = self.items_used();
        let last = self.last.take().filter(|(asked, _)| *asked == op);
        let LeadsTo { site, item } = to.into();
        let least = self.least_of.get(module)?;
        let library = antt_text::show::first_name(here.unwrap_or_default());
        let looks = self.globals.looks();
        let looks = self.globals.looks();
        let made_by = match self.row_spelled_for(row_for, None) {
        let mods: Vec<&crate::build::Module<'t>> = if blocks {
        let module = table.module.clone();
        let mounted = self.mounts.child(child)?;
        let mut asked = self.asked_outside.take();
        let mut at_hand: TextSet<&str> = (self.leaves.iter().zip(&used).filter(|it| *it.1))
        let mut binds = |x: TokIx, by| {
        let mut found = Vec::new();
        let mut group = self.builder.group(&names, &mods);
        let mut holes = Vec::new();
        let mut items = self.uses.items.borrow_mut();
        let mut members = Vec::new();
        let mut of_the_module: TextMap<&str, usize> = TextMap::default();
        let mut out = self.rows_declared_in(FILE, None);
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut read = Vec::new();
        let mut roots: Vec<TmRef> = self.modules.iter().flat_map(|m| types(&m.1)).collect();
        let mut rows = parent.as_ref().ok()?.modules.iter();
        let mut s = Scoper {
        let mut takes_apart = |tm: &'a Tm| match tm {
        let mut to_follow: Vec<usize> = (0..used.len()).filter(|&k| used[k]).collect();
        let mut todo = vec![$group];
        let mut todo = vec![(self, self, false)];
        let mut todo = vec![self];
        let mut todo = vec![self];
        let mut todo = vec![self];
        let mut todo = Vec::new();
        let mut todo: Vec<&Scoped> = vec![self];
        let mut upto = 0;
        let mut used = self.with_the_leaves_gone_through(self.leaves.iter().map(used).collect());
        let mut walked = self.asked.walked();
        let name = name.characters();
        let name = row.name.to_string();
        let name = self.index.name(op);
        let name = self.index.name(op);
        let name = self.text(tok).to_string();
        let name = self.text(tok);
        let name = self.text(tok);
        let name = self.text(tok);
        let name = self.text(tok);
        let name = self.text(tok);
        let name = self.text(tok);
        let names = &self.frames[at].names;
        let names = &self.frames[FILE].names;
        let names = Exports::new(names);
        let names = self.level_names(own, true);
        let namespaces = (names.iter().map(|i| i.global))
        let of_a_plugin = !self.keeps_its_imports && self.is_a_plugins();
        let of_visible = |v: &Visible| match v {
        let of_visible = |v: &Visible| match v {
        let opened = match &winner {
        let own = self.frames[scope].lines.used.iter();
        let p = Pending {
        let parts = (self.index.pattern(op).iter()).filter_map(|p| match p {
        let passed_on = |leaf: &HeaderLeaf| {
        let passed_on: crate::hash::Set<(&str, Option<GlobalId>)> = (self.rows())
        let path = path.characters();
        let path = Unmarked::of(path);
        let qualified = Vec::from_iter(self.qualified_where(|it| it.first() == (led, part)));
        let row = self.globals.get(g);
        let row_for = RowFor::Declaration(self.text(tok));
        let s = self.site(sp);
        let said = self.globals.looks().as_its_table_says();
        let said = self.globals.looks().as_its_table_says();
        let said = self.globals.looks().as_its_table_says();
        let sealed = (names.iter().map(|i| i.global))
        let shared = |row: &Import| matches!(names.get(&row.spelling), Some(Visible::Cons(_)));
        let shares = as_con
        let shares = |f: &Frame<'_>| {
        let site = |span| {
        let sp = self.span(tok);
        let span = toks.span(self.name);
        let stepped_into = self.asked.stepped_into.borrow();
        let still_there =
        let taken = self.parameters_of.get().into_iter();
        let types = |binders: &[Binder]| binders.iter().map(|b| b.ty).collect::<Vec<_>>();
        let under = match &self.kind {
        let unused = self.leaves.iter().zip(used).filter(|(_, used)| !used);
        let used =
        let used = self.leaves.iter().zip(used).filter(|(_, used)| *used);
        let used = self.with_the_leaves_gone_through(self.leaves.iter().map(used).collect());
        let used = self.with_the_leaves_gone_through(used);
        let used = |leaf: &HeaderLeaf| self.has_used(leaf, &items) || alone(&leaf.module);
        let v = match row.kind {
        let v = match self.globals.get(g).kind {
        let why = WhyNot::no_such_beginning(path.characters(), library, true);
        let winner = self.winner(op);
        let written = |leaf: &HeaderLeaf| {
        loop {
        made_by,
        match &self.kind {
        match &self.kind {
        match *it.it {
        match kind {
        match self {
        match self {
        match self.least_of.get_mut(&module) {
        match self.qualified(op) {
        match self.tables.least(|_, e| e.module == module) {
        match self.whole.module_line() {
        match self.winner(op) {
        match v {
        match winner {
        matches!(
        members
        mentioned.sort_unstable();
        mod_lines: Option<Arc<crate::session::tree::ModLines>>,
        module: String,
        ModuleExports {
        modules: Vec<ModuleRow>,
        ModuleWord {
        ModuleWord {
        mut names: Vec<Import>,
        mut self,
        name: Scoper::name_spelling(name),
        named
        names_an_opened_value(toks, self.name)
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        opened
        OpInfo {
        Option<&'a crate::span::LineMap>,
        out
        out
        out
        out.extend(
        out.sort_by_cached_key(|i| {
        own: Option<&cst::LevelParams>,
        own: Option<&cst::LevelParams>,
        read
        read.retain(|at| {
        read.sort_by_key(|at| (at.start, std::cmp::Reverse(at.end)));
        reason = "the build's own tables: they go with the build, which every cached file states"
        reason = "the id is of a row that a line asked a table for, or of the prelude's, which moves only with the build"
        reason = "through the door that leaves no mark: an editor's color"
        roots
        s
        ScopeError {
        Sealing {
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self.absent = absent;
        self.asked.missed.take()
        self.asked.paths()
        self.asked.sought()
        self.asked.taken()
        self.asked_outside.borrow_mut().extend(asked);
        self.asked_outside.borrow_mut().insert(asked);
        self.at_a_limit
        self.available = available;
        self.bound.entry(name.into()).or_insert(last);
        self.check_fresh_for(row_for, tok, as_con)
        self.check_fresh_for(RowFor::Definition(name), tok, false)
        self.check_fresh_in_its_block(tok, as_con, false)
        self.check_usable(tok)?;
        self.check_usable_word(name, self.span(tok))
        self.covers_no_library_of_a_line(tok)?;
        self.frames.bind_top(name, v, &mut self.ops)
        self.frames.innermost(name).map(|it| it.it.into_owned())
        self.frames.is_declared_in_the_sections(name);
        self.frames.qualifier(q).cloned()
        self.given_children = (given_children
        self.globals.marks()
        self.group.as_mut().expect("a node is made inside a group")
        self.group.replace(g)
        self.group_mut().raw_push(span, tm)
        self.group_mut().raw_take(n, at)
        self.header_told = false;
        self.heads = heads;
        self.homes = homes;
        self.homes.get(&file).map(String::as_str).or_else(|| {
        self.in_words().filter(|(_, table)| table.block_in == 0)
        self.index.is_part(text, self.watermark.get())
        self.index.sections_of(text, self.watermark.get())
        self.is_no_member_beside(name, self.span(tok), &[])?;
        self.keeps_its_imports = keeps;
        self.known = Some(Default::default());
        self.last.take();
        self.level_places.get(name).copied().filter(still_there)
        self.libraries = libraries;
        self.lines.0 = Some(lines);
        self.locals.lookup(name)
        self.mentioned = Some(mentioned);
        self.mod_lines = Some(mod_lines);
        self.mod_lines_for_the_leaves = mod_lines;
        self.mod_lines_for_the_leaves = Some(Arc::clone(&mod_lines));
        self.module_name = (!module.is_empty()).then(|| module.to_string());
        self.modules_begun = begun;
        self.mounts = mounts;
        self.mounts.whole(path)
        self.not_at_hand = libraries;
        self.notes_the_home_of(g, at);
        self.passed_over
        self.pending.named(name).next_back()
        self.pending.push(p, &mut self.ops);
        self.pending.truncate(n, &mut self.ops);
        self.plugins = plugins;
        self.private_links = private_links;
        self.read_once = true;
        self.reads_on = true;
        self.record(sp, s, kind);
        self.refused_a_grouping
        self.refused_a_line
        self.rename.unwrap_or(self.name)
        self.resolutions
        self.resolutions.dedup();
        self.resolutions.push(Resolution {
        self.resolutions.sort_by_key(|r| {
        self.rows_of(self.frames.scope())
        self.sort_the_rows(&mut names);
        self.sort_the_rows(&mut out);
        self.tables.any(|name, table| look(name, table))
        self.tables.contains_key(name.characters())
        self.tables.get(name.characters())
        self.taken_from.sorted()
        self.text(t).rsplit('.').next().unwrap_or_default()
        self.toks.kind(t) == TokKind::Name
        self.toks.span(t)
        self.toks.text(self.src, t)
        self.type_of(&self.frames.means(name)?)
        self.unfoldable_globals.extend(open.then_some(g));
        self.uses.items.borrow_mut().insert(g);
        self.waits_on.as_deref()
        self.watermark.replace(depth)
        self.went_on
        self.with_loaded(Arc::new(with_reasons_in_words(&available)))
        self.with_mod_lines(mod_lines)
        self.with_the_blocks(module)
        Self::res_kind(self.globals.get(g).kind)
        Self::res_kind(self.globals.looks().for_words_and_the_editor().get(g).kind)
        SeqItem::Operand(self.placed(n, at))
        shared_names!($group, $terms, $definitions, |_, _| (), |_| ())
        shared_names!(self, terms, found);
        shared_names!(self, terms, Vec::new())
        shared_names!(self, terms, Vec::new(), binds, takes_apart);
        shared_names!(self, terms_mut, Vec::new())
        Site {
        Some(&rows.find(|row| row.table.file == file)?.table.module)
        Some(&self.qualified[op.0.checked_sub(ops::QUALIFIED)? as usize])
        Some((Unmarked::of(least), self.tables.get(least)?))
        Some(mounted)
        Some(self.asked.takes(self.parameters_of.get()?))
        src: &'a str,
        stack: antt_terms::StackBudget,
        std::cell::OnceCell<crate::span::LineMap>,
        std::mem::replace(&mut self.group, outer).expect("a group was begun")
        t.map_or("…", str::trim_start)
        toks: &'a Tokens,
        Toks::new(self.src, self.toks)
        under.modules.iter().map(|(id, ..)| *id).collect()
        Unmarked::of(&self.mounts.written(whole))
        unused.map(|(leaf, _)| leaf.at).collect()
        use crate::matter::scope::MadeARow;
        used
        used
        used.map(|(leaf, _)| leaf.at).collect()
        Vec::from_iter(by_a_host.clone().map(given))
        walked
        walked.retain(|w| Some(&*w.module) != self.module_name.as_deref());
        wanted_for: crate::matter::scope::WantedFor::ADeclaration,
        while let Some((group, of, inside)) = todo.pop() {
        while let Some((ps, by)) = parts.pop() {
        while let Some(g) = todo.pop() {
        while let Some(g) = todo.pop() {
        while let Some(group) = todo.pop() {
        while let Some(group) = todo.pop() {
        while let Some(group) = todo.pop() {
        while let Some(group) = todo.pop() {
        while let Some(k) = to_follow.pop() {
        while let Some(Scoped { ast, kind, .. }) = todo.pop() {
        {
        {
        {
        {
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
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if let Some(p) = self.pending.named(name).next_back() {
        } else {
        } else {
        })
        })
        })
        })
        }));
        });
        });
        });
        });
        });
        })?;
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
        };
        };
    #[cfg(test)]
    #[cfg(test)]
    #[cfg(test)]
    #[cold]
    #[expect(
    #[expect(
    #[expect(
    #[inline(never)]
    #[inline(never)]
    #[inline]
    ($group:expr, $terms:ident, $definitions:expr) => {
    ($group:expr, $terms:ident, $definitions:expr, $binds:expr, $passes:expr) => {{
    ($s:expr) => {
    ($s:expr) => {
    )
    ) -> crate::build::Group<'t> {
    ) -> ModuleExports {
    ) -> Scoper<'a, 't> {
    ) -> Self {
    ) -> Vec<crate::names::NameRef<'t>> {
    ),
    )]
    )]
    )]
    // ---- declaring
    // ---- helpers
    // ---- lookup
    ///
    ///
    ///
    ///
    ///   any of them. But not if it is a spare name of the item ([`Scoper::is_a_spare_name`]);
    ///   as a stated import, syntax or none (`crate::session::entry`, `MayCite::reached_by`);
    ///   plug-in may build that module by what the lines ask of it.
    ///   seen as this file sees it, because a line names it. So if that table is what says that a member of a `pub ruleset` is `pub`. Under a plug-in's root every leaf whose path begins with that module is used: the
    /// ([`Scoper::syntax_term`])
    /// ([`Scoper::syntax_term`]); while one of those is scoped, `cst` is that one
    /// ([`Scoper::syntax_use`])
    /// ([`Scoper::unused_leaves`]). It is noted here, at the one look-up, so that no reader of names can pass it by: whoever only looks for the
    /// ([`Scoper::with_lines`]), or else made when the first term inside a body is read
    /// ([`Self::level_names`]); with `blocks`, the enclosing `module _` blocks' telescopes are
    /// ([`Self::not_in_scope_at`]).
    /// (`Head::Sibling`, `Head::Where`, `PatHead::Sibling`), in an order that is a function of the tree.
    /// (a raw reference: the resolver still writes the arena directly).
    /// (a use takes that binder's id from it), or a global
    /// (at slots ≥ it), a `where` frame's clause pattern variables before it
    /// (for the sites that an editor is shown, alone)
    /// (only those below the watermark), then the pending members, then the frames, nearest first. It is
    /// (Or the file's own module, for a named block of it.) In the first case `spelling` is the path up to the shared name, as it is written in a declaration, and from a library's name on for a `use` line; `at` is where the path stands
    /// (the session reads the tree): `pub use` passes on none of them
    /// (§2.4), not of names: another front end's names do not pass here.
    /// - if a name of the text was resolved to an item that it brought, through whichever leaf: the right to unfold an item comes with
    /// - if a pattern or a binder asked whether its spelling is a constructor's;
    /// - if a token was read as a part of an operator that it brought;
    /// - if its name begins the path of another leaf that is used;
    /// - if the reading of a name began at the name that it brought, or stepped into the module that it brought, or a plug-in asked for that module's table;
    /// - if the reading of a name stepped into the module that its path begins with, it is the first such leaf, and none of them is used otherwise: that module's table is at hand, and
    /// - of a module that has a child: the modules below may name what this one's lines bring, and have their turns after it;
    /// - of a module under a plug-in's root, unless it keeps its imports ([`crate::plugin::PluginModule::keeps_its_imports`]): its lines are what the plug-in's syntax may reach, wherever that is used, and what a module that the plug-in fills may cite through it
    /// - of a text of which something went unread, or which has a hole.
    /// [`Admit::brought`] has been called, or is not to be: [`Scoper::telling_what_it_brings`]. So it is false only in a file's header.
    /// [`Admit::held_as`], for a term that a host hands over
    /// [`Admit::patterns_read`], of the group that is being scoped
    /// [`antt_text::show::Mounts::below_as_written`], noted likewise.
    /// [`antt_text::show::Mounts::child`]. The library that is mounted there is noted.
    /// [`antt_text::show::Mounts::cover`], noted likewise.
    /// [`antt_text::show::Mounts::whole`] of `path`, which begins at the top. What the path means is noted, if there are mounts.
    /// [`Ast::instances_told`] of the blocks; those of blocks that have ended may still be among them
    /// [`crate::plugin::PluginModule::keeps_its_imports`]
    /// [`crate::session::entry::Built::pattern_variables`]
    /// [`crate::session::entry::GuestScope::levels`]
    /// [`crate::session::entry::GuestScope::tactics_refused`], by their rows
    /// [`crate::session::Modules::mounts`]
    /// [`FieldOpened::labels`]
    /// [`Frames::below`]
    /// [`Frames::note_declared_twice`]
    /// [`Frames::share`]: those that share a name, whether the text declares one of them, and those that stay hidden
    /// [`ImportWords::settled`]
    /// [`Leaf::applied`]
    /// [`Leaf::form`]
    /// [`Leaf::written`]
    /// [`Scoped::declared_names`] with the names of its clauses' `where`-functions, at any depth, and
    /// [`Scoper::a_probes_contents`]): [`Scoper::passes_a_grouping`] goes by it.
    /// [`Scoper::is_the_files_own`] of `whole`, once asked
    /// [`Scoper::may_have_read_less`]
    /// [`Scoper::passing_over_what_is_known`]: the words that have been read. `None`: nothing is passed over, as from the first `use` line in the body on
    /// [`Scoper::read_once_with`]
    /// [`Scoper::reading_on`]
    /// [`Scoper::refused_a_line`]
    /// [`Scoper::waits_on`]
    /// [`Scoper::with_mentioned`], sorted
    /// [`Scoper::with_mod_lines_for_the_leaves`]
    /// [`Scoper::with_mod_lines`]
    /// [`Scoper::with_modules`], with each reason as data.
    /// [`Self::asked_outside`]
    /// [`Self::below`], to be changed in place.
    /// [`Self::check_fresh`] of the name in a signature.
    /// [`Self::check_fresh`] without the test against the rows that the header made. An `opened` name may also hide what the own line of a named block further out has brought.
    /// [`Self::check_usable`] of the name `name`: it is written at `at`, or it was given as data and `at` is only where it is reported.
    /// [`Self::declare`], of a row that no text declares. `open`: it is a definition that unfolds everywhere.
    /// [`Self::global_res_kind`] of a name on a `use` line, with no mark: the resolution table is for an editor alone.
    /// [`Self::in_words`], less the named blocks.
    /// [`Self::left_sides`] of each of those functions
    /// [`Self::marked_here`]
    /// [`Self::shared_names`], to be changed in place.
    /// [`Self::sorted`], each name as a string: for the words of a message.
    /// [`Self::with_heads`]
    /// [`Self::with_libraries_not_at_hand`]
    /// [`Self::with_libraries`]
    /// [`Self::with_mod_lines`], for a print that is read back. Nobody fetches what it asks for and reads it again, so a module whose lines have not been read goes by the rule of a text
    /// `build.rs`'s crate-private `raw_*` methods ("the scope checker's doors" there) until each
    /// `by_part`, under its first name part
    /// `by_part`, under its last name part
    /// `by_skeleton`
    /// `defines`)
    /// `Derive` in the text of a derivation. A `use` line enters its own ([`Self::import_line`]).
    /// `led` if it begins with a hole, else `nud`, under its first name part
    /// `module _` header's group takes its OWN names alone (`in_force: false`): every group of the
    /// `None` if something else stopped the file, or nothing did.
    /// `None`: whatever the table has under the name: a line given as data that does not say.
    /// `open` line defines; a `mutual` block member by member. `declare` enters a name and answers with its id, which the kinds of a sort's constructors and of a record's fields hold.
    /// `P` beside a module `P.S` would give `P.S.x` two readings, and the kernel two items of one name.)
    /// `resolutions` had where it was bound.
    /// `term` (the term syntax), `pat_seq`/`tm_to_pat`/`tuple_pat_elem` (the pattern readers'
    /// `where`-bound function's group lists no blocks: its clause's group does.
    /// a `mod` line, which may declare a child that is given as well
    /// A binding occurrence of a global-to-be: its own site.
    /// a block name's is the declaring block's (constructors that share a name share its fixity), an import's came with it.
    /// a block's frame names its number before its header is closed (asserted equal there)
    /// A bug of antt's own, found here ([`crate::elab::error::ElabError::internal`]).
    /// a cofibration variable
    /// a constructor, or the several that share the spelling: a lone one is held so too
    /// a declaration of the text
    /// a field's projection function
    /// a function of the enclosing clause's `where` block, by its signature's name token
    /// a group for the session, and the value unless the group admits it; the names are still to be bound
    /// a host's leaf is read by itself, before what it will give to a module is at hand
    /// A leaf is used
    /// a local binds the operator
    /// a located `ResourceLimit` error, and does not overflow the stack.
    /// a member of a clause's `where` block
    /// a member of an item covers a name of the module that shares the item's spelling
    /// a module that a `use` line brings, which may share its spelling with an item that a line brings
    /// A name antt's own text declares or binds must be usable: if it has holes, they alternate with atoms, and each atom is itself a name. A rule of this notation
    /// A name given as data, which is reported at `at`.
    /// A name of the text was resolved to `v` ([`Scoper::unused_leaves`]).
    /// A name the session makes visible unqualified. One that `Prim` defines comes as the prelude's,
    /// a nested term pays.
    /// A new group of this text: its level names are those in force and the declaration's own
    /// A node made by one of the builder's formers, as the operand the operator resolver is handed
    /// a probe's contents are being read ([`Scoper::a_probes_contents`]), or the words below a `*`
    /// A probe's contents are left at the first refusal. A term that a plug-in asked for is read to its end, and the
    /// A reading that elaborates nothing is reading a probe's contents, and not a term that a plug-in has asked for inside them ([`Scoper::reading_on`],
    /// A record's fields are being read below an `open f use *`, and the session did not tell what that brings. So a name that nothing binds may be a field. This refusal is put into the tree
    /// a refusal that the plug-in of the use in hand was told and may not drop ([`crate::plugin::Refusal::sticks`])
    /// A token of the text is read as the part `part` of an operator. Every operator that a `use` line brought and that has the part counts as
    /// a usable name.
    /// a use of imported syntax, which may name anything
    /// among them.
    /// an earlier binder of the signature has the name too
    /// an interval variable
    /// and the dedup is total).
    /// another of them.
    /// are checked and entered by `import_decl`.)
    /// Begin a group (the current one steps aside and is handed back to [`Self::end_group`]).
    /// begins with the opener of a plug-in's syntax, sorted ([`Self::operators_for_good`])
    /// block's body lists the enclosing blocks' first.
    /// block's if it may carry one (a module parameter, a record field), a pending member's or
    /// bound. (Of an `open` that was refused the name is listed too: the reader binds it, so it hides what is spelled like it. No text writes a field by it,
    /// brought in by two imports: an error on use, not on import (spec §3.1)
    /// budget: this pass probes the real stack as it descends ([`Scoper::stack`]), and the builder's
    /// can change what the telescope means
    /// candidate for an overloaded constructor name.
    /// checked here: two such imports of one spelling make it ambiguous on use unless all are
    /// constructors. A file declaration of that spelling shadows it. (An `import` line's `using` items
    /// copy grafted into its arena ([`Scoper::new_group`]), so nothing the body goes on to declare (a
    /// counted limit would be a second limit that trips at another depth.
    /// declaration need name what was looked at, so a checked file needs a read of each.
    /// definition spelled like a name the telescope uses, the pending names of a `mutual` block)
    /// each `x as y` of a record type so far, label and binder, for the refusal of a label that is used in the binder's place
    /// Each call of a tactic in it or below it: the declaration, the tactic's row, [`crate::session::TacticCall::in_an_abstract_body`], and the place of the name.
    /// each is a name of the module as if a `mod` line declared it, so that nothing else here takes the name. (A type `S` in module
    /// each: that spelling, which is the item's name here too; the module's table; and the path by which the leaf's line leads to the module, from a library's name on. For the words
    /// empty if no line gives levels to a module
    /// enclosing `module _` blocks, outermost first, as the groups inside them see them. A block's
    /// End the current group: it is returned, and `outer` is current again.
    /// entered meanwhile, admitted or not, is private
    /// Every leaf counts as used that is marked `pub` or `syntax`, or joins a row that another line marks `pub`. So does every leaf
    /// Every name that this group declares, in the order that gives the names their ids, each with the kind that the group's syntax gives it: a
    /// field projected from the opened value, `t'.f`
    /// fields, or all of a mutual block's).
    /// fixities declared in this block, by operator name, with the declaring token
    /// For a reading that elaborates nothing and is asked only where the text's names lead ([`NamesOnly`]). Inside a declaration a placeholder
    /// For a reading that goes on: a right side is not read if that would note no path and no use that is not noted yet ([`Scoper::right_side`]). What would be refused in it is not seen.
    /// for each module with tables here, the least name among theirs
    /// For each use of a name that several constructors share, in a term or a pattern of it or of a group below it: those constructors.
    /// For leaves that are given as data: the lines serve the words alone, which say of a leaf's last name that it is a child.
    /// for such a name, and is told if the record's own run finds no fault before it. Also set for the rest of a sequence whose operators this reading cannot resolve ([`Self::is_an_argument`]).
    /// Found layer by layer, in the order in which a name of that spelling is looked up: the locals
    /// from naming one of the latter on a line: the name is idle there, and the elaborator's note says so
    /// function's name; a data declaration's sort, then its constructors; a record, then its fields; a ruleset's name; the value that an
    /// globals of definitions that are marked `unfoldable`, or unfold everywhere ([`Sealing::everywhere`]). Nobody is kept
    /// globals of groups not marked `pub`: their rows are for this module and those below it ([`Scoper::exports`])
    /// grafted at the start of its arena, each a copy of the telescope as scoped at its header (the
    /// group, or to have left another in its place. Every use around that one is refused with it too
    /// has fetched for such a path so far, by name: a whole path, or one that goes down from a qualifier.
    /// header brings the module; where a line given as data that does not say its form brings both, that line's place
    /// how many bytes of `whole` may be a module's name: all, or for syntax what stands round it
    /// how many calls of tactics have been read
    /// how many fields stand below the line in hand
    /// How many level parameters the module has, if it takes those of another ([`Self::parameters_of`]).
    /// how many locals were in scope when the frame opened: a module's parameters come after it
    /// how many parameters of the enclosing blocks [`Scoper::opened_here`] has compared in all, while it searched for a parameter's place
    /// how many sequence items have been read since the last walk
    /// how many steps all the walks have been charged
    /// how many steps the last walk over every operator spelling was charged ([`Scoper::check_all_ops`])
    /// how many uses of imported syntax are being built now. A use may stand in a term that the
    /// how many uses of imported syntax have been met so far, refused ones too ([`Scoper::a_probes_contents`])
    /// how many walks there have been
    /// If [`Scoper::file`] stopped at a `use` line because the loader had no such module to give ([`Available`]: it found
    /// in a reading that goes on: some plug-in was found at fault ([`Scoper::syntax_use`]), so it goes on past nothing more
    /// in a reading that goes on: the refusals that it has gone on past, in order, less those that a plug-in has been told of
    /// In the order of the names.
    /// inside a `mutual` block: data sorts and constructors stay pending after their declaration
    /// inside a declaration that is not marked `pub`: every global
    /// is printed of it would read back as the word.
    /// it ([`Scoper::paths`]). It stops as ever at a limit, and once a plug-in is at fault.
    /// it brings the right to unfold its item
    /// it has gone on past some refusal ([`Scoper::has_gone_on`])
    /// it has met a limit, perhaps one that a plug-in was told of and dropped ([`Scoper::met_a_limit`])
    /// it is another function of that function's `mutual` block
    /// it is marked `pub` or `syntax`: it counts as used whoever names it
    /// it is the function whose `where` block is being read (D10)
    /// it is the name whose own signature, header, type or list is being read
    /// it is the record whose fields are being read: a record is not recursive
    /// its `.f` projections, in order, as written at the `open`, and then the fields of the groups that the name stands in
    /// its function's name and signature, and how many nodes the function's group had when that was read
    /// Its kind, as a report and an editor's diagnostic name it.
    /// its line is marked `pub`, `unfoldable`
    /// its own ends is not thereby something that the text may name.
    /// its signature's type
    /// its whole path
    /// kind of node moves onto the builder's public formers. `None` outside any group
    /// level parameter names in scope (enclosing modules', then the declaration's)
    /// library): such a line is refused
    /// like-named thing is never meant in silence ([`Self::refuse_hidden`])
    /// likewise the children, which make no row: the spelling and the path
    /// Likewise the last word in a call that is another tactic's option and has a numeral after it: its place, the called tactic as written, and the called tactic's own options.
    /// Likewise the last word or option left behind a tactic's name among arguments, `f search depth 3`: its place, and the refusal.
    /// lines brought.
    /// locals it mentions are the enclosing blocks' parameters, in scope since their headers). A
    /// Make `q`, one name, a module qualifier for `exports` (`q.f`). The session does this for `Prim`, and for
    /// Make an admitted global visible in the current block under the spelling of `tok`.
    /// marked `syntax`
    /// marked `syntax` (`crate::plugin::MARKER`)
    /// members of a `mutual` block.
    /// module that exports it, its name there, and its name here with where that stands
    /// module's join the top level), record fields left out, each constructor
    /// names resolved against what is visible there — and every group of the body is begun with a
    /// names that no module on a `use` line has ([`Self::with_a_dash`])
    /// no mark of its own, and what stands in it is marked one by one.)
    /// no tree: a term that a front end hands over. Its modules are those that its lines state, and a module has a child if such a module is among them.
    /// none, or failed to make it): the module, as the line writes it. The error says why in the loader's words.
    /// Nor may it be the word of a syntax that the text brings in, `quote` under `quote {◌}`, which only an escape could write: what
    /// not marked `pub`, and a declaration that could be: a signature, `data`, `record`, `ruleset`. (A block has
    /// not taken on the index's word: the index says which spellings are operators here, never what
    /// nothing that binds or assumes anything ([`Self::statement_term`]).
    /// number. It is read off the text, so it does not hang on which holes the elaborator comes to, or how often.
    /// of a `mod _` block, the operators that were declared in it
    /// of a `mutual` block's members' clauses': every token that a mention inside the group may mean
    /// Of a leaf that is written in a text: what the text has between `use` and the path, nothing or `package.`, for a refusal that says what to write. `None`: given as data.
    /// of a refusal ([`Self::the_way_to_a_module_of_that_name_which_has`])
    /// of a shared spelling separately, with the fixities declared for them; and the names that its `use`
    /// of an outermost `mod _` block, all that was declared in it
    /// Of each leaf, whether it is used: `used` says so, or its name begins the path of a used leaf.
    /// of rows that the table had when it was begun, in their order. By it a finding names the module of an item of an earlier one ([`Self::named`] gives the last).
    /// of the last `ruleset` whose list is one name: where the name stands, and what it means
    /// of the leaf that was read last: whether it brought a module, and whether it brought an item ([`Self::use_line`])
    /// of the modules that this file's `use` paths begin with, as written, those whose `mod` line is not marked `pub`
    /// off a clause), `block` (anonymous modules nest), and mixfix
    /// one file, where any `import` is then "not found"
    /// one of them denotes.
    /// one that has no members, a definition or an axiom: it may be spelled like a child that a `mod` line declares
    /// Only these are read by a path that no `use` line names. Without this call nothing is: the text is one that a front end hands over, which no loader has seen, and what the host has at hand for
    /// opened value, so a reading that elaborates nothing may have read on.
    /// operator too.
    /// Or something is not written yet: the text has a hole, and what fills it may use any leaf
    /// over an application spine, which a flat `f x₁ … xₙ` makes n deep, are loops
    /// own cycles), `cof` and `level` (formulas and levels), `clause` (a `where` block hangs
    /// part was met.
    /// Pattern variables of that group that may be warned of if nothing uses them: each with the definition that it hides, if any, and with how many rows
    /// plug-in asked for and antt refused, or what the plug-in would have asked for had antt not refused it something ([`Scoper::a_plugin_was_refused`]).
    /// plug-in is then told of the first refusal in it. (A refused grouping that may hang on a type does not end a probe's contents: [`Scoper::passes_a_grouping`].)
    /// plug-in of another use asked for ([`Scoper::syntax_term`]), so it can be more than one
    /// reading a left-hand side: unbound names become pattern variables
    /// references. Never inlined: inlined into `seq_item` it grows that frame, which every level of
    /// Refuse to descend further when the thread's stack is past its budget ([`Scoper::new`]):
    /// refused. No table's hash covers what lies inside an item (the field `f` of `R` for `use M.{R.f}` and for `open r use {f}`), and no
    /// resolution ([`fixity::resolve`]), to which it is handed — since the descent is as deep as
    /// scope errors of declaration groups that were skipped (the file goes on after each)
    /// since its value was not admitted.)
    /// so many names of the path, from the first, are what the line's first name stands for, a module that another line brings: no item's member comes before it
    /// something of the text went unread: the contents of a probe behind a refusal, a term that a
    /// stands for an item that is refused, and the rest is read. So a path whose module is still to be fetched does not hide the paths behind
    /// stands for its value; `None` for a label of a record type with no name, which is declared nowhere, and where the value's type is not known
    /// syntax. Without them no import of a plug-in's module resolves, so no use is reached.
    /// telescope is scoped ONCE, at the header, into a small arena of its own (the header's group) —
    /// that is offered to the session and has a report ([`Self::offering_an_open`]), since a telescope has none of its own
    /// that path is written behind `package`, which is no part of `spelling`
    /// The `module _` blocks that it stands in, outermost first. (A `mutual` block's wrapper lists none: its members do, all the same ones.)
    /// the block it is declared in (for its fixity)
    /// the bounds that a `use` line has met, by the parameter's name
    /// the budget of the thread this scoper runs on ([`Scoper::new`]). Every cycle of
    /// The child of a native extension's module that the file `file` is, if its parent's table is at hand.
    /// The children declared by this file's `mod` lines that cannot be had (see the field).
    /// the children that this file's `mod` lines declare and that cannot be had, each with why (the session asks the
    /// the clauses whose `where` blocks are being read, innermost last
    /// the declaration being read, a definition or a `mutual` block, is such a one
    /// The declaration sites of an overloaded constructor name's candidates.
    /// The definitions that head a pattern of it or of a group below it.
    /// the definitions that this file has declared, each with what it says of unfolding (`scope/shown.rs`)
    /// The dotted names of this text that have been read as paths so far ([`Asked::paths`]); the list is empty afterward.
    /// the empty groups of `use` lines whose paths are still to be read ([`Self::read_the_empty_groups`])
    /// The export list of [`Scoper::module_exports`].
    /// the first name of its path, if that was read in the scope of the module that this header heads, not among the libraries
    /// the first names of the header's `use` paths that were read among the libraries and are not written behind `package.` ([`Self::check_fresh`])
    /// the first names of those that are written behind `package.`
    /// the first names of what it lends behind names alone, and the single names that it refuses
    /// the first part of an operator, behind a module ([`Scoper::begins_an_operator`])
    /// The fixity in scope for the operator, given its winning binding: a local's is its
    /// the frame for which the line in hand brings its names
    /// the function or `mutual` block being read: whether it is private, and its sealing
    /// The functions of `where` blocks that it, or a group below it, names.
    /// the functions whose clauses are being read, innermost last ([`Self::unbound`])
    /// the globs of the header's `use` lines that are still to be read, in written order ([`Self::read_the_globs`])
    /// the group being scoped: its arena is where every node goes, written straight into it by
    /// the group of each such clause's function, while a function of its block is being read
    /// the group that is being offered is that of an `open` line whose value is a name: it declares nothing, and has no report if it is admitted
    /// the group's names were checked fresh (and made pending) by `mutual` already
    /// The groups that stand directly in it, in order: those of its clauses' `where` blocks, or the
    /// the header has been read
    /// the header's lines that are read when the file's parameters are in scope, with their marks `pub` and `unfoldable`
    /// the hints of the names under which the file's `open`s have had their values admitted so far ([`ScopedKind::Open`],
    /// The holes of its text and of the groups below it, in the order of their places: each one's place, and its name if it has one, without the `?`. A hole's rank here is its
    /// the host refuses it, with this number ([`Lent::Refused`])
    /// the index has the operator's innermost local in another slot, with no event
    /// the index is told that a block binds the operator, and none does
    /// the index is told that a block's binding of the operator is gone, and it is not
    /// the index loses a block's binding of the operator, with no event on that spelling
    /// the innermost block binds `◌⊗◌` and does not report it
    /// the innermost block binds the operator
    /// the innermost local leaves
    /// the items that a name was resolved to, or that a binder's spelling could have meant
    /// the items that it brought
    /// The items that the reading of the text has used so far: those that a name was resolved to, and those that a leaf brought as an operator of which a
    /// the k-th name an `open` of this file brought in ([`Scoper::opened`]): a use is the
    /// the keyword of a mark written twice (its second occurrence)
    /// the labels that the left of the clause in hand writes for arguments, `x` of `{x = p}` unless `p` is `_`
    /// The last name of the path at `t`.
    /// The last option's word met in or right after a tactic's call with no numeral after it, which makes it an ordinary name: its place, the tactic as written, and
    /// the last step of the last walk down a path was a row that is not `pub`
    /// the last walk down a dotted name ended at [`Self::sees_one_of_two`]
    /// the leaf's own line applies it, and the path has not come to it yet
    /// The least name under which a table of `module` stands, and that table.
    /// The leaves of the header's `use` lines that the reading of this text has not used, by their places. To be asked when
    /// The leaves of the header's `use` lines that the reading of this text has used so far, by their places.
    /// the leaves of the header's `use` lines, in order ([`Scoper::unused_leaves`])
    /// The level names a group begun now has: those in force, then the declaration's own as
    /// The libraries that this text may name ([`crate::session::Modules::may_begin_with`]).
    /// The libraries that this text may name and of which the check has parts at most ([`crate::plugin::Plugin::at_hand`]).
    /// the line is marked `pub`, `unfoldable`
    /// The line map of the text, where the caller keeps one.
    /// the line stands in a `where` block, or has its list in a record's body
    /// the located `ResourceLimit` error. One compare on the hot path.
    /// the members of the block so far
    /// the members, and their names, of the items that were asked for them ([`Self::has_member`])
    /// the module that each file of the session is, for those that the session says it of ([`Self::with_homes`])
    /// the module that it brought, by that module's own name
    /// the module that its path begins with, by that module's own name
    /// the module this frame is the body of, if any
    /// the module's whole name; by the mounts, where its library is mounted for this file
    /// the modules an `import` here may name (see [`Available`]); empty in a session that reads
    /// The modules at which the paths of this text have ended so far ([`Asked::sought`]); the list is empty afterward.
    /// The modules named by this file's `use` lines whose `mod` line is not marked `pub` (see the field).
    /// the modules that a leaf which brings an item passed by: the table that it took the item from has a row of the item's spelling that denotes a module. Of
    /// the modules that the lines read so far name, as written, each with its table as this file sees it (for
    /// The modules that the lines read so far took something from, or brought: each by the name written, with its table as this file sees it.
    /// The modules that the reading of this text's names has led to so far, by name; the list is empty afterward. The text's own module is not
    /// The modules that this file is, for a term of a host whose entry has begun several (`Entry::next_module`): to the table of globals they are one file. Each comes with the number
    /// The modules this file's `import`s may name. A reason in it is words alone, and is told as such ([`WhyNot::InWords`]): whoever has it as data calls [`Scoper::with_loaded`].
    /// The name `name` of the text was looked for among what the header brought ([`Scoper::is_a_spare_name`]).
    /// The name a declaration is about to introduce must be fresh in its block: not declared
    /// The name at `at` ends in the item `g`: the module that declares it is noted ([`Led::ByAnItem`]).
    /// The name at `at`, in the text's body, ends in the item `g`. Only a reader of names says this.
    /// the name at which [`Self::check_fresh_in_its_block`] last found a block's name declared again
    /// the name of a definition that antt derives for a data type, whether or not this type has it ([`Scoper::derived_named`])
    /// the name parts of all those operators, sorted
    /// the name that it brings: the spelling of the row that it makes
    /// The name that the export gets here.
    /// the name, and the fixity that is in force for it where it is, if one is ([`Scoped::opened`]); `None` if a front end lends it, or the name could not be
    /// the named blocks of the scope that begins with it, by their numbers
    /// the names every `open` of the file brought in so far, indexed by [`Visible::Opened`]
    /// the names for modules that lines have taken from rows that are not `pub`
    /// the names of the module that are covered, sorted; at least one
    /// the names of the text that were looked for among what the header brought
    /// the names that a `*` has brought so far, and their parts
    /// the names that cannot be used where the scoper stands, since the file is declaring them or a host refuses them, innermost last, each with
    /// the names that go on behind a `do` block in the sequence that is resolved next
    /// the names that nothing in scope means, and that no field or list below binds
    /// the names that the file's `open` lines have brought so far
    /// The names that the group's `open` lines bring: its own, if it is one, and those in its `where` blocks.
    /// the names that they bind, their own and those of their lists too
    /// The nested actions met so far in the statements that are being read, in the order in which they run.
    /// the number of the named block whose body it is
    /// the number the next `module _` block takes: the builder's own count, kept beside it because
    /// the opened value's head: a local, by its place in the scope checker's own stack of locals
    /// the operator is put into a part map's list under one of its keys, with no event
    /// the operator is taken out of a part map's list under one of its keys, with no event
    /// the operator last asked for, with its binding: the scope cannot change while this view borrows it
    /// The operator that the events and faults are about: two name parts, the first after a hole.
    /// the operator-shaped names in scope, indexed for mixfix resolution as they are bound and
    /// the operators that this sequence has written behind a module
    /// the operators written behind a module in the open sequences, and where the innermost one's begin
    /// the operators' spellings of the file and of its imports that share no name part with another of them, and have none that
    /// the other of `led` and `nud`, which must never hold it
    /// the parts of the operators among those
    /// The path from the top by which this text writes the module `whole`. It is noted, so a warning that is kept goes when the path moves.
    /// the path of the `use` line whose arguments are being read, and what stands for it
    /// the paths that the host lends ([`Scoper::guest_path`])
    /// the plug-ins of the session ([`Scoper::with_plugins`])
    /// The plug-ins whose [`crate::plugin::Plugin::build`] makes the node for each use of imported
    /// the program's nesting and runs before the kernel's own probes could fire; the walkers
    /// the projection function `R.f` of the field (its site is where go-to-definition lands); of a line that the scope checker refused, the row that
    /// The raw reference of a node the builder has made, for a caller that still hands on raw
    /// The record or data type that `name` means, whose members come before the names of a module of that name.
    /// The refusal of a path from the top whose beginning `path` is no library that this text can name so, and no mount.
    /// The refused leaves that do not stop the file ([`Self::may_be_gone_past`], [`Self::enter_refused_leaves`]): each with the token that names its row, the name that it would have brought, and its refusal.
    /// The resolution table, sorted by occurrence (then site and item, so that equal rows are adjacent
    /// The rows for items that this file's `pub use` lines have made so far, which every module sees: each spelling with the item that it denotes.
    /// The rows for what is declared in the block `at`, or for the name `only`.
    /// the rows of the module's table that antt made ([`is_made`])
    /// The rows that lines have made for the table of the scope in hand. Below the header only a `pub` line makes a row of the file's.
    /// the rows that stand for their names once the header has ended
    /// The rows that were asked for so far and have not been looked up; the list is empty afterward.
    /// the same of the dotted name that the walk has just read, whose place its reader is still to say ([`Self::module_path_read`])
    /// The scoper probes `stack` (the calling thread's budget, as `antt_terms::with_large_stack` hands it
    /// The sealing that these marks and the names on an `unfolding` line give.
    /// the session has told what some `open f use *` of a record's body brings
    /// the spellings that [`Admit::header_brings`] was told, sorted: the first segments of what [`Admit::brought`] was told are among them
    /// The stretches of a host's text that antt itself read for it, or for a group below it ([`Ast::read_by_antt`]), in the text's order; but for those that lie within
    /// the syntax that this text's imports brought in: what its uses are known by here (its word, or with no word its opener), the
    /// the table of the first module to which a line gave `..`: this module takes its parameters
    /// The table of the module for which `q`, one name, is a qualifier here.
    /// the tables from which lines took definitions marked `pattern`
    /// the tables that were taken at levels, each with what [`Self::taken_at`] made of it
    /// The terms from which all that it holds is reached; not those of the groups below it.
    /// the text is read to its end.
    /// the text's constructors may share names with those of its header, which a host's do not
    /// the text's line map, for what is lexed after the text was: its owner's
    /// the token naming the field in the `open`'s list: a use is the projection by it
    /// The tokens naming what this group declares (function, sort and constructors, record and
    /// the tokens that were read as parts of operators
    /// the tree that the scope checker was made over. It keeps the trees of the terms read later
    /// the value was not typed, so the field's fixity is not known: the `open` was refused or skipped, or this reading elaborates nothing
    /// The whole table that has these rows.
    /// the word `abbrev`
    /// the word `axiom`
    /// the word `pub`
    /// the word `unfoldable`
    /// The word's last name, at the same place.
    /// the word. It is never cleared: only that word at that place matches it. If the name is not in scope, the refusal says what the option wants
    /// their names
    /// their refusals, which are told unless the file stops: then their modules may not have been fetched
    /// Their rows that denote modules: each spelling with the module's whole name.
    /// there already, not pending, not a parameter of the module whose body this block is, and
    /// this file by any road.
    /// This file's module name (for messages that cite it).
    /// this file's own module name, when it is one (messages)
    /// This file's whole table so far ([`ModuleExports`]): the names its top-level blocks declared (an anonymous
    /// This is a text for whose paths the loader fetches modules, and `mentioned` are those of [`Scoper::with_modules`] that it
    /// This is a text of a session that has a tree of modules, and `mod_lines` are the `mod` lines that the session has read so far. At each step down a dotted name they are asked first
    /// this module's children where they are given and not declared by `mod` lines ([`Self::with_given_children`])
    /// This module's children where they are given and not declared by its `mod` lines (`crate::session::Modules::children_given`):
    /// this module's children, by its `mod` lines: the name's token, and whether the line is marked `pub`
    /// this pass's call graph whose depth follows the program's nesting passes a probe of it —
    /// this scope checker builds through the surface builder). Made with the UNLIMITED stack
    /// This text is the file or module that the session's reports are about: when its header is read, the session is told
    /// those of [`Self::brought`] that a binder has bound since the last group was handed over ([`Admit::rebinds`])
    /// Those that denote modules.
    /// those that have been read, each with what it brought ([`Self::globs_read`])
    /// to the session) while descending: text nested deeper than the thread can follow is refused with
    /// Two places are read as the check that elaborates reads them, since that check goes on after a refusal there by itself.
    /// unasked, and yields to another module's import; any other counts as asked for. Nothing is
    /// unbound (module `optable`); every structure above that binds names reports to it
    /// used, whichever of them the parse settles on: those that lose can still have steered it.
    /// what [`Scoper::may_miss_more`] has noted, for [`Admit::refused_too`]
    /// What `name` means by the frames, nearest first. What is found counts as used
    /// What `name` means, if the text has bound it.
    /// what a name that is not in scope is told)
    /// what it brings ([`Admit::brought`]). Not for text that is scoped on the way: a built-in module's.
    /// what mints this text's groups and numbers its `module _` blocks (as
    /// what the `unfolding` lines of the `module _` blocks around name, and how many of these a definition has taken already ([`Self::with_the_blocks_lines`])
    /// What the first names of this text's `use` paths stand for in the module's own scope, as the loader read the header (`crate::session::tree::Tree::heads`).
    /// what the host hands to the plug-ins that build this text's uses of syntax ([`Scoper::guest_handed`])
    /// What the operator denotes here ([`OpsHere::look_up`], kept for the next call that asks the same).
    /// what the paths of the text that were read so far met covered in other modules' tables ([`Covered::through`])
    /// What the prelude, the session and the header's lines have brought.
    /// what the signatures of the file's private declarations name, for advice
    /// what the telescope of a `module _` block noted that is told in any case ([`PatternRead::always`]): for the first group under it
    /// what the text binds in this block
    /// what the text of the group in hand has bound so far ([`Admit::binds`])
    /// what this check has asked of other modules' tables
    /// What this check has asked of other modules' tables so far; the list is empty afterward ([`Asked::taken`]).
    /// What this check has looked at in the session's table of globals so far ([`Looks`]), be it in a header, in a group, or in a term that was then
    /// what this file may unfold of what its `use` lines brought: the globals whose rows said so
    /// What was asked of the mounts and of the given children, for the module's checked file.
    /// where in `levels` each spelling was put last
    /// where it is called). A
    /// Where it is not this file's header that gives the spelling to both, but the table of another module, which a path of this file goes through: that module's whole name, likewise.
    /// Where it stands: in the header, or at a path in a declaration.
    /// where it stands: the last piece of its path, through its `as` name if it has one
    /// where its last part stands
    /// where the header writes the spelling for the second time; where a glob brings one of the two, or both, where that glob stands; for a type of the prelude, where the
    /// Where the operator was declared, for the resolution table: one site, or one per
    /// where this file is several modules ([`Self::with_modules_begun`]): each with the number of its first row in the table of globals, in their order
    /// Whether `look` holds of some table, given with the characters of its name.
    /// Whether a nested action `(← t)` that is met now can be lifted: the walk stands in the expression of a `do` statement, and has come there through
    /// Whether a use of `op` could be read with some of its parts as names. `a_name(k)`: whether its k-th part could be a name. Yes if each part could, or is a part of another
    /// Whether it brings a module or an item: a leaf that is written with no braces, `use a.b.c`, brings a module, and one that is written in braces an item.
    /// whether some `where` block of the text holds an `open` line
    /// Whether the `*` of a record's line brought it: no list names it, so its token stands in no text.
    /// whether the module reached has a child of the next name (`Scoper::module_below`). They hold the lines of every module whose table this text can come to hold. Without this call the text has
    /// Whether the reading of the text has used what the leaf brought, or under a plug-in's root stepped into the module that its path begins with ([`Scoper::unused_leaves`]). `used`: [`Scoper::items_used`].
    /// Whether the text never writes the name that `leaf` brings, and has each of its items, with as much right to unfold it, under a name that it does write.
    /// Whether the walk stands in a `do` block.
    /// Whether this check has refused a `use`, `open` or `mod` line among declarations. A reading that goes on may have taken it, and so read the names below otherwise.
    /// Whether this check has refused how the operators of some term group, or has left text unread where it knew what the `*` of a record's `open` line brings. Both can hang on the type of an
    /// Whether this reading has gone on past a refusal ([`Scoper::reading_on`]).
    /// Whether this reading, one that goes on, has met a limit anywhere. A reading with other frames may then read more than this one has.
    /// Which module each file of the session is: by it the scope checker knows the module of a record that reached
    /// Which module the file `file` is, if that was said or its table is at hand.
    /// While [`Self::may_lift`]: how many locals were in scope where the statement begins, and where its block begins.
    /// while uses are being built: the report of the first of them that was found to have misused the
    /// why. A use of one is refused and told why, whatever else has that spelling (but for a constructor's name that other types share): an import's or the prelude's
    /// With no field known, a name of a `where` block's line leads to its place in the list, and the editor on from there (`crate::ide`).
    /// with no tree.
    /// words of a refusal marks too. That costs a warning at most, in a text that is refused anyway.
    /// written (exactly what [`Self::push_levels`] will push: it still checks them for clashes,
    a_plugin_was_at_fault: bool,
    a_star_was_told: bool,
    a_word_left_behind: Option<(Span, String)>,
    a_word_with_no_numeral: Option<(Span, String, &'static str)>,
    abbreviation: Option<TokIx>,
    above: Vec<b::WhereFunction<'t>>,
    absent: Vec<(String, String)>,
    again: bool,
    again: Option<TokIx>,
    alias: Option<ImportWord<'l>>,
    Ambiguous(Vec<GlobalId>),
    anothers_option: Option<(Span, String, &'static [crate::tactic::Opt])>,
    AnotherSlot,
    antt_text::print::Names::readings(name, &mut |base, _| bases.push(base.to_string()));
    applied: Vec<Applied>,
    applied: Vec<Applied>,
    around: Vec<Around<'t>>,
    aside: Vec<Option<crate::build::Group<'t>>>,
    asked: Asked,
    asked_outside: std::cell::RefCell<std::collections::BTreeSet<AskedOutside>>,
    at: Span,
    at: Span,
    at: Span,
    at: Span,
    at: Span,
    at: Span,
    at: Span,
    at_a_limit: bool,
    atoms::atoms(name).filter(|_| fixity::is_operator_name(name))
    available: Arc<LoadedModules>,
    axiom: Option<TokIx>,
    bases
    bases.retain(|base| !base.is_empty());
    behind: crate::hash::Map<(Option<Lent<'t>>, String), (Lent<'t>, Vec<String>)>,
    behind_a_block: Vec<Span>,
    behind_package: Vec<Unmarked<'static>>,
    below: layers::Below<'a>,
    Block(Meant<'s>),
    block: Option<usize>,
    BlockBinds,
    blocks: TextMap<&'a str, usize>,
    blocks_unfold: (Vec<(Span, GlobalId)>, usize),
    bound: crate::elab::Binds,
    bound: TextMap<String, usize>,
    bound_in_the_file: std::cell::OnceCell<crate::hash::TextSet<&'a str>>,
    bounds_read: crate::hash::Map<TokIx, antt_terms::level::Level>,
    brought: Option<String>,
    brought: Vec<String>,
    builder: crate::build::Builder<'t>,
    by.strip_prefix(A_NESTED_ACTION)?.strip_suffix('`')
    ByTheHost(u64),
    calls_read: usize,
    came_by_a_private_row: std::cell::Cell<bool>,
    children: Vec<(TokIx, bool)>,
    children_named: crate::hash::TextSet<String>,
    children_passed_by: Vec<(String, String)>,
    Cof,
    Cons(Vec<GlobalId>),
    Constructor,
    counts: bool,
    Covered(Covered),
    covered_by_the_walk: std::cell::RefCell<Option<Covered>>,
    covered_on_the_way: std::cell::RefCell<Vec<Covered>>,
    cst: &'a Cst,
    Declaration(&'n str),
    declared: Set<GlobalId>,
    declared_again: std::cell::Cell<Option<TokIx>>,
    Definition(&'n str),
    definitions: crate::hash::Map<GlobalId, shown::Declared>,
    DerivedName,
    Dim,
    e
    empty_groups: Vec<cst::UseLeaf>,
    empty_groups_refused: Vec<ScopeError>,
    explicit_before: bool,
    field: Option<GlobalId>,
    Fields,
    file: FileId,
    file: FileId,
    FirstPart,
    fixities: TextMap<String, (Fixity, TokIx)>,
    fn a_mount_lies_on(&self, whole: &str) -> bool {
    fn answer_beneath(&self, depth: u32) -> u32 {
    fn as_a_warning_says(&self, whole: &str) -> String {
    fn begin_group(&mut self, g: crate::build::Group<'t>) -> Option<crate::build::Group<'t>> {
    fn below_a_mount(&self, whole: &str) -> Option<(String, usize)> {
    fn binds(&mut self, name: &str, last: usize) {
    fn came_by_a_star(&self, toks: &Tokens) -> bool {
    fn check_fresh(&self, tok: TokIx, as_con: bool) -> SResult<()> {
    fn check_fresh_definition(&self, tok: TokIx) -> SResult<()> {
    fn check_fresh_for(&self, row_for: RowFor<'_>, tok: TokIx, as_con: bool) -> SResult<()> {
    fn check_fresh_in_its_block(&self, tok: TokIx, as_con: bool, opened: bool) -> SResult<()> {
    fn check_usable(&self, tok: TokIx) -> SResult<()> {
    fn check_usable_word(&self, name: &str, at: Span) -> SResult<()> {
    fn con_sites(&self, cs: &[GlobalId]) -> Vec<LeadsTo> {
    fn covers_no_library_of_a_line(&self, tok: TokIx) -> SResult<()> {
    fn end_group(&mut self, outer: Option<crate::build::Group<'t>>) -> crate::build::Group<'t> {
    fn err<T>(&self, span: Span, msg: impl Into<crate::message::Message>) -> SResult<T> {
    fn fixity(&self, op: OpId) -> Option<Fixity> {
    fn fixity_of(&self, op: OpId, winner: &Winner<'_, '_>) -> Option<Fixity> {
    fn given(by_a_host: &Option<(usize, Passes)>, at: Span) -> Vec<Applied> {
    fn given(text: &'l str, at: Span) -> ImportWord<'l> {
    fn global_res_kind(&self, g: GlobalId) -> ResKind {
    fn group_mut(&mut self) -> &mut crate::build::Group<'t> {
    fn has_used(&self, leaf: &HeaderLeaf, used: &crate::hash::Set<GlobalId>) -> bool {
    fn header(&self) -> &Lines<'a> {
    fn info(&self, op: OpId) -> OpInfo {
    fn internal<T>(&self, span: Span, what: impl std::fmt::Display) -> SResult<T> {
    fn is_a_plugins(&self) -> bool {
    fn is_a_spare_name(&self, leaf: &HeaderLeaf) -> bool {
    fn is_below(&self, last: Option<&usize>) -> bool {
    fn is_name_tok(&self, t: TokIx) -> bool {
    fn is_part(&self, text: &str) -> bool {
    fn items_used(&self) -> crate::hash::Set<GlobalId> {
    fn last(&self) -> ModuleWord<'_> {
    fn last_name(&self, t: TokIx) -> &'a str {
    fn leads_nowhere(&self, path: &str) -> crate::message::ImportRefused {
    fn level_index(&self, name: &str) -> Option<u32> {
    fn level_names(
    fn levels_of_the_module_line(&self) -> &[TokIx] {
    fn lines(&self) -> &crate::span::LineMap {
    fn lines_in_hand(&self) -> &Lines<'a> {
    fn listed_at(&self, toks: &Tokens, file: FileId) -> Option<LeadsTo> {
    fn local(&self) -> ImportWord<'l> {
    fn look_up(&self, op: OpId) -> Winner<'s, 't> {
    fn lookup_blocks(&self, name: &str) -> Option<Visible> {
    fn lookup_frames(&self, name: &str) -> Option<Visible> {
    fn lookup_local(&self, name: &str) -> Option<(usize, &Local<'t>)> {
    fn lookup_pending(&self, name: &str) -> Option<&Pending> {
    fn lost_a_name(&mut self, module: &str) {
    fn module_of_the_file(&self, file: FileId) -> Option<&str> {
    fn module_rows(&self) -> impl Iterator<Item = &ModuleRow> {
    fn mounted_as(&self, child: &str) -> Option<&(String, String)> {
    fn name(&self, op: OpId) -> &str {
    fn names_the_item(&self, g: GlobalId, at: Span) {
    fn native_child_of_the_file(&self, file: FileId) -> Option<&str> {
    fn new_group(
    fn node(&mut self, span: Span, tm: Tm) -> TmRef {
    fn notes_the_home_of(&self, g: GlobalId, at: Span) {
    fn of(word: ImportWord<'l>) -> ModuleWord<'l> {
    fn operand(&mut self, n: crate::build::Node, at: Span) -> SeqItem {
    fn pattern(&self, op: OpId) -> &[fixity::PatElem] {
    fn placed(&mut self, n: crate::build::Node, at: Span) -> TmRef {
    fn probe(&self, span: Span) -> SResult<()> {
    fn push_pending(&mut self, tok: TokIx, kind: ResKind) {
    fn qualified(&self, op: OpId) -> Option<&'s ops::Qualified> {
    fn qualified_where(&self, is: impl Fn(&ops::Qualified) -> bool) -> impl Iterator<Item = OpId> {
    fn reads_without(&self, op: OpId, a_name: &dyn Fn(usize) -> bool) -> bool {
    fn record(&mut self, occurrence: Span, to: impl Into<LeadsTo>, kind: ResKind) {
    fn record_binding(&mut self, tok: TokIx, kind: ResKind) {
    fn res_kind(kind: GlobalKind) -> ResKind {
    fn res_kind_for_the_editor(&self, g: GlobalId) -> ResKind {
    fn rows(&self) -> impl Iterator<Item = &Import> {
    fn rows_declared_in(&self, at: usize, only: Option<&str>) -> Vec<Import> {
    fn rows_of(&self, scope: usize) -> impl Iterator<Item = &Import> {
    fn sealing(&self, unfolding: Vec<(Span, GlobalId)>) -> Sealing {
    fn sections_of(&self, text: &str) -> Vec<(OpId, Vec<bool>)> {
    fn site(&self, span: Span) -> Site {
    fn sites(&self, op: OpId) -> Vec<LeadsTo> {
    fn sort_the_rows(&self, out: &mut [Import]) {
    fn span(&self, t: TokIx) -> Span {
    fn starting_with(&self, led: bool, part: &str) -> impl Iterator<Item = OpId> + '_ {
    fn table_of(
    fn text(&self, t: TokIx) -> &'a str {
    fn toks_view(&self) -> Toks<'a> {
    fn too_deep(&self, span: Span) -> ScopeError {
    fn truncate_pending(&mut self, n: usize) {
    fn type_named(&self, name: &str) -> Option<GlobalId> {
    fn type_of(&self, it: &Meant<'_>) -> Option<GlobalId> {
    fn uses_the_operators_with_the_part(&self, part: &str) {
    fn uses_the_spelling(&self, name: &str) {
    fn uses_what_is_visible(&self, v: &Visible) {
    fn where_functions_named(&self) -> Vec<TokIx> {
    fn winner(&self, op: OpId) -> Winner<'s, 't> {
    fn with_part(&self, part: &str) -> Vec<OpId> {
    fn with_the_leaves_gone_through(&self, mut used: Vec<bool>) -> Vec<bool> {
    form: Option<LeafForm>,
    form: Option<LeafForm>,
    format!(
    frame: usize,
    frames: &'s Frames<'s>,
    frames: Frames<'a>,
    free_names: Option<unbound::Free>,
    from_private_rows: Vec<Unmarked<'static>>,
    Generated,
    given_children: Vec<Unmarked<'static>>,
    Global(GlobalId),
    Global(GlobalId),
    globals: &'s GlobalTable,
    globals: Looked<'a>,
    globs: Vec<glob::Glob>,
    globs_read: Vec<GlobRead>,
    group: Option<crate::build::Group<'t>>,
    handed: Vec<(String, Var<'t>)>,
    head: OpenedHead,
    head_of_a_line: Option<(TokIx, GlobalId, Passes)>,
    header_told: bool,
    heads: Arc<crate::session::tree::Heads>,
    hidden: Hiddens,
    homes: Arc<crate::hash::Map<FileId, String>>,
    if refuses_a_part && !said {
    if_unused: Vec<(String, Span, Option<GlobalId>, usize)>,
    in_a_do_block: bool,
    in_a_probe: bool,
    in_force: late_lines::InForce,
    in_hand: (bool, Sealing),
    in_mutual: bool,
    in_private: bool,
    in_the_body: bool,
    in_unfoldable: bool,
    index: &'s OpIndex,
    IndexForgets,
    IndexForgetsUntold,
    IndexInvents,
    instance: Option<TokIx>,
    instances_above: Vec<InstanceTold>,
    item: GlobalId,
    items: std::cell::RefCell<crate::hash::Set<GlobalId>>,
    items: Vec<GlobalId>,
    keeps_its_imports: bool,
    kind: crate::ast::BinderKind,
    kind: crate::matter::scope::OwnerKind,
    kind: ResKind,
    known: Option<TextSet<&'a str>>,
    labels: Vec<String>,
    labels: Vec<TokIx>,
    labels_before_as: Vec<(TokIx, TokIx)>,
    last: std::cell::RefCell<Option<(OpId, Winner<'s, 't>)>>,
    LastPart,
    LayerDoesNotReport,
    leaf_brought: (bool, bool),
    least_of: TextMap<String, String>,
    leaves: Vec<HeaderLeaf>,
    leaves_by_name: std::cell::OnceCell<Arc<LeavesByName<'a>>>,
    left: usize,
    left_sides: Vec<Option<SResult<LeftSides>>>,
    lent: TextSet<String>,
    let a_word = |c: char| c.is_whitespace() || c == '(' || c == ')';
    let finding = crate::matter::scope::Finding::AlreadyANameOfThisModule {
    let finding = crate::matter::scope::Finding::DeclaredAlreadyInThisBlock { name };
    let mut bases = Vec::new();
    let name = Scoper::name_spelling(name);
    let refuses_a_part = matches!(e.message.matter(), Some(Matter::Scope(found)) if matches!(**found, Finding::PartCannotStandHere { .. }));
    let said = (e.message.added().iter()).any(|added| {
    let t = (action.strip_prefix("(←"))
    level_places: TextMap<&'a str, u32>,
    levels: Passes,
    levels: Vec<TokIx>,
    lhs: ClauseLhs,
    libraries: Option<Arc<[String]>>,
    lift_from: (usize, usize),
    lifts: Vec<Lift<'t>>,
    lines: (
    lines: layers::Lines<'a>,
    lines_of: usize,
    Listed(OpsKey),
    Local(usize),
    Local(usize, &'s Local<'t>),
    LocalBinds,
    LocalLeaves,
    locals: &'s Locals<'t>,
    locals: Locals<'t>,
    locals_base: usize,
    made_by: crate::matter::scope::MadeARow,
    made_rows: Vec<Import>,
    marked: Vec<Arc<ModuleExports>>,
    marked_here: std::cell::OnceCell<Vec<TokIx>>,
    may_lift: bool,
    may_unfold: Set<GlobalId>,
    members_known: std::cell::RefCell<crate::hash::Map<GlobalId, Members>>,
    mentioned: Option<Vec<String>>,
    missed: Vec<(Span, ScopeError)>,
    mod_lines: Option<Arc<crate::session::tree::ModLines>>,
    mod_lines_for_the_leaves: Option<Arc<crate::session::tree::ModLines>>,
    ModLine(&'n Unmarked<'n>),
    module: ModuleWord<'l>,
    module: Option<ModuleId>,
    module: String,
    module_name: Option<String>,
    ModuleBrought(&'n Unmarked<'n>),
    modules: Vec<crate::build::Module<'t>>,
    modules_begun: Vec<(u32, String)>,
    mounts: antt_text::show::Mounts,
    name: &str,
    name: ImportWord<'l>,
    name: String,
    name: String,
    name: TokIx,
    name: TokIx,
    name: Unmarked<'l>,
    named: named::Blocks<'a, 't>,
    names: TextMap<String, Visible>,
    names: usize,
    names_alone: Vec<String>,
    names_may_be_lent: Option<ScopeError>,
    names_of_refused_leaves: Vec<GlobalId>,
    next_module: u32,
    no_module_has: std::cell::RefCell<TextSet<String>>,
    not_at_hand: Vec<String>,
    noted_by_a_telescope: Vec<PatternRead>,
    Nothing,
    of: (TokIx, TmRef, u32),
    of_a_clause: bool,
    OfABlock(Box<Scoped>, Option<OpenedValue>),
    OfAClause(Box<b::WhereFunction<'t>>, OpenedValue),
    offering_an_open: bool,
    op: Node,
    Opened(u32),
    opened: &'s [Opened],
    opened: Vec<Opened>,
    opened_alone: Vec<String>,
    opened_names: Set<String>,
    opened_values: Set<String>,
    opens_in_a_clause: std::cell::OnceCell<bool>,
    operator_parts: Vec<String>,
    operators: TextSet<String>,
    ops: OpIndex,
    ops_read: u64,
    ops_walked: u64,
    options: &'static [crate::tactic::Opt],
    OtherRole,
    owed: std::cell::Cell<bool>,
    Own(crate::matter::scope::OwnPart),
    OwnWhere,
    parameters_of: std::cell::OnceCell<Arc<ModuleExports>>,
    Part,
    parts: std::cell::RefCell<crate::hash::TextSet<String>>,
    parts: TextMap<String, usize>,
    passed_by: Vec<(String, Arc<ModuleExports>, String)>,
    passed_over: bool,
    passes_unknown_members: bool,
    pattern: Option<TokIx>,
    pattern_mode: bool,
    patterns_read: Vec<PatternRead>,
    Pending(&'s Pending),
    pending: &'s Pendings,
    pending: Pendings,
    plugins: crate::plugin::Plugins,
    private: bool,
    private_globals: Set<GlobalId>,
    private_links: Vec<String>,
    projs: Vec<TokIx>,
    pub at: Span,
    pub errors: Vec<ScopeError>,
    pub fn asked(&self) -> std::collections::BTreeMap<String, [AskedOfView; 2]> {
    pub fn at(&self) -> Span {
    pub fn declare(&mut self, tok: TokIx, g: GlobalId) -> SResult<()> {
    pub fn declared_names(&self) -> Vec<TokIx> {
    pub fn declares(&self, declare: &mut dyn FnMut(TokIx, GlobalKind) -> GlobalId) {
    pub fn exports(&self) -> Vec<Import> {
    pub fn finish(mut self) -> Vec<Resolution> {
    pub fn import(&mut self, i: Import) {
    pub fn items_passed_on_to_all(&self) -> Vec<(String, GlobalId)> {
    pub fn kind(&self) -> &'static str {
    pub fn module_exports(&self, module: String) -> ModuleExports {
    pub fn modules_passed_on_to_all(&self) -> Vec<(String, String)> {
    pub fn named(mut self, module: &str) -> Self {
    pub fn new(
    pub fn paths(&self) -> Vec<PathRead> {
    pub fn qualify(&mut self, q: &str, exports: Arc<ModuleExports>) {
    pub fn sought(&self) -> Vec<String> {
    pub fn telling_what_it_brings(mut self) -> Self {
    pub fn walked(&self) -> Vec<Walked> {
    pub fn with_absent(mut self, absent: Vec<(String, String)>) -> Self {
    pub fn with_given_children(mut self, given_children: Vec<String>) -> Self {
    pub fn with_homes(mut self, homes: Arc<crate::hash::Map<FileId, String>>) -> Self {
    pub fn with_loaded(mut self, available: Arc<LoadedModules>) -> Self {
    pub fn with_mentioned(mut self, mut mentioned: Vec<String>) -> Self {
    pub fn with_modules(self, available: Arc<Available>) -> Self {
    pub fn with_plugins(mut self, plugins: crate::plugin::Plugins) -> Self {
    pub fn with_private_links(mut self, private_links: Vec<String>) -> Self {
    pub module: String,
    pub names: Vec<String>,
    pub rooted: bool,
    pub spelling: String,
    pub through: Option<String>,
    pub(crate) brings_nothing: bool,
    pub(crate) const OPERATOR: &str = "◌⊕◌⊖◌";
    pub(crate) fn any(&self, look: impl Fn(&str, &Arc<ModuleExports>) -> bool) -> bool {
    pub(crate) fn asked_outside(&self) -> std::collections::BTreeSet<AskedOutside> {
    pub(crate) fn below(&self) -> impl DoubleEndedIterator<Item = &Scoped> {
    pub(crate) fn below_mut(&mut self) -> impl Iterator<Item = &mut Scoped> {
    pub(crate) fn blocks(&self) -> Vec<ModuleId> {
    pub(crate) fn by_the_mounts(&self, path: &str) -> Option<(String, usize)> {
    pub(crate) fn declare_given(&mut self, g: GlobalId, open: bool) -> Result<(), String> {
    pub(crate) fn definitions_in_patterns(&self) -> Vec<GlobalId> {
    pub(crate) fn enter(&mut self, name: &Unmarked<'_>, table: Arc<ModuleExports>) {
    pub(crate) fn get(&self, name: &Unmarked<'_>) -> Option<&Arc<ModuleExports>> {
    pub(crate) fn has(&self, name: &Unmarked<'_>) -> bool {
    pub(crate) fn has_gone_on(&self) -> bool {
    pub(crate) fn has_passed_over(&self) -> bool {
    pub(crate) fn holes(&self, tk: Toks<'_>) -> crate::elab::meta::HolesOfTheText {
    pub(crate) fn in_words(&self) -> impl Iterator<Item = (&str, &Arc<ModuleExports>)> {
    pub(crate) fn keeping_its_imports(mut self, keeps: bool) -> Self {
    pub(crate) fn levels_of_another(&self) -> Option<u32> {
    pub(crate) fn looked_at(&self) -> &LookedAt {
    pub(crate) fn may_have_read_less(&self) -> bool {
    pub(crate) fn members(&self) -> Vec<TokIx> {
    pub(crate) fn met_a_limit(&self) -> bool {
    pub(crate) fn missed(&self) -> Vec<Missed> {
    pub(crate) fn module_brought_as(&self, q: &str) -> Option<Arc<ModuleExports>> {
    pub(crate) fn names_opened(&self) -> Vec<TokIx> {
    pub(crate) fn of_files(&self) -> impl Iterator<Item = (&str, &Arc<ModuleExports>)> {
    pub(crate) fn of_module(&self, module: &str) -> Option<(Unmarked<'_>, &Arc<ModuleExports>)> {
    pub(crate) fn passing_over_what_is_known(mut self) -> Self {
    pub(crate) fn pattern_variables<'a>(&'a self, tk: Toks<'_>) -> Vec<PatternVariable> {
    pub(crate) fn read_once_with(mut self, mod_lines: Arc<crate::session::tree::ModLines>) -> Self {
    pub(crate) fn reading_on(mut self) -> Self {
    pub(crate) fn refused_a_line(&self) -> bool {
    pub(crate) fn remove(&mut self, name: &Unmarked<'_>) {
    pub(crate) fn roots(&self) -> Vec<TmRef> {
    pub(crate) fn shared_names(&self) -> Vec<&Vec<GlobalId>> {
    pub(crate) fn shared_names_mut(&mut self) -> Vec<&mut Vec<GlobalId>> {
    pub(crate) fn sorted(&self) -> impl Iterator<Item = (Unmarked<'_>, &Arc<ModuleExports>)> {
    pub(crate) fn tactic_calls(&self) -> Vec<(&Scoped, GlobalId, bool, Span)> {
    pub(crate) fn taken_from(&self) -> impl Iterator<Item = (Unmarked<'_>, &Arc<ModuleExports>)> {
    pub(crate) fn unused_leaves(&self) -> Vec<Span> {
    pub(crate) fn used_leaves(&self) -> Vec<Span> {
    pub(crate) fn waits_on(&self) -> Option<&str> {
    pub(crate) fn what_antt_read(&self) -> Vec<Span> {
    pub(crate) fn with_heads(mut self, heads: Arc<crate::session::tree::Heads>) -> Self {
    pub(crate) fn with_libraries(mut self, libraries: Option<Arc<[String]>>) -> Self {
    pub(crate) fn with_libraries_not_at_hand(mut self, libraries: Vec<String>) -> Self {
    pub(crate) fn with_lines(mut self, lines: &'a crate::span::LineMap) -> Self {
    pub(crate) fn with_mod_lines(mut self, mod_lines: Arc<crate::session::tree::ModLines>) -> Self {
    pub(crate) fn with_mod_lines_for_the_leaves(
    pub(crate) fn with_modules_begun(mut self, begun: Vec<(u32, String)>) -> Self {
    pub(crate) fn with_mounts(mut self, mounts: antt_text::show::Mounts) -> Self {
    pub(crate) held_as: Option<AsksTheKernel<'a>>,
    pub(crate) last_listed: Option<(Span, Head)>,
    pub(crate) lent_levels: &'a [(crate::names::Name, u32)],
    pub(crate) ops_walked_in_all: u64,
    pub(crate) ops_walks: u64,
    pub(crate) places_compared: std::cell::Cell<u64>,
    pub(crate) tactics_refused: Vec<GlobalId>,
    public: bool,
    public: bool,
    public: Option<TokIx>,
    qualified: &'s [ops::Qualified],
    qualified: (Vec<ops::Qualified>, usize),
    qualifier: Option<ModuleWord<'l>>,
    read_as_libraries: Vec<Unmarked<'static>>,
    read_once: bool,
    reads_on: bool,
    rebound: Vec<String>,
    refusals_passed: Vec<ScopeError>,
    refused_a_grouping: bool,
    refused_a_line: bool,
    refused_leaves: Vec<(TokIx, String, ScopeError)>,
    rename: Option<ImportWord<'l>>,
    resolutions: Vec<Resolution>,
    Role,
    row: GlobalId,
    s.frames.pop(&mut s.ops);
    ScopeError::of(at, finding)
    ScopeError::of(at, finding)
    set: Option<&'static str>,
    settled: usize,
    settled: usize,
    shapes: &'static [crate::tactic::Shape],
    shared: TextMap<String, (Vec<GlobalId>, bool, Vec<GlobalId>)>,
    shares_names: bool,
    SiblingsWhere,
    signatures: Vec<InHand>,
    site: Site,
    Skeleton,
    skip_fresh: bool,
    span: Span,
    spellings: std::cell::RefCell<crate::hash::TextSet<String>>,
    src: &'a str,
    stack: antt_terms::StackBudget,
    stated: crate::hash::Map<GlobalId, Vec<GlobalId>>,
    sticks: Option<ScopeError>,
    stopped_at_one_of_two: std::cell::Cell<bool>,
    syntax: bool,
    syntax: bool,
    syntax: Option<usize>,
    syntax: Vec<(String, Arc<ModuleExports>, String, String, Span)>,
    tables: TextMap<String, Arc<ModuleExports>>,
    Tactic(TacticAt),
    taken_from: NamedTables,
    Term(Node),
    Term,
    text: &'l str,
    through: Option<Unmarked<'static>>,
    tok: TokIx,
    toks.generated(name).is_some_and(|(_, g)| &*g.by == AN_OPEN)
    toks: &'a Tokens,
    toks: &'s Tokens,
    twice: Vec<GlobalId>,
    ty: ExprId,
    unfoldable: bool,
    unfoldable: bool,
    unfoldable: Option<TokIx>,
    unfoldable_globals: Set<GlobalId>,
    unfolds: bool,
    unknown: Vec<(String, usize)>,
    Unlisted(OpsKey),
    Unmarked::of(item) == *module
    unread: std::cell::Cell<bool>,
    untyped: bool,
    use crate::matter::scope::{Finding, Note};
    use crate::matter::{Added, Matter};
    use_at_fault: Option<ScopeError>,
    uses: Uses,
    uses_at_work: u32,
    uses_met: u64,
    using: Vec<ImportItem<'l>>,
    val: Node,
    views: std::cell::RefCell<Vec<(Arc<ModuleExports>, Arc<ModuleExports>)>>,
    waiting_lines: Vec<(&'a cst::UseDecl, (bool, bool))>,
    waits_on: Option<String>,
    watermark: std::cell::Cell<u32>,
    went_on: bool,
    Where(TokIx),
    Where(TokIx),
    whole: &'a Cst,
    whole: &'l str,
    within: usize,
    written: Dotted<'n>,
    written: Option<&'static str>,
    written: Option<&'static str>,
    written: Option<(String, Option<Fixity>)>,
    x: Var<'t>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
    };
    };
    };
    }};
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[cold]
#[cold]
#[cold]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Default)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, PartialEq, Eq)]
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[inline(never)]
#[inline(never)]
#[non_exhaustive]
#[non_exhaustive]
) -> ScopeError {
// (a macro reaches only the modules that are declared after it)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! admitting the group or, ahead of that, by declaring them; so this module never sees the kernel.
//! an error within one.
//! constructors); then the block frames — a `where` block's names, the file's names declared so
//! editor tooling reads. It runs per declaration group, in file order: a group's names enter
//! far, names brought in by `use` lines and the prelude. Shadowing is allowed between scopes and is
//! function in its own clauses, mutual siblings, a data declaration's sorts and earlier
//! members of the group being scoped that are not admitted yet (*pending*: the
//! Scope checking (spec §3): names to binding sites, application sequences and left-hand
//! scope when the session that drives it has given them their ids (the [`Admit`] callback), by
//! Scopes, innermost first: the *locals* (pattern variables, `let`/λ/Π-bound names and, below
//! sides through mixfix resolution (§2.4), patterns recognized, implicit structure kept
//! syntactic — producing the [`crate::ast`] the elaborator consumes and the *resolution table* the
//! them, the telescopes of enclosing `module _ (Γ)` blocks — one vector, innermost last); the
/// ([`crate::session::is_builtin_module`]), so none is looked for as a file, whether or not an extension ships it.
/// ([`fixity::Operators`]): the names the index has bound there — locals only below
/// ([`Scoper::check_fresh`]) and for the session's of a group that a host gives, so that the two cannot differ.
/// (A leaf that nothing uses is warned of too, and is kept apart: [`Scoper::unused_leaves`].)
/// (docs/surface-syntax.md §2.2 "record", open).
/// [`NamedTables::enter`] and [`NamedTables::remove`] write it, and keep an index by module, so that [`NamedTables::of_module`] needs no walk of the map.
/// `[syntax] name [as rename]`.
/// `e` arose inside a λ, a `let` or a `do` block that ends a sequence. If it refuses a name part for
/// `name` takes the action's place, since an action that is left standing runs again. The statement is `name ← …` where the words were cut, and where they
/// `R.f` is the field `f` of the record `R`, and not the `f` of the module `c.R`. It is warned of: in the file whose header it is, and in a file whose path goes
/// `two'`, `two''`, then `two3`, `two4` and so on ([`antt_text::print::Names::readings`]).
/// `watermark`, the depth of the context where the sequence being read begins, or the body of a Σ binder in it — each denoting
/// A clause whose `where` block is being read.
/// A field of a record type with no name: its label, its binder and its type.
/// A field's binder, its type, and the list of the `open` line under it.
/// A function whose clauses are being read.
/// A leaf of a `use` line gives one or the other, and a glob neither.
/// A list of the part maps that holds an operator, or must not.
/// A map from names (qualifiers, or modules' names as the lines spell them) to modules' tables. Only
/// A member of the group being scoped, not admitted yet.
/// A module's name on an import line, or the name that the line gives a module here.
/// A nested action `(← t)` that is lifted out of a statement ([`Scoper::do_from`]): the `◌>>=◌` that its block looked up, `t`, the variable that stands
/// A spelling that a header gives both to an item that has members and to a module, where a member covers a name of the module:
/// A tactic that a name was resolved to: its row, its shapes, options and set, and the row's site.
/// another binder with none), else a pending member of the group, else the innermost block's
/// binding, else the import. That is read here, when a name part is met, from the same
/// borrows all of the scope checker).
/// debug assertions, which antt's tests are built with, so that the walk runs more often there.
/// hold a `do` block, whose lines they have laid on one.
/// How a signature binds a name ([`Scoper::bound_by_telescope`]).
/// How many steps [`Scoper::check_all_ops`] may be charged for each sequence item read. It is 16 with
/// How the maker of the variable that stands for a nested action is given ([`crate::names::Origin::Generated`]) begins: "the nested action `(← t)`".
/// in its place, and that place, brackets and all.
/// name. A file's first token is none: it is the virtual one that opens the file's body (`crate::layout::layout`).
/// One leaf of a `use` line, as [`Scoper::words_of_a_leaf`] takes it.
/// One leaf of the header's `use` lines, as [`Scoper::unused_leaves`] wants it.
/// One name an `open t use {…}` brought into a block: which field, of what value
/// One name of an import line: what it spells, and where it stands or, for a line given as data,
/// sequence's end (`if λ x. x then a else b`): say so, once. (Out of line: its caller recurses as deep as the text nests.)
/// Something in a module's header, or in a path of its text that goes by another module's header, that is likely not what its author meant. It is warned of and refuses nothing: no
/// structures name lookup reads; nothing is copied per sequence.
/// that a line brings, an item beside a child module.
/// The binding an operator name resolves to at a point.
/// The body of [`Scoped::shared_names`] and of its twin: one text, so that the two come to the same places. These must be all the places at which a
/// The current group's arena, to read (a field path, so that other fields stay free to borrow).
/// The current group, to call a former on (a field path, as `ast!`: [`Scoper::group_mut`]
/// The leaves of a text's `use` lines, each with its line, by the name that it brings.
/// The left side of each clause of a function, with the clause's place.
/// The maker of the name that stands for the value of an `open` line.
/// The marks in front of a declaration ([`cst::Decl::Marked`]), as written.
/// The module that the first `names` names of a leaf's whole path lead to is taken at `levels`.
/// The most bytes of a nested action's words that are kept for showing; a longer one ends in ` …)`.
/// The operators usable at one point of the file, as the mixfix resolver queries them
/// The parts of `name`, if it is an operator's.
/// The refusal of a group that a host gives, which declares `name` at `at` a second time.
/// The refusal, at `at`, of a declaration of `name`, which `made_by` has made a row of the module's table already: for the scope checker's own check of a text
/// The spellings of which `name` may be antt's display with a suffix added. The display tells a variable from something else of its spelling by a suffix:
/// The token of an anonymous pattern that stands for something refused ([`Scoper::reading_on`]). An anonymous pattern's token must be no
/// The value of an `open`, as each use of a name projects from it: [`Opened::head`], and the projections written on it.
/// The words of the nested action, `(← t)`, that made a generated binder whose maker is given as `by`; `None` if another made it.
/// through that module's table and ends at such a member ([`Covered::through`]).
/// tree holds candidates, since the read-back of a print does not compare their order (`GroupKey::con_set`). `$binds` is told of each name that a case's or a clause's pattern binds, and `$passes` of each term.
/// verdict and no exit status moves by it.
/// What [`Scoper::import_line`] reads: one module, and the name that the module itself gets here or the item that is taken from it.
/// What [`Scoper::plant`] does. The first three are honest events, reported as they should be.
/// What a local binder ranges over, as far as the syntax says.
/// What a name at an item of a sequence stands for.
/// What a name written behind the name of a record or a data type is ([`Scoper::member_behind`]).
/// What a refused declaration that writes `[ ]` is told, where `[]` is in scope.
/// What a row of the module's table is to be made for, under which name ([`Scoper::row_spelled_for`]).
/// What a spelling denotes in a block frame.
/// What a statement `e` of a `do` block calls, if another comes after it.
/// What ends `[ a, b ]`.
/// What has a member, for [`Scoper::member_behind`]: which kind of thing, which item, and how the text writes it.
/// What puts an element of `[ a, b ]` before the rest ([`Scoper::list`]).
/// What the fields below the first `open f use *` of a record's body write. Each number counts fields from the record's end, and tells the last field that writes the word.
/// what the innermost layer binding it says: a local (a module parameter with its block's fixity,
/// What the reading of a text has used of what its header brought ([`Scoper::unused_leaves`]). (Behind cells: the readers of names take `&self`.)
/// What the scope checker makes of an `open` line ([`Scoper::open_line`]).
/// What the statement `b ← e` of a `do` block calls ([`Scoper::expr_do`]).
/// What to write so that `name` names what the nested action of the words `action`, `(← t)`, gave: the statement `name ← t`, where it goes, and that
/// where it is reported.
/// Whether the item spelled `item` and the module named `module` are two things under ONE NAME, of which a module's table takes only one: a declaration beside a module
/// which no operator is open there, the part may have been meant for an operator begun before the
/// Why a module named `Prim.Native.X`, or like a child of that, is not to be had: every such name counts as a built-in module's
/// Why a name cannot be used where the scoper stands ([`Scoper::hidden`]).
const A_NESTED_ACTION: &str = "the nested action `";
const ACTION_WORDS_CAP: usize = 120;
const AN_OPEN: &str = "an `open`";
const LIST_NIL: &str = "[]";
const NO_EMPTY_LIST: &str = "`[ ]` is the empty system; the empty list is written `[]`";
const NO_NAME: TokIx = TokIx(0);
enum Behind {
enum Hidden {
enum Named {
enum OpenedHead {
enum OpenLine<'t> {
enum RowFor<'n> {
enum Visible {
enum Winner<'s, 't> {
fn noting_how_far_a_tail_reaches(mut e: ScopeError) -> ScopeError {
fn parts_of(name: &str) -> impl Iterator<Item = &str> {
fn self_pop_where_frame(s: &mut Scoper<'_, '_>) {
fn with_the_displays_suffix_off(name: &str) -> Vec<String> {
impl Applied {
impl fixity::Operators for OpsHere<'_, '_> {
impl HeaderWarning {
impl Marks {
impl NamedTables {
impl Opened {
impl OpsFault {
impl Scoped {
impl WordsBelow {
impl<'a, 't> Scoper<'a, 't> {
impl<'l> ImportItem<'l> {
impl<'l> ImportWord<'l> {
impl<'l> ModuleWord<'l> {
impl<'s, 't> OpsHere<'s, 't> {
macro_rules! ast {
macro_rules! grp {
macro_rules! shared_names {
mod binding;
mod blocks;
mod decls;
mod exports;
mod expr;
mod found;
mod glob;
mod guests;
mod header;
mod imports;
mod late_lines;
mod layers;
mod locals;
mod means;
mod members;
mod named;
mod nested;
mod open;
mod operands;
mod ops;
mod optable;
mod paths;
mod patterns;
mod plain_names;
mod scoped;
mod shown;
mod tables;
mod tactic_calls;
mod unbound;
pub enum HeaderWarning {
pub enum LocalKind {
pub struct Covered {
pub struct Scoper<'a, 't> {
pub use exports::*;
pub use glob::{Brought, GlobRead};
pub use scoped::*;
pub use tables::*;
pub(crate) const DO_BIND: &str = "◌>>=◌";
pub(crate) const DO_THEN: &str = "◌>>◌";
pub(crate) const LIST_CONS: &str = "◌∷◌";
pub(crate) const NO_EXTENSION_SHIPS_IT: &str = "a `Prim.Native.…` module belongs to a native extension, and this session was offered none that ships it (`antt --help` lists those that `--allow-native-ext` and the project file's \"native-extensions\" take)";
pub(crate) const OPS_CHECK_SHARE: u64 = if cfg!(debug_assertions) { 16 } else { 1 };
pub(crate) enum OpsFault {
pub(crate) enum OpsKey {
pub(crate) fn a_declaration_wants_a_name_that_is_a_row(
pub(crate) fn declared_already(name: &str, at: Span) -> ScopeError {
pub(crate) fn how_to_name_what_it_gave(name: &str, action: &str) -> String {
pub(crate) fn names_an_opened_value(toks: &crate::token::Tokens, name: TokIx) -> bool {
pub(crate) fn nested_action_of(by: &str) -> Option<&str> {
pub(crate) fn takes_the_name(item: &str, module: &Unmarked<'_>) -> bool {
pub(crate) mod term_names;
pub(crate) struct NamedTables {
pub(crate) use found::{name_part, operator_as_kept, operator_named};
pub(crate) use header::Told;
struct Applied {
struct Around<'t> {
struct BoundSo {
struct Frame<'a> {
struct HeaderLeaf {
struct ImportItem<'l> {
struct ImportWord<'l> {
struct ImportWords<'l> {
struct InHand {
struct Leaf<'l> {
struct Lift<'t> {
struct Marks {
struct ModuleWord<'l> {
struct Opened {
struct OpsHere<'s, 't> {
struct OwnerBehind<'n> {
struct Pending {
struct TacticAt {
struct Uses {
struct WordsBelow {
type FieldBelow<'a> = (TokIx, ExprId, Option<&'a cst::UsingList>);
type FieldRead<'t> = (TokIx, Var<'t>, TmRef);
type LeavesByName<'a> = TextMap<&'a str, Vec<(&'a cst::UseDecl, cst::UseLeaf)>>;
type LeftSides = Vec<(ClauseLhs, Span)>;
type Members = (Vec<GlobalId>, Arc<TextSet<String>>);
type OpenedValue = (OpenedHead, Vec<TokIx>);
type SResult<T> = Result<T, ScopeError>;
use antt_text::atoms::{self, Unmarked};
use crate::artifact::AskedOutside;
use crate::ast::*;
use crate::build::{self as b, Bind, Blank, LamBind, LetBind, Node, NodeSort, TuplePattern, Var};
use crate::cst::{self, Cst, DeclId, ExprId, Item};
use crate::fixity::{self, OpId, OpInfo, SeqItem};
use crate::hash::{Set, TextMap, TextSet};
use crate::message::{OwnScope, WhyNot};
use crate::session::entry::{BoundBy, LeafForm, Lent, PatternVariable};
use crate::session::tree::Link;
use crate::span::Span;
use crate::token::{TokIx, TokKind, Tokens};
use found::Plain;
use layers::{Came, Clash, FILE, Frames, HEADER, Hiddens, Lines, Meant, Pendings};
use locals::{Local, Locals};
use means::{Begins, ByTheTree, Dotted};
use optable::OpIndex;
use std::sync::Arc;
use tactic_calls::ReadSoFar;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
