







































                        (row.global, row.unfold)
                        .extend((!it.passes.is_empty()).then(|| (text.clone(), it.passes.clone())));
                        antt_text::show::Ways::rank(it)
                        let named = self.asked.named(&exports, rest);
                        let row = named.iter().find(|i| is_def(i.global))?;
                        named.extend(b.names.iter().map(|name| self.text(*name)));
                    && !said.is_a_field(row.global))
                    && file != table.file
                    && let Some(home) = self.home_of(row.global)
                    && said.name(row.global) == row.spelling
                    && self.header().imports.denotes(name).is_none()
                    && self.lookup_frames(name).is_none()
                    && self.taken_from.of_module(home).is_none()
                    && table.passes(row).is_empty()
                    *best = std::cmp::min_by_key(*best, &table.module, |it| {
                    .any(antt_text::atoms::has_a_hole)
                    .chain(body.split(|c: char| !c.is_alphanumeric() && c != '_'))
                    .into_iter()
                    .map(|row| (row, Ok(row.global))),
                    .then(|| (spelling.clone(), Ok(g)))
                    // (a dotted spelling that is no module's path here cannot be written: say, a whole name behind a `use`d name that is
                    // spelled like its library)
                    brought: Self::fixity_declared(Some(brought)).expect("given"),
                    false => part.starts_with(&**known_by),
                    false => says.spellings.push(child),
                    false => Vec::from_iter(it.listed()),
                    for_a_line.extend(this.written_the_long_way((decls, mounted), &sealed));
                    if let cst::Binder::Typed(b) | cst::Binder::Implicit(b) = binder {
                    let best = best.or_insert(&table.module);
                    let best = by.entry(format!("{home}.{}", row.spelling));
                    name: s.named_at(at),
                    names.push((text, GlobalId(g)));
                    None => (*told, self.may_unfold.contains(told)),
                    None if spelling.contains('.') => return None,
                    passes
                    return Some((spelling.clone(), told.clone()));
                    Some((exports, rest)) => {
                    taken.extend(o.using.items.iter().map(|it| it.local()));
                    taken.extend(u.leaves(false, false).iter().map(cst::UseLeaf::local));
                    theirs.entry(text).or_default().push(name);
                    true => it.listed_among(few.iter().copied()),
                    true => part == known_by,
                    true => says.words.push((Of::AChild, child)),
                    || !(self.header().through_rows.iter()).any(|(through, _)| through == q)
                    }
                    }
                    });
                !name.contains('.') && fixity::is_operator_name(name) && alone(name)
                !self.src.contains(name.as_str())
                && !(self.module_rows()).any(|row| takes_the_name(it, &row.spelling))
                && ![name, row.name]
                && !matches!(row.kind, GlobalKind::Con { .. } | GlobalKind::Field { .. })
                && !name.contains('.')
                && !self.frames[FILE].shared.contains_key(*it)
                && !self.rows().any(|row| row.public && row.spelling == *it)
                && header.is_asked_for(name, false)
                && self.own_child_named(it).is_none()
                &b.names,
                &b.spelling,
                (body.split(|c| !crate::token::is_name_char(c)))
                (g == *told && is_def(g) && (may || from_below(g)))
                (row.public
                (self.errors).extend(own.and_then(|own| self.restates(fixity, own).err()));
                (self.frames).declare_fixity(name.to_string(), fixity, at, &mut self.ops);
                (self.frames).share((FILE, name), (fixity, [true, false]), &mut self.ops);
                .chain((1..).map(|k| format!("X{k}")))
                .chain(in_brackets)
                .chain(self.header().imports.spellings()))
                .collect()
                .collect(),
                .collect();
                .filter(free)
                .header()
                .held_against(name)
                .imports
                .is_some_and(|(home, here)| ModuleExports::seen_whole_from(home, here))
                .map(move |m| (name, m.global))
                .map(|(_, table)| table.module.clone()))
                .map(|(row, it)| (format!("{behind}.{}", row.spelling), it))
                .map(|s| s.0.clone())
                .qualifiers
                .sorted()
                .take(crate::report::TRIAL_RUNS as usize + 1)
                .then_some(file)
                // (one named `Prim` hides the prelude's qualifier, which is always among the spellings)
                // (only what the other has too is kept below)
                // (the definition that the line would take the spelling for, and whether its row lets this file unfold it)
                // (the help takes the first that fits: so those of fewer names first, each kind in its order)
                _ => Arc::clone(&row.table),
                _ => taken.extend((self.group_names(d).into_iter().flatten()).map(|(tok, ..)| tok)),
                _ => true,
                _ if row.table.block_in > 0 => self.as_this_file_sees(&row.table),
                b.at.end,
                b.at.start,
                c.names.iter().map(move |x| format!("{head}.{x}"))
                continue;
                crate::matter::scope::Finding::FixityOfASharedConstructor {
                cst::Decl::Module { body, .. } => todo.extend(body.items.iter()),
                cst::Decl::Module { name: Some(_), .. } if !opened => {}
                cst::Decl::Mutual(b) => todo.extend(b.items.iter()),
                cst::Decl::Open(_) => {}
                cst::Decl::Open(o) if opened => {
                false => whole.into(),
                for (text, g) in listed {
                for binder in params {
                for mounted in [false, true] {
                for_a_line.sort_by_cached_key(|(spelling, _)| spelling.split('.').count());
                if counts(row).is_some()
                if let Some((text, _)) = name.rsplit_once('.') {
                is_a_name.then(|| antt_text::show::first_name(self.text(t)))
                let (g, may) = match self.module_path(Dotted::plain(spelling)) {
                let (to, _) = self.module_path(Dotted::plain(&format!("{behind}._")))?;
                let at = own.map_or(at, |it| it.1);
                let behind_it = beside.unlisted.binary_search_by(|of| of.text.cmp(&it.text));
                let few = theirs.get(&*it.text).map_or(&[][..], |all| &all[..]);
                let file = self.globals.file_of(row.global);
                let fixity = self.frames.fixity(self.frames.top(), name);
                let for_a_line = names.iter().filter(|it| sealed(it.1));
                let head = &c.spelling;
                let is_a_name = matches!(self.toks.kind(t), TokKind::Name | TokKind::QName);
                let listed = match behind_it.is_err() && few.len() < it.items.places() {
                let mut for_a_line = Vec::from_iter(for_a_line.map(|it| (it.0.clone(), Ok(it.1))));
                let Ok(told) = told else {
                let own = self.frames[self.frames.top()].fixities.get(name).copied();
                line @ cst::Decl::Use(u) if opened && !line.is_of_the_header() => {
                match child == crate::session::PRIM_MODULE_NAME {
                match known_by.chars().any(char::is_alphanumeric) {
                names.extend(rows(path.into_owned(), table));
                None => (name, *g, self.header().imports.fixity_brought(name, *g)),
                None => (self.asked.named(table, &it.row.spelling).pop())
                None if (*leads_here)? => Some((&it.row, Err(it.of.0.clone()))),
                says.words.push((Of::AModule, child.clone()));
                self.frames.is_declared_in_the_sections(name);
                shared.binary_search(&part).is_err() && !opens(part) && !words.contains(part)
                Some((row, _)) => sealed(row.global).then_some((row, Ok(row.global))),
                Some(lent) => (name, *g, self.frames.fixity(lent.at, name)),
                Some(Ok(own_view)) => Arc::clone(own_view),
                Some(to.module == table.module)
                Some(Visible::Cons(all)) => !all.iter().any(|g| as_declared(name, g)),
                Some(Visible::Global(g)) => !as_declared(name, g),
                table.block_in > 0
                this.named_on_a_line(&for_a_line)
                todo.extend(body.items.iter());
                true => self.mounts.written(whole),
                {
                || self.a_line_waits_with(name))
                }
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
            !declared.contains(g)
            !name.starts_with(antt_text::atoms::HOLE) && !name.ends_with(antt_text::atoms::HOLE)
            && !matches!(row().kind, GlobalKind::Field { .. })
            && (matches!(header.denotes(name), Some(Visible::Cons(_)))
            && *row().name == *name
            &names,
            &self.covered_for_good(),
            &self.qualifiers_for_good(decls),
            (a.at.start, a.at.end, &a.spelling, &a.names).cmp(&(
            (all.filter(|it| it.1.1 || f.names.contains_key(it.0))).map(|it| &**it.0)
            (all.into_iter())
            (all.iter().copied().chain(self.header().imports.asked())).collect();
            (home.zip(self.module_name.as_deref()))
            (names, passes)
            (Of::BeginsAPath, first.to_string())
            (says.passed_on, says.passed_on_by) = self.passed_on();
            (says.words).extend(declared.map(|it| (Of::Declared, it.to_string())));
            (says.words).extend(words.into_sorted().map(|it| (Of::AWord, it.to_string())));
            (self.covered_on_the_way.borrow_mut()).push(Covered { at, ..covered });
            (self.shares_with_the_header(it) && !self.a_line_waits_with(it))
            (self.syntax.iter()).any(|(known_by, ..)| {
            ))
            .chain(behind_a_word.map(|s| s.3.clone()));
            .chain(brought)
            .chain(heads.iter().cloned())
            .chain(known_by)
            .chain(self.taken_anywhere(decls));
            .chain(self.taken_from().map(|(path, _)| entry(&path)))
            .chain(shared.chain(waiting).map(String::from))
            .chain(waiting.map(|leaf| leaf.local()))
            .collect()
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
            .filter(|(_, g)| said.is_an_instance(*g))
            .filter(|(_, table)| table.taken_at.is_empty() || self.holds_the_block(table))
            .filter(|(name, _)| {
            .filter(|(name, _, fixity)| closed(name) || fixity.is_some())
            .filter(|(name, fixity)| closed(name) || fixity.is_some())
            .filter(|(q, _)| !taken.contains(&q.characters()))
            .filter(|(q, table)| {
            .filter(|it| self.shares_with_the_header(it));
            .filter(|name| fixity::is_operator_name(name) && alone(name))
            .filter(|same| same.len() > 1)
            .filter(|t| in_blocks || !inside(t).is_ok_and(|k| all[k].1.contains('.')))
            .filter_map(|(name, g)| as_declared(name, g).then_some(*g))
            .filter_map(|(spelling, told)| {
            .filter_map(|tok| self.text(tok).rsplit('.').next());
            .flat_map(|c| {
            .flat_map(|d| self.group_names(*d).into_iter().flatten())
            .map(|(_, g, fixity)| (g, fixity))
            .map(|(name, fixity)| (name.to_string(), fixity))
            .map(|(name, g)| (g, self.header().imports.passes(name, g)));
            .map(|(name, g)| (name, self.globals.get(g).name.to_string()))
            .map(|(name, g)| match self.frames.innermost(name) {
            .map(|(q, _)| q.to_string())
            .map(|(q, table)| (q.to_string(), table.module.clone()))
            .map(|(tok, ..)| self.text(tok))
            .map(|name| (name, fixity(name)))
            .map(|name| name.to_string())
            .map(|same| same[0])
            // (a plug-in reads the body of its bracket later, perhaps by a narrower rule for names than antt's)
            // (a refused line may have the name)
            // (no mark: a reading by names alone does not come here, and must find the same leaves unused)
            // (where the path leads to another table, it takes the item to tell whether that has it too)
            // (which module a file is holds for every text, but for this file's own items)
            _ = beside.map(|item| self.fields_or_constructors(item));
            _ => None,
            admit.can_stand_on_a_line(may_stand);
            admit.free_for_a_use_line(&free, &under_a_name);
            all.sort_by_key(|it| &it.0.spelling);
            all[from..].iter().take_while(alike).any(|of| of == it)
            at,
            at.ok().map(|at| of[at].1.clone())
            at: *at,
            atoms::atoms(name).all(|part| {
            beside_a_shelf: false,
            beside_a_shelf: true,
            but: &listed,
            but: &|_| false,
            but_of: &above,
            but_of: &|_| false,
            by_table.extend(once.map(|it| (table.module.clone(), Arc::clone(&it.0))));
            clippy::disallowed_methods,
            clippy::disallowed_methods,
            clippy::disallowed_methods,
            clippy::disallowed_methods,
            clippy::disallowed_methods,
            covered: self.covered_for_good(),
            false => self.finds_cold(self.span(at), |s| {
            false => Vec::new(),
            for (name, _) in beside.names.iter().filter(|_| !of.unlisted.is_empty()) {
            for child in declared.chain(given) {
            for it in of.unlisted.iter().filter(alone) {
            for row in alone.filter(|rows| rows.len() == 1).flatten() {
            heads,
            held: admit.prints().then_some(&held),
            held: Some(held),
            here.is_some_and(|here| ModuleExports::seen_whole_from(module, here))
            here: self.file,
            here: self.file,
            if free(&path) && mounted == (path != whole) {
            if let cst::Decl::Module { params, body, .. } = self.cst.decl(self.unwrap_private(d).1)
            if let Some(fixity) = self.fixity_brought(name) {
            if self.lookup_blocks(name).is_none() {
            if taken.contains(&q.characters()) {
            let (mut names, mut passes) = (of.names.clone(), of.passes.clone());
            let a_file = self.plugins.leave_to_a_file(&row.table.module);
            let alike = |of: &&Behind| (&of.text, &of.module) == (&it.text, &it.module);
            let all = &|_| true;
            let all = (names
            let all = (names.not_on_a_shelf().iter()).chain(names.sealed_on_the_shelf(true));
            let all = all.filter(|row| row.unfold && sealed(row.global));
            let all = f.shared.sorted();
            let alone = rows.chunk_by(|a, b| a.spelling == b.spelling);
            let alone = |it: &&Behind| !has(&beside.unlisted, it);
            let at = of.binary_search_by(|it| (*it.0).cmp(name));
            let behind = self.behind_a_qualifier(q.characters(), table, unlisted.as_deref_mut());
            let bodies = (0..self.toks.len() as u32).map(TokIx);
            let bodies = bodies.filter(|t| self.toks.kind(*t) == TokKind::SyntaxBody);
            let brought = self.brought.iter().map(String::as_str);
            let counts = |row: &Import| {
            let declared = self.declared_children().map(|c| c.to_string());
            let declared = taken.filter(|name| !atoms::has_a_hole(name));
            let first = antt_text::show::first_name(path.characters());
            let free = |name: &String| {
            let free: Vec<String> = (std::iter::once("X".to_string()))
            let from = all.partition_point(|of| (&of.text, &of.module) < (&it.text, &it.module));
            let given = self.given_children.iter().map(Unmarked::to_string);
            let heads = of.heads.iter().filter(|head| !not_of.heads.contains(head));
            let here = self.module_name.as_deref();
            let home = self.homes.get(&self.globals.file_of(g));
            let home = |file| self.homes.get(&file).map(String::as_str);
            let in_brackets = bodies.map(|t| self.text(t)).flat_map(|body| {
            let known_by = self.syntax.iter().map(|syntax| &*syntax.0);
            let late = late.filter_map(|it| match it.found.get() {
            let late = names.late().filter(|it| it.row.unfold);
            let leads_here = std::cell::LazyCell::new(|| {
            let may_stand = self.leaving_no_mark(|this| {
            let mut all = self.header().imports.held_against(name).map(|m| m.global);
            let mut all = Vec::from_iter(all.map(|row| (row, Ok(row.global))).chain(late));
            let mut theirs: TextMap<&str, Vec<&str>> = Default::default();
            let names = (0..self.toks.len() as u32).map(TokIx).filter_map(|t| {
            let names = self.asked.all_of(table).some_names();
            let once = (!self.homes.is_empty()).then(|| table.passed_on_once(&counts, &home));
            let once = once.filter(|it| it.1.binary_search(&self.file).is_err());
            let one = (all.next()).filter(|g| all.next().is_none() && said.is_a_pattern(*g));
            let passing = behind.iter().filter(|b| !b.passes.is_empty());
            let path = match mounted {
            let row = self.globals.get(*g);
            let rows = once.map_or(table.names.not_on_a_shelf(), |it| &it.2);
            let sealed = |g| admit.is_sealed(g);
            let seen = a_file.then(|| match self.held(&row.table.module) {
            let tables = self.taken_from.sorted();
            let taken = self.taken_anywhere(decls).into_iter();
            let under_a_name: Vec<String> = (self
            let words: TextSet<&str> = all.flat_map(atoms::atoms).chain([""]).collect();
            match self.cst.decl(self.unwrap_private(d).1) {
            mine.dedup();
            mine.extend_from_slice(theirs);
            mine.sort();
            module: self.as_a_warning_says(&row.table.module),
            module: self.as_a_warning_says(&table.module),
            names,
            names,
            names.extend(behind.into_iter().map(|b| (b.path, b.item)));
            names: vec![member.to_string()],
            openers: (self.syntax.iter().filter(|s| !s.3.contains(' ')))
            operators,
            passed_on: Vec::new(),
            passed_on_by: Vec::new(),
            passes,
            passes.extend(passing.map(|b| (b.path.clone(), b.passes.clone())));
            passes.sort_by(|a, b| a.0.cmp(&b.0));
            patterns,
            qualifiers: self.qualifiers_for_good(&[]),
            reason = "the ids are of rows of tables that a line names"
            reason = "the ids are of rows that the header's lines asked a table for"
            reason = "the ids are of rows that the header's lines asked a table for"
            reason = "the ids are of rows that the header's lines asked a table for"
            reason = "the list goes to the unfolding help alone, which is shown only when a declaration is refused"
            renamed,
            return None;
            return self.err(*at, format!("`{word}` begins this syntax, and a name or a module is brought in under that spelling too: bring one of the two in under another name (`… as …`)"));
            rooted,
            rooted: false,
            said,
            said,
            says,
            says.taken_from = tables.map(|(_, table)| table.module.clone()).collect();
            self.asked.behind_a_qualifier(table);
            self.header()
            self.names.iter().any(|it| it.1 == g) || self.unlisted.iter().any(|it| it.has(g.0))
            self.spellings_brought(self.header().imports.asked().chain(self.lent()).collect());
            Some((name.to_string(), one?))
            Some(self.behind_the_row(from, row, seen?))
            spelling: path,
            spelling: q.to_string(),
            spellings: spellings.collect(),
            taken,
            taken_from: Vec::new(),
            through: (self.holds_the_block(table)).then(|| self.as_a_warning_says(table.home())),
            through: Some(self.as_a_warning_says(&table.module)),
            true => Ok(()),
            true => self.header().imports.unasked_operators(),
            unlisted,
            Vec::from_iter(heads.map(|head| (Of::AsAName, head.clone())))
            Visible::Cons(all) if all.len() == 1 => Some((name.to_string(), all[0])),
            Visible::Global(g) => Some((name.to_string(), g)),
            words: (modules.chain(both).chain(self.libraries_named())).collect(),
            written_behind((q, beside), table, &asked, &below, all, &covers, unlisted)
            {
            |name| match self.frames.means(name).as_ref().map(|it| &*it.it) {
            |path: &str| !taken.contains(&path.split('.').next().expect("a name has a segment"));
            }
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
            })
            })
            })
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
        #[expect(
        #[expect(
        #[expect(
        #[expect(
        #[expect(
        &mut self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        (!names.is_empty()).then(|| Covered {
        (covered.into_iter().map(HeaderWarning::Covered)).collect()
        (decls, mounted): (&[DeclId], bool),
        (head, member): (&str, &str),
        (heads, says)
        (item, at): &(GlobalId, Span),
        (listed.collect(), by_table)
        (names, passes)
        (names.iter())
        (own, others, [alone, parts])
        (path, rooted): (String, bool),
        (self.brought).extend(preludes.iter().map(|(name, _)| name.clone()));
        (self.covered_names().iter())
        (self.fixity_brought(name)).filter(|_| shared && self.shares_with_the_header(name))
        (self.frames.spellings()).chain(self.names_alone.iter().map(String::as_str))
        (self.header().imports.fixity(name)).filter(|_| layers::takes_a_fixity(name))
        (self.header().qualifiers.sorted())
        (self.names).retain(|it| theirs.contains(&it) && alike(&it.0));
        (self.names, self.passes) = list(&self, other);
        (self.opened_alone, self.operator_parts) = (alone, parts);
        (self.operators).retain(|it| other.operators.contains(it) && named(it.0));
        (self.says.openers).extend_from_slice(&other.says.openers);
        (self.says.spellings).extend_from_slice(&other.says.spellings);
        (self.says.words).extend(other.says.words.iter().cloned().chain(alone));
        (self.shares_names && takes(Constructor) && !takes(Declaration))
        (self.taken_among(decls, false).into_iter().chain(blocks)).collect()
        (table, row, seen): (&ModuleExports, &ModuleRow, &ModuleExports),
        (there.iter().any(|r| self.covers(item.global, r))).then(|| Covered {
        (told, used)
        (written.map(entry))
        );
        );
        )]
        )]
        )]
        )]
        )]
        //
        // (a child of the module is in the module's scope, where it hides a library of its spelling)
        // (a line may unfold what this file or a module above declares, whatever its row says)
        // (a name may be read more than once)
        // (a parameter of a `module _` block may be an operator too, and is read together with one that shares a part with it)
        // (a qualifier's first segment too: in a group that binds it, what could be printed behind it is written otherwise)
        // (a token that begins with the opener of syntax that the header brings is lexed as a use of that syntax, and so is a token that
        // (a word that is a qualifier in one scope alone may be an item's name in the other, so it is marked as a name)
        // (among them are the names that `open` lines bring and the blocks' parameters, whose fixities are looked at where each is in force)
        // (In a text the prelude's operators are printed as what a line brings is, `¬ A`. A module that a host program builds keeps their whole names, since the host may give
        // (Not a constructor: ways go by whole names, which two constructors may share. Nor a field, which is read through its record, nor an operator, whose fixity goes with its name. Nor by a dotted name: a term cannot reach its own module by a path.)
        // (Not into a part, nor into a plug-in's module: any question to a table that has syntax counts as going through all of it, [`Asked::of`], whether
        // (only a file that prints something is held to the rows that lead to these items)
        // (Only sealed definitions whose row gives the right to unfold. Those are few, and the test of each spelling looks through the modules that the header names.)
        // (so that nothing is printed or advised by a name of the prelude's that is refused above the file's own declaration or `open` line)
        // (That an item is also brought under a qualifier's first segment is said apart. `Prim` is always such a segment.)
        // (the item beside a module's name is looked at whatever rows the module has, since a file is not held to all of them)
        // (the item that is spelled like the module)
        // (the parts that stand in the list more than once)
        // (what only one of the two leaves unlisted is listed)
        // (where `quote {◌}` is brought in, nothing else is called `quote`)
        // And what stands behind a module that such a module's table has a row for, `Q.AA.x` after `pub use lib.A as AA`, and so on through a chain of
        // is such a syntax's word)
        // names one module ([`Self::qualifier_is_new`]). Left out: a row that a member of an item spelled `Q` covers, and one that denotes
        // or not a report prints anything, and nothing would hold that to the row that led there.)
        // several things (constructors that share a spelling). (The display sorts the ways: `antt_text::show::Ways`.)
        // something else the spelling of a part of one.)
        // the file holds it, else the row's, which is the view from outside.
        // them. Each table is taken as the reader of a path takes it ([`Self::module_below`]): the file's own view of the module if
        // What a module has that the header brings under a qualifier, `Q.x`. The header's own checks see to it that `Q`
        [Vec<String>; 2],
        admit.brought(
        admit.header_brings(says);
        admit.instances_brought(instances.collect(), self.globals.for_the_session());
        admit.names_pass(passes, unlisted);
        admit.operators(&own, &others);
        admit.patterns_brought(self.patterns_brought());
        admit.qualifiers_begin_with(&heads);
        admit: &mut dyn Admit,
        all.any(|it| self.last_name(it.local()) == name)
        all.dedup();
        all.extend(self.header().imports.spellings());
        all.extend(self.parameters_anywhere(decls));
        all.retain(|name| atoms::has_a_hole(name));
        all.sort_unstable();
        also: Vec<(String, GlobalId)>,
        at: Span,
        brought: &[(String, GlobalId)],
        clippy::disallowed_fields,
        clippy::disallowed_methods,
        covered
        covered.dedup();
        covered.extend(self.covered_on_the_way.borrow().iter().cloned());
        covered.sort_by(|a, b| {
        covered.sort_by_key(|c| (c.at.start, c.at.end));
        decls: &[DeclId],
        decls: &[DeclId],
        decls: &[DeclId],
        either(&mut self.covered, &other.covered);
        either(&mut self.heads, &other.heads);
        either(&mut self.taken, &other.taken);
        for (_, table) in self.taken_from.of_files() {
        for (name, at) in Vec::from_iter(all.map(|it| (*it.0, it.1[0].0))) {
        for (q, table) in self.header().qualifiers.sorted() {
        for (whole, table) in self.taken_from.of_files() {
        for_a_text: bool,
        if for_a_text && admit.prints() {
        if for_a_text && admit.prints() {
        if for_a_text {
        if let Some((word, .., at)) = behind_a_word.find(|s| says.spellings.contains(&s.0)) {
        if let Some(covered) = self.covered_by_the_walk.borrow_mut().take() {
        if self.mentioned.is_some() {
        let (_, operators, [alone, _]) = self.operators_for_good(&[], &names);
        let (all, operators) = (Vec::new(), self.header().imports.unasked_operators());
        let (header, all) = (&self.header().imports, self.frames[FILE].below.get(name));
        let (heads, mut says) =
        let (heads, mut says) = self.spellings_brought(self.header().imports.asked().collect());
        let (mut names, mut passes) = self.brought_for_good(&[], operators, Some(&mut unlisted));
        let (mut names, mut passes) = self.brought_for_good(decls, preludes, Some(&mut unlisted));
        let (own, others, [alone, parts]) = self.operators_for_good(decls, &names);
        let (their_names, their_passes) = list(other, &self);
        let [item] = self.asked.named(table, head)[..] else {
        let above = |module: &str| {
        let alike = |name: &str| passes(&self.passes, name) == passes(&their_passes, name);
        let all = self.frames[FILE].below.sorted_where(shares);
        let all = self.toks.in_blocks.get().map_or(&[][..], |it| it);
        let all = self.toks.in_blocks.get().map_or(&[][..], |it| it);
        let all = Vec::new();
        let alone = (all.iter().filter(|name| alone(name)))
        let alone = [alone(&self, other), alone(other, &self)].concat();
        let alone = |name: &str| {
        let alone = |of: &Told, not_of: &Told| {
        let as_declared = |name: &str, g: &GlobalId| self.is_declared_here_as(name, *g);
        let asked = |table: &ModuleExports, beside: Option<GlobalId>| {
        let behind_a_word = self.syntax.iter().filter(|s| s.3.contains(' '));
        let below = |from: &ModuleExports, row: &ModuleRow| {
        let beside = self.shared(q);
        let blocks = all.iter().filter(|it| it.2.0 && !it.1.contains('.'));
        let blocks = blocks.map(|it| &*it.1);
        let both = both.map(|head| (Of::AsAName, head.clone()));
        let both = heads.iter().filter(|head| items.contains(head.as_str()));
        let closed = |name: &str| {
        let covers = |item: GlobalId, row: &Import| self.covers(item, row);
        let declared = (self.held_as).map(|held| Apart {
        let declared = admit.takes_names_unlisted().then_some(Apart {
        let declared: Set<GlobalId> = (names.iter())
        let either = |mine: &mut Vec<String>, theirs: &[String]| {
        let entry = |path: &Unmarked<'_>| {
        let fixity = |name| self.frames.fixity(self.frames.top(), name);
        let free =
        let free = |name: &&str| self.lookup_local(name).is_none() && !self.is_lent_alone(name);
        let from = self.modules_begun.last().map_or(0, |it| it.0);
        let from_below = |g: GlobalId| {
        let has = |all: &[Behind], it: &Behind| {
        let heads: Vec<String> = (self.header().qualifiers.sorted())
        let held = |g| admit.held_as(g);
        let inside = |t: &TokIx| all.binary_search_by_key(t, |it| it.0);
        let instances = (self.header().imports.asked().flat_map(named))
        let is_def = |g: GlobalId| unmarked.get(g).kind.may_be_unfolded();
        let lent = |it| OpenedHere { lent: true, ..it };
        let lent = |name: &str| match self.lookup_blocks(name)? {
        let list = |of: &Told, beside: &Told| {
        let listed = by.into_sorted().map(|(whole, by)| (whole, by.to_string()));
        let listed = |table: &ModuleExports| table.file == self.file || table.whole;
        let marked = |name: &str| {
        let modules = heads.iter().map(|head| (Of::AModule, head.clone()));
        let mut all = (self.waiting_lines.iter()).flat_map(|it| it.0.leaves(false, false));
        let mut all: Vec<&str> = self.taken_anywhere(decls);
        let mut behind_a_word = self.syntax.iter().filter(|s| s.3.contains(' '));
        let mut by: TextMap<String, &str> = Default::default();
        let mut by_table = Vec::new();
        let mut covered = self.covered_names();
        let mut covered = Vec::from_iter(shared.filter_map(|it| self.covered_under(it.0, it.1)));
        let mut named: Vec<&str> = Vec::new();
        let mut names = self.header().imports.asked_alone();
        let mut names = Vec::new();
        let mut own: WithFixities<String> = (decls.iter())
        let mut parts: Vec<String> = shared.iter().map(|part| part.to_string()).collect();
        let mut passes = self.header().imports.passing();
        let mut patterns = self.patterns_brought();
        let mut shared: Vec<&str> = all.iter().flat_map(|name| atoms::atoms(name)).collect();
        let mut taken = says.spellings.clone();
        let mut taken = Vec::new();
        let mut todo: Vec<DeclId> = decls.to_vec();
        let mut todo: Vec<DeclId> = decls.to_vec();
        let mut unlisted = Unlisted { all, declared };
        let mut unlisted = Unlisted { all, declared };
        let mut unlisted = unlisted.all;
        let named = |g: GlobalId| {
        let named = |name| {
        let names = self.covered_by(*item, &self.as_this_file_sees(table));
        let opens = |part: &str| {
        let others = (brought.iter())
        let passes = |of: &[(String, Passes)], name: &str| {
        let preludes = match for_a_text {
        let preludes = taken.filter(|name| self.is_the_preludes(name));
        let renamed = (names.extract_if(.., |(_, g)| self.is_of_this_module(*g)))
        let renamed = |name: &str, g: &GlobalId| {
        let row = || self.globals.get(g);
        let rows = |behind: String, table: &ModuleExports| -> Vec<(String, OnALine)> {
        let said = self.globals.looks().as_its_table_says();
        let said = self.globals.looks().as_its_table_says();
        let said = self.globals.looks().as_its_table_says();
        let said = self.globals.looks().as_its_table_says();
        let said = self.globals.looks().as_its_table_says();
        let says = HeaderSays {
        let shared = self.frames.lines().flat_map(|it| it.shared.sorted());
        let shared = self.frames.outward().flat_map(|(_, f)| {
        let shared = self.frames[FILE].shared.contains_key(name) || self.a_line_waits_with(name);
        let shared: Vec<&str> = (shared.chunk_by(|a, b| a == b))
        let shares = |it: &&str| {
        let spellings = (items.sorted().map(|it| it.to_string()))
        let table = (self.frames.qualifier(q)).filter(|_| self.shared(q) == Some(shared.0))?;
        let table = (table, false);
        let taken = (self.taken(decls, true).into_iter())
        let taken = self.taken(decls, false);
        let taken = self.taken_anywhere(decls).into_iter();
        let taken = self.taken_before_a_dot(decls);
        let taken = self.taken_before_a_dot(decls);
        let taken = self.taken_before_a_dot(decls);
        let taken: TextSet<&str> = self.taken_among(decls, false).into_iter().collect();
        let takes = |so| all.is_some_and(|all| all.iter().any(|it| it.1 == so));
        let theirs: TextSet<_> = other.renamed.iter().collect();
        let theirs: TextSet<_> = their_names.iter().collect();
        let there = self.asked.named(seen, member);
        let told = Told {
        let unlisted = unlisted.all;
        let unmarked = self.globals.looks().for_words_and_the_editor();
        let used = self.used_in_force().into_iter().map(lent).collect();
        let variables = self.locals.iter().filter_map(|it| it.name.as_deref());
        let waiting = (self.waiting_lines.iter()).flat_map(|it| it.0.leaves(false, false));
        let waiting = (self.waiting_lines.iter()).flat_map(|it| it.0.leaves(false, false));
        let waiting = (waiting.map(|it| self.last_name(it.local())))
        let words: TextSet<&str> =
        let written = self.read_as_libraries.iter().chain(&self.behind_package);
        match brought == own {
        mut unlisted: Option<&mut Unlisted<'_>>,
        named
        names
        names.extend(also);
        names.extend(self.frames.spellings().filter(free).filter_map(lent));
        names.retain(|(name, g)| self.globals.file_of(*g) != self.file || renamed(name, g));
        names.retain(|(s, _)| !taken.contains(&s.as_str()));
        Ok(())
        own.dedup_by(|a, b| a.0 == b.0);
        own.sort_by(|a, b| a.0.cmp(&b.0));
        parts.dedup();
        passes.sort_by(|a, b| a.0.cmp(&b.0));
        patterns.retain(|it| names.contains(it));
        q: &str,
        q: &str,
        reason = "a file whose report asks of an entry is held to what these tables say of the name (session/walks.rs)"
        says.sort();
        says.sort();
        says.spellings.extend(preludes.map(str::to_string));
        sealed: &dyn Fn(GlobalId) -> bool,
        self
        self.brought = says.spellings.clone();
        self.brought.dedup();
        self.brought.sort();
        self.covered_in(table, q, shared)
        self.globals.file_of(g) == self.file && g.0 >= from
        self.globals.marks().for_what_is_printed(|| {
        self.header().imports.asked().filter_map(marked).collect()
        self.header_told = true;
        self.is_of_this_module(g)
        self.opened_alone = alone;
        self.patterns.retain(|it| other.patterns.contains(it));
        self.qualifiers.retain(|it| other.qualifiers.contains(it));
        self.renamed.retain(|it| theirs.contains(&it));
        self.says.sort();
        self.taken_among(decls, true)
        self.tell_of_the_header(&[], false, admit)
        self.those_that_pass_terms_apart(&mut names, &mut passes);
        self.those_that_pass_terms_apart(&mut names, &mut passes);
        self.unlisted.retain(|it| has(&other.unlisted, it));
        shared.sort_unstable();
        table: &Arc<ModuleExports>,
        table: &Arc<ModuleExports>,
        taken
        taken.chain(self.lent()).chain(variables).collect()
        taken.into_iter().map(|tok| self.text(tok)).collect()
        taken.retain(
        unlisted.sort_by(|a, b| (&a.text, &a.module).cmp(&(&b.text, &b.module)));
        unlisted: Option<&mut Unlisted<'_>>,
        use layers::Takes::{Constructor, Declaration};
        while let Some(d) = todo.pop() {
        while let Some(d) = todo.pop() {
        WithFixities<GlobalId>,
        WithFixities<String>,
        }
        }
        }
        }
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
    #[expect(
    ) -> (
    ) -> (ByName<GlobalId>, ByName<Passes>) {
    ) -> Option<Covered> {
    ) -> Option<Covered> {
    ) -> SResult<()> {
    ) -> Vec<(String, OnALine)> {
    ) -> Vec<Reached> {
    ) {
    )]
    /// ([`Admit::can_stand_on_a_line`], [`Admit::free_for_a_use_line`]).
    /// ([`Self::covered_names`]); and the bare names that constructors share with those that lines bring, which do not say which one is meant.
    /// ([`Self::covers`]). `seen`: the module's table as the path would go on by it. `path`: the path as it is written, up to `head`, and whether it stands behind `package`. `at`: where it
    /// [`HeaderSays::passed_on`], with the best-ranked module ([`antt_text::show::Ways::rank`]) where several pass an item on. Left out: an item that the module itself declares, a private row, a row that denotes several
    /// [`Self::fixity_brought`], if the file's constructors share `name`.
    /// [`Self::tell_of_the_header`] for a module that a host builds, whose `use` lines have been read one by one ([`Self::use_line`]). What its groups will declare is not known
    /// `also`: names that count as brought though no line asks for them. `unlisted`: as for [`written_behind`].
    /// `for_a_text`: there is a text, into which a reader can paste a line. If not, what only advice for such a line goes by is left untold
    /// `in_blocks`: in named blocks too. (A printer knows where their names hold.)
    /// A path of this text has come to `table`, another module's, which has under `head` an item and the row `row` that denotes a module, and goes on by the one name `member`, a
    /// and may yet refuse it.
    /// by text and module
    /// declaration is refused, but its name is entered, and the file's own names are looked up first.
    /// frame by now, and `brought` is what [`Admit::brought`] was told. It goes by the file's text alone, as [`Self::brought_for_good`] does. Left out: an
    /// in a `module _` body or in a `mutual` block. Of a host's term: what the host has bound around it.
    /// is pasted into the file goes down the `mod` lines. So not a qualifier whose line comes to its module through a row: from such a one a path goes down only
    /// is told with the group: [`Admit::blocks_bind`].)
    /// Items of the module that are lent under other names alone: the lent name, and the declared one. They go by names, not by rows, since the kernel hides a promised definition from the walk
    /// level or in a `module _` body, and names what it brings), and what a declaration there would declare. Such a
    /// member of the item, which is what the path then means. What the reader is warned of, if the module has that name too, as another thing
    /// names that mean something else in the term, so that an own item of such a name is not written bare
    /// one answer for the whole file, whenever a text is printed. Left out: what an `open` brings (it stands at the top
    /// operator with a name part that occurs twice among the operators of the file and of its imports. Two that share a part are read
    /// other modules' tables and empties the list. A module that is all header asks those tables for the covered names here and nowhere else, so without this its cached file would
    /// outlive an edit that changes them.
    /// plug-in's syntax, or that is a name of the file or of its `use` lines too (restriction R1).
    /// Refuses the fixity `own`, which is given to the shared name at `at`, unless it is the one that was `brought`.
    /// Spellings that the file may be able to write and antt does not print by: `lib.A.x`, by the whole name of a module that a `use` line names; if `mounted`,
    /// stands.
    /// The first segments of the qualifiers, sorted; and what [`Admit::header_brings`] is told of them, of the names `items`, of syntax and of libraries, unsorted.
    /// The fixity with which the header brought `name`. None for a closed operator, whose fixity is never read.
    /// The header has been read, and no declaration yet: tells the session of it ([`Admit::header_brings`] and what is said after it). `decls`: the file's declarations.
    /// The header has brought its constructors. A name that they share with the file's is the file's from now on, with their fixity.
    /// The qualifiers of the header that [`Self::brought_for_good`] goes through, each with the whole name of its module: those from which a path that
    /// The spellings of the parameters of every `module _` block of the file, whose declarations are `decls`.
    /// The spellings that a declaration or an `open` line takes anywhere in the file, whose declarations are `decls`: at the top level,
    /// The spellings that a declaration takes there. They are names of the module; what an `open` line brings is not.
    /// The spellings that a host lends or opens for its term, variables apart, the first name of each dotted path that it lends with no owner, and the names that it refuses.
    /// The texts `Q.x` that mean a member of an item `Q` and not the `x` of the module that the header brings under the same spelling
    /// The walk was the reading of the name at `at`: what it met covered on its way is warned of there. Only a reader of names says this ([`Asked::was_the_reading_of`]).
    /// The words of [`Of::BeginsAPath`]. (A host's lines have no text, so they go by the modules that they take names from.)
    /// things or a field, a row under another name than the item's own, and an item from whose own module the header takes names.
    /// those that pass the tests of [`Self::unfolded`]. (Asked when the header has been read, with no block of the file open. What the blocks around a group bind
    /// together (spec §2.4, restriction R2), and the other may have no fixity. And one with a part that begins with the opener of a
    /// What [`Admit::brought`] is told; `decls` are the file's declarations. It goes by the file's TEXT alone, so that it is
    /// What [`Admit::can_stand_on_a_line`] is told: of `names`, which are the sealed among what [`Admit::brought`] was told and [`Self::written_the_long_way`],
    /// What [`Admit::operators`] is told, and [`Self::opened_alone`] with [`Self::operator_parts`]. `decls` are the file's declarations, whose fixity lines are in the
    /// What [`Admit::patterns_brought`] is told.
    /// What can be written behind `q`, a name for the module of `table`.
    /// What holds both in this scope and in `other`: a way to write something counts if both have it, and a spelling is taken if either takes it.
    /// What is taken outside the named blocks, and the names of the outermost of them.
    /// What the header and the text's paths are warned of, in the order of the places. To be asked once the whole text is read and before [`Self::asked`], which hands over what was asked of
    /// What the header's shared spellings cover ([`Covered`]), in the order of the places.
    /// What the scope says of names in which this scope checker has read a host's term. `names` has no item of the module, and no constructor, field or operator of the host's earlier modules.
    /// What the shared spelling `q` covers.
    /// where the file could also write the module's own whole path, which is not known here. (A named block has no children, so it is always kept.)
    /// Where the names of [`Self::taken_anywhere`] are written, or with no `opened` those of [`Self::declared_anywhere`].
    /// Whether `g` is an item of this module, and not of an entry's earlier module, which is the same file.
    /// Whether the file declares constructors alone under `name`, and the header brings some, or may yet.
    /// Whether this module declares `g` under `name`. (A field's row has the field's name alone, which a definition may have too.)
    /// whose first segment a declaration or an `open` line anywhere in the file takes.
    /// With it come the names that pass terms, for [`Scoped::opened`].
    /// with the path at which the file's mounts put the library in place of its name, where that is another. They are candidates for [`Self::named_on_a_line`], which tests each. Left out, as in [`Self::brought_for_good`]: those
    /// yet, so nothing is left out for a declaration's sake, as it is in a text: a name counts as taken from the group on that declares it.
    fn a_line_waits_with(&self, name: &str) -> bool {
    fn covered_names(&self) -> Vec<Covered> {
    fn fixity_brought(&self, name: &str) -> Option<Fixity> {
    fn is_of_this_module(&self, g: GlobalId) -> bool {
    fn lent(&self) -> impl Iterator<Item = &str> {
    fn libraries_named(&self) -> Vec<(Of, String)> {
    fn parameters_anywhere(&self, decls: &[DeclId]) -> Vec<&'a str> {
    fn passed_on(&self) -> (ByName<String>, ByName<crate::elab::PassedOn>) {
    fn patterns_brought(&self) -> Vec<(String, GlobalId)> {
    fn qualifiers_for_good(&self, decls: &[DeclId]) -> Vec<(String, String)> {
    fn shares_with_the_header(&self, name: &str) -> bool {
    fn spellings_brought(&self, items: TextSet<&str>) -> (Vec<String>, HeaderSays) {
    fn taken_among(&self, decls: &[DeclId], in_blocks: bool) -> Vec<&str> {
    fn taken_anywhere(&self, decls: &[DeclId]) -> Vec<&str> {
    fn taken_before_a_dot(&self, decls: &[DeclId]) -> TextSet<&str> {
    pub covered: Vec<String>,
    pub heads: Vec<String>,
    pub names: Vec<(String, GlobalId)>,
    pub operators: WithFixities<GlobalId>,
    pub passes: Vec<(String, Passes)>,
    pub patterns: Vec<(String, GlobalId)>,
    pub qualifiers: Vec<(String, String)>,
    pub renamed: Vec<(String, String)>,
    pub says: HeaderSays,
    pub taken: Vec<String>,
    pub unlisted: Vec<Behind>,
    pub(crate) fn and(mut self, other: &Told) -> Told {
    pub(crate) fn covered_for_good(&self) -> Vec<String> {
    pub(crate) fn header_warnings(&self) -> Vec<HeaderWarning> {
    pub(crate) fn the_stated_lines_are_read(&mut self, admit: &mut dyn Admit) -> SResult<()> {
    pub(crate) fn told_of_a_guest(&mut self) -> (Told, Vec<OpenedHere>) {
    pub(super) fn behind_a_qualifier(
    pub(super) fn brought_for_good(
    pub(super) fn covered_behind(
    pub(super) fn covered_in(
    pub(super) fn covered_under(&self, q: &str, shared: &(GlobalId, Span)) -> Option<Covered> {
    pub(super) fn declared_anywhere(&self, decls: &[DeclId]) -> Vec<&'a str> {
    pub(super) fn is_declared_here_as(&self, name: &str, g: GlobalId) -> bool {
    pub(super) fn named_on_a_line(&self, names: &[(String, OnALine)]) -> Vec<(String, OnALine)> {
    pub(super) fn operators_for_good(
    pub(super) fn restates(&self, brought: Fixity, (own, at): (Fixity, TokIx)) -> SResult<()> {
    pub(super) fn share_constructors_with_the_header(&mut self) {
    pub(super) fn shared_fixity(&self, name: &str) -> Option<Fixity> {
    pub(super) fn taken(&self, decls: &[DeclId], opened: bool) -> Vec<TokIx> {
    pub(super) fn tell_of_the_header(
    pub(super) fn what_the_walk_met_covered_stands_at(&self, at: Span) {
    pub(super) fn written_the_long_way(
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Debug, Default, PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a file's header brings into scope for the whole file, and what the session is told of it.
/// ([`Scoper::tell_of_the_header`]).
/// What the scope of a term that a host hands over says of names ([`Scoper::told_of_a_guest`]). Each list is one that a text's header tells the session
impl Told {
impl<'a, 't> Scoper<'a, 't> {
pub(crate) struct Told {
type ByName<T> = Vec<(String, T)>;
use antt_text::show::Behind;
use crate::elab::{HeaderSays, OfTheHeader as Of};
use super::*;
}
}
}
